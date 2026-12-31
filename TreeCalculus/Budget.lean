/-
# Evaluation under a step budget, exact at the threshold

The fuel-bounded evaluators `Tree.ap`, `Tree.apD` and `Tree.runDisp` bound the
depth of recursion, not the work: every recursive call receives the same
reduced fuel, so all they give is that fuel equal to the cost suffices
(`Tree.EvalC.ap`), and they may succeed with much less (`ap 2 idT leaf`
succeeds, though strict evaluation of `idT leaf` costs `4`;
`ap_succeeds_below_cost`). A checker that runs with a step budget needs more:
the budget must be one counter, threaded through the run, and the run must
succeed exactly when the evaluation costs at most the budget.

This module defines such evaluators. Each node first pays for its own step;
the first premise receives what is left, the second premise what the first
left over, and so on. `budgetC` charges the unit count of `EvalC`;
`budgetDisp` charges disp's count `EvalDisp` (memo off), including its two
free shortcuts inside an S step: a branch written as a constant function
`△ △ v` is read off for nothing (`kcCall`, disp's `kc`), and leaf and stem
heads cost nothing. Applied to a step-budgeted checker: if the checker's
counter is `budgetDisp`'s, then "out of budget" with budget `b` means exactly
"the application costs disp more than `b` steps, or diverges"
(`budgetDisp_eq_none_iff`), and a returned result is the result, with its
exact count (`budgetDisp_eq_some_iff`).

* `budgetCAux`, `budgetC`            strict evaluation under a threaded budget, unit count
* `budgetC_sound`                    a returned `(r, u)` is an `EvalC` run of cost `u ≤ b`
* `budgetC_eq_some_iff`              **`budgetC b a c = some (r, u) ↔ EvalC a c r u ∧ u ≤ b`**
* `budgetC_threshold`                **for a run of cost `n`: success with budget `b` iff
                                     `n ≤ b`, failure iff `b < n`**
* `budgetC_isSome_iff`, `budgetC_eq_none_iff`, `budgetC_none`   success iff some run costs at
                                     most `b`; failure iff none does, i.e. divergence or cost
                                     above `b`
* `budgetC_mono`, `budgetC_none_anti`   monotone in the budget
* `budgetC_ap`                       a budgeted success is found by `ap` with fuel `b`
* `kcCall`, `budgetDispAux`, `budgetDisp`   the same for disp's count, with the K-literal
                                     and C fast-path shortcuts
* `kcCall_budgetDisp_eq_some_iff`    **what a branch of an S step is charged: `kc y n`**
* `budgetDisp_sound`, `budgetDisp_eq_some_iff`, `budgetDisp_threshold`,
  `budgetDisp_isSome_iff`, `budgetDisp_eq_none_iff`, `budgetDisp_none`,
  `budgetDisp_mono`, `budgetDisp_none_anti`   **the same five facts for disp's count**
* `specWorkC`, `specWorkC_eq`        **the speculated work of `Tree.Bounded`, computed by the
                                     budgeted evaluator: `specWorkC = specWork`**
* `ap_succeeds_below_cost`, `budgetC_idT`, `budgetDisp_idT`   the audit's case: `ap 2`
                                     succeeds on `idT leaf`; `budgetC` succeeds exactly from
                                     budget `4`, `budgetDisp` exactly from budget `1`
* `budgetDisp_kLit`, `budgetDisp_cFast`   both shortcuts are charged nothing, kernel-checked
* `budgetC_omega`, `budgetDisp_omega`   `Ω Ω` fails at every budget

Not proved: the budget models a counter decremented once per charged step and
checked before each step; it says nothing about time or memory beyond that
count, and nothing about disp's memo (the count is the memo-off count, as in
`Tree.Disp`). The results apply to a checker whose counter is disp's count and
which stops as soon as that count would exceed the budget; that disp's checker
is such a checker is not checked here (`Tree.Disp`'s header cites disp's source
for the count itself). The fuel
argument of `budgetCAux`/`budgetDispAux` only makes the recursion structural;
the public evaluators fix it to `b + 1`, which the results show is enough.
-/
import TreeCalculus.Bounded

namespace TreeCalculus
namespace Tree

/-! ## Strict evaluation under a budget -/

/-- Strict evaluation under a budget `b`, charging `EvalC`'s unit count; `f`
is fuel that only makes the recursion structural (the public `budgetC` sets it
to `b + 1`). Each node pays its own step first; the first premise then runs
on what is left, the next on what that left over. Returns the result and the
budget used. -/
def budgetCAux : Nat → Nat → Tree → Tree → Option (Tree × Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, _, _ => none
  | _ + 1, _ + 1, leaf, z => some (stem z, 1)
  | _ + 1, _ + 1, stem u, z => some (fork u z, 1)
  | _ + 1, _ + 1, fork leaf y, _ => some (y, 1)
  | f + 1, b + 1, fork (stem x) y, z =>
    match budgetCAux f b x z with
    | none => none
    | some (xz, n1) =>
      match budgetCAux f (b - n1) y z with
      | none => none
      | some (yz, n2) =>
        match budgetCAux f (b - n1 - n2) xz yz with
        | none => none
        | some (r, n3) => some (r, n1 + n2 + n3 + 1)
  | _ + 1, _ + 1, fork (fork w _) _, leaf => some (w, 1)
  | f + 1, b + 1, fork (fork _ x) _, stem u =>
    match budgetCAux f b x u with
    | none => none
    | some (r, n) => some (r, n + 1)
  | f + 1, b + 1, fork (fork _ _) y, fork u v =>
    match budgetCAux f b y u with
    | none => none
    | some (yu, n1) =>
      match budgetCAux f (b - n1) yu v with
      | none => none
      | some (r, n2) => some (r, n1 + n2 + 1)

/-- Strict evaluation of `a c` under the step budget `b`: `some (r, used)` or
`none` ("out of budget"). -/
def budgetC (b : Nat) (a c : Tree) : Option (Tree × Nat) := budgetCAux (b + 1) b a c

theorem budgetCAux_sound : ∀ (f b : Nat) (a c r : Tree) (u : Nat),
    budgetCAux f b a c = some (r, u) → EvalC a c r u ∧ u ≤ b := by
  intro f
  induction f with
  | zero => intro b a c r u h; simp [budgetCAux] at h
  | succ f ih =>
    intro b a c r u h
    match b, a, c with
    | 0, a, c => simp [budgetCAux] at h
    | b + 1, leaf, z =>
      simp [budgetCAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.leaf z, by omega⟩
    | b + 1, stem u', z =>
      simp [budgetCAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.stem u' z, by omega⟩
    | b + 1, fork leaf y, z =>
      simp [budgetCAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.k y z, by omega⟩
    | b + 1, fork (stem x) y, z =>
      simp only [budgetCAux] at h
      rcases hx : budgetCAux f b x z with _ | ⟨xz, n1⟩
      · simp [hx] at h
      · simp only [hx] at h
        rcases hy : budgetCAux f (b - n1) y z with _ | ⟨yz, n2⟩
        · simp [hy] at h
        · simp only [hy] at h
          rcases h3 : budgetCAux f (b - n1 - n2) xz yz with _ | ⟨r', n3⟩
          · simp [h3] at h
          · simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨e1, l1⟩ := ih _ _ _ _ _ hx
            obtain ⟨e2, l2⟩ := ih _ _ _ _ _ hy
            obtain ⟨e3, l3⟩ := ih _ _ _ _ _ h3
            exact ⟨.s e1 e2 e3, by omega⟩
    | b + 1, fork (fork w x) y, leaf =>
      simp [budgetCAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.tleaf w x y, by omega⟩
    | b + 1, fork (fork w x) y, stem u' =>
      simp only [budgetCAux] at h
      rcases hx : budgetCAux f b x u' with _ | ⟨r', k'⟩
      · simp [hx] at h
      · simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e, l⟩ := ih _ _ _ _ _ hx
        exact ⟨.tstem e, by omega⟩
    | b + 1, fork (fork w x) y, fork u' v =>
      simp only [budgetCAux] at h
      rcases hy : budgetCAux f b y u' with _ | ⟨yu, n1⟩
      · simp [hy] at h
      · simp only [hy] at h
        rcases h2 : budgetCAux f (b - n1) yu v with _ | ⟨r', n2⟩
        · simp [h2] at h
        · simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨e1, l1⟩ := ih _ _ _ _ _ hy
          obtain ⟨e2, l2⟩ := ih _ _ _ _ _ h2
          exact ⟨.tfork e1 e2, by omega⟩

theorem EvalC.budgetCAux {a c r : Tree} {n : Nat} (h : EvalC a c r n) :
    ∀ f b, n ≤ b → b < f → budgetCAux f b a c = some (r, n) := by
  induction h with
  | leaf z =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rfl
  | stem u z =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rfl
  | k y z =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rfl
  | @s x y z xz yz r n1 n2 n3 _ _ _ ih1 ih2 ih3 =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e1 := ih1 f b (by omega) (by omega)
    have e2 := ih2 f (b - n1) (by omega) (by omega)
    have e3 := ih3 f (b - n1 - n2) (by omega) (by omega)
    simp [Tree.budgetCAux, e1, e2, e3]
  | tleaf w x y =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rfl
  | @tstem w x y u r n _ ih =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e := ih f b (by omega) (by omega)
    simp [Tree.budgetCAux, e]
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e1 := ih1 f b (by omega) (by omega)
    have e2 := ih2 f (b - n1) (by omega) (by omega)
    simp [Tree.budgetCAux, e1, e2]

/-- **Soundness.** A result returned under budget `b` is the result of strict
evaluation, and the budget used is its exact cost, at most `b`. -/
theorem budgetC_sound {b : Nat} {a c r : Tree} {u : Nat} (h : budgetC b a c = some (r, u)) :
    EvalC a c r u ∧ u ≤ b :=
  budgetCAux_sound _ _ _ _ _ _ h

/-- **Completeness at the threshold.** An evaluation of cost `n ≤ b` is found
under budget `b`, with `n` reported as used. -/
theorem EvalC.budgetC {a c r : Tree} {n b : Nat} (h : EvalC a c r n) (hb : n ≤ b) :
    budgetC b a c = some (r, n) :=
  h.budgetCAux _ _ hb (Nat.lt_succ_self b)

/-- **The budgeted evaluator is exact.** -/
theorem budgetC_eq_some_iff {b : Nat} {a c r : Tree} {u : Nat} :
    budgetC b a c = some (r, u) ↔ EvalC a c r u ∧ u ≤ b :=
  ⟨budgetC_sound, fun ⟨h, hb⟩ => h.budgetC hb⟩

/-- **Success exactly when some evaluation costs at most the budget.** -/
theorem budgetC_isSome_iff {b : Nat} {a c : Tree} :
    (budgetC b a c).isSome ↔ ∃ r n, EvalC a c r n ∧ n ≤ b := by
  constructor
  · intro h
    rcases e : budgetC b a c with _ | ⟨r, n⟩
    · simp [e] at h
    · exact ⟨r, n, budgetC_sound e⟩
  · rintro ⟨r, n, h, hb⟩
    simp [h.budgetC hb]

/-- **Out of budget exactly when no evaluation costs at most the budget.** -/
theorem budgetC_eq_none_iff {b : Nat} {a c : Tree} :
    budgetC b a c = none ↔ ¬ ∃ r n, EvalC a c r n ∧ n ≤ b := by
  rw [← budgetC_isSome_iff]
  cases budgetC b a c <;> simp

/-- **Out of budget means divergence or a cost above the budget.** -/
theorem budgetC_none {b : Nat} {a c : Tree} (h : budgetC b a c = none) :
    (∀ r n, ¬ EvalC a c r n) ∨ ∃ r n, EvalC a c r n ∧ b < n := by
  rw [budgetC_eq_none_iff] at h
  by_cases hex : ∃ r n, EvalC a c r n
  · obtain ⟨r, n, hn⟩ := hex
    exact .inr ⟨r, n, hn, by
      apply Nat.lt_of_not_le
      intro hle
      exact h ⟨r, n, hn, hle⟩⟩
  · exact .inl fun r n hn => hex ⟨r, n, hn⟩

/-- **The threshold.** For an evaluation of cost `n`, the budgeted evaluator
returns it, with `n` used, exactly from budget `n` on, and is out of budget
exactly below `n`. -/
theorem budgetC_threshold {a c r : Tree} {n : Nat} (h : EvalC a c r n) (b : Nat) :
    (budgetC b a c = some (r, n) ↔ n ≤ b) ∧ (budgetC b a c = none ↔ b < n) := by
  refine ⟨⟨fun e => (budgetC_sound e).2, h.budgetC⟩, ?_⟩
  rw [budgetC_eq_none_iff]
  constructor
  · intro hn
    apply Nat.lt_of_not_le
    intro hle
    exact hn ⟨r, n, h, hle⟩
  · rintro hlt ⟨r', n', h', hle⟩
    have := (h.det h').2
    omega

/-- **Monotone in the budget.** -/
theorem budgetC_mono {b b' : Nat} (hbb : b ≤ b') {a c : Tree} {p : Tree × Nat}
    (h : budgetC b a c = some p) : budgetC b' a c = some p := by
  obtain ⟨r, u⟩ := p
  obtain ⟨e, hu⟩ := budgetC_sound h
  exact e.budgetC (Nat.le_trans hu hbb)

theorem budgetC_none_anti {b b' : Nat} (hbb : b ≤ b') {a c : Tree}
    (h : budgetC b' a c = none) : budgetC b a c = none := by
  rcases e : budgetC b a c with _ | p
  · rfl
  · rw [budgetC_mono hbb e] at h; cases h

/-- A budgeted success is also found by the depth-bounded evaluator `ap` with
fuel `b` (the converse fails: `ap_succeeds_below_cost`). -/
theorem budgetC_ap {b : Nat} {a c r : Tree} {u : Nat} (h : budgetC b a c = some (r, u)) :
    ap b a c = some r := by
  obtain ⟨e, hu⟩ := budgetC_sound h
  exact ap_mono_le hu e.ap

/-! ## disp's count under a budget -/

/-- A branch of an S step, as disp runs it: a branch written as a constant
function `△ △ v` is read off for nothing; any other branch is run by `run`. -/
def kcCall (run : Tree → Tree → Option (Tree × Nat)) (x z : Tree) : Option (Tree × Nat) :=
  match x with
  | fork leaf v => some (v, 0)
  | _ => run x z

/-- disp's evaluation under a budget `b`, charging disp's count (memo off):
leaf and stem heads are free, K, S and triage dispatches cost one step each,
paid before their premises run, and inside an S step a branch written as a
constant function is read off for nothing (`kcCall`). As for `budgetCAux`,
`f` is structural fuel only. -/
def budgetDispAux : Nat → Nat → Tree → Tree → Option (Tree × Nat)
  | 0, _, _, _ => none
  | _ + 1, _, leaf, z => some (stem z, 0)
  | _ + 1, _, stem u, z => some (fork u z, 0)
  | _ + 1, 0, fork _ _, _ => none
  | _ + 1, _ + 1, fork leaf y, _ => some (y, 1)
  | f + 1, b + 1, fork (stem x) y, z =>
    match kcCall (budgetDispAux f b) x z with
    | none => none
    | some (xz, n1) =>
      match isK xz with
      | some w => some (w, n1 + 1)
      | none =>
        match kcCall (budgetDispAux f (b - n1)) y z with
        | none => none
        | some (yz, n2) =>
          match budgetDispAux f (b - n1 - n2) xz yz with
          | none => none
          | some (r, n3) => some (r, n1 + n2 + n3 + 1)
  | _ + 1, _ + 1, fork (fork w _) _, leaf => some (w, 1)
  | f + 1, b + 1, fork (fork _ x) _, stem u =>
    match budgetDispAux f b x u with
    | none => none
    | some (r, n) => some (r, n + 1)
  | f + 1, b + 1, fork (fork _ _) y, fork u v =>
    match budgetDispAux f b y u with
    | none => none
    | some (yu, n1) =>
      match budgetDispAux f (b - n1) yu v with
      | none => none
      | some (r, n2) => some (r, n1 + n2 + 1)

/-- disp's evaluation of `a c` under the step budget `b`: `some (r, used)` or
`none` ("out of budget"). -/
def budgetDisp (b : Nat) (a c : Tree) : Option (Tree × Nat) := budgetDispAux (b + 1) b a c

theorem isKLit_true {x : Tree} (h : isKLit x = true) : ∃ v, x = fork leaf v := by
  match x, h with
  | fork leaf v, _ => exact ⟨v, rfl⟩

theorem kcCall_of_not {run : Tree → Tree → Option (Tree × Nat)} {x : Tree} (z : Tree)
    (h : isKLit x = false) : kcCall run x z = run x z := by
  match x, h with
  | leaf, _ => rfl
  | stem _, _ => rfl
  | fork (stem _) _, _ => rfl
  | fork (fork _ _) _, _ => rfl

theorem kcCall_sound {run : Tree → Tree → Option (Tree × Nat)} {x z v : Tree} {m B : Nat}
    (hrun : ∀ v' m', run x z = some (v', m') → EvalDisp x z v' m' ∧ m' ≤ B)
    (h : kcCall run x z = some (v, m)) : ∃ n, EvalDisp x z v n ∧ m = kc x n ∧ m ≤ B := by
  cases hk : isKLit x
  · rw [kcCall_of_not z hk] at h
    obtain ⟨e, l⟩ := hrun _ _ h
    exact ⟨m, e, by simp [kc, hk], l⟩
  · obtain ⟨v', rfl⟩ := isKLit_true hk
    simp only [kcCall, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨1, .k _ _, by simp [kc, isKLit], Nat.zero_le _⟩

theorem kcCall_complete {run : Tree → Tree → Option (Tree × Nat)} {x z v : Tree} {n : Nat}
    (h : EvalDisp x z v n) (hrun : isKLit x = false → run x z = some (v, n)) :
    kcCall run x z = some (v, kc x n) := by
  cases hk : isKLit x
  · rw [kcCall_of_not z hk, hrun hk]; simp [kc, hk]
  · obtain ⟨v', rfl⟩ := isKLit_true hk
    cases h
    rfl

theorem budgetDispAux_sound : ∀ (f b : Nat) (a c r : Tree) (u : Nat),
    budgetDispAux f b a c = some (r, u) → EvalDisp a c r u ∧ u ≤ b := by
  intro f
  induction f with
  | zero => intro b a c r u h; simp [budgetDispAux] at h
  | succ f ih =>
    intro b a c r u h
    match b, a, c with
    | b, leaf, z =>
      simp [budgetDispAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.leaf z, by omega⟩
    | b, stem u', z =>
      simp [budgetDispAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.stem u' z, by omega⟩
    | 0, fork _ _, c => simp [budgetDispAux] at h
    | b + 1, fork leaf y, z =>
      simp [budgetDispAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.k y z, by omega⟩
    | b + 1, fork (stem x) y, z =>
      simp only [budgetDispAux] at h
      rcases hx : kcCall (budgetDispAux f b) x z with _ | ⟨xz, n1⟩
      · simp [hx] at h
      · simp only [hx] at h
        obtain ⟨m1, e1, k1, l1⟩ := kcCall_sound (fun _ _ => ih _ _ _ _ _) hx
        rcases hk : isK xz with _ | w
        · simp only [hk] at h
          rcases hy : kcCall (budgetDispAux f (b - n1)) y z with _ | ⟨yz, n2⟩
          · simp [hy] at h
          · simp only [hy] at h
            obtain ⟨m2, e2, k2, l2⟩ := kcCall_sound (fun _ _ => ih _ _ _ _ _) hy
            rcases h3 : budgetDispAux f (b - n1 - n2) xz yz with _ | ⟨r', n3⟩
            · simp [h3] at h
            · simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨e3, l3⟩ := ih _ _ _ _ _ h3
              refine ⟨?_, by omega⟩
              have := EvalDisp.s e1 (isK_none.mp hk) e2 e3
              rwa [← k1, ← k2] at this
        · simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨?_, by omega⟩
          have := EvalDisp.sk (y := y) (isK_some.mp hk ▸ e1)
          rwa [← k1] at this
    | b + 1, fork (fork w x) y, leaf =>
      simp [budgetDispAux] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.tleaf w x y, by omega⟩
    | b + 1, fork (fork w x) y, stem u' =>
      simp only [budgetDispAux] at h
      rcases hx : budgetDispAux f b x u' with _ | ⟨r', k'⟩
      · simp [hx] at h
      · simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e, l⟩ := ih _ _ _ _ _ hx
        exact ⟨.tstem e, by omega⟩
    | b + 1, fork (fork w x) y, fork u' v =>
      simp only [budgetDispAux] at h
      rcases hy : budgetDispAux f b y u' with _ | ⟨yu, n1⟩
      · simp [hy] at h
      · simp only [hy] at h
        rcases h2 : budgetDispAux f (b - n1) yu v with _ | ⟨r', n2⟩
        · simp [h2] at h
        · simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨e1, l1⟩ := ih _ _ _ _ _ hy
          obtain ⟨e2, l2⟩ := ih _ _ _ _ _ h2
          exact ⟨.tfork e1 e2, by omega⟩

theorem EvalDisp.budgetDispAux {a c r : Tree} {n : Nat} (h : EvalDisp a c r n) :
    ∀ f b, n ≤ b → b < f → budgetDispAux f b a c = some (r, n) := by
  induction h with
  | leaf z =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    cases b <;> rfl
  | stem u z =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    cases b <;> rfl
  | k y z =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rfl
  | @sk x y z w n h1 ih =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e1 := kcCall_complete (run := Tree.budgetDispAux f b) h1 (fun hk =>
      ih f b (by simp [kc, hk] at hb; omega) (by omega))
    simp [Tree.budgetDispAux, e1, isK]
  | @s x y z xz yz r n1 n2 n3 h1 hne h2 _ ih1 ih2 ih3 =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e1 := kcCall_complete (run := Tree.budgetDispAux f b) h1 (fun hk =>
      ih1 f b (by simp [kc, hk] at hb; omega) (by omega))
    have e2 := kcCall_complete (run := Tree.budgetDispAux f (b - kc x n1)) h2 (fun hk =>
      ih2 f _ (by simp [kc, hk] at hb ⊢; omega) (by omega))
    have e3 := ih3 f (b - kc x n1 - kc y n2) (by omega) (by omega)
    have hk : isK xz = none := isK_none.mpr hne
    simp [Tree.budgetDispAux, e1, e2, e3, hk]
  | tleaf w x y =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rfl
  | @tstem w x y u r n _ ih =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e := ih f b (by omega) (by omega)
    simp [Tree.budgetDispAux, e]
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    intro f b hb hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e1 := ih1 f b (by omega) (by omega)
    have e2 := ih2 f (b - n1) (by omega) (by omega)
    simp [Tree.budgetDispAux, e1, e2]

/-- **Soundness.** A result returned under budget `b` is disp's result, and
the budget used is disp's count, at most `b`. -/
theorem budgetDisp_sound {b : Nat} {a c r : Tree} {u : Nat}
    (h : budgetDisp b a c = some (r, u)) : EvalDisp a c r u ∧ u ≤ b :=
  budgetDispAux_sound _ _ _ _ _ _ h

/-- **Completeness at the threshold.** A disp run of count `n ≤ b` is found
under budget `b`, with `n` reported as used. -/
theorem EvalDisp.budgetDisp {a c r : Tree} {n b : Nat} (h : EvalDisp a c r n) (hb : n ≤ b) :
    budgetDisp b a c = some (r, n) :=
  h.budgetDispAux _ _ hb (Nat.lt_succ_self b)

/-- **The budgeted evaluator is exact for disp's count.** -/
theorem budgetDisp_eq_some_iff {b : Nat} {a c r : Tree} {u : Nat} :
    budgetDisp b a c = some (r, u) ↔ EvalDisp a c r u ∧ u ≤ b :=
  ⟨budgetDisp_sound, fun ⟨h, hb⟩ => h.budgetDisp hb⟩

theorem budgetDisp_isSome_iff {b : Nat} {a c : Tree} :
    (budgetDisp b a c).isSome ↔ ∃ r n, EvalDisp a c r n ∧ n ≤ b := by
  constructor
  · intro h
    rcases e : budgetDisp b a c with _ | ⟨r, n⟩
    · simp [e] at h
    · exact ⟨r, n, budgetDisp_sound e⟩
  · rintro ⟨r, n, h, hb⟩
    simp [h.budgetDisp hb]

/-- **Out of budget exactly when disp's evaluator does not finish within the
budget**: it diverges, or its count exceeds `b`. -/
theorem budgetDisp_eq_none_iff {b : Nat} {a c : Tree} :
    budgetDisp b a c = none ↔ ¬ ∃ r n, EvalDisp a c r n ∧ n ≤ b := by
  rw [← budgetDisp_isSome_iff]
  cases budgetDisp b a c <;> simp

theorem budgetDisp_none {b : Nat} {a c : Tree} (h : budgetDisp b a c = none) :
    (∀ r n, ¬ EvalDisp a c r n) ∨ ∃ r n, EvalDisp a c r n ∧ b < n := by
  rw [budgetDisp_eq_none_iff] at h
  by_cases hex : ∃ r n, EvalDisp a c r n
  · obtain ⟨r, n, hn⟩ := hex
    exact .inr ⟨r, n, hn, by
      apply Nat.lt_of_not_le
      intro hle
      exact h ⟨r, n, hn, hle⟩⟩
  · exact .inl fun r n hn => hex ⟨r, n, hn⟩

/-- **The threshold, in disp's count.** -/
theorem budgetDisp_threshold {a c r : Tree} {n : Nat} (h : EvalDisp a c r n) (b : Nat) :
    (budgetDisp b a c = some (r, n) ↔ n ≤ b) ∧ (budgetDisp b a c = none ↔ b < n) := by
  refine ⟨⟨fun e => (budgetDisp_sound e).2, h.budgetDisp⟩, ?_⟩
  rw [budgetDisp_eq_none_iff]
  constructor
  · intro hn
    apply Nat.lt_of_not_le
    intro hle
    exact hn ⟨r, n, h, hle⟩
  · rintro hlt ⟨r', n', h', hle⟩
    have := (h.det h').2
    omega

theorem budgetDisp_mono {b b' : Nat} (hbb : b ≤ b') {a c : Tree} {p : Tree × Nat}
    (h : budgetDisp b a c = some p) : budgetDisp b' a c = some p := by
  obtain ⟨r, u⟩ := p
  obtain ⟨e, hu⟩ := budgetDisp_sound h
  exact e.budgetDisp (Nat.le_trans hu hbb)

theorem budgetDisp_none_anti {b b' : Nat} (hbb : b ≤ b') {a c : Tree}
    (h : budgetDisp b' a c = none) : budgetDisp b a c = none := by
  rcases e : budgetDisp b a c with _ | p
  · rfl
  · rw [budgetDisp_mono hbb e] at h; cases h

/-- **A branch of an S step under a budget** is charged what disp charges it,
`kc y n`: it returns `(r, m)` exactly when `y z` has a disp run with result
`r` and count `n`, and `m = kc y n ≤ b`. -/
theorem kcCall_budgetDisp_eq_some_iff {b : Nat} {y z r : Tree} {m : Nat} :
    kcCall (budgetDisp b) y z = some (r, m) ↔ ∃ n, EvalDisp y z r n ∧ m = kc y n ∧ m ≤ b := by
  constructor
  · exact kcCall_sound (fun _ _ => budgetDisp_sound)
  · rintro ⟨n, h, rfl, hb⟩
    exact kcCall_complete h (fun hk => h.budgetDisp (by simpa [kc, hk] using hb))

/-! ## The speculated work, computed -/

/-- The work of a speculation of `y z` under the budget `k` (`specWork` of
`Tree.Bounded`), computed by running the branch on disp's budgeted evaluator:
what it used if it finished, else the whole budget. -/
def specWorkC (k : Nat) (y z : Tree) : Nat :=
  match kcCall (budgetDisp k) y z with
  | some (_, n) => n
  | none => k

/-- **The computed speculated work is `specWork`.** -/
theorem specWorkC_eq (k : Nat) (y z : Tree) : specWorkC k y z = specWork k y z := by
  unfold specWorkC
  rcases e : kcCall (budgetDisp k) y z with _ | ⟨r, m⟩
  · -- the branch did not finish within `k`
    have hnot : ∀ r n, EvalDisp y z r n → k < kc y n := by
      intro r n hn
      apply Nat.lt_of_not_le
      intro hle
      rw [(kcCall_budgetDisp_eq_some_iff.mpr ⟨n, hn, rfl, hle⟩)] at e
      cases e
    exact (specWork_cut hnot).symm
  · obtain ⟨n, hn, rfl, hb⟩ := kcCall_budgetDisp_eq_some_iff.mp e
    exact (specWork_done hn hb).symm

/-! ## Examples, checked by the kernel -/

/-- The audit's case: the depth-bounded `ap` succeeds on `idT leaf` with fuel
`2`, below the cost `4`. -/
theorem ap_succeeds_below_cost : ap 2 idT leaf = some leaf ∧ EvalC idT leaf leaf 4 :=
  ⟨by decide, .s (.stem _ _) (.leaf _) (.k _ _)⟩

/-- **`idT leaf` under a budget, strict count**: computed at budgets `3` and
`4`, and in general it succeeds exactly from budget `4` on. -/
theorem budgetC_idT :
    budgetC 3 idT leaf = none ∧ budgetC 4 idT leaf = some (leaf, 4) ∧
      ∀ b, (budgetC b idT leaf).isSome ↔ 4 ≤ b := by
  refine ⟨by decide, by decide, fun b => ?_⟩
  have h := budgetC_threshold (ap_succeeds_below_cost.2) b
  constructor
  · intro hs
    apply Nat.le_of_not_lt
    intro hlt
    rw [h.2.mpr hlt] at hs
    cases hs
  · intro hb
    rw [h.1.mpr hb]
    rfl

/-- **`idT leaf` under a budget, disp's count**: the first branch `△ △` has a
stem head and is free, its value `K △` triggers the K-discard, so disp's count
is `1`; it succeeds exactly from budget `1` on. -/
theorem budgetDisp_idT :
    budgetDisp 0 idT leaf = none ∧ budgetDisp 1 idT leaf = some (leaf, 1) ∧
      ∀ b, (budgetDisp b idT leaf).isSome ↔ 1 ≤ b := by
  refine ⟨by decide, by decide, fun b => ?_⟩
  have hId : EvalDisp idT leaf leaf 1 := EvalDisp.sk (EvalDisp.stem leaf leaf)
  have h := budgetDisp_threshold hId b
  constructor
  · intro hs
    apply Nat.le_of_not_lt
    intro hlt
    rw [h.2.mpr hlt] at hs
    cases hs
  · intro hb
    rw [h.1.mpr hb]
    rfl

/-- **The K-literal shortcut is free**: in `△ (△ (K (K △))) Ω Ω` the first
branch `K (K △)` is read off without a step and its value `K △` discards the
divergent `Ω Ω`, so the application costs disp one step, the S dispatch:
budget `1` suffices and `0` does not. -/
theorem budgetDisp_kLit :
    budgetDisp 0 (fork (stem (fork leaf (fork leaf leaf))) omegaT) omegaT = none ∧
    budgetDisp 1 (fork (stem (fork leaf (fork leaf leaf))) omegaT) omegaT = some (leaf, 1) := by
  decide

/-- **The C fast-path is free**: in `△ (△ △) (K (△ △)) △` the first branch
has a leaf head (free), the second is read off, and `△ △` applied to `△ △`
has a stem head (free), so the application costs disp one step, the S
dispatch: budget `1` suffices and `0` does not. -/
theorem budgetDisp_cFast :
    budgetDisp 0 (fork (stem leaf) (fork leaf (stem leaf))) leaf = none ∧
    budgetDisp 1 (fork (stem leaf) (fork leaf (stem leaf))) leaf =
      some (fork leaf (stem leaf), 1) := by
  decide

/-- **A divergent application fails at every budget**, strict count. -/
theorem budgetC_omega (b : Nat) : budgetC b omegaT omegaT = none :=
  budgetC_eq_none_iff.mpr fun ⟨r, _, h, _⟩ => omegaT_div r h.eval.evalD

/-- **A divergent application fails at every budget**, disp's count. -/
theorem budgetDisp_omega (b : Nat) : budgetDisp b omegaT omegaT = none :=
  budgetDisp_eq_none_iff.mpr fun ⟨r, _, h, _⟩ => omegaT_div r h.evalD

/-- The speculated work, computed: `Ω Ω` uses the whole budget, a branch
written as a constant function nothing, and the second branch of
`Tree.bounded_cut_slow` (disp's count `2`) is cut off by budget `1`. -/
theorem specWorkC_examples :
    specWorkC 7 omegaT omegaT = 7 ∧ specWorkC 7 (fork leaf omegaT) omegaT = 0 ∧
    specWorkC 1 (fork (stem idT) leaf) leaf = 1 ∧ specWorkC 2 (fork (stem idT) leaf) leaf = 2 ∧
    specWorkC 9 (fork (stem idT) leaf) leaf = 2 := by
  decide

end Tree
end TreeCalculus

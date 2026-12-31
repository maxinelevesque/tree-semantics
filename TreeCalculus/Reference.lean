/-
# Reference implementations: a counting evaluator and a grade checker

Two programs disp can run against its own, each proved to agree with the
relation it implements.

* `runDisp`                    a fuel-bounded evaluator that returns the result and disp's
                               step count
* `runDisp_sound`, `EvalDisp.run`, `evalDisp_iff_run`   it agrees with `EvalDisp`
* `toDisp`                     trees in disp's syntax (`t` for `△`), for exporting vectors
* `vectors`, `vectors_ok`, `vectors_sound`   conformance vectors whose results and step counts
                               the kernel has checked: the K-discard of a divergent branch,
                               the K-literal shortcut, the C fast-path, triage, and a
                               recursive count-down through the fixed point
* `Usage.chk`, `Usage.chk_sound`   a bidirectional checker for usage-interval types, sound for
                               `Usage.ITyped`: what it accepts gets every theorem of
                               `Tree.Usage`, `Tree.Relevance` and `Tree.Disp`
-/
import TreeCalculus.Total

namespace TreeCalculus
namespace Tree
open Expr

/-! ## A counting evaluator -/

/-- disp's evaluation with its step count, given `n` units of fuel. -/
def runDisp : Nat → Tree → Tree → Option (Tree × Nat)
  | 0, _, _ => none
  | _ + 1, leaf, z => some (stem z, 0)
  | _ + 1, stem u, z => some (fork u z, 0)
  | _ + 1, fork leaf y, _ => some (y, 1)
  | n + 1, fork (stem x) y, z =>
    match runDisp n x z with
    | none => none
    | some (xz, n1) =>
      match isK xz with
      | some w => some (w, kc x n1 + 1)
      | none =>
        match runDisp n y z with
        | none => none
        | some (yz, n2) =>
          match runDisp n xz yz with
          | none => none
          | some (r, n3) => some (r, kc x n1 + kc y n2 + n3 + 1)
  | _ + 1, fork (fork w _) _, leaf => some (w, 1)
  | n + 1, fork (fork _ x) _, stem u =>
    match runDisp n x u with
    | none => none
    | some (r, k) => some (r, k + 1)
  | n + 1, fork (fork _ _) y, fork u v =>
    match runDisp n y u with
    | none => none
    | some (yu, n1) =>
      match runDisp n yu v with
      | none => none
      | some (r, n2) => some (r, n1 + n2 + 1)

/-- **What the evaluator returns is a disp run with that count.** -/
theorem runDisp_sound : ∀ (n : Nat) (a b r : Tree) (k : Nat),
    runDisp n a b = some (r, k) → EvalDisp a b r k := by
  intro n
  induction n with
  | zero => intro a b r k h; simp [runDisp] at h
  | succ n ih =>
    intro a b r k h
    match a, b with
    | leaf, z => simp [runDisp] at h; obtain ⟨rfl, rfl⟩ := h; exact .leaf z
    | stem u, z => simp [runDisp] at h; obtain ⟨rfl, rfl⟩ := h; exact .stem u z
    | fork leaf y, z => simp [runDisp] at h; obtain ⟨rfl, rfl⟩ := h; exact .k y z
    | fork (stem x) y, z =>
      simp only [runDisp] at h
      rcases hx : runDisp n x z with _ | ⟨xz, n1⟩
      · simp [hx] at h
      · simp only [hx] at h
        rcases hk : isK xz with _ | w
        · simp only [hk] at h
          rcases hy : runDisp n y z with _ | ⟨yz, n2⟩
          · simp [hy] at h
          · simp only [hy] at h
            rcases h3 : runDisp n xz yz with _ | ⟨r', n3⟩
            · simp [h3] at h
            · simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .s (ih _ _ _ _ hx) (isK_none.mp hk) (ih _ _ _ _ hy) (ih _ _ _ _ h3)
        · simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .sk (isK_some.mp hk ▸ ih _ _ _ _ hx)
    | fork (fork w x) y, leaf => simp [runDisp] at h; obtain ⟨rfl, rfl⟩ := h; exact .tleaf w x y
    | fork (fork w x) y, stem u =>
      simp only [runDisp] at h
      rcases hx : runDisp n x u with _ | ⟨r', k'⟩
      · simp [hx] at h
      · simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .tstem (ih _ _ _ _ hx)
    | fork (fork w x) y, fork u v =>
      simp only [runDisp] at h
      rcases hy : runDisp n y u with _ | ⟨yu, n1⟩
      · simp [hy] at h
      · simp only [hy] at h
        rcases h2 : runDisp n yu v with _ | ⟨r', n2⟩
        · simp [h2] at h
        · simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .tfork (ih _ _ _ _ hy) (ih _ _ _ _ h2)

theorem runDisp_mono : ∀ (n : Nat) (a b : Tree) (p : Tree × Nat),
    runDisp n a b = some p → runDisp (n + 1) a b = some p := by
  intro n
  induction n with
  | zero => intro a b p h; simp [runDisp] at h
  | succ n ih =>
    intro a b p h
    match a, b with
    | leaf, z => simpa [runDisp] using h
    | stem u, z => simpa [runDisp] using h
    | fork leaf y, z => simpa [runDisp] using h
    | fork (stem x) y, z =>
      simp only [runDisp] at h ⊢
      rcases hx : runDisp n x z with _ | ⟨xz, n1⟩
      · simp [hx] at h
      · simp only [hx] at h
        rw [ih _ _ _ hx]
        rcases hk : isK xz with _ | w
        · simp only [hk] at h ⊢
          rcases hy : runDisp n y z with _ | ⟨yz, n2⟩
          · simp [hy] at h
          · simp only [hy] at h
            rw [ih _ _ _ hy]
            rcases h3 : runDisp n xz yz with _ | ⟨r', n3⟩
            · simp [h3] at h
            · simp only [h3] at h
              dsimp only
              rw [ih _ _ _ h3]
              exact h
        · simpa [hk] using h
    | fork (fork w x) y, leaf => simpa [runDisp] using h
    | fork (fork w x) y, stem u =>
      simp only [runDisp] at h ⊢
      rcases hx : runDisp n x u with _ | ⟨r', k'⟩
      · simp [hx] at h
      · simp only [hx] at h
        rw [ih _ _ _ hx]
        exact h
    | fork (fork w x) y, fork u v =>
      simp only [runDisp] at h ⊢
      rcases hy : runDisp n y u with _ | ⟨yu, n1⟩
      · simp [hy] at h
      · simp only [hy] at h
        rw [ih _ _ _ hy]
        rcases h2 : runDisp n yu v with _ | ⟨r', n2⟩
        · simp [h2] at h
        · simp only [h2] at h
          dsimp only
          rw [ih _ _ _ h2]
          exact h

theorem runDisp_mono_le {n m : Nat} (hnm : n ≤ m) {a b : Tree} {p : Tree × Nat}
    (h : runDisp n a b = some p) : runDisp m a b = some p := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact runDisp_mono _ _ _ _ ih

/-- **Every disp run is found with enough fuel.** -/
theorem EvalDisp.run {a b r : Tree} {k : Nat} (h : EvalDisp a b r k) :
    ∃ n, runDisp n a b = some (r, k) := by
  induction h with
  | leaf z => exact ⟨1, rfl⟩
  | stem u z => exact ⟨1, rfl⟩
  | k y z => exact ⟨1, rfl⟩
  | @sk x y z w n _ ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f + 1, by simp [runDisp, hf, isK]⟩
  | @s x y z xz yz r n1 n2 n3 _ hne _ _ ih1 ih2 ih3 =>
    obtain ⟨f1, h1⟩ := ih1
    obtain ⟨f2, h2⟩ := ih2
    obtain ⟨f3, h3⟩ := ih3
    have e1 := runDisp_mono_le (show f1 ≤ f1 + f2 + f3 by omega) h1
    have e2 := runDisp_mono_le (show f2 ≤ f1 + f2 + f3 by omega) h2
    have e3 := runDisp_mono_le (show f3 ≤ f1 + f2 + f3 by omega) h3
    have hk : isK xz = none := isK_none.mpr hne
    exact ⟨f1 + f2 + f3 + 1, by simp [runDisp, e1, e2, e3, hk]⟩
  | tleaf w x y => exact ⟨1, rfl⟩
  | tstem _ ih =>
    obtain ⟨f, hf⟩ := ih
    exact ⟨f + 1, by simp [runDisp, hf]⟩
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    obtain ⟨f1, h1⟩ := ih1
    obtain ⟨f2, h2⟩ := ih2
    have e1 := runDisp_mono_le (show f1 ≤ f1 + f2 by omega) h1
    have e2 := runDisp_mono_le (show f2 ≤ f1 + f2 by omega) h2
    exact ⟨f1 + f2 + 1, by simp [runDisp, e1, e2]⟩

/-- **The evaluator is correct and complete for disp's count.** -/
theorem evalDisp_iff_run {a b r : Tree} {k : Nat} :
    EvalDisp a b r k ↔ ∃ n, runDisp n a b = some (r, k) :=
  ⟨EvalDisp.run, fun ⟨n, h⟩ => runDisp_sound n a b r k h⟩

/-! ## Conformance vectors -/

/-- A test: apply `f` to `x`; disp should answer `r` in `steps` steps (memo
off). -/
structure Vector where
  name : String
  f : Tree
  x : Tree
  r : Tree
  steps : Nat

/-- The S-based identity of bracket abstraction, `△ (△ (△ △)) △`. -/
def idS : Tree := fork (stem (stem leaf)) leaf
/-- The triage identity `△ (△ △ △) △`. -/
def idTri : Tree := fork (fork leaf leaf) leaf

def vectors : List Vector := [
  { name := "leaf builds a stem, free", f := leaf, x := leaf, r := stem leaf, steps := 0 },
  { name := "stem builds a fork, free", f := stem leaf, x := num 2, r := fork leaf (num 2),
    steps := 0 },
  { name := "K rule", f := fork leaf (num 3), x := num 1, r := num 3, steps := 1 },
  { name := "S identity: c x is a constant function, so b x is skipped", f := idS, x := num 3,
    r := num 3, steps := 1 },
  { name := "triage identity on a fork", f := idTri, x := fork (num 1) leaf,
    r := fork (num 1) leaf, steps := 1 },
  { name := "triage identity on a stem", f := idTri, x := num 2, r := num 2, steps := 1 },
  { name := "K-literal shortcut and K-discard: the divergent branch ω ω is never run",
    f := fork (stem (fork leaf (fork leaf leaf))) omegaT, x := omegaT, r := leaf, steps := 1 },
  { name := "C fast-path: the second branch △ △ u is read off",
    f := fork (stem leaf) (fork leaf (num 1)), x := num 2, r := fork (num 2) (num 1),
    steps := 1 },
  { name := "count-down through the fixed point, from 0", f := fixOf countStep, x := num 0,
    r := leaf, steps := 20 },
  { name := "count-down through the fixed point, from 3", f := fixOf countStep, x := num 3,
    r := leaf, steps := 80 }
]

/-- A tree in disp's syntax, `t` for `△`, parenthesized when asked. -/
def toDispP : Bool → Tree → String
  | _, leaf => "t"
  | p, stem u => let s := "t " ++ toDispP true u; if p then "(" ++ s ++ ")" else s
  | p, fork u v =>
    let s := "t " ++ toDispP true u ++ " " ++ toDispP true v; if p then "(" ++ s ++ ")" else s

/-- A tree in disp's syntax. -/
def toDisp (t : Tree) : String := toDispP false t

example : toDisp (fork (stem leaf) leaf) = "t (t t) t" := by decide

/-- One vector passes: the evaluator, with ample fuel, gives its answer. -/
def Vector.ok (v : Vector) : Bool := runDisp 200 v.f v.x == some (v.r, v.steps)

/-- **The kernel has checked every vector.** -/
theorem vectors_ok : vectors.all Vector.ok = true := by decide

/-- So each vector is a theorem about disp's evaluation and its count. -/
theorem vectors_sound : ∀ v ∈ vectors, EvalDisp v.f v.x v.r v.steps := by
  intro v hv
  have h := List.all_eq_true.mp vectors_ok v hv
  simp only [Vector.ok, beq_iff_eq] at h
  exact runDisp_sound _ _ _ _ _ h

/-! ## A checker for usage-interval types -/

namespace Usage
open Gr

/-- Bidirectional checking of `ITyped`: with an expected type, check; without,
infer. A λ needs an expected type. Returns the type and the usage. -/
def chk : List ITy → Tm → Option ITy → Option (ITy × (Nat → Gr))
  | Γ, .var i, exp =>
    match Γ[i]? with
    | some A => if exp.all (· == A) then some (A, fun j => if j = i then one else zero) else none
    | none => none
  | _, .const _, exp => if exp.all (· == .base) then some (.base, fun _ => zero) else none
  | Γ, .lam b, some (.arr lo hi A B) =>
    match chk (A :: Γ) b (some B) with
    | some (_, U) =>
      if U 0 ≤ hi ∧ lo ≤ ofCount (tcnt (fun j => j == 0) b) then
        some (.arr lo hi A B, fun i => U (i + 1))
      else none
    | none => none
  | _, .lam _, _ => none
  | Γ, .app e1 e2, exp =>
    match chk Γ e1 none with
    | some (.arr _ hi A B, U1) =>
      match chk Γ e2 (some A) with
      | some (_, U2) =>
        if exp.all (· == B) then some (B, fun i => U1 i + hi.atLeastOne * U2 i) else none
      | none => none
    | some (.base, U1) =>
      match chk Γ e2 (some .base) with
      | some (_, U2) => if exp.all (· == .base) then some (.base, fun i => U1 i + U2 i) else none
      | none => none
    | none => none

theorem all_beq {A : ITy} {exp : Option ITy} (h : exp.all (· == A) = true) :
    ∀ B, exp = some B → B = A := by
  intro B hB
  subst hB
  simpa using h

/-- **The checker is sound**: what it accepts is derivable, at the expected
type if one was given. -/
theorem chk_sound : ∀ (e : Tm) (Γ : List ITy) (exp : Option ITy) (A : ITy) (U : Nat → Gr),
    chk Γ e exp = some (A, U) → ITyped Γ e A U ∧ ∀ B, exp = some B → B = A := by
  intro e
  induction e with
  | var i =>
    intro Γ exp A U h
    simp only [chk] at h
    rcases hi : Γ[i]? with _ | A'
    · simp [hi] at h
    · simp only [hi] at h
      split at h
      · rename_i hex
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.var hi, all_beq hex⟩
      · cases h
  | const t =>
    intro Γ exp A U h
    simp only [chk] at h
    split at h
    · rename_i hex
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.const Γ t, all_beq hex⟩
    · cases h
  | lam b ih =>
    intro Γ exp A U h
    match exp, h with
    | some (.arr lo hi A' B), h =>
      simp only [chk] at h
      rcases hb : chk (A' :: Γ) b (some B) with _ | ⟨B', U'⟩
      · simp [hb] at h
      · simp only [hb] at h
        split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hty, hB⟩ := ih _ _ _ _ hb
          cases hB B rfl
          exact ⟨.lam hty hc.1 hc.2, fun _ hx => (Option.some.inj hx).symm⟩
        · cases h
    | some .base, h => simp [chk] at h
    | none, h => simp [chk] at h
  | app e1 e2 ih1 ih2 =>
    intro Γ exp A U h
    simp only [chk] at h
    rcases h1 : chk Γ e1 none with _ | ⟨T, U1⟩
    · simp [h1] at h
    · obtain ⟨ty1, _⟩ := ih1 _ _ _ _ h1
      cases T with
      | arr lo hi A' B =>
        simp only [h1] at h
        rcases h2 : chk Γ e2 (some A') with _ | ⟨A'', U2⟩
        · simp [h2] at h
        · simp only [h2] at h
          obtain ⟨ty2, hA⟩ := ih2 _ _ _ _ h2
          cases hA A' rfl
          split at h
          · rename_i hex
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨.app ty1 ty2, all_beq hex⟩
          · cases h
      | base =>
        simp only [h1] at h
        rcases h2 : chk Γ e2 (some .base) with _ | ⟨A'', U2⟩
        · simp [h2] at h
        · simp only [h2] at h
          obtain ⟨ty2, hA⟩ := ih2 _ _ _ _ h2
          cases hA .base rfl
          split at h
          · rename_i hex
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨.tapp ty1 ty2, all_beq hex⟩
          · cases h

/-- Checking a closed program at a type. -/
def check (e : Tm) (A : ITy) : Option (Nat → Gr) := (chk [] e (some A)).map Prod.snd

theorem check_sound {e : Tm} {A : ITy} {U : Nat → Gr} (h : check e A = some U) :
    ITyped [] e A U := by
  simp only [check, Option.map_eq_some_iff] at h
  obtain ⟨⟨A', U'⟩, h, rfl⟩ := h
  obtain ⟨ty, hA⟩ := chk_sound _ _ _ _ _ h
  cases hA A rfl
  exact ty

/-- The identity checks at `[1, 1]`: it mentions its argument and uses it once. -/
example : (check (.lam (.var 0)) (.arr .one .one .base .base)).isSome = true := by decide

/-- A constant function does not check with `lo = 1`: its argument is not needed. -/
example : (check (.lam (.const leaf)) (.arr .one .one .base .base)).isSome = false := by decide

/-- …but checks with `lo = 0`, and grade `0`. -/
example : (check (.lam (.const leaf)) (.arr .zero .zero .base .base)).isSome = true := by decide

/-- `λx. △ x x` uses its argument twice: it does not check at grade 1. -/
example : (check (.lam (.app (.app (.const leaf) (.var 0)) (.var 0)))
    (.arr .one .one .base .base)).isSome = false := by decide

end Usage

end Tree
end TreeCalculus

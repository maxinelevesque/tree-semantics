/-
# Sealing through the K-discard: calls compiled in the usual way

`Tree.EvalN` lets a sealed run call its hypothesis, but refuses disp's
K-discard test on a neutral, so a call `h a` compiled by bracket abstraction,
an S step whose first branch returns `h` itself, is refused, and the
refusal is needed: two hypotheses with the same answer and cost on `△` give the
plainly compiled `λh. h △` different costs (`plain_kdiscard_inspects`). Here a
sealed run may instead branch at that test. When the value tested, `xz`, is a
neutral or a fork with a neutral at its head, the run takes one answer and
records it as an assumption: the filling of `xz` is, or is not, a constant
function `△ △ w`. If it is, the S step answers `w`, skipping the second branch
and its count; for a neutral `xz` that answer is written as the answer of the
call `xz △`, marked as made by a branch, so that disp charges nothing for it.
If it is not, the run goes on as disp does. The walker collects both answers
into a finite decision tree of runs.

* `Assm`, `NTree.Sat`               assumptions "the filling of `v` is (not) `△ △ w`", and
                                    a filling meeting a list of them
* `EvalA`                           disp's evaluation on trees with holes and neutrals, with
                                    its calls and the assumptions it takes at the K-discard
* `EvalA.fill`                      **one sealed run stands for every run that meets its
                                    assumptions**: the filled run has the filled result, at the
                                    sealed count plus what disp charges for the calls
* `EvalA.answers_of_run`, `EvalA.fill_iff`   under the assumptions, disp's evaluator finishes
                                    on the filled inputs exactly when every call finishes
* `EvalA.nil_iff`, `EvalN.toA`, `EvalN.fill_viaA`   **the runs of `EvalN` are exactly the
                                    runs with no assumptions**, and `EvalN.fill` is the special case
* `KAgree`                          two trees look the same to the K-discard: both constant
                                    functions or neither, and both `△` or neither
* `EvalA.free_sat`, `EvalA.free`, `EvalA.free_fo`   **parametricity across the K-discard**:
                                    fillings related by `G`, with `G` (and `S`, at call answers)
                                    respecting `KAgree`, meet the same assumptions, and the
                                    conclusion of `EvalN.free` holds
* `KDec`, `KDec.paths`, `KDec.select`   decision trees of runs, their branches, and the branch
                                    a filling takes
* `KDec.select_mem`, `KDec.select_sat`, `KDec.eq_select_of_sat`   **the branches cover every
                                    filling, and each filling meets exactly one branch**
* `runA`, `runA_sound`, `walkA`, `walkA_sound`   **the walker**, producing the decision tree
                                    (pruned of tests a path has already decided), sound
* `walkA_fill`, `sealedK_free_theorem`, `sealedK_related`   the decision tree stands for
                                    every run; related hypotheses take the same branch
* `plainT_tree`, `plainT_cost`, `plainT_branch_costs`   **`λh. h △` compiled plainly**: two
                                    branches, cost `2 + kc g m` for every `g`, and the costs 2
                                    and 3 of `plain_kdiscard_inspects`
* `plainTwice_tree`, `old_examples_walk`   two plain calls; the old examples need no test
* `kagree_needed`                   `KAgree` cannot be dropped from `EvalA.free_fo`

Not proved here. The walker still refuses triage on a neutral, and applying a
fork with a neutral at its head as a function (`ktestT` stays refused); applying
a neutral itself records a call. Only the K-discard test is turned into a
branch. A run that tests the
answer of a call needs `KAgree` of the answers' relation `S` too (`EvalA.free`);
only when every tested value has a hole at its head is `S` free (`free_fo`).
Pruning removes only tests repeated on the same skeleton value; a tree may still
contain branches no filling takes (a hole assumed to be a constant function and
later, at the head of a tested fork, assumed to be `△`, say), and nothing says
the tree is minimal. The free
theorems keep the hypothesis of `EvalN.free` that related hypotheses be
functions on all of `SkN G S`. There is no completeness: nothing says the
walker finds a tree for every function that inspects its hypothesis only at
the K-discard. Whether disp's own walker branches, or refuses, at the same
places is not checked.
-/
import TreeCalculus.SealingFn

namespace TreeCalculus
namespace Tree

open NTree

/-- An assumption a sealed run makes when it meets disp's K-discard test on a
value it may not inspect: the filling of `val` is (`isK = true`) or is not
(`isK = false`) a constant function `△ △ w`. -/
structure Assm (V : Type) where
  val : NTree V
  isK : Bool
  deriving DecidableEq, Repr

namespace NTree
variable {V : Type}

/-- The assumption holds for the filling `σ`, `φ`. -/
def Holds (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (a : Assm V) : Prop :=
  isKLit (fill σ φ a.val) = a.isK

/-- Every assumption in `A` holds for the filling `σ`, `φ`. -/
def Sat (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (A : List (Assm V)) : Prop :=
  ∀ a ∈ A, Holds σ φ a

theorem sat_nil (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) : Sat σ φ ([] : List (Assm V)) :=
  fun _ h => nomatch h

theorem sat_append {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {A B : List (Assm V)} :
    Sat σ φ (A ++ B) ↔ Sat σ φ A ∧ Sat σ φ B := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩
  · rintro ⟨h1, h2⟩ a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h1 a ha
    · exact h2 a ha

theorem sat_cons {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} {a : Assm V} {A : List (Assm V)} :
    Sat σ φ (a :: A) ↔ Holds σ φ a ∧ Sat σ φ A := by
  constructor
  · intro h
    exact ⟨h a (List.mem_cons_self ..), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
  · rintro ⟨h1, h2⟩ b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1
    · exact h2 b hb

/-- What an S step assumes when it goes past the K-discard on `xz`: nothing if
`xz` is certainly not a constant function, otherwise that its filling is not one. -/
def kNo (xz : NTree V) : List (Assm V) := if notKb xz then [] else [⟨xz, false⟩]

theorem kNo_eq_nil {xz : NTree V} (h : NotK xz) : kNo xz = [] := by
  simp [kNo, h]

theorem isKN_of_notK {xz : NTree V} (h : NotK xz) : isKN xz = false := by
  match xz, h with
  | leaf, _ | stem _, _ | fork (stem _) _, _ | fork (fork _ _) _, _ => rfl

end NTree

theorem isKLit_iff {t : Tree} : isKLit t = true ↔ ∃ w, t = .fork .leaf w := by
  constructor
  · intro h
    match t, h with
    | .fork .leaf w, _ => exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩; rfl

theorem not_fork_leaf_of_isKLit {t : Tree} (h : isKLit t = false) : ∀ w, t ≠ .fork .leaf w := by
  rintro w rfl; cases h

/-- disp's evaluation with its step count on trees with holes and neutrals,
collecting the calls it makes and the assumptions it takes at the K-discard.
`EvalA true x z r n cs A` evaluates `x z` as a branch of an S step: `n` is what
disp charges for the branch, and a neutral `x` gives the call `x z`, marked as
made by a branch. `EvalA false` is ordinary evaluation.

At the K-discard on a value `xz` that is a neutral, or a fork with a neutral at
its head, a run may take either answer, recording it as an assumption: if the
filling of `xz` is a constant function `△ △ w` (`skn`, `skf`), the S step answers
`w`, which for a neutral `xz` is the answer of the call `xz △`, charged nothing;
otherwise (`s`, with the assumption `kNo xz`) it goes on as disp does, the
assumption being empty when `xz` is certainly not a constant function. A
neutral may be applied (a call, `app`), copied and built into data; no rule
triages on a neutral or has a fork with a neutral at its head as the function. -/
inductive EvalA {V : Type} :
    Bool → NTree V → NTree V → NTree V → Nat → List (Call V) → List (Assm V) → Prop where
  | br {x z r n cs A} : isNeu x = false → EvalA false x z r n cs A →
      EvalA true x z r (kcN x n) cs A
  | brn {x z} : isNeu x = true → EvalA true x z (.app x z) 0 [⟨x, z, true⟩] []
  | leaf (z) : EvalA false .leaf z (.stem z) 0 [] []
  | stem (u z) : EvalA false (.stem u) z (.fork u z) 0 [] []
  | k (y z) : EvalA false (.fork .leaf y) z y 1 [] []
  | sk {x y z w n cs A} : EvalA true x z (.fork .leaf w) n cs A →
      EvalA false (.fork (.stem x) y) z w (n + 1) cs A
  | skn {x y z xz n cs A} : EvalA true x z xz n cs A → isNeu xz = true →
      EvalA false (.fork (.stem x) y) z (.app xz .leaf) (n + 1)
        (cs ++ [⟨xz, .leaf, true⟩]) (A ++ [⟨xz, true⟩])
  | skf {x y z f w n cs A} : EvalA true x z (.fork f w) n cs A → isNeu f = true →
      EvalA false (.fork (.stem x) y) z w (n + 1) cs (A ++ [⟨.fork f w, true⟩])
  | s {x y z xz yz r n1 n2 n3 cs1 cs2 cs3 A1 A2 A3} : EvalA true x z xz n1 cs1 A1 →
      isKN xz = false → EvalA true y z yz n2 cs2 A2 → EvalA false xz yz r n3 cs3 A3 →
      EvalA false (.fork (.stem x) y) z r (n1 + n2 + n3 + 1) (cs1 ++ cs2 ++ cs3)
        (A1 ++ kNo xz ++ A2 ++ A3)
  | tleaf (w x y) : EvalA false (.fork (.fork w x) y) .leaf w 1 [] []
  | tstem {w x y u r n cs A} : EvalA false x u r n cs A →
      EvalA false (.fork (.fork w x) y) (.stem u) r (n + 1) cs A
  | tfork {w x y u v yu r n1 n2 cs1 cs2 A1 A2} :
      EvalA false y u yu n1 cs1 A1 → EvalA false yu v r n2 cs2 A2 →
      EvalA false (.fork (.fork w x) y) (.fork u v) r (n1 + n2 + 1) (cs1 ++ cs2) (A1 ++ A2)
  | app {f a} : isNeu f = true → EvalA false f a (.app f a) 0 [⟨f, a, false⟩] []

namespace EvalA
variable {V : Type}

theorem cast {br : Bool} {a b r : NTree V} {n n' : Nat} {cs cs' : List (Call V)}
    {A A' : List (Assm V)} (h : EvalA br a b r n cs A) (e1 : n = n') (e2 : cs = cs')
    (e3 : A = A') : EvalA br a b r n' cs' A' := by
  subst e1 e2 e3; exact h

/-- A function that runs, and is not neutral, is written as a constant function
exactly when its filling is. -/
theorem kc_fill {x z r : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA false x z r n cs A) (hx : isNeu x = false) (σ : V → Tree)
    (φ : Tree → Tree → Tree × Nat) (m : Nat) : kc (NTree.fill σ φ x) m = kcN x m := by
  cases h <;> simp_all [kc, kcN, isKLit, isKN, NTree.fill, isNeu]

/-- A function written as a constant function makes no calls and no assumptions. -/
theorem nil_of_isKN {x z r : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA false x z r n cs A) (hk : isKN x = true) : cs = [] ∧ A = [] := by
  cases h with
  | app hf => cases x <;> simp_all [isKN, isNeu]
  | _ => simp_all [isKN]

theorem kc_fill_charges {x z r : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA false x z r n cs A) (hx : isNeu x = false) (σ : V → Tree)
    (φ : Tree → Tree → Tree × Nat) :
    kc (NTree.fill σ φ x) (n + charges σ φ cs) = kcN x n + charges σ φ cs := by
  rw [h.kc_fill hx σ φ]
  unfold kcN
  split
  · rw [(h.nil_of_isKN (by assumption)).1]; rfl
  · rfl

/-- **One sealed run stands for every run that meets its assumptions.** The
form with the branch mode: an ordinary run fills to a run of disp's evaluator
at the sealed count plus what disp charges for the calls; a branch fills to a
run whose cost, as disp charges a branch, is that. -/
theorem fill_br {br : Bool} {a b r : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA br a b r n cs A) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat)
    (hφ : Answers σ φ cs) (hA : Sat σ φ A) :
    (br = false → EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ r)
      (n + charges σ φ cs)) ∧
    (br = true → ∃ m, EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ r) m ∧
      kc (NTree.fill σ φ a) m = n + charges σ φ cs) := by
  induction h with
  | @br x z r n cs A hx h1 ih =>
    refine ⟨(fun e => nomatch e), fun _ => ⟨_, (ih hφ hA).1 rfl, ?_⟩⟩
    exact h1.kc_fill_charges hx σ φ
  | @brn x z hx =>
    refine ⟨(fun e => nomatch e), fun _ => ⟨_, hφ _ (List.mem_singleton_self _), ?_⟩⟩
    simp [charges, charge]
  | leaf z => exact ⟨fun _ => .leaf _, (fun e => nomatch e)⟩
  | stem u z => exact ⟨fun _ => .stem _ _, (fun e => nomatch e)⟩
  | k y z => exact ⟨fun _ => .k _ _, (fun e => nomatch e)⟩
  | @sk x y z w n cs A h1 ih =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    obtain ⟨m, e1, e2⟩ := (ih hφ hA).2 rfl
    have := EvalDisp.sk (y := NTree.fill σ φ y) e1
    rw [e2] at this
    simp only [NTree.fill]
    rw [show n + 1 + charges σ φ cs = n + charges σ φ cs + 1 by omega]
    exact this
  | @skn x y z xz n cs A h1 hxz ih =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    obtain ⟨hφ1, hφ2⟩ := EvalN.answers_append hφ
    obtain ⟨hA1, hA2⟩ := sat_append.mp hA
    obtain ⟨m, e1, e2⟩ := (ih hφ1 hA1).2 rfl
    have hk : isKLit (NTree.fill σ φ xz) = true := hA2 _ (List.mem_singleton_self _)
    obtain ⟨w0, hw⟩ := isKLit_iff.mp hk
    have hc := hφ2 _ (List.mem_singleton_self _)
    simp only [NTree.fill] at hc
    rw [hw] at hc e1
    obtain ⟨ew, em⟩ := hc.det (.k _ _)
    have := EvalDisp.sk (y := NTree.fill σ φ y) e1
    rw [e2] at this
    simp only [NTree.fill, charges_append, charges_cons, charges_nil, charge, ite_true, hw, ew]
    simp only [kc, isKLit, ite_true]
    rw [show n + 1 + (charges σ φ cs + (0 + 0)) = n + charges σ φ cs + 1 by omega]
    exact this
  | @skf x y z f w n cs A h1 hf ih =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    obtain ⟨hA1, hA2⟩ := sat_append.mp hA
    obtain ⟨m, e1, e2⟩ := (ih hφ hA1).2 rfl
    have hk : isKLit (NTree.fill σ φ (.fork f w)) = true := hA2 _ (List.mem_singleton_self _)
    obtain ⟨w0, hw⟩ := isKLit_iff.mp hk
    simp only [NTree.fill, Tree.fork.injEq] at hw
    simp only [NTree.fill] at e1
    rw [hw.1] at e1
    have := EvalDisp.sk (y := NTree.fill σ φ y) e1
    rw [e2] at this
    simp only [NTree.fill]
    rw [show n + 1 + charges σ φ cs = n + charges σ φ cs + 1 by omega]
    exact this
  | @s x y z xz yz r n1 n2 n3 cs1 cs2 cs3 A1 A2 A3 h1 hkn h2 h3 ih1 ih2 ih3 =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    obtain ⟨h12, hφ3⟩ := EvalN.answers_append hφ
    obtain ⟨hφ1, hφ2⟩ := EvalN.answers_append h12
    obtain ⟨hA123, hA3⟩ := sat_append.mp hA
    obtain ⟨hA12, hA2⟩ := sat_append.mp hA123
    obtain ⟨hA1, hAk⟩ := sat_append.mp hA12
    obtain ⟨m1, d1, c1⟩ := (ih1 hφ1 hA1).2 rfl
    obtain ⟨m2, d2, c2⟩ := (ih2 hφ2 hA2).2 rfl
    have d3 := (ih3 hφ3 hA3).1 rfl
    have hne : ∀ w, NTree.fill σ φ xz ≠ .fork .leaf w := by
      by_cases hn : notKb xz = true
      · exact NotK.fill hn σ φ
      · have : kNo xz = [⟨xz, false⟩] := by simp [kNo, hn]
        rw [this] at hAk
        exact not_fork_leaf_of_isKLit (hAk _ (List.mem_singleton_self _))
    have := EvalDisp.s d1 hne d2 d3
    rw [c1, c2] at this
    simp only [NTree.fill]
    rw [charges_append, charges_append]
    rw [show n1 + n2 + n3 + 1 + (charges σ φ cs1 + charges σ φ cs2 + charges σ φ cs3)
      = n1 + charges σ φ cs1 + (n2 + charges σ φ cs2) + (n3 + charges σ φ cs3) + 1 by omega]
    exact this
  | tleaf w x y => exact ⟨fun _ => .tleaf _ _ _, (fun e => nomatch e)⟩
  | @tstem w x y u r n cs A _ ih =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    simp only [NTree.fill]
    rw [show n + 1 + charges σ φ cs = n + charges σ φ cs + 1 by omega]
    exact .tstem ((ih hφ hA).1 rfl)
  | @tfork w x y u v yu r n1 n2 cs1 cs2 A1 A2 _ _ ih1 ih2 =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    obtain ⟨hφ1, hφ2⟩ := EvalN.answers_append hφ
    obtain ⟨hA1, hA2⟩ := sat_append.mp hA
    simp only [NTree.fill]
    rw [charges_append,
      show n1 + n2 + 1 + (charges σ φ cs1 + charges σ φ cs2)
        = n1 + charges σ φ cs1 + (n2 + charges σ φ cs2) + 1 by omega]
    exact .tfork ((ih1 hφ1 hA1).1 rfl) ((ih2 hφ2 hA2).1 rfl)
  | @app f a _ =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    have hc := hφ _ (List.mem_singleton_self _)
    simp only [NTree.fill, charges_cons, charges_nil, charge]
    simpa using hc

/-- **One sealed run stands for every run that meets its assumptions.** If
disp's evaluation runs on trees with holes and neutrals from `a` and `b` to `r`
at sealed count `n`, making the calls `cs` and the assumptions `A`, then for
every filling `σ` of the holes and every `φ` under which every assumption in `A`
holds and which gives disp's answer and cost on each call in `cs`, disp's
evaluator runs on the filled inputs to the filled result, at cost `n` plus what
disp charges for the calls. -/
theorem fill {a b r : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA false a b r n cs A) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat)
    (hφ : Answers σ φ cs) (hA : Sat σ φ A) :
    EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ r) (n + charges σ φ cs) :=
  (h.fill_br σ φ hφ hA).1 rfl

/-- **Calls terminate when the filled run does.** If the assumptions hold and
disp's evaluator finishes on the filled inputs, a truthful `φ` answers every
call the sealed run makes. -/
theorem answers_of_run {br : Bool} {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    {A : List (Assm V)} (h : EvalA br a b r n cs A) {σ : V → Tree}
    {φ : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hA : Sat σ φ A) {r' : Tree} {m' : Nat}
    (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m') : Answers σ φ cs := by
  induction h generalizing r' m' with
  | leaf z => exact fun _ hc => nomatch hc
  | stem u z => exact fun _ hc => nomatch hc
  | k y z => exact fun _ hc => nomatch hc
  | tleaf w x y => exact fun _ hc => nomatch hc
  | br _ _ ih => exact ih hA hr
  | brn _ => exact EvalN.answers_cons (hφ.answer hr) (fun _ hc => nomatch hc)
  | sk _ ih =>
    simp only [NTree.fill] at hr
    cases hr with
    | sk h1 => exact ih hA h1
    | s h1 _ _ _ => exact ih hA h1
  | @skn x y z xz n cs A h1 hxz ih =>
    obtain ⟨hA1, hA2⟩ := sat_append.mp hA
    have hk : isKLit (NTree.fill σ φ xz) = true := hA2 _ (List.mem_singleton_self _)
    obtain ⟨w0, hw⟩ := isKLit_iff.mp hk
    have hK : EvalDisp (NTree.fill σ φ xz) (NTree.fill σ φ .leaf) w0 1 := by
      rw [hw]; exact .k _ _
    have a2 : Answers σ φ [(⟨xz, .leaf, true⟩ : Call V)] :=
      EvalN.answers_cons (hφ.answer hK) (fun _ hc => nomatch hc)
    simp only [NTree.fill] at hr
    cases hr with
    | sk h1 => exact EvalN.answers_append' (ih hA1 h1) a2
    | s h1 _ _ _ => exact EvalN.answers_append' (ih hA1 h1) a2
  | skf _ _ ih =>
    obtain ⟨hA1, _⟩ := sat_append.mp hA
    simp only [NTree.fill] at hr
    cases hr with
    | sk h1 => exact ih hA1 h1
    | s h1 _ _ _ => exact ih hA1 h1
  | @s x y z xz yz r n1 n2 n3 cs1 cs2 cs3 A1 A2 A3 h1 hkn h2 h3 ih1 ih2 ih3 =>
    obtain ⟨hA123, hA3⟩ := sat_append.mp hA
    obtain ⟨hA12, hA2⟩ := sat_append.mp hA123
    obtain ⟨hA1, hAk⟩ := sat_append.mp hA12
    have hne : ∀ w, NTree.fill σ φ xz ≠ .fork .leaf w := by
      by_cases hn : notKb xz = true
      · exact NotK.fill hn σ φ
      · have : kNo xz = [⟨xz, false⟩] := by simp [kNo, hn]
        rw [this] at hAk
        exact not_fork_leaf_of_isKLit (hAk _ (List.mem_singleton_self _))
    simp only [NTree.fill] at hr
    cases hr with
    | sk h1' =>
      have a1 := ih1 hA1 h1'
      obtain ⟨_, d1, _⟩ := (h1.fill_br σ φ a1 hA1).2 rfl
      exact absurd (d1.det h1').1 (hne _)
    | s h1' _ h2' h3' =>
      have a1 := ih1 hA1 h1'
      have a2 := ih2 hA2 h2'
      obtain ⟨_, d1, _⟩ := (h1.fill_br σ φ a1 hA1).2 rfl
      obtain ⟨_, d2, _⟩ := (h2.fill_br σ φ a2 hA2).2 rfl
      obtain ⟨e1, _⟩ := d1.det h1'
      obtain ⟨e2, _⟩ := d2.det h2'
      subst e1 e2
      exact EvalN.answers_append' (EvalN.answers_append' a1 a2) (ih3 hA3 h3')
  | tstem _ ih =>
    simp only [NTree.fill] at hr
    cases hr with
    | tstem h1 => exact ih hA h1
  | @tfork w x y u v yu r n1 n2 cs1 cs2 A1 A2 h1 _ ih1 ih2 =>
    obtain ⟨hA1, hA2⟩ := sat_append.mp hA
    simp only [NTree.fill] at hr
    cases hr with
    | tfork h1' h2' =>
      have a1 := ih1 hA1 h1'
      obtain ⟨e1, _⟩ := (h1.fill σ φ a1 hA1).det h1'
      subst e1
      exact EvalN.answers_append' a1 (ih2 hA2 h2')
  | app _ => exact EvalN.answers_cons (hφ.answer hr) (fun _ hc => nomatch hc)

/-- **One sealed run stands for every terminating run that meets its
assumptions.** For a truthful `φ` under which the assumptions hold, disp's
evaluator finishes on the filled inputs exactly when every call the sealed run
makes finishes. -/
theorem fill_iff {a b r : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA false a b r n cs A) (σ : V → Tree) {φ : Tree → Tree → Tree × Nat}
    (hφ : Truthful φ) (hA : Sat σ φ A) :
    (∃ r' m', EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r' m') ↔
      (∀ c ∈ cs, ∃ r' m', EvalDisp (NTree.fill σ φ c.fn) (NTree.fill σ φ c.arg) r' m') := by
  constructor
  · rintro ⟨r', m', hr⟩ c hc
    exact ⟨_, _, h.answers_of_run hφ hA hr c hc⟩
  · intro hc
    exact ⟨_, _, h.fill σ φ (fun c h' => by
      obtain ⟨r', m', e⟩ := hc c h'
      exact hφ.answer e) hA⟩

/-- Every call is a call of a neutral. -/
theorem calls_neu {br : Bool} {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    {A : List (Assm V)} (h : EvalA br a b r n cs A) : ∀ c ∈ cs, isNeu c.fn = true := by
  induction h with
  | leaf | stem | k | tleaf => intro _ hc; nomatch hc
  | br _ _ ih => exact ih
  | brn hx => intro c hc; rcases List.mem_singleton.mp hc with rfl; exact hx
  | sk _ ih => exact ih
  | skn _ hxz ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih c hc
    · rcases List.mem_singleton.mp hc with rfl; exact hxz
  | skf _ _ ih => exact ih
  | s _ _ _ _ ih1 ih2 ih3 =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact ih1 c hc
      · exact ih2 c hc
    · exact ih3 c hc
  | tstem _ ih => exact ih
  | tfork _ _ ih1 ih2 =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih1 c hc
    · exact ih2 c hc
  | app hf => intro c hc; rcases List.mem_singleton.mp hc with rfl; exact hf

/-- A run builds its result, its calls and the values it tests from its inputs
and the answers of its calls. -/
theorem appsIn {P : NTree V → NTree V → Prop} {br : Bool} {a b r : NTree V} {n : Nat}
    {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA br a b r n cs A) (ha : AppsIn P a) (hb : AppsIn P b) (hc : ∀ c ∈ cs, P c.fn c.arg) :
    AppsIn P r ∧ (∀ c ∈ cs, AppsIn P c.fn ∧ AppsIn P c.arg) ∧ ∀ x ∈ A, AppsIn P x.val := by
  induction h with
  | leaf z => exact ⟨hb, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | stem u z => exact ⟨⟨ha, hb⟩, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | k y z => exact ⟨ha.2, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | tleaf w x y => exact ⟨ha.1.1, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | br _ _ ih => exact ih ha hb hc
  | brn _ =>
    refine ⟨⟨hc _ (List.mem_singleton_self _), ha, hb⟩, fun c h => ?_, fun _ h => nomatch h⟩
    rcases List.mem_singleton.mp h with rfl
    exact ⟨ha, hb⟩
  | sk _ ih => obtain ⟨r1, c1, v1⟩ := ih ha.1 hb hc; exact ⟨r1.2, c1, v1⟩
  | @skn x y z xz n cs A _ _ ih =>
    have hc1 := fun c h => hc c (List.mem_append_left _ h)
    have hck : P xz .leaf := hc _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨r1, c1, v1⟩ := ih ha.1 hb hc1
    refine ⟨⟨hck, r1, trivial⟩, fun c h => ?_, fun x h => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact c1 c h
      · rcases List.mem_singleton.mp h with rfl; exact ⟨r1, trivial⟩
    · rcases List.mem_append.mp h with h | h
      · exact v1 x h
      · rcases List.mem_singleton.mp h with rfl; exact r1
  | skf _ _ ih =>
    obtain ⟨r1, c1, v1⟩ := ih ha.1 hb hc
    refine ⟨r1.2, c1, fun x h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact v1 x h
    · rcases List.mem_singleton.mp h with rfl; exact r1
  | @s x y z xz yz r n1 n2 n3 cs1 cs2 cs3 A1 A2 A3 _ _ _ _ ih1 ih2 ih3 =>
    have hc1 := fun c h => hc c (List.mem_append_left _ (List.mem_append_left _ h))
    have hc2 := fun c h => hc c (List.mem_append_left _ (List.mem_append_right _ h))
    have hc3 := fun c h => hc c (List.mem_append_right _ h)
    obtain ⟨r1, c1, v1⟩ := ih1 ha.1 hb hc1
    obtain ⟨r2, c2, v2⟩ := ih2 ha.2 hb hc2
    obtain ⟨r3, c3, v3⟩ := ih3 r1 r2 hc3
    refine ⟨r3, fun c h => ?_, fun x h => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact c1 c h
        · exact c2 c h
      · exact c3 c h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact v1 x h
          · unfold kNo at h
            split at h
            · nomatch h
            · rcases List.mem_singleton.mp h with rfl; exact r1
        · exact v2 x h
      · exact v3 x h
  | tstem _ ih => exact ih ha.1.2 hb hc
  | tfork _ _ ih1 ih2 =>
    have hc1 := fun c h => hc c (List.mem_append_left _ h)
    have hc2 := fun c h => hc c (List.mem_append_right _ h)
    obtain ⟨r1, c1, v1⟩ := ih1 ha.2 hb.1 hc1
    obtain ⟨r2, c2, v2⟩ := ih2 r1 hb.2 hc2
    refine ⟨r2, fun c h => ?_, fun x h => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact c1 c h
      · exact c2 c h
    · rcases List.mem_append.mp h with h | h
      · exact v1 x h
      · exact v2 x h
  | app _ =>
    refine ⟨⟨hc _ (List.mem_singleton_self _), ha, hb⟩, fun c h => ?_, fun _ h => nomatch h⟩
    rcases List.mem_singleton.mp h with rfl
    exact ⟨ha, hb⟩

end EvalA

/-! ## The runs of `EvalN` are the runs with no assumptions -/

namespace EvalN
variable {V : Type}

theorem cast' {a b r : NTree V} {n n' : Nat} {cs cs' : List (Call V)} (h : EvalN a b r n cs)
    (e1 : n = n') (e2 : cs = cs') : EvalN a b r n' cs' := by
  subst e1 e2; exact h

/-- **A run of `EvalN` is a run of `EvalA` with no assumptions.** -/
theorem toA {a b r : NTree V} {n : Nat} {cs : List (Call V)} (h : EvalN a b r n cs) :
    EvalA false a b r n cs [] := by
  induction h with
  | leaf z => exact .leaf _
  | stem u z => exact .stem _ _
  | k y z => exact .k _ _
  | @sk x y z w n cs h1 ih => exact .sk (.br (h1.not_neu_of_res rfl) ih)
  | @s x y z xz yz r n1 n2 n3 cs1 cs2 cs3 h1 hne hy h2 _ ih1 ih2 ih3 =>
    have hx := h1.not_neu_of_res hne.not_neu
    have hk : isKN xz = false := isKN_of_notK hne
    exact (EvalA.s (.br hx ih1) hk (.br hy ih2) ih3).cast rfl rfl (by simp [kNo_eq_nil hne])
  | @sn x y z xz r n1 n3 cs1 cs3 h1 hne hy _ ih1 ih3 =>
    have hx := h1.not_neu_of_res hne.not_neu
    have hk : isKN xz = false := isKN_of_notK hne
    exact (EvalA.s (.br hx ih1) hk (.brn hy) ih3).cast (by omega) (by simp)
      (by simp [kNo_eq_nil hne])
  | tleaf w x y => exact .tleaf _ _ _
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact ih1.tfork ih2
  | app hf => exact .app hf

end EvalN

namespace EvalA
variable {V : Type}

/-- **A run of `EvalA` with no assumptions is a run of `EvalN`**; a branch with no
assumptions is an `EvalN` run charged as disp charges a branch, or a call of a
neutral. -/
theorem toN_br {br : Bool} {a b r : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA br a b r n cs A) (hA : A = []) :
    (br = false → EvalN a b r n cs) ∧
    (br = true → (isNeu a = false ∧ ∃ n', EvalN a b r n' cs ∧ n = kcN a n') ∨
      (isNeu a = true ∧ r = .app a b ∧ n = 0 ∧ cs = [⟨a, b, true⟩])) := by
  induction h with
  | br hx _ ih => exact ⟨(fun e => nomatch e), fun _ => .inl ⟨hx, _, (ih hA).1 rfl, rfl⟩⟩
  | brn hx => exact ⟨(fun e => nomatch e), fun _ => .inr ⟨hx, rfl, rfl, rfl⟩⟩
  | leaf z => exact ⟨fun _ => .leaf _, (fun e => nomatch e)⟩
  | stem u z => exact ⟨fun _ => .stem _ _, (fun e => nomatch e)⟩
  | k y z => exact ⟨fun _ => .k _ _, (fun e => nomatch e)⟩
  | @sk x y z w n cs A _ ih =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    rcases (ih hA).2 rfl with ⟨_, n', h1, rfl⟩ | ⟨_, e, _⟩
    · exact .sk h1
    · cases e
  | skn _ _ _ => simp at hA
  | skf _ _ _ => simp at hA
  | @s x y z xz yz r n1 n2 n3 cs1 cs2 cs3 A1 A2 A3 _ _ _ _ ih1 ih2 ih3 =>
    refine ⟨fun _ => ?_, (fun e => nomatch e)⟩
    simp only [List.append_eq_nil_iff] at hA
    obtain ⟨⟨⟨hA1, hAk⟩, hA2⟩, hA3⟩ := hA
    have hne : NotK xz := by
      unfold kNo at hAk; split at hAk
      · assumption
      · cases hAk
    rcases (ih1 hA1).2 rfl with ⟨_, n1', h1, rfl⟩ | ⟨_, e, _⟩
    · have h3 := (ih3 hA3).1 rfl
      rcases (ih2 hA2).2 rfl with ⟨hy, n2', h2, rfl⟩ | ⟨hy, rfl, rfl, rfl⟩
      · exact .s h1 hne hy h2 h3
      · exact (EvalN.sn h1 hne hy h3).cast' (by omega) (by simp)
    · subst e; exact absurd hne (by simp [NotK, notKb])
  | tleaf w x y => exact ⟨fun _ => .tleaf _ _ _, (fun e => nomatch e)⟩
  | tstem _ ih => exact ⟨fun _ => .tstem ((ih hA).1 rfl), (fun e => nomatch e)⟩
  | tfork _ _ ih1 ih2 =>
    simp only [List.append_eq_nil_iff] at hA
    exact ⟨fun _ => .tfork ((ih1 hA.1).1 rfl) ((ih2 hA.2).1 rfl), (fun e => nomatch e)⟩
  | app hf => exact ⟨fun _ => .app hf, (fun e => nomatch e)⟩

/-- **The runs of `EvalN` are exactly the runs of `EvalA` with no assumptions.** -/
theorem nil_iff {a b r : NTree V} {n : Nat} {cs : List (Call V)} :
    EvalA false a b r n cs [] ↔ EvalN a b r n cs :=
  ⟨fun h => (h.toN_br rfl).1 rfl, EvalN.toA⟩

end EvalA

/-- `EvalN.fill` again, as the special case of `EvalA.fill` with no assumptions. -/
theorem EvalN.fill_viaA {V : Type} {a b r : NTree V} {n : Nat} {cs : List (Call V)}
    (h : EvalN a b r n cs) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) (hφ : Answers σ φ cs) :
    EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ r) (n + charges σ φ cs) :=
  h.toA.fill σ φ hφ (sat_nil σ φ)

/-! ## Parametricity across the K-discard -/

/-- `g` and `g'` look the same to the K-discard: both are constant functions
`△ △ w` or neither is, and both are `△` or neither is (the second matters when
a neutral is the head of a tested fork). -/
def KAgree (g g' : Tree) : Prop := isKLit g = isKLit g' ∧ (g = .leaf ↔ g' = .leaf)

theorem isKLit_fork_eq {t t' v v' : Tree} (h : t = .leaf ↔ t' = .leaf) :
    isKLit (.fork t v) = isKLit (.fork t' v') := by
  cases t <;> cases t' <;> simp_all [isKLit]

open NTree in
/-- Filling one skeleton two ways, with related hypotheses that look the same to
the K-discard, gives values that are both constant functions or neither. -/
theorem isKLit_fill_rel {V : Type} {Q : NTree V → Prop} {G S : Tree → Tree → Prop}
    {σ σ' : V → Tree} {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x))
    (hfun : ∀ f, Q f → ∀ g g', NeuRel G S f g g' → FunRel (SkN G S) S g g')
    (hkG : ∀ g g', G g g' → KAgree g g') (hkS : ∀ g g', S g g' → KAgree g g') :
    ∀ u : NTree V, AppsIn (Called Q σ φ) u → isKLit (fill σ φ u) = isKLit (fill σ' φ' u)
  | .leaf, _ => rfl
  | .stem _, _ => rfl
  | .hole x, _ => (hkG _ _ (hσ x)).1
  | .app f a, hu => (hkS _ _ (fill_rel hφ hφ' hσ hfun (.app f a) hu).2.2).1
  | .fork .leaf _, _ => rfl
  | .fork (.stem _) _, _ => rfl
  | .fork (.fork _ _) _, _ => rfl
  | .fork (.hole x) _, _ => isKLit_fork_eq (hkG _ _ (hσ x)).2
  | .fork (.app f a) _, hu =>
    isKLit_fork_eq (hkS _ _ (fill_rel hφ hφ' hσ hfun (.app f a) hu.1).2.2).2

namespace EvalA
variable {V : Type}

open NTree in
/-- **Parametricity across the K-discard, for fillings that meet the same
assumptions.** Take a sealed run from `a` and `b` to the skeleton `t` at count
`n`, with calls `cs` (of neutrals allowed by `Q`) and assumptions `A`, and two
fillings `σ`, `σ'` of its holes by `G`-related trees, with calls answered
truthfully, both meeting every assumption in `A`. Suppose that pairs related by
`G` at a hole, or by `S` at the answer of a call allowed by `Q`, are functions
from `SkN G S` to `S`, and that the calls written in the inputs are allowed and
answer on the first side. If disp's evaluator answers the first filling with
`r` at cost `m`, then `r` is the first filling of `t`, `m` is `n` plus what disp
charges for the calls, disp's evaluator answers the second filling with the
second filling of `t` at `n` plus what it charges for the calls there, and the
two answers are related by `SkN G S`. -/
theorem free_sat {a b t : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA false a b t n cs A) {Q : NTree V → Prop} (hQ : ∀ c ∈ cs, Q c.fn)
    {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x))
    (hfun : ∀ f, Q f → ∀ g g', NeuRel G S f g g' → FunRel (SkN G S) S g g')
    (ha : AppsIn (Called Q σ φ) a) (hb : AppsIn (Called Q σ φ) b)
    (hA : Sat σ φ A) (hA' : Sat σ' φ' A)
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    r = NTree.fill σ φ t ∧ m = n + NTree.charges σ φ cs ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' t)
        (n + NTree.charges σ' φ' cs) ∧
      SkN G S r (NTree.fill σ' φ' t) := by
  have Ans := h.answers_of_run hφ hA hr
  obtain ⟨e1, e2⟩ := (h.fill σ φ Ans hA).det hr
  have hcalls : ∀ c ∈ cs, Called Q σ φ c.fn c.arg := fun c hc => ⟨hQ c hc, _, _, Ans c hc⟩
  obtain ⟨ht, hcs, _⟩ := h.appsIn ha hb hcalls
  have Ans' : Answers σ' φ' cs := fun c hc => by
    obtain ⟨⟨_, _, _, e⟩, _⟩ := (fill_rel hφ hφ' hσ hfun (.app c.fn c.arg)
      ⟨hcalls c hc, (hcs c hc).1, (hcs c hc).2⟩).1
    exact hφ'.answer e
  refine ⟨e1.symm, e2.symm, h.fill σ' φ' Ans' hA', ?_⟩
  rw [← e1]
  exact (fill_rel hφ hφ' hσ hfun t ht).2.1

open NTree in
/-- The assumptions carry over: under the hypotheses of `free_sat` except
`hA'`, with `G`- and `S`-related pairs looking the same to the K-discard, if
disp's evaluator answers the first filling then the second filling meets the
assumptions too. -/
theorem sat_transfer {a b t : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA false a b t n cs A) {Q : NTree V → Prop} (hQ : ∀ c ∈ cs, Q c.fn)
    {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x))
    (hfun : ∀ f, Q f → ∀ g g', NeuRel G S f g g' → FunRel (SkN G S) S g g')
    (hkG : ∀ g g', G g g' → KAgree g g') (hkS : ∀ g g', S g g' → KAgree g g')
    (ha : AppsIn (Called Q σ φ) a) (hb : AppsIn (Called Q σ φ) b) (hA : Sat σ φ A)
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    Sat σ' φ' A := by
  have Ans := h.answers_of_run hφ hA hr
  have hcalls : ∀ c ∈ cs, Called Q σ φ c.fn c.arg := fun c hc => ⟨hQ c hc, _, _, Ans c hc⟩
  obtain ⟨_, _, hv⟩ := h.appsIn ha hb hcalls
  intro x hx
  have := hA x hx
  unfold Holds at this ⊢
  rw [← isKLit_fill_rel hφ hφ' hσ hfun hkG hkS x.val (hv x hx)]
  exact this

open NTree in
/-- **Parametricity across the K-discard.** As `EvalN.free`, for a run that may
take assumptions at the K-discard: if pairs related by `G` or `S` are functions
from `SkN G S` to `S` and look the same to the K-discard (`KAgree`), and the
first filling meets the assumptions, then so does the second, and the
conclusion of `free_sat` holds. -/
theorem free {a b t : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA false a b t n cs A) {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x)) (hfun : ∀ g g', G g g' ∨ S g g' → FunRel (SkN G S) S g g')
    (hk : ∀ g g', G g g' ∨ S g g' → KAgree g g')
    (ha : AppsIn (Called (fun f => isNeu f = true) σ φ) a)
    (hb : AppsIn (Called (fun f => isNeu f = true) σ φ) b) (hA : Sat σ φ A)
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    Sat σ' φ' A ∧ r = NTree.fill σ φ t ∧ m = n + NTree.charges σ φ cs ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' t)
        (n + NTree.charges σ' φ' cs) ∧
      SkN G S r (NTree.fill σ' φ' t) := by
  have hfun' : ∀ f : NTree V, isNeu f = true → ∀ g g', NeuRel G S f g g' →
      FunRel (SkN G S) S g g' := by
    intro f hf g g' hn
    match f, hf, hn with
    | .hole _, _, hn => exact hfun g g' (.inl hn)
    | .app _ _, _, hn => exact hfun g g' (.inr hn)
  have hA' := h.sat_transfer h.calls_neu hφ hφ' hσ hfun' (fun g g' hg => hk g g' (.inl hg))
    (fun g g' hg => hk g g' (.inr hg)) ha hb hA hr
  exact ⟨hA', h.free_sat h.calls_neu hφ hφ' hσ hfun' ha hb hA hA' hr⟩

end EvalA

namespace NTree
variable {V : Type}

/-- A hole, or a fork with a hole at its head: a value whose K-discard test asks
only about a hypothesis. -/
def holeHead : NTree V → Bool
  | hole _ => true
  | fork (hole _) _ => true
  | _ => false

end NTree

namespace EvalA
variable {V : Type}

open NTree in
/-- **Parametricity across the K-discard, when only hypotheses are called and
tested.** If every call the run makes is a call of a hole, and every value it
tests at the K-discard is a hole or has a hole at its head, it suffices that
pairs related by `G` are functions from `SkN G S` to `S` and look the same to the
K-discard; `S` may be any relation. The conclusion is that of `free`. -/
theorem free_fo {a b t : NTree V} {n : Nat} {cs : List (Call V)} {A : List (Assm V)}
    (h : EvalA false a b t n cs A) (hcs : ∀ c ∈ cs, ∃ x, c.fn = .hole x)
    (hvals : ∀ x ∈ A, holeHead x.val = true)
    {G S : Tree → Tree → Prop} {σ σ' : V → Tree}
    {φ φ' : Tree → Tree → Tree × Nat} (hφ : Truthful φ) (hφ' : Truthful φ')
    (hσ : ∀ x, G (σ x) (σ' x)) (hfun : ∀ g g', G g g' → FunRel (SkN G S) S g g')
    (hk : ∀ g g', G g g' → KAgree g g')
    (ha : AppsIn (Called (fun f => ∃ x, f = .hole x) σ φ) a)
    (hb : AppsIn (Called (fun f => ∃ x, f = .hole x) σ φ) b) (hA : Sat σ φ A)
    {r : Tree} {m : Nat} (hr : EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) r m) :
    Sat σ' φ' A ∧ r = NTree.fill σ φ t ∧ m = n + NTree.charges σ φ cs ∧
      EvalDisp (NTree.fill σ' φ' a) (NTree.fill σ' φ' b) (NTree.fill σ' φ' t)
        (n + NTree.charges σ' φ' cs) ∧
      SkN G S r (NTree.fill σ' φ' t) := by
  have hfun' : ∀ f : NTree V, (∃ x, f = .hole x) → ∀ g g', NeuRel G S f g g' →
      FunRel (SkN G S) S g g' := by
    rintro f ⟨x, rfl⟩ g g' hn
    exact hfun g g' hn
  have hA' : Sat σ' φ' A := by
    intro x hx
    have h1 := hA x hx
    have h2 := hvals x hx
    unfold Holds at h1 ⊢
    rw [← h1]
    obtain ⟨val, isK⟩ := x
    match val, h2 with
    | .hole v, _ => exact ((hk _ _ (hσ v)).1).symm
    | .fork (.hole v) _, _ => exact (isKLit_fork_eq (hk _ _ (hσ v)).2).symm
  exact ⟨hA', h.free_sat hcs hφ hφ' hσ hfun' ha hb hA hA' hr⟩

end EvalA

/-! ## Decision trees of sealed runs -/

/-- A finite decision tree: `test v t e` goes on with `t` when the filling of
`v` is a constant function `△ △ w`, and with `e` otherwise. -/
inductive KDec (V α : Type) where
  | done : α → KDec V α
  | test : NTree V → KDec V α → KDec V α → KDec V α
  deriving DecidableEq, Repr

namespace KDec
variable {V α β : Type}

/-- The branches of the tree: for each leaf, the assumptions on its path. -/
def paths : KDec V α → List (List (Assm V) × α)
  | done a => [([], a)]
  | test v t e => (paths t).map (fun p => (⟨v, true⟩ :: p.1, p.2)) ++
      (paths e).map (fun p => (⟨v, false⟩ :: p.1, p.2))

/-- The branch that the filling `σ`, `φ` takes. -/
def select (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) : KDec V α → List (Assm V) × α
  | done a => ([], a)
  | test v t e =>
    if isKLit (NTree.fill σ φ v) then (⟨v, true⟩ :: (select σ φ t).1, (select σ φ t).2)
    else (⟨v, false⟩ :: (select σ φ e).1, (select σ φ e).2)

/-- **The branches cover every filling**: the branch a filling takes is a branch. -/
theorem select_mem (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) :
    ∀ t : KDec V α, select σ φ t ∈ paths t
  | done a => List.mem_singleton_self _
  | test v t e => by
    simp only [select, paths]
    split
    · exact List.mem_append_left _ (List.mem_map_of_mem (select_mem σ φ t))
    · exact List.mem_append_right _ (List.mem_map_of_mem (select_mem σ φ e))

/-- The filling meets the assumptions of the branch it takes. -/
theorem select_sat (σ : V → Tree) (φ : Tree → Tree → Tree × Nat) :
    ∀ t : KDec V α, Sat σ φ (select σ φ t).1
  | done _ => sat_nil σ φ
  | test v t e => by
    simp only [select]
    split
    · exact sat_cons.mpr ⟨by simpa [Holds] using ‹_›, select_sat σ φ t⟩
    · rename_i hk
      exact sat_cons.mpr ⟨by simpa [Holds] using hk, select_sat σ φ e⟩

/-- **Exactly one branch**: a branch whose assumptions a filling meets is the
branch it takes. -/
theorem eq_select_of_sat {σ : V → Tree} {φ : Tree → Tree → Tree × Nat} :
    ∀ (t : KDec V α) (p : List (Assm V) × α), p ∈ paths t → Sat σ φ p.1 → p = select σ φ t
  | done a, p, hp, _ => List.mem_singleton.mp hp
  | test v t e, p, hp, hs => by
    simp only [paths, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨h1, h2⟩ := sat_cons.mp hs
      have hk : isKLit (NTree.fill σ φ v) = true := h1
      simp only [select, hk, ite_true]
      rw [← eq_select_of_sat t q hq h2]
    · obtain ⟨h1, h2⟩ := sat_cons.mp hs
      have hk : isKLit (NTree.fill σ φ v) = false := h1
      simp only [select, hk]
      rw [← eq_select_of_sat e q hq h2]
      rfl

/-- Continue every leaf; fail if any continuation fails. -/
def bind : KDec V α → (α → Option (KDec V β)) → Option (KDec V β)
  | done a, f => f a
  | test v t e, f =>
    match bind t f, bind e f with
    | some t', some e' => some (test v t' e')
    | _, _ => none

/-- `bind` after a computation that may fail. -/
def bindO (o : Option (KDec V α)) (f : α → Option (KDec V β)) : Option (KDec V β) :=
  match o with
  | none => none
  | some t => t.bind f

theorem mem_paths_bind {f : α → Option (KDec V β)} :
    ∀ {t : KDec V α} {t' : KDec V β}, bind t f = some t' → ∀ p ∈ paths t',
      ∃ q ∈ paths t, ∃ u, f q.2 = some u ∧ ∃ p' ∈ paths u, p = (q.1 ++ p'.1, p'.2)
  | done a, t', h, p, hp => ⟨([], a), List.mem_singleton_self _, t', h, p, hp, rfl⟩
  | test v t e, t', h, p, hp => by
    simp only [bind] at h
    split at h
    · rename_i t1 e1 ht he
      cases h
      simp only [paths, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨p1, hp1, rfl⟩ | ⟨p1, hp1, rfl⟩
      · obtain ⟨q, hq, u, hu, p', hp', e⟩ := mem_paths_bind ht p1 hp1
        refine ⟨(⟨v, true⟩ :: q.1, q.2), ?_, u, hu, p', hp', ?_⟩
        · simp only [paths, List.mem_append, List.mem_map]
          exact .inl ⟨q, hq, rfl⟩
        · rw [e]; rfl
      · obtain ⟨q, hq, u, hu, p', hp', e⟩ := mem_paths_bind he p1 hp1
        refine ⟨(⟨v, false⟩ :: q.1, q.2), ?_, u, hu, p', hp', ?_⟩
        · simp only [paths, List.mem_append, List.mem_map]
          exact .inr ⟨q, hq, rfl⟩
        · rw [e]; rfl
    · cases h

theorem mem_paths_bindO {o : Option (KDec V α)} {f : α → Option (KDec V β)} {t' : KDec V β}
    (h : bindO o f = some t') : ∀ p ∈ paths t',
      ∃ t, o = some t ∧ ∃ q ∈ paths t, ∃ u, f q.2 = some u ∧ ∃ p' ∈ paths u,
        p = (q.1 ++ p'.1, p'.2) := by
  intro p hp
  match o, h with
  | some t, h => exact ⟨t, rfl, mem_paths_bind h p hp⟩

end KDec

/-! ## The walker -/

/-- What a sealed run returns: the skeleton, the count and the calls. -/
abbrev Res (V : Type) := NTree V × Nat × List (Call V)

/-- The branch of an S step where the K-discard finds a constant function
`xz = △ △ w`: the answer `w`, read off a fork, or the answer of the call `xz △`
when `xz` is a neutral. -/
def kYes {V : Type} (xz : NTree V) (n1 : Nat) (cs1 : List (Call V)) : Res V :=
  match xz with
  | .fork _ w => (w, n1 + 1, cs1)
  | xz => (.app xz .leaf, n1 + 1, cs1 ++ [⟨xz, .leaf, true⟩])

/-- The right child of a fork. -/
def kRight {V : Type} : NTree V → NTree V
  | .fork _ w => w
  | t => t

open KDec in
/-- **The walker**, with fuel: sealed evaluation that branches at the K-discard
on a value that is a neutral or has a neutral at its head, giving a decision
tree of runs. With `br = true` it evaluates a branch of an S step. It answers
`none` where `EvalA` has no rule (a neutral triaged, or a fork with a neutral at
its head applied as a function; applying a neutral itself records a call), or
the fuel runs out, in any branch. -/
def runA {V : Type} : Nat → Bool → NTree V → NTree V → Option (KDec V (Res V))
  | 0, _, _, _ => none
  | n + 1, true, x, z =>
    if isNeu x then some (.done (.app x z, 0, [⟨x, z, true⟩]))
    else bindO (runA n false x z) fun q => some (.done (q.1, kcN x q.2.1, q.2.2))
  | _ + 1, false, .leaf, z => some (.done (.stem z, 0, []))
  | _ + 1, false, .stem u, z => some (.done (.fork u z, 0, []))
  | _ + 1, false, .hole x, z => some (.done (.app (.hole x) z, 0, [⟨.hole x, z, false⟩]))
  | _ + 1, false, .app f a, z => some (.done (.app (.app f a) z, 0, [⟨.app f a, z, false⟩]))
  | _ + 1, false, .fork .leaf y, _ => some (.done (y, 1, []))
  | n + 1, false, .fork (.stem x) y, z =>
    bindO (runA n true x z) fun q =>
      if isKN q.1 then some (.done (kRight q.1, q.2.1 + 1, q.2.2))
      else
        (bindO (runA n true y z) fun q2 =>
          bindO (runA n false q.1 q2.1) fun q3 =>
            some (.done (q3.1, q.2.1 + q2.2.1 + q3.2.1 + 1, q.2.2 ++ q2.2.2 ++ q3.2.2))).map
          fun e => if notKb q.1 then e else .test q.1 (.done (kYes q.1 q.2.1 q.2.2)) e
  | _ + 1, false, .fork (.fork w _) _, .leaf => some (.done (w, 1, []))
  | n + 1, false, .fork (.fork _ x) _, .stem u =>
    bindO (runA n false x u) fun q => some (.done (q.1, q.2.1 + 1, q.2.2))
  | n + 1, false, .fork (.fork _ _) y, .fork u v =>
    bindO (runA n false y u) fun q1 => bindO (runA n false q1.1 v) fun q2 =>
      some (.done (q2.1, q1.2.1 + q2.2.1 + 1, q1.2.2 ++ q2.2.2))
  | _ + 1, false, .fork (.fork _ _) _, .hole _ => none
  | _ + 1, false, .fork (.fork _ _) _, .app _ _ => none
  | _ + 1, false, .fork (.hole _) _, _ => none
  | _ + 1, false, .fork (.app _ _) _, _ => none

theorem KDec.mem_paths_done {V α : Type} {a : α} {p : List (Assm V) × α}
    (h : p ∈ (KDec.done a : KDec V α).paths) : p = ([], a) :=
  List.mem_singleton.mp h

/-- **The walker is sound**: every branch of the decision tree it returns is a
run of `EvalA` with the assumptions on its path. -/
theorem runA_sound {V : Type} : ∀ (k : Nat) (br : Bool) (a b : NTree V) (T : KDec V (Res V)),
    runA k br a b = some T → ∀ p ∈ T.paths, EvalA br a b p.2.1 p.2.2.1 p.2.2.2 p.1 := by
  intro k
  induction k with
  | zero => intro br a b T h; simp [runA] at h
  | succ n ih =>
    intro br a b T h p hp
    match br, a, b with
    | true, x, z =>
      simp only [runA] at h
      split at h
      · rename_i hx
        cases h
        obtain rfl := KDec.mem_paths_done hp
        exact .brn hx
      · rename_i hx
        obtain ⟨t, ht, q, hq, u, hu, p', hp', rfl⟩ := KDec.mem_paths_bindO h p hp
        cases hu
        obtain rfl := KDec.mem_paths_done hp'
        exact (EvalA.br (by simpa using hx) (ih _ _ _ _ ht q hq)).cast rfl rfl (by simp)
    | false, .leaf, z =>
      simp only [runA, Option.some.injEq] at h; subst h
      obtain rfl := KDec.mem_paths_done hp; exact .leaf z
    | false, .stem u, z =>
      simp only [runA, Option.some.injEq] at h; subst h
      obtain rfl := KDec.mem_paths_done hp; exact .stem u z
    | false, .hole x, z =>
      simp only [runA, Option.some.injEq] at h; subst h
      obtain rfl := KDec.mem_paths_done hp; exact .app rfl
    | false, .app f a, z =>
      simp only [runA, Option.some.injEq] at h; subst h
      obtain rfl := KDec.mem_paths_done hp; exact .app rfl
    | false, .fork .leaf y, z =>
      simp only [runA, Option.some.injEq] at h; subst h
      obtain rfl := KDec.mem_paths_done hp; exact .k y z
    | false, .fork (.stem x) y, z =>
      simp only [runA] at h
      obtain ⟨t1, ht1, ⟨A1, xz, n1, cs1⟩, hq, u, hu, p', hp', rfl⟩ := KDec.mem_paths_bindO h p hp
      have h1 := ih _ _ _ _ ht1 _ hq
      simp only at h1 hu
      split at hu
      · rename_i hk
        cases hu
        obtain rfl := KDec.mem_paths_done hp'
        match xz, hk, h1 with
        | .fork .leaf w, _, h1 => exact (EvalA.sk h1).cast rfl rfl (by simp)
      · rename_i hk
        have hk : isKN xz = false := by simpa using hk
        rcases hrest : KDec.bindO (runA n true y z) _ with _ | e
        · rw [hrest] at hu; cases hu
        rw [hrest] at hu
        simp only [Option.map_some, Option.some.injEq] at hu
        -- the branch past the K-discard
        have past : ∀ pe ∈ e.paths, EvalA false (.fork (.stem x) y) z pe.2.1 pe.2.2.1 pe.2.2.2
            (A1 ++ kNo xz ++ pe.1) := by
          intro pe hpe
          obtain ⟨t2, ht2, q2, hq2, u2, hu2, p'', hp'', rfl⟩ := KDec.mem_paths_bindO hrest pe hpe
          have h2 := ih _ _ _ _ ht2 _ hq2
          obtain ⟨t3, ht3, q3, hq3, u3, hu3, p3, hp3, rfl⟩ := KDec.mem_paths_bindO hu2 p'' hp''
          have h3 := ih _ _ _ _ ht3 _ hq3
          cases hu3
          obtain rfl := KDec.mem_paths_done hp3
          exact (EvalA.s h1 hk h2 h3).cast rfl rfl (by simp)
        split at hu
        · rename_i hnk
          subst hu
          have := past p' hp'
          rwa [kNo_eq_nil hnk, List.append_nil] at this
        · rename_i hnk
          subst hu
          simp only [KDec.paths, List.mem_append, List.mem_map] at hp'
          rcases hp' with ⟨py, hpy, rfl⟩ | ⟨pe, hpe, rfl⟩
          · obtain rfl := KDec.mem_paths_done hpy
            match xz, hnk, hk, h1 with
            | .hole v, _, _, h1 => exact (EvalA.skn h1 rfl).cast rfl rfl (by simp)
            | .app f a, _, _, h1 => exact (EvalA.skn h1 rfl).cast rfl rfl (by simp)
            | .fork (.hole v) w, _, _, h1 => exact (EvalA.skf h1 rfl).cast rfl rfl (by simp)
            | .fork (.app f a) w, _, _, h1 => exact (EvalA.skf h1 rfl).cast rfl rfl (by simp)
          · have := past pe hpe
            have hkn : kNo xz = [⟨xz, false⟩] := by simp [kNo, hnk]
            rw [hkn] at this
            exact this.cast rfl rfl (by simp)
    | false, .fork (.fork w x) y, .leaf =>
      simp only [runA, Option.some.injEq] at h; subst h
      obtain rfl := KDec.mem_paths_done hp; exact .tleaf w x y
    | false, .fork (.fork w x) y, .stem u =>
      simp only [runA] at h
      obtain ⟨t1, ht1, q, hq, u', hu, p', hp', rfl⟩ := KDec.mem_paths_bindO h p hp
      cases hu
      obtain rfl := KDec.mem_paths_done hp'
      exact (EvalA.tstem (w := w) (y := y) (ih _ _ _ _ ht1 q hq)).cast rfl rfl (by simp)
    | false, .fork (.fork w x) y, .fork u v =>
      simp only [runA] at h
      obtain ⟨t1, ht1, q1, hq1, u1, hu1, p', hp', rfl⟩ := KDec.mem_paths_bindO h p hp
      obtain ⟨t2, ht2, q2, hq2, u2, hu2, p'', hp'', rfl⟩ := KDec.mem_paths_bindO hu1 p' hp'
      cases hu2
      obtain rfl := KDec.mem_paths_done hp''
      exact (EvalA.tfork (w := w) (x := x) (ih _ _ _ _ ht1 q1 hq1) (ih _ _ _ _ ht2 q2 hq2)).cast
        rfl rfl (by simp)
    | false, .fork (.fork _ _) _, .hole _ => simp [runA] at h
    | false, .fork (.fork _ _) _, .app _ _ => simp [runA] at h
    | false, .fork (.hole _) _, _ => simp [runA] at h
    | false, .fork (.app _ _) _, _ => simp [runA] at h


/-! ## Pruning, and the walker's decision tree -/

namespace KDec
variable {V α : Type} [DecidableEq V]

/-- Drop the tests a path has already decided: a test of `v` below a test of
`v` follows the answer already taken. -/
def prune (known : List (Assm V)) : KDec V α → KDec V α
  | done a => done a
  | test v t e =>
    if (⟨v, true⟩ : Assm V) ∈ known then prune known t
    else if (⟨v, false⟩ : Assm V) ∈ known then prune known e
    else test v (prune (⟨v, true⟩ :: known) t) (prune (⟨v, false⟩ :: known) e)

/-- Every branch of the pruned tree comes from a branch of the tree with the
same leaf and the same assumptions, up to those already known. -/
theorem mem_paths_prune :
    ∀ (t : KDec V α) (known : List (Assm V)) (p : List (Assm V) × α), p ∈ paths (prune known t) →
      ∃ q ∈ paths t, q.2 = p.2 ∧ (∀ a ∈ q.1, a ∈ p.1 ∨ a ∈ known) ∧ ∀ a ∈ p.1, a ∈ q.1
  | done a, known, p, hp => by
    simp only [prune] at hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨([], a), List.mem_singleton_self _, rfl, (fun _ h => nomatch h), fun _ h => h⟩
  | test v t e, known, p, hp => by
    simp only [prune] at hp
    split at hp
    · rename_i hv
      obtain ⟨q, hq, e2, hs, hs'⟩ := mem_paths_prune t known p hp
      refine ⟨(⟨v, true⟩ :: q.1, q.2), ?_, e2, fun a ha => ?_,
        fun a ha => List.mem_cons_of_mem _ (hs' a ha)⟩
      · simp only [paths, List.mem_append, List.mem_map]; exact .inl ⟨q, hq, rfl⟩
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact .inr hv
        · exact hs a ha
    · split at hp
      · rename_i _ hv
        obtain ⟨q, hq, e2, hs, hs'⟩ := mem_paths_prune e known p hp
        refine ⟨(⟨v, false⟩ :: q.1, q.2), ?_, e2, fun a ha => ?_,
          fun a ha => List.mem_cons_of_mem _ (hs' a ha)⟩
        · simp only [paths, List.mem_append, List.mem_map]; exact .inr ⟨q, hq, rfl⟩
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact .inr hv
          · exact hs a ha
      · simp only [paths, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨p1, hp1, rfl⟩ | ⟨p1, hp1, rfl⟩
        · obtain ⟨q, hq, e2, hs, hs'⟩ := mem_paths_prune t _ p1 hp1
          refine ⟨(⟨v, true⟩ :: q.1, q.2), ?_, e2, fun a ha => ?_, fun a ha => ?_⟩
          · simp only [paths, List.mem_append, List.mem_map]; exact .inl ⟨q, hq, rfl⟩
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact .inl (List.mem_cons_self ..)
            · rcases hs a ha with h | h
              · exact .inl (List.mem_cons_of_mem _ h)
              · rcases List.mem_cons.mp h with rfl | h
                · exact .inl (List.mem_cons_self ..)
                · exact .inr h
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hs' a ha)
        · obtain ⟨q, hq, e2, hs, hs'⟩ := mem_paths_prune e _ p1 hp1
          refine ⟨(⟨v, false⟩ :: q.1, q.2), ?_, e2, fun a ha => ?_, fun a ha => ?_⟩
          · simp only [paths, List.mem_append, List.mem_map]; exact .inr ⟨q, hq, rfl⟩
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact .inl (List.mem_cons_self ..)
            · rcases hs a ha with h | h
              · exact .inl (List.mem_cons_of_mem _ h)
              · rcases List.mem_cons.mp h with rfl | h
                · exact .inl (List.mem_cons_self ..)
                · exact .inr h
          · rcases List.mem_cons.mp ha with rfl | ha
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hs' a ha)

end KDec

/-- **The walker**: the decision tree of sealed runs of `a` on `b`, with the
tests a path has already decided pruned. -/
def walkA {V : Type} [DecidableEq V] (k : Nat) (a b : NTree V) : Option (KDec V (Res V)) :=
  (runA k false a b).map (KDec.prune [])

/-- **The walker is sound**: each branch of its decision tree is a run of
`EvalA` whose assumptions are, as a set, those on the branch's path. -/
theorem walkA_sound {V : Type} [DecidableEq V] {k : Nat} {a b : NTree V} {T : KDec V (Res V)}
    (h : walkA k a b = some T) : ∀ p ∈ T.paths,
      ∃ A, (∀ x ∈ A, x ∈ p.1) ∧ (∀ x ∈ p.1, x ∈ A) ∧ EvalA false a b p.2.1 p.2.2.1 p.2.2.2 A := by
  intro p hp
  unfold walkA at h
  rcases hT : runA k false a b with _ | T0
  · rw [hT] at h; cases h
  rw [hT] at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  obtain ⟨q, hq, e2, hs, hs'⟩ := KDec.mem_paths_prune T0 [] p hp
  refine ⟨q.1, fun x hx => ?_, hs', ?_⟩
  · rcases hs x hx with h | h
    · exact h
    · nomatch h
  · rw [← e2]; exact runA_sound k false a b T0 hT q hq

/-- **One decision tree stands for every run.** If the walker returns the
decision tree `T`, then every filling `σ`, `φ` takes exactly one branch of `T`
(`KDec.select_mem`, `KDec.eq_select_of_sat`), it meets that branch's
assumptions, and if `φ` gives disp's answer and cost on that branch's calls,
disp's evaluator runs on the filled inputs to the branch's skeleton filled, at
its count plus what disp charges for its calls. -/
theorem walkA_fill {V : Type} [DecidableEq V] {k : Nat} {a b : NTree V} {T : KDec V (Res V)}
    (h : walkA k a b = some T) (σ : V → Tree) (φ : Tree → Tree → Tree × Nat)
    (hφ : Answers σ φ (T.select σ φ).2.2.2) :
    Sat σ φ (T.select σ φ).1 ∧
    EvalDisp (NTree.fill σ φ a) (NTree.fill σ φ b) (NTree.fill σ φ (T.select σ φ).2.1)
      ((T.select σ φ).2.2.1 + charges σ φ (T.select σ φ).2.2.2) := by
  have hs := KDec.select_sat σ φ T
  obtain ⟨A, hA, hA2, hrun⟩ := walkA_sound h _ (KDec.select_mem σ φ T)
  exact ⟨hs, hrun.fill σ φ hφ (fun x hx => hs x (hA x hx))⟩

/-- **Parametricity through the K-discard, for a closed function.** Let the
walker return the decision tree `T` for a closed function `f` on a sealed
hypothesis. Suppose that pairs related by `G` or `S` are functions from
`SkN G S` to `S` and look the same to the K-discard (`KAgree`), and let `g`, `g'`
be related by `G`. If disp's evaluator answers `f g` with `r` at cost `m`, then
`g` and `g'` take the same branch of `T`; `r` is that branch's skeleton filled
with `g` and disp's answers to the calls, and `m` is its count plus what disp
charges for the calls; and disp's evaluator answers `f g'` with the skeleton
filled with `g'`, at the count plus what disp charges there, related to `r` by
`SkN G S`. -/
theorem sealedK_free_theorem {f : Tree} {k : Nat} {T : KDec Unit (Res Unit)}
    (h : walkA k (NTree.ofTree f) (.hole ()) = some T) {G S : Tree → Tree → Prop}
    (hfun : ∀ g g', G g g' ∨ S g g' → FunRel (SkN G S) S g g')
    (hk : ∀ g g', G g g' ∨ S g g' → KAgree g g')
    {g g' : Tree} (hg : G g g') {r : Tree} {m : Nat} (hr : EvalDisp f g r m) :
    T.select (fun _ => g') dispAns = T.select (fun _ => g) dispAns ∧
    r = NTree.fill (fun _ => g) dispAns (T.select (fun _ => g) dispAns).2.1 ∧
    m = (T.select (fun _ => g) dispAns).2.2.1 +
      NTree.charges (fun _ => g) dispAns (T.select (fun _ => g) dispAns).2.2.2 ∧
    EvalDisp f g' (NTree.fill (fun _ => g') dispAns (T.select (fun _ => g) dispAns).2.1)
      ((T.select (fun _ => g) dispAns).2.2.1 +
        NTree.charges (fun _ => g') dispAns (T.select (fun _ => g) dispAns).2.2.2) ∧
    SkN G S r (NTree.fill (fun _ => g') dispAns (T.select (fun _ => g) dispAns).2.1) := by
  have hs := KDec.select_sat (fun _ => g) dispAns T
  obtain ⟨A, hA, hA2, hrun⟩ := walkA_sound h _ (KDec.select_mem (fun _ => g) dispAns T)
  have hr' : EvalDisp (NTree.fill (fun _ => g) dispAns (NTree.ofTree f : NTree Unit))
      (NTree.fill (fun _ => g) dispAns (.hole ())) r m := by
    rw [NTree.fill_ofTree]; exact hr
  have hsA : Sat (fun _ => g) dispAns A := fun x hx => hs x (hA x hx)
  obtain ⟨hA', e1, e2, h2, hsk⟩ := hrun.free dispAns_truthful dispAns_truthful
    (σ' := fun _ => g') (fun _ => hg) hfun hk (NTree.appsIn_ofH _ _) trivial hsA hr'
  rw [NTree.fill_ofTree] at h2
  refine ⟨?_, e1, e2, h2, hsk⟩
  -- the second filling meets the whole branch, so it takes the same branch
  refine (KDec.eq_select_of_sat T _ (KDec.select_mem _ _ T) ?_).symm
  exact fun x hx => hA' x (hA2 x hx)

/-- **A closed function whose run may branch at the K-discard is related to
itself**, by the approximation relation of relational Löb, from `G` to
`SkN G S`, at every index, whenever pairs related by `G` or `S` are related by
that relation from `SkN G S` to `S` and look the same to the K-discard. -/
theorem sealedK_related {f : Tree} {fuel : Nat} {T : KDec Unit (Res Unit)}
    (h : walkA fuel (NTree.ofTree f) (.hole ()) = some T) (G S : Tree → Tree → Prop)
    (hfun : ∀ g g', G g g' ∨ S g g' →
      ∀ k, ((SRel.ofRel (SkN G S)).arr (SRel.ofRel S)).R k g g')
    (hk : ∀ g g', G g g' ∨ S g g' → KAgree g g') :
    ∀ k, ((SRel.ofRel G).arr (SRel.ofRel (SkN G S))).R k f f := by
  intro k j _ a a' hg r m hm _
  obtain ⟨_, _, _, h2, hs⟩ :=
    sealedK_free_theorem h (fun g g' hgg => funRel_of_arr (hfun g g' hgg)) hk hg hm
  exact ⟨_, h2.evalD, hs⟩

/-! ## Examples -/

open Expr

/-- **`λh. h △`, compiled plainly, is handled.** The walker tests whether the
hypothesis is a constant function; both branches answer `h △` at sealed count 2,
and they differ in how disp charges the call: nothing on the first, when `h` is
`△ △ w` and the K-discard reads `w` off, and in full on the second. -/
theorem plainT_tree :
    walkA 300 (NTree.ofTree plainT : NTree Unit) (.hole ()) =
      some (.test (.hole ()) (.done (hLeaf, 2, [⟨.hole (), .leaf, true⟩]))
        (.done (hLeaf, 2, [⟨.hole (), .leaf, false⟩]))) := by
  decide

/-- So, for every hypothesis `g` that answers `△` with `r` at cost `m`, disp's
evaluator answers the plainly compiled `λh. h △` on `g` with `r` at cost
`2 + kc g m`. -/
theorem plainT_cost {g r : Tree} {m : Nat} (hg : EvalDisp g .leaf r m) :
    EvalDisp plainT g r (2 + kc g m) := by
  have hm := dispAns_truthful _ _ _ _ hg
  cases hk : isKLit g with
  | true =>
    have hsel : KDec.select (fun _ => g) dispAns (.test (.hole ())
        (.done (hLeaf, 2, [⟨.hole (), .leaf, true⟩]))
        (.done (hLeaf, 2, [⟨.hole (), .leaf, false⟩])) : KDec Unit (Res Unit)) =
        ([⟨.hole (), true⟩], (hLeaf, 2, [⟨.hole (), .leaf, true⟩])) := by
      simp [KDec.select, NTree.fill, hk]
    have := (walkA_fill plainT_tree (fun _ => g) dispAns (by
      rw [hsel]; intro c hc
      rcases List.mem_singleton.mp hc with rfl
      simpa [NTree.fill, hm] using hg)).2
    rw [hsel] at this
    simpa [NTree.fill_ofTree, NTree.fill, hLeaf, charges, charge, hm] using this
  | false =>
    have hsel : KDec.select (fun _ => g) dispAns (.test (.hole ())
        (.done (hLeaf, 2, [⟨.hole (), .leaf, true⟩]))
        (.done (hLeaf, 2, [⟨.hole (), .leaf, false⟩])) : KDec Unit (Res Unit)) =
        ([⟨.hole (), false⟩], (hLeaf, 2, [⟨.hole (), .leaf, false⟩])) := by
      simp [KDec.select, NTree.fill, hk]
    have := (walkA_fill plainT_tree (fun _ => g) dispAns (by
      rw [hsel]; intro c hc
      rcases List.mem_singleton.mp hc with rfl
      simpa [NTree.fill, hm] using hg)).2
    rw [hsel] at this
    simpa [NTree.fill_ofTree, NTree.fill, hLeaf, charges, charge, hm, kc, hk] using this

/-- **The two branches' costs, 2 and 3**, on the hypotheses of
`plain_kdiscard_inspects`, which both answer `△` on `△` at cost 1; they are the
counts disp's evaluator gives (`plain_kdiscard_inspects`). -/
theorem plainT_branch_costs :
    EvalDisp plainT (.fork .leaf .leaf) .leaf 2 ∧
    EvalDisp plainT (.fork (.fork .leaf .leaf) .leaf) .leaf 3 :=
  ⟨plainT_cost (.k _ _), plainT_cost (.tleaf _ _ _)⟩

/-- `λh. △ (h △) (h △)`, compiled plainly. -/
def plainTwice : Tree :=
  lam ρ0 (.app (.app (.const .leaf) (.app (.var none) (.const .leaf)))
    (.app (.var none) (.const .leaf)))

/-- Two plainly compiled calls: the second test of `h` is decided by the first,
so the pruned tree has two branches, at sealed count 6. -/
theorem plainTwice_tree :
    walkA 300 (NTree.ofTree plainTwice : NTree Unit) (.hole ()) =
      some (.test (.hole ())
        (.done (.fork hLeaf hLeaf, 6, [⟨.hole (), .leaf, true⟩, ⟨.hole (), .leaf, true⟩]))
        (.done (.fork hLeaf hLeaf, 6, [⟨.hole (), .leaf, false⟩, ⟨.hole (), .leaf, false⟩]))) := by
  decide

/-- The old examples, through the new walker: calls written through `callT`
need no test, and the walker returns a single run, the one `runN` finds. -/
theorem old_examples_walk :
    walkA 300 (NTree.ofTree twiceFork : NTree Unit) (.hole ()) =
      some (.done (.fork hLeaf hLeaf, 12, [⟨.hole (), .leaf, true⟩, ⟨.hole (), .leaf, true⟩])) ∧
    walkA 300 (NTree.ofTree nestT : NTree Unit) (.hole ()) =
      some (.done (.app (.hole ()) hLeaf, 10,
        [⟨.hole (), .leaf, true⟩, ⟨.hole (), hLeaf, true⟩])) ∧
    walkA 300 (NTree.ofTree triageT : NTree Unit) (.hole ()) = none ∧
    walkA 300 (NTree.ofTree ktestT : NTree Unit) (.hole ()) = none :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- `λh. h (△ △)`, compiled plainly. -/
def plainStemT : Tree := lam ρ0 (.app (.var none) (.const (.stem .leaf)))

/-- `△ △ △` and `△ (△ △ △) △`. -/
def gK : Tree := .fork .leaf .leaf
def gT : Tree := .fork (.fork .leaf .leaf) .leaf

/-- `△ (△ △ △) △` answers on every argument. -/
theorem gT_total : ∀ x, ∃ r m, EvalDisp gT x r m
  | .leaf => ⟨_, _, .tleaf _ _ _⟩
  | .stem u => ⟨_, _, .tstem (.leaf u)⟩
  | .fork u v => ⟨_, _, .tfork (.leaf u) (.stem u v)⟩

/-- **`KAgree` cannot be dropped from `EvalA.free_fo`.** For `λh. h (△ △)`,
compiled plainly, the K-discard branch is a sealed run that calls only the
hole and tests only the hole. Relate `g = △ △ △` to `g' = △ (△ △ △) △` by `G`,
and let `S` be the full relation: `G`-related pairs are functions from `SkN G S`
to `S`, `g` meets the branch's assumption, and disp's evaluator answers on `g`;
every hypothesis of `free_fo` holds except `KAgree g g'`. Its conclusion fails:
disp's evaluator does not answer `g'` with the branch's skeleton filled with
`g'` at the branch's count. -/
theorem kagree_needed :
    EvalA false (NTree.ofTree plainStemT : NTree Unit) (.hole ()) hLeaf 2
      [⟨.hole (), .leaf, true⟩] [⟨.hole (), true⟩] ∧
    (∀ a b, (a = gK ∧ b = gT) → FunRel (SkN (fun a b => a = gK ∧ b = gT) (fun _ _ => True))
      (fun _ _ => True) a b) ∧
    Sat (fun _ => gK) dispAns [(⟨.hole (), true⟩ : Assm Unit)] ∧
    (∃ r m, EvalDisp plainStemT gK r m) ∧
    ¬ KAgree gK gT ∧
    ¬ EvalDisp plainStemT gT (NTree.fill (fun _ => gT) dispAns hLeaf)
      (2 + charges (fun _ => gT) dispAns [(⟨.hole (), .leaf, true⟩ : Call Unit)]) := by
  have hrun : runA 300 false (NTree.ofTree plainStemT : NTree Unit) (.hole ()) =
      some (.test (.hole ()) (.done (hLeaf, 2, [⟨.hole (), .leaf, true⟩]))
        (.done (.app (.hole ()) (.stem .leaf), 2, [⟨.hole (), .stem .leaf, false⟩]))) := by
    decide
  refine ⟨runA_sound _ _ _ _ _ hrun ([⟨.hole (), true⟩], (hLeaf, 2, [⟨.hole (), .leaf, true⟩]))
    (by simp [KDec.paths]), ?_, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨rfl, rfl⟩ x x' _ r m _
    obtain ⟨r', m', h'⟩ := gT_total x'
    exact ⟨r', m', h', trivial⟩
  · intro x hx
    rcases List.mem_singleton.mp hx with rfl
    rfl
  · exact ⟨_, _, runDisp_sound 50 _ _ _ _ (by decide : runDisp 50 plainStemT gK = some (.leaf, 2))⟩
  · intro h; cases h.1
  · intro h
    have hm := dispAns_truthful gT .leaf .leaf 1 (.tleaf _ _ _)
    simp only [NTree.fill, hLeaf, charges, charge, List.map, List.sum_cons, List.sum_nil,
      ite_true, hm] at h
    have h' := runDisp_sound 50 _ _ _ _ (by decide : runDisp 50 plainStemT gT = some (.stem .leaf, 3))
    have := (h.det h').1
    cases this

end Tree
end TreeCalculus

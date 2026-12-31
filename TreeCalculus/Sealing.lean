/-
# Sealing preserves parametricity

disp checks a function against a function type by applying it to a sealed
hypothesis, a fresh value that the walker forbids the program to inspect, and
checking the result (`bind_hyp`, the walker; `research/sequent.typ`, move 4).
`archive/TOWER.md` keeps one metatheorem outside disp's trusted core:
sealing preserves parametricity, to be proved with a step-indexed logical
relation. In tree calculus the metatheorem is operational, and no
step-indexing is needed.

Run disp's evaluator on trees with holes (`HTree`): a hole may be copied and
built into data, but no rule applies a hole, triages on a hole, or decides
whether a value whose head is a hole is a constant function. That last
refusal is not optional: disp's K-discard asks whether `x z` is `△ △ w`, which
inspects the left child of `x z` (`kdiscard_inspects`).

* `HTree`, `fill`, `NotK`           trees with holes, filling them, and values that are
                                    certainly not constant functions whatever fills them
* `EvalH`                           disp's evaluation and step count on trees with holes
* `EvalH.fill`                      **one symbolic run stands for every run**: filling the
                                    holes gives a run of disp's evaluator with the same count
* `runH`, `runH_sound`, `runH_fill`  the symbolic evaluator as a function, so that a sealed
                                    run can be found by computation
* `sealed_free_theorem`             **parametricity**: related hypotheses give results with
                                    the same skeleton, at the same cost
* `sealed_related`                  a sealed function is related to itself by relational
                                    Löb's relation, for every relation on hypotheses
* `kdiscard_inspects`               the K-discard distinguishes arguments that differ only
                                    in the head child of a value it tests
-/
import TreeCalculus.Bounded

namespace TreeCalculus
namespace Tree

/-- Trees with holes for sealed hypotheses. -/
inductive HTree (V : Type) where
  | leaf : HTree V
  | stem : HTree V → HTree V
  | fork : HTree V → HTree V → HTree V
  | hole : V → HTree V
  deriving DecidableEq

namespace HTree
variable {V : Type}

/-- Fill the holes. -/
def fill (σ : V → Tree) : HTree V → Tree
  | leaf => .leaf
  | stem u => .stem (fill σ u)
  | fork u v => .fork (fill σ u) (fill σ v)
  | hole x => σ x

/-- A tree as a tree with no holes. -/
def ofTree : Tree → HTree V
  | .leaf => leaf
  | .stem u => stem (ofTree u)
  | .fork u v => fork (ofTree u) (ofTree v)

theorem fill_ofTree (σ : V → Tree) : ∀ t : Tree, fill σ (ofTree t) = t
  | .leaf => rfl
  | .stem u => by simp [fill, ofTree, fill_ofTree σ u]
  | .fork u v => by simp [fill, ofTree, fill_ofTree σ u, fill_ofTree σ v]

/-- Certainly not a constant function `△ △ w`, whatever fills the holes. -/
def notKb : HTree V → Bool
  | leaf => true
  | stem _ => true
  | fork leaf _ => false
  | fork (hole _) _ => false
  | fork _ _ => true
  | hole _ => false

/-- Certainly not a constant function `△ △ w`, whatever fills the holes. -/
abbrev NotK (t : HTree V) : Prop := notKb t = true

theorem NotK.fill {t : HTree V} (h : NotK t) (σ : V → Tree) : ∀ w, fill σ t ≠ .fork .leaf w := by
  intro w e
  match t, h, e with
  | leaf, _, e => cases e
  | stem _, _, e => cases e
  | fork (stem _) _, _, e => cases e
  | fork (fork _ _) _, _, e => cases e

/-- Written as a constant function `△ △ w`. -/
def isKH : HTree V → Bool
  | fork leaf _ => true
  | _ => false

def kcH (x : HTree V) (n : Nat) : Nat := if isKH x then 0 else n

end HTree

open HTree

/-- disp's evaluation with its step count on trees with holes. No rule has a
hole as the function, a hole as the argument of triage, or a value with a
hole at its head as the first branch's result in an S step. -/
inductive EvalH {V : Type} : HTree V → HTree V → HTree V → Nat → Prop where
  | leaf (z) : EvalH .leaf z (.stem z) 0
  | stem (u z) : EvalH (.stem u) z (.fork u z) 0
  | k (y z) : EvalH (.fork .leaf y) z y 1
  | sk {x y z w n} : EvalH x z (.fork .leaf w) n →
      EvalH (.fork (.stem x) y) z w (kcH x n + 1)
  | s {x y z xz yz r n1 n2 n3} : EvalH x z xz n1 → NotK xz → EvalH y z yz n2 → EvalH xz yz r n3 →
      EvalH (.fork (.stem x) y) z r (kcH x n1 + kcH y n2 + n3 + 1)
  | tleaf (w x y) : EvalH (.fork (.fork w x) y) .leaf w 1
  | tstem {w x y u r n} : EvalH x u r n → EvalH (.fork (.fork w x) y) (.stem u) r (n + 1)
  | tfork {w x y u v yu r n1 n2} :
      EvalH y u yu n1 → EvalH yu v r n2 →
      EvalH (.fork (.fork w x) y) (.fork u v) r (n1 + n2 + 1)

/-- A function that runs is not a hole and has no hole at its head, so it is
written as a constant function exactly when its filling is. -/
theorem EvalH.kc_fill {V : Type} {x z r : HTree V} {n : Nat} (h : EvalH x z r n)
    (σ : V → Tree) (m : Nat) : kc (fill σ x) m = kcH x m := by
  cases h <;> simp [kc, kcH, isKLit, isKH, fill]

/-- **One symbolic run stands for every run.** If disp's evaluation runs on
trees with holes, then filling the holes with any trees gives a run of disp's
evaluator, with the result filled the same way and the same step count. -/
theorem EvalH.fill {V : Type} {a b r : HTree V} {n : Nat} (h : EvalH a b r n) (σ : V → Tree) :
    EvalDisp (HTree.fill σ a) (HTree.fill σ b) (HTree.fill σ r) n := by
  induction h with
  | leaf z => exact .leaf _
  | stem u z => exact .stem _ _
  | k y z => exact .k _ _
  | @sk x y z w n h1 ih =>
    have := EvalDisp.sk (y := HTree.fill σ y) ih
    rwa [h1.kc_fill σ] at this
  | s h1 hne h2 _ ih1 ih2 ih3 =>
    have := EvalDisp.s ih1 (hne.fill σ) ih2 ih3
    rwa [h1.kc_fill σ, h2.kc_fill σ] at this
  | tleaf w x y => exact .tleaf _ _ _
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-! ## A symbolic evaluator you can run -/

/-- disp's evaluation on trees with holes, with fuel: the walker as a function.
It answers `none` where `EvalH` has no rule (a hole applied, triaged, or tested
for being a constant function) or the fuel runs out. -/
def runH {V : Type} : Nat → HTree V → HTree V → Option (HTree V × Nat)
  | 0, _, _ => none
  | _ + 1, .leaf, z => some (.stem z, 0)
  | _ + 1, .stem u, z => some (.fork u z, 0)
  | _ + 1, .fork .leaf y, _ => some (y, 1)
  | n + 1, .fork (.stem x) y, z =>
    match runH n x z with
    | none => none
    | some (xz, n1) =>
      match xz with
      | .fork .leaf w => some (w, kcH x n1 + 1)
      | xz =>
        if notKb xz then
          match runH n y z with
          | none => none
          | some (yz, n2) =>
            match runH n xz yz with
            | none => none
            | some (r, n3) => some (r, kcH x n1 + kcH y n2 + n3 + 1)
        else none
  | _ + 1, .fork (.fork w _) _, .leaf => some (w, 1)
  | n + 1, .fork (.fork _ x) _, .stem u =>
    match runH n x u with
    | none => none
    | some (r, k) => some (r, k + 1)
  | n + 1, .fork (.fork _ _) y, .fork u v =>
    match runH n y u with
    | none => none
    | some (yu, n1) =>
      match runH n yu v with
      | none => none
      | some (r, n2) => some (r, n1 + n2 + 1)
  | _ + 1, .fork (.fork _ _) _, .hole _ => none
  | _ + 1, .fork (.hole _) _, _ => none
  | _ + 1, .hole _, _ => none

/-- **The symbolic evaluator is sound.** -/
theorem runH_sound {V : Type} : ∀ (n : Nat) (a b r : HTree V) (k : Nat),
    runH n a b = some (r, k) → EvalH a b r k := by
  intro n
  induction n with
  | zero => intro a b r k h; simp [runH] at h
  | succ n ih =>
    intro a b r k h
    match a, b with
    | .leaf, z => simp [runH] at h; obtain ⟨rfl, rfl⟩ := h; exact .leaf z
    | .stem u, z => simp [runH] at h; obtain ⟨rfl, rfl⟩ := h; exact .stem u z
    | .fork .leaf y, z => simp [runH] at h; obtain ⟨rfl, rfl⟩ := h; exact .k y z
    | .fork (.stem x) y, z =>
      simp only [runH] at h
      rcases hx : runH n x z with _ | ⟨xz, n1⟩
      · simp [hx] at h
      · simp only [hx] at h
        match xz, h with
        | .fork .leaf w, h =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .sk (ih _ _ _ _ hx)
        | .fork (.hole _) _, h => simp [notKb] at h
        | .hole _, h => simp [notKb] at h
        | .leaf, h | .stem _, h | .fork (.stem _) _, h | .fork (.fork _ _) _, h =>
          dsimp only at h
          split at h
          case isFalse => cases h
          rename_i hnk
          rcases hy : runH n y z with _ | ⟨yz, n2⟩
          · rw [hy] at h; cases h
          · rw [hy] at h
            dsimp only at h
            rcases h3 : runH n _ yz with _ | ⟨r', n3⟩
            · rw [h3] at h; cases h
            · rw [h3] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .s (ih _ _ _ _ hx) hnk (ih _ _ _ _ hy) (ih _ _ _ _ h3)
    | .fork (.fork w x) y, .leaf =>
      simp [runH] at h; obtain ⟨rfl, rfl⟩ := h; exact .tleaf w x y
    | .fork (.fork w x) y, .stem u =>
      simp only [runH] at h
      rcases hx : runH n x u with _ | ⟨r', k'⟩
      · simp [hx] at h
      · simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .tstem (ih _ _ _ _ hx)
    | .fork (.fork w x) y, .fork u v =>
      simp only [runH] at h
      rcases hy : runH n y u with _ | ⟨yu, n1⟩
      · simp [hy] at h
      · simp only [hy] at h
        rcases h2 : runH n yu v with _ | ⟨r', n2⟩
        · simp [h2] at h
        · simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .tfork (ih _ _ _ _ hy) (ih _ _ _ _ h2)
    | .fork (.fork _ _) _, .hole _ => simp [runH] at h
    | .fork (.hole _) _, _ => simp [runH] at h
    | .hole _, _ => simp [runH] at h

/-- So a symbolic run found by the evaluator stands for every run. -/
theorem runH_fill {V : Type} {n : Nat} {a b r : HTree V} {k : Nat} (h : runH n a b = some (r, k))
    (σ : V → Tree) : EvalDisp (HTree.fill σ a) (HTree.fill σ b) (HTree.fill σ r) k :=
  (runH_sound n a b r k h).fill σ

/-- Two trees with the same skeleton, holes filled by related trees. -/
def Skel {V : Type} (R : Tree → Tree → Prop) (a a' : Tree) : Prop :=
  ∃ (t : HTree V) (σ σ' : V → Tree), (∀ x, R (σ x) (σ' x)) ∧ a = fill σ t ∧ a' = fill σ' t

/-- **Parametricity.** Run a closed function on a sealed hypothesis. If the
run finishes with result `t` at cost `n`, then for any relation `R` and any
two arguments related by `R`, disp's evaluator answers both, at cost `n`, with
results of the same skeleton `t`. -/
theorem sealed_free_theorem {f : Tree} {t : HTree Unit} {n : Nat}
    (h : EvalH (ofTree f) (.hole ()) t n) (R : Tree → Tree → Prop) {a a' : Tree} (hr : R a a') :
    EvalDisp f a (fill (fun _ => a) t) n ∧ EvalDisp f a' (fill (fun _ => a') t) n ∧
      Skel (V := Unit) R (fill (fun _ => a) t) (fill (fun _ => a') t) := by
  have h1 := h.fill (fun _ => a)
  have h2 := h.fill (fun _ => a')
  simp only [fill_ofTree, HTree.fill] at h1 h2
  exact ⟨h1, h2, t, _, _, fun _ => hr, rfl, rfl⟩

/-- **A sealed function is related to itself**, by the approximation relation
of relational Löb, from `R` to the skeleton relation of `R`, at every index
and for every `R`. -/
theorem sealed_related {f : Tree} {t : HTree Unit} {n : Nat}
    (h : EvalH (ofTree f) (.hole ()) t n) (R : Tree → Tree → Prop) :
    ∀ k, ((SRel.ofRel R).arr (SRel.ofRel (Skel (V := Unit) R))).R k f f := by
  intro k j _ a a' hr r m hm _
  obtain ⟨h1, h2, hs⟩ := sealed_free_theorem h R hr
  obtain ⟨e, _⟩ := hm.det h1
  subst e
  exact ⟨_, h2.evalD, hs⟩

/-- The identity, as a sealed function: its symbolic run returns the hole. -/
theorem idS_sealed : EvalH (ofTree idS) (.hole ()) (.hole ()) 1 :=
  .sk (.stem _ _)

/-- **The K-discard inspects.** `x = λz. △ z △`, compiled, puts its argument at
the head of `x z`. On `△` the result is the constant function `△ △ △`, and the
S step answers `△` at once; on `△ △` it is not, and the S step goes on to apply
it. A sealed evaluator must refuse at that test, as `EvalH` does: `△ (hole) △`
is not `NotK`. -/
def headOf : Tree := Expr.lamA ρ0 (.app (.app (.const leaf) (.var none)) (.const leaf))

theorem kdiscard_inspects :
    (runDisp 50 (fork (stem headOf) leaf) leaf).map Prod.fst = some leaf ∧
    (runDisp 50 (fork (stem headOf) leaf) (stem leaf)).map Prod.fst ≠ some leaf ∧
    ¬ NotK (HTree.fork (.hole ()) (.leaf : HTree Unit)) := by
  refine ⟨by decide, by decide, by decide⟩

end Tree
end TreeCalculus

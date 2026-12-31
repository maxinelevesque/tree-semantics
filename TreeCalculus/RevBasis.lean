/-
# One atom is enough

The eval-free universal fragment of `RevCore` has seven atoms: `swap`, `assoc`,
`assocInv`, `stem`, `stemInv`, `unit`, `unitInv`. This module shows that one
atom and its inverse are enough: a single partial injection `g` on trees such
that `g`, `g⁻¹` and the four constructors `seq`, `tri`, `on`, `loop` define all
seven atoms exactly, and hence compile every eval-free program exactly,
`tape_universal` included.

**One-atom calculi.** `OneProg` has two atoms, `gen` and `genInv`, and the four
constructors of `RevCore`. `OneRun G P x y` is its semantics for an atom given
by a relation `G` (the graph of `g`): `gen` runs `G`, `genInv` runs `G`
backwards, and the constructors are as in `Run`, with the same loop tags.

**The atom.** Let `T = ((△, △), △)`. Then

* `g (T, ((u, v), w)) = (T, (u, (w, v)))`
* `g (T, y) = (T, △y)`     when `y` is not a fork with a fork on the left
* `g x = (△, x)`           for every other `x`

(`basisStep`, `basisA`, `basisT`). The three rules have disjoint domains and
disjoint ranges, so `g` is a total injection (`basisStep_inj`). It is a
controlled gate: forks tagged `T` get a rotation or a stem, everything else is
wrapped with a leaf. The rotation moves `w` off the right spine, and the three
rules shift (leaves, stems) by `(0, 0)`, `(0, 1)` and `(1, 0)`.

**The definitions.** `id = g; g⁻¹` (`g` is total). The default rule gives `unit`
once a tag is avoided: `on g id` replaces the left part `l` of a fork by `g l`,
which is never `T`, so `g` then wraps; `on id (on g⁻¹ id)` undoes the first step
inside the wrapper (`basisUnit`). From `unit`, `x ↦ (T, x)` (`basisWrap`), and
conjugating `g` by it gives the controlled rule as a program on every tree
(`basisCore`, computing `basisA`). Then `stem` is `unit`, the core, and `unitInv`
under the new stem; `swap` wraps the left part with a leaf, rotates
`((△, p), q) ↦ (△, (q, p))` and unwraps; `assoc` rotates and swaps back. The
inverse atoms are the reversed programs (`oneRun_rev_iff`).

* `OneProg`, `OneRun`, `OneIter`, `OneProg.rev`, `oneRun_rev_iff`   one-atom calculi;
                                  reversal of loop-free programs
* `basisStep`, `basisG`, `basisStep_inj`   **the atom, a total injection**
* `basis_unit_iff`, `basis_stem_iff`, `basis_swap_iff`, `basis_assoc_iff`   the four atoms,
                                  exactly, and their inverses (`basis_unitInv_iff`, …)
* `oneAtom`, `basis_atom_iff`     **every non-eval atom `a` of `RevCore` is a program:
                                  `OneRun basisG (oneAtom a) x y ↔ Run ok (.atom a) x y`**
* `oneCompile`, `basis_compile_iff`   **exact compilation of every eval-free program**
* `basis_universal`               **universality on trees: for `M.WF` and `M.Computes f`,
                                  `OneRun basisG (oneCompile (tapeProg M)) t y ↔ f t = some y`**
* `one_shift_mul`, `one_constShift_not_both`   **lower bound: if every step of the atom
                                  shifts (leaves, stems) by the same vector, every run shifts
                                  by an integer multiple of it, so `△ ↦ △△` and `△ ↦ (△, △)`
                                  are not both programs; a one-atom basis needs an atom whose
                                  shift depends on its input** (`basis_shift_not_const`)
* `oneRun_det`, `one_spineRel`, `one_swap_needs`   **lower bound: if the atom and its
                                  inverse keep `SpineRel`, no program swaps; so the atom must
                                  move information off the right spine**
                                  (`basis_not_spineRel`)

**Not proved here.** Whether an atom that is its own inverse (a one-atom
language without `genInv`) suffices. Whether fewer pattern rules suffice: the
default rule above is a complement, which spelled out as linear patterns with
disjoint domains takes twelve rules (seventeen in all, by a hand count not
checked in Lean). Whether the tag `T` can be avoided. Running time: each atom of
`RevCore` becomes a fixed loop-free program, so one atom step should cost a
bounded number of `g` steps, but nothing about cost is proved. Universality on
trees rests, as in `RevTape`, on the cited completeness of reversible Turing
machines and an unformalised transport step.
-/
import TreeCalculus.RevTape

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Calculi with one atom -/

/-- Programs over one atom `gen` and its inverse `genInv`, with the four
constructors of `RevCore`. -/
inductive OneProg where
  | gen
  | genInv
  | seq (a b : OneProg)
  | tri (a b c : OneProg)
  | on (a b : OneProg)
  | loop (d : Bool) (a : OneProg)
  deriving DecidableEq, Repr

/-- The reversed program. -/
def OneProg.rev : OneProg → OneProg
  | .gen => .genInv
  | .genInv => .gen
  | .seq a b => .seq b.rev a.rev
  | .tri a b c => .tri a.rev b.rev c.rev
  | .on a b => .on a.rev b.rev
  | .loop d a => .loop (!d) a.rev

/-- The program has no `loop`. -/
def OneProg.loopFree : OneProg → Bool
  | .gen | .genInv => true
  | .seq a b => a.loopFree && b.loopFree
  | .tri a b c => a.loopFree && b.loopFree && c.loopFree
  | .on a b => a.loopFree && b.loopFree
  | .loop _ _ => false

theorem OneProg.rev_rev (P : OneProg) : P.rev.rev = P := by
  induction P with
  | gen | genInv => rfl
  | seq a b iha ihb => simp only [OneProg.rev, iha, ihb]
  | tri a b c iha ihb ihc => simp only [OneProg.rev, iha, ihb, ihc]
  | on a b iha ihb => simp only [OneProg.rev, iha, ihb]
  | loop d a ih => simp only [OneProg.rev, ih, Bool.not_not]

theorem OneProg.loopFree_rev (P : OneProg) : P.rev.loopFree = P.loopFree := by
  induction P with
  | gen | genInv => rfl
  | seq a b iha ihb => simp only [OneProg.rev, OneProg.loopFree, iha, ihb, Bool.and_comm]
  | tri a b c iha ihb ihc => simp only [OneProg.rev, OneProg.loopFree, iha, ihb, ihc]
  | on a b iha ihb => simp only [OneProg.rev, OneProg.loopFree, iha, ihb]
  | loop d a _ => rfl

mutual
/-- `OneRun G P x y`: with the atom whose graph is `G`, program `P` maps `x` to `y`. -/
inductive OneRun (G : Tree → Tree → Prop) : OneProg → Tree → Tree → Prop where
  | gen {x y} : G x y → OneRun G .gen x y
  | genInv {x y} : G y x → OneRun G .genInv x y
  | seq {a b x y z} : OneRun G a x y → OneRun G b y z → OneRun G (.seq a b) x z
  | triL {a b c r r'} : OneRun G a (fork leaf r) (fork leaf r') →
      OneRun G (.tri a b c) (fork leaf r) (fork leaf r')
  | triS {a b c t r t' r'} : OneRun G b (fork (stem t) r) (fork (stem t') r') →
      OneRun G (.tri a b c) (fork (stem t) r) (fork (stem t') r')
  | triF {a b c t₁ t₂ r s₁ s₂ r'} :
      OneRun G c (fork (fork t₁ t₂) r) (fork (fork s₁ s₂) r') →
      OneRun G (.tri a b c) (fork (fork t₁ t₂) r) (fork (fork s₁ s₂) r')
  | onL {a b} : OneRun G (.on a b) leaf leaf
  | onS {a b u u'} : OneRun G a u u' → OneRun G (.on a b) (stem u) (stem u')
  | onF {a b u v u' v'} : OneRun G a u u' → OneRun G b v v' →
      OneRun G (.on a b) (fork u v) (fork u' v')
  | loop {d a x z} : Tagged (startTag d) x → OneIter G d a x z → OneRun G (.loop d a) x z

/-- `OneIter G d a x z`: the loop iteration, as `Iter`. -/
inductive OneIter (G : Tree → Tree → Prop) : Bool → OneProg → Tree → Tree → Prop where
  | done {d a x z} : OneRun G a x z → Tagged (endTag d) z → OneIter G d a x z
  | step {d a x y z} : OneRun G a x y → ¬ Tagged (endTag d) y → ¬ Tagged (startTag d) y →
      OneIter G d a y z → OneIter G d a x z
end

section Generic
variable {G : Tree → Tree → Prop}

theorem oneRun_gen_iff {x y : Tree} : OneRun G .gen x y ↔ G x y :=
  ⟨fun h => by cases h with | gen h => exact h, .gen⟩

theorem oneRun_genInv_iff {x y : Tree} : OneRun G .genInv x y ↔ G y x :=
  ⟨fun h => by cases h with | genInv h => exact h, .genInv⟩

theorem oneRun_seq_iff {a b : OneProg} {x z : Tree} :
    OneRun G (.seq a b) x z ↔ ∃ y, OneRun G a x y ∧ OneRun G b y z :=
  ⟨fun h => by cases h with | seq h1 h2 => exact ⟨_, h1, h2⟩,
   fun ⟨_, h1, h2⟩ => .seq h1 h2⟩

theorem oneRun_on_leaf_iff {a b : OneProg} {y : Tree} : OneRun G (.on a b) leaf y ↔ y = leaf :=
  ⟨fun h => by cases h; rfl, fun h => by subst h; exact .onL⟩

theorem oneRun_on_stem_iff {a b : OneProg} {u y : Tree} :
    OneRun G (.on a b) (stem u) y ↔ ∃ u', OneRun G a u u' ∧ y = stem u' :=
  ⟨fun h => by cases h with | onS h => exact ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ .onS h⟩

theorem oneRun_on_fork_iff {a b : OneProg} {u v y : Tree} :
    OneRun G (.on a b) (fork u v) y ↔
      ∃ u' v', OneRun G a u u' ∧ OneRun G b v v' ∧ y = fork u' v' :=
  ⟨fun h => by cases h with | onF h h' => exact ⟨_, _, h, h', rfl⟩,
   fun ⟨_, _, h, h', e⟩ => e ▸ .onF h h'⟩

/-- Reversal of a loop-free program runs it backwards. -/
theorem oneRun_rev_of_loopFree :
    ∀ (P : OneProg), P.loopFree = true → ∀ {x y : Tree}, OneRun G P x y → OneRun G P.rev y x
  | .gen, _, _, _, h => by cases h with | gen h => exact .genInv h
  | .genInv, _, _, _, h => by cases h with | genInv h => exact .gen h
  | .seq a b, hP, _, _, h => by
      simp only [OneProg.loopFree, Bool.and_eq_true] at hP
      cases h with
      | seq h1 h2 =>
        exact .seq (oneRun_rev_of_loopFree b hP.2 h2) (oneRun_rev_of_loopFree a hP.1 h1)
  | .tri a b c, hP, _, _, h => by
      simp only [OneProg.loopFree, Bool.and_eq_true] at hP
      cases h with
      | triL h => exact .triL (oneRun_rev_of_loopFree a hP.1.1 h)
      | triS h => exact .triS (oneRun_rev_of_loopFree b hP.1.2 h)
      | triF h => exact .triF (oneRun_rev_of_loopFree c hP.2 h)
  | .on a b, hP, _, _, h => by
      simp only [OneProg.loopFree, Bool.and_eq_true] at hP
      cases h with
      | onL => exact .onL
      | onS h => exact .onS (oneRun_rev_of_loopFree a hP.1 h)
      | onF h h' =>
        exact .onF (oneRun_rev_of_loopFree a hP.1 h) (oneRun_rev_of_loopFree b hP.2 h')
  | .loop _ _, hP, _, _, _ => by simp [OneProg.loopFree] at hP

/-- **The reversed program runs exactly the backward runs** (loop-free programs). -/
theorem oneRun_rev_iff {P : OneProg} (hP : P.loopFree = true) {x y : Tree} :
    OneRun G P.rev x y ↔ OneRun G P y x := by
  refine ⟨fun h => ?_, oneRun_rev_of_loopFree P hP⟩
  have := oneRun_rev_of_loopFree P.rev (by rw [OneProg.loopFree_rev]; exact hP) h
  rwa [OneProg.rev_rev] at this

end Generic

/-! ## The atom -/

/-- The tag of the controlled rules: `((△, △), △)`. -/
def basisT : Tree := fork (fork leaf leaf) leaf

/-- The controlled action: rotate a fork with a fork on the left, otherwise add
a stem. -/
def basisA : Tree → Tree
  | fork (fork u v) w => fork u (fork w v)
  | y => stem y

/-- **The atom.** `(T, y) ↦ (T, basisA y)`, and `x ↦ (△, x)` otherwise. -/
def basisStep : Tree → Tree
  | fork l y => if l = basisT then fork basisT (basisA y) else fork leaf (fork l y)
  | x => fork leaf x

/-- The graph of the atom. -/
def basisG (x y : Tree) : Prop := basisStep x = y

def basisAInv : Tree → Option Tree
  | fork u (fork w v) => some (fork (fork u v) w)
  | stem y => some y
  | _ => none

theorem basisAInv_basisA (y : Tree) : basisAInv (basisA y) = some y := by
  match y with
  | fork (fork _ _) _ => rfl
  | leaf => rfl
  | stem _ => rfl
  | fork leaf _ => rfl
  | fork (stem _) _ => rfl

theorem basisStep_fork_ne {l : Tree} (h : l ≠ basisT) (y : Tree) :
    basisStep (fork l y) = fork leaf (fork l y) := by
  simp [basisStep, h]

/-- A left inverse of the atom. -/
def basisStepInv : Tree → Option Tree
  | fork l y =>
      if l = basisT then (basisAInv y).map (fork basisT) else if l = leaf then some y else none
  | _ => none

theorem basisStepInv_basisStep (x : Tree) : basisStepInv (basisStep x) = some x := by
  cases x with
  | leaf => rfl
  | stem t => rfl
  | fork l y =>
    by_cases h : l = basisT
    · subst h; simp [basisStep, basisStepInv, basisAInv_basisA]
    · rw [basisStep_fork_ne h]; simp [basisStepInv, basisT]

/-- **The atom is injective** (and total). -/
theorem basisStep_inj {x y : Tree} (h : basisStep x = basisStep y) : x = y := by
  have hx := basisStepInv_basisStep x
  rw [h, basisStepInv_basisStep] at hx
  exact (Option.some.inj hx).symm

@[simp] theorem basisStep_inj_iff {x y : Tree} : basisStep x = basisStep y ↔ x = y :=
  ⟨basisStep_inj, fun h => h ▸ rfl⟩

@[simp] theorem basisStep_leaf : basisStep leaf = fork leaf leaf := rfl
@[simp] theorem basisStep_stem (t : Tree) : basisStep (stem t) = fork leaf (stem t) := rfl
@[simp] theorem basisStep_tag (y : Tree) : basisStep (fork basisT y) = fork basisT (basisA y) := by
  simp [basisStep]

/-- The atom never produces the tag. -/
theorem basisStep_ne_tag (l : Tree) : basisStep l ≠ basisT := by
  cases l with
  | leaf => simp [basisT]
  | stem _ => simp [basisT]
  | fork l y =>
    by_cases h : l = basisT
    · subst h; rw [basisStep_tag]; simp [basisT]
    · rw [basisStep_fork_ne h]; simp [basisT]

@[simp] theorem basisStep_fork_step (l r : Tree) :
    basisStep (fork (basisStep l) r) = fork leaf (fork (basisStep l) r) :=
  basisStep_fork_ne (basisStep_ne_tag l) r

@[simp] theorem basisA_rot (u v w : Tree) : basisA (fork (fork u v) w) = fork u (fork w v) := rfl
@[simp] theorem basisA_leaf : basisA leaf = stem leaf := rfl
@[simp] theorem basisA_stem (t : Tree) : basisA (stem t) = stem (stem t) := rfl
@[simp] theorem basisA_forkLeaf (r : Tree) : basisA (fork leaf r) = stem (fork leaf r) := rfl
@[simp] theorem basisA_forkStem (t r : Tree) : basisA (fork (stem t) r) = stem (fork (stem t) r) :=
  rfl

theorem basis_gen_iff {x y : Tree} : OneRun basisG .gen x y ↔ y = basisStep x := by
  rw [oneRun_gen_iff, basisG, eq_comm]

theorem basis_genInv_iff {x y : Tree} : OneRun basisG .genInv x y ↔ basisStep y = x := by
  rw [oneRun_genInv_iff, basisG]

/-! ## The seven atoms as programs -/

/-- The identity, `g; g⁻¹`. -/
def basisId : OneProg := .seq .gen .genInv

theorem basis_id_iff {x y : Tree} : OneRun basisG basisId x y ↔ y = x := by
  simp [basisId, oneRun_seq_iff, basis_gen_iff, basis_genInv_iff]

/-- `unit`: replace the left part by its image, wrap, and undo the first step. -/
def basisUnit : OneProg := .seq (.on .gen basisId) (.seq .gen (.on basisId (.on .genInv basisId)))

/-- **`unit`, exactly.** -/
theorem basis_unit_iff {x y : Tree} : OneRun basisG basisUnit x y ↔ y = fork leaf x := by
  cases x with
  | leaf =>
    simp [basisUnit, oneRun_seq_iff, oneRun_on_leaf_iff, oneRun_on_fork_iff, basis_gen_iff,
      basis_id_iff]
  | stem t =>
    simp [basisUnit, oneRun_seq_iff, oneRun_on_stem_iff, oneRun_on_fork_iff, basis_gen_iff,
      basis_genInv_iff, basis_id_iff]
  | fork l r =>
    simp [basisUnit, oneRun_seq_iff, oneRun_on_fork_iff, basis_gen_iff, basis_genInv_iff,
      basis_id_iff]

theorem basisUnit_loopFree : basisUnit.loopFree = true := rfl

/-- **`unitInv`, exactly.** -/
theorem basis_unitInv_iff {x y : Tree} : OneRun basisG basisUnit.rev x y ↔ x = fork leaf y := by
  rw [oneRun_rev_iff basisUnit_loopFree, basis_unit_iff]

/-- `x ↦ (T, x)`. -/
def basisWrap : OneProg := .seq basisUnit (.on (.seq basisUnit (.on basisUnit basisId)) basisId)

theorem basis_wrap_iff {x y : Tree} : OneRun basisG basisWrap x y ↔ y = fork basisT x := by
  simp [basisWrap, oneRun_seq_iff, oneRun_on_fork_iff, basis_unit_iff, basis_id_iff, basisT]

theorem basisWrap_loopFree : basisWrap.loopFree = true := rfl

theorem basis_wrapInv_iff {x y : Tree} : OneRun basisG basisWrap.rev x y ↔ x = fork basisT y := by
  rw [oneRun_rev_iff basisWrap_loopFree, basis_wrap_iff]

/-- The controlled action on every tree: wrap with `T`, apply `g`, unwrap. -/
def basisCore : OneProg := .seq basisWrap (.seq .gen basisWrap.rev)

theorem basis_core_iff {x y : Tree} : OneRun basisG basisCore x y ↔ y = basisA x := by
  simp [basisCore, oneRun_seq_iff, basis_wrap_iff, basis_gen_iff, basis_wrapInv_iff, eq_comm]

/-- `stem`: `x ↦ (△, x) ↦ △(△, x) ↦ △x`. -/
def basisStem : OneProg := .seq basisUnit (.seq basisCore (.on basisUnit.rev basisId))

/-- **`stem`, exactly.** -/
theorem basis_stem_iff {x y : Tree} : OneRun basisG basisStem x y ↔ y = stem x := by
  simp [basisStem, oneRun_seq_iff, basis_unit_iff, basis_core_iff, oneRun_on_stem_iff,
    basis_unitInv_iff]

theorem basisStem_loopFree : basisStem.loopFree = true := rfl

/-- **`stemInv`, exactly.** -/
theorem basis_stemInv_iff {x y : Tree} : OneRun basisG basisStem.rev x y ↔ x = stem y := by
  rw [oneRun_rev_iff basisStem_loopFree, basis_stem_iff]

/-- `swap`: `(p, q) ↦ ((△, p), q) ↦ (△, (q, p)) ↦ (q, p)`. -/
def basisSwap : OneProg := .seq (.on basisUnit basisId) (.seq basisCore basisUnit.rev)

theorem basis_swap_fork {u v y : Tree} : OneRun basisG basisSwap (fork u v) y ↔ y = fork v u := by
  simp [basisSwap, oneRun_seq_iff, oneRun_on_fork_iff, basis_unit_iff, basis_id_iff,
    basis_core_iff, basis_unitInv_iff]
  exact eq_comm

theorem basis_swap_leaf {y : Tree} : OneRun basisG basisSwap leaf y ↔ False := by
  simp [basisSwap, oneRun_seq_iff, oneRun_on_leaf_iff, basis_core_iff, basis_unitInv_iff]

theorem basis_swap_stem {t y : Tree} : OneRun basisG basisSwap (stem t) y ↔ False := by
  simp [basisSwap, oneRun_seq_iff, oneRun_on_stem_iff, basis_unit_iff, basis_core_iff,
    basis_unitInv_iff]

/-- **`swap`, exactly.** -/
theorem basis_swap_iff {x y : Tree} :
    OneRun basisG basisSwap x y ↔ ∃ u v, x = fork u v ∧ y = fork v u := by
  cases x with
  | leaf => simp [basis_swap_leaf]
  | stem t => simp [basis_swap_stem]
  | fork p q =>
    rw [basis_swap_fork]
    exact ⟨fun h => ⟨p, q, rfl, h⟩, fun ⟨u, v, h1, h2⟩ => by cases h1; exact h2⟩

/-- `assoc`: rotate, then swap the two parts of the right part. -/
def basisAssoc : OneProg := .seq basisCore (.seq basisSwap (.seq (.on basisSwap basisId) basisSwap))

/-- **`assoc`, exactly.** -/
theorem basis_assoc_iff {x y : Tree} :
    OneRun basisG basisAssoc x y ↔
      ∃ u v w, x = fork (fork u v) w ∧ y = fork u (fork v w) := by
  match x with
  | fork (fork u v) w =>
    simp [basisAssoc, oneRun_seq_iff, basis_core_iff, basis_swap_fork, oneRun_on_fork_iff,
      basis_id_iff]
    exact ⟨fun h => ⟨u, v, w, ⟨⟨rfl, rfl⟩, rfl⟩, h⟩,
      fun ⟨_, _, _, ⟨⟨h1, h2⟩, h3⟩, h4⟩ => by subst h1 h2 h3; exact h4⟩
  | leaf => simp [basisAssoc, oneRun_seq_iff, basis_core_iff, basis_swap_stem]
  | stem _ => simp [basisAssoc, oneRun_seq_iff, basis_core_iff, basis_swap_stem]
  | fork leaf _ => simp [basisAssoc, oneRun_seq_iff, basis_core_iff, basis_swap_stem]
  | fork (stem _) _ => simp [basisAssoc, oneRun_seq_iff, basis_core_iff, basis_swap_stem]

theorem basisAssoc_loopFree : basisAssoc.loopFree = true := rfl

/-- **`assocInv`, exactly.** -/
theorem basis_assocInv_iff {x y : Tree} :
    OneRun basisG basisAssoc.rev x y ↔
      ∃ u v w, x = fork u (fork v w) ∧ y = fork (fork u v) w := by
  rw [oneRun_rev_iff basisAssoc_loopFree, basis_assoc_iff]
  exact ⟨fun ⟨u, v, w, h1, h2⟩ => ⟨u, v, w, h2, h1⟩,
    fun ⟨u, v, w, h1, h2⟩ => ⟨u, v, w, h2, h1⟩⟩

/-! ## Compiling `RevCore` -/

/-- The program for each atom of `RevCore`. `eval` is not translated. -/
def oneAtom : Atom → OneProg
  | .swap => basisSwap
  | .assoc => basisAssoc
  | .assocInv => basisAssoc.rev
  | .stem => basisStem
  | .stemInv => basisStem.rev
  | .unit => basisUnit
  | .unitInv => basisUnit.rev
  | .eval => .gen

/-- **Each of the seven non-eval atoms is a program over the one atom**, exactly:
it has the same runs, in every fragment allowing them (`all` and `okNoEval`
included). -/
theorem basis_atom_iff {ok : Atom → Bool} [SimOk ok] (a : Atom) (ha : a ≠ .eval) (x y : Tree) :
    OneRun basisG (oneAtom a) x y ↔ Run ok (.atom a) x y := by
  have hok : ok a = true := SimOk.ok_of_ne a ha
  cases a with
  | swap =>
    rw [oneAtom, basis_swap_iff]
    exact ⟨fun ⟨u, v, h1, h2⟩ => h1 ▸ h2 ▸ .swap u v hok,
      fun h => by cases h; exact ⟨_, _, rfl, rfl⟩⟩
  | assoc =>
    rw [oneAtom, basis_assoc_iff]
    exact ⟨fun ⟨u, v, w, h1, h2⟩ => h1 ▸ h2 ▸ .assoc u v w hok,
      fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩⟩
  | assocInv =>
    rw [oneAtom, basis_assocInv_iff]
    exact ⟨fun ⟨u, v, w, h1, h2⟩ => h1 ▸ h2 ▸ .assocInv u v w hok,
      fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩⟩
  | stem =>
    rw [oneAtom, basis_stem_iff]
    exact ⟨fun h => h ▸ .stem x hok, fun h => by cases h; rfl⟩
  | stemInv =>
    rw [oneAtom, basis_stemInv_iff]
    exact ⟨fun h => h ▸ .stemInv y hok, fun h => by cases h; rfl⟩
  | unit =>
    rw [oneAtom, basis_unit_iff]
    exact ⟨fun h => h ▸ .unit x hok, fun h => by cases h; rfl⟩
  | unitInv =>
    rw [oneAtom, basis_unitInv_iff]
    exact ⟨fun h => h ▸ .unitInv y hok, fun h => by cases h; rfl⟩
  | eval => exact absurd rfl ha

/-- The compiler: atoms by `oneAtom`, constructors to constructors. -/
def oneCompile : Prog → OneProg
  | .atom a => oneAtom a
  | .seq a b => .seq (oneCompile a) (oneCompile b)
  | .tri a b c => .tri (oneCompile a) (oneCompile b) (oneCompile c)
  | .on a b => .on (oneCompile a) (oneCompile b)
  | .loop d a => .loop d (oneCompile a)

theorem oneIter_iff_iter {G : Tree → Tree → Prop} {ok : Atom → Bool} {A : OneProg} {a : Prog}
    (h : ∀ x y, OneRun G A x y ↔ Run ok a x y) {d : Bool} {x z : Tree} :
    OneIter G d A x z ↔ Iter ok d a x z := by
  constructor
  · intro hi
    induction hi using OneIter.rec (motive_1 := fun _ _ _ _ => True) with
    | done hr ht _ => exact .done ((h _ _).1 hr) ht
    | step hr hn hs _ _ ih => exact .step ((h _ _).1 hr) hn hs (ih h)
    | _ => trivial
  · intro hi
    induction hi using Iter.rec (motive_1 := fun _ _ _ _ => True) with
    | done hr ht _ => exact .done ((h _ _).2 hr) ht
    | step hr hn hs _ _ ih => exact .step ((h _ _).2 hr) hn hs (ih h)
    | _ => trivial

/-- **Exact compilation.** Every eval-free program of `RevCore` and its
translation have the same runs. -/
theorem basis_compile_iff {ok : Atom → Bool} [SimOk ok] :
    ∀ (P : Prog), P.allowed okNoEval = true →
      ∀ x y, OneRun basisG (oneCompile P) x y ↔ Run ok P x y
  | .atom a, hP, x, y => by
      have ha : a ≠ .eval := by rintro rfl; simp [Prog.allowed, okNoEval] at hP
      exact basis_atom_iff a ha x y
  | .seq a b, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := basis_compile_iff (ok := ok) a hP.1
      have ihb := basis_compile_iff (ok := ok) b hP.2
      simp only [oneCompile, oneRun_seq_iff, iha, ihb, sim_seq_iff]
  | .tri a b c, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := basis_compile_iff (ok := ok) a hP.1.1
      have ihb := basis_compile_iff (ok := ok) b hP.1.2
      have ihc := basis_compile_iff (ok := ok) c hP.2
      constructor
      · intro h
        cases h with
        | triL h => exact .triL ((iha _ _).1 h)
        | triS h => exact .triS ((ihb _ _).1 h)
        | triF h => exact .triF ((ihc _ _).1 h)
      · intro h
        cases h with
        | triL h => exact .triL ((iha _ _).2 h)
        | triS h => exact .triS ((ihb _ _).2 h)
        | triF h => exact .triF ((ihc _ _).2 h)
  | .on a b, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := basis_compile_iff (ok := ok) a hP.1
      have ihb := basis_compile_iff (ok := ok) b hP.2
      constructor
      · intro h
        cases h with
        | onL => exact .onL
        | onS h => exact .onS ((iha _ _).1 h)
        | onF h h' => exact .onF ((iha _ _).1 h) ((ihb _ _).1 h')
      · intro h
        cases h with
        | onL => exact .onL
        | onS h => exact .onS ((iha _ _).2 h)
        | onF h h' => exact .onF ((iha _ _).2 h) ((ihb _ _).2 h')
  | .loop d a, hP, x, y => by
      have ih := basis_compile_iff (ok := ok) a hP
      constructor
      · intro h
        cases h with
        | loop ht hi => exact .loop ht ((oneIter_iff_iter ih).1 hi)
      · intro h
        cases h with
        | loop ht hi => exact .loop ht ((oneIter_iff_iter ih).2 hi)

/-- **Universality on trees with one atom.** If a reversible Turing machine in
standard form computes `f` on codes of trees, the translation of `tapeProg M`
computes `f` on trees, exactly, with `g` and `g⁻¹` as its only atoms. -/
theorem basis_universal (M : Rtm) (hM : M.WF) (f : Tree → Option Tree) (hf : M.Computes f)
    (t y : Tree) : OneRun basisG (oneCompile (tapeProg M)) t y ↔ f t = some y := by
  rw [basis_compile_iff (ok := okNoEval) _ (allowed_tapeProg M)]
  exact tape_universal (ok := okNoEval) M hM f hf t y

/-! ## Lower bounds: what a single atom must do -/

/-- The change in the number of leaves from `x` to `y`. -/
def oneShiftL (x y : Tree) : Int := (nLeaves y : Int) - (nLeaves x : Int)

/-- The change in the number of stems from `x` to `y`. -/
def oneShiftS (x y : Tree) : Int := (nStems y : Int) - (nStems x : Int)

/-- **Constant shifts stay on a line.** If every step of the atom changes
(leaves, stems) by the same vector `(cL, cS)`, every run of every program
changes them by an integer multiple of it, loops included. -/
theorem one_shift_mul {G : Tree → Tree → Prop} {cL cS : Int}
    (hG : ∀ x y, G x y → oneShiftL x y = cL ∧ oneShiftS x y = cS) {P : OneProg} {x y : Tree}
    (h : OneRun G P x y) : ∃ n : Int, oneShiftL x y = n * cL ∧ oneShiftS x y = n * cS := by
  induction h using OneRun.rec
    (motive_2 := fun _ _ x z _ =>
      ∃ n : Int, oneShiftL x z = n * cL ∧ oneShiftS x z = n * cS) with
  | gen h => exact ⟨1, by simpa using hG _ _ h⟩
  | genInv h =>
    obtain ⟨h1, h2⟩ := hG _ _ h
    refine ⟨-1, ?_, ?_⟩ <;> simp only [oneShiftL, oneShiftS, Int.neg_one_mul] at * <;> omega
  | seq _ _ ih1 ih2 =>
    obtain ⟨n1, h1, h1'⟩ := ih1
    obtain ⟨n2, h2, h2'⟩ := ih2
    refine ⟨n1 + n2, ?_, ?_⟩ <;> simp only [oneShiftL, oneShiftS, Int.add_mul] at * <;> omega
  | triL _ ih | triS _ ih | triF _ ih => exact ih
  | onL => exact ⟨0, by simp [oneShiftL, oneShiftS]⟩
  | onS _ ih =>
    obtain ⟨n, h1, h2⟩ := ih
    refine ⟨n, ?_, ?_⟩ <;> simp only [oneShiftL, oneShiftS, nLeaves, nStems] at * <;> omega
  | onF _ _ ih1 ih2 =>
    obtain ⟨n1, h1, h1'⟩ := ih1
    obtain ⟨n2, h2, h2'⟩ := ih2
    refine ⟨n1 + n2, ?_, ?_⟩ <;>
      simp only [oneShiftL, oneShiftS, nLeaves, nStems, Int.add_mul] at * <;> omega
  | loop _ _ ih => exact ih
  | done _ _ ih => exact ih
  | step _ _ _ _ ih1 ih2 =>
    obtain ⟨n1, h1, h1'⟩ := ih1
    obtain ⟨n2, h2, h2'⟩ := ih2
    refine ⟨n1 + n2, ?_, ?_⟩ <;> simp only [oneShiftL, oneShiftS, Int.add_mul] at * <;> omega

/-- **One atom with a constant shift is not enough.** If every step of the atom
changes (leaves, stems) by the same vector, then `△ ↦ △△` and `△ ↦ (△, △)` are
not both programs. -/
theorem one_constShift_not_both {G : Tree → Tree → Prop} {cL cS : Int}
    (hG : ∀ x y, G x y → oneShiftL x y = cL ∧ oneShiftS x y = cS) :
    ¬ ((∃ P, OneRun G P leaf (stem leaf)) ∧ (∃ Q, OneRun G Q leaf (fork leaf leaf))) := by
  rintro ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩
  obtain ⟨n, hn1, hn2⟩ := one_shift_mul hG hP
  obtain ⟨m, hm1, hm2⟩ := one_shift_mul hG hQ
  simp only [oneShiftL, oneShiftS, nLeaves, nStems] at hn1 hn2 hm1 hm2
  have h0 : n * cL = 0 := by omega
  rcases Int.mul_eq_zero.mp h0 with h | h
  · subst h; omega
  · subst h; omega

/-- The atom of this module has no constant shift: `(0, 1)` on `(T, △)`, `(1, 0)`
on `△`. -/
theorem basis_shift_not_const :
    ¬ ∃ cL cS : Int, ∀ x y, basisG x y → oneShiftL x y = cL ∧ oneShiftS x y = cS := by
  rintro ⟨cL, cS, h⟩
  have h1 := h leaf _ rfl
  have h2 := h (fork basisT leaf) _ rfl
  simp [basisStep, basisT, oneShiftL, oneShiftS, nLeaves, nStems] at h1 h2
  omega

/-! ### Information must leave the right spine -/

section Spine
variable {G : Tree → Tree → Prop}

/-- With an atom that is a partial injection, every program is a partial function. -/
theorem oneRun_det (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') {P : OneProg} {x y y' : Tree}
    (h : OneRun G P x y) (h' : OneRun G P x y') : y = y' := by
  induction h using OneRun.rec (motive_2 := fun d a x z _ => ∀ z', OneIter G d a x z' → z = z')
    generalizing y' with
  | gen h => cases h' with | gen h' => exact hfun _ _ _ h h'
  | genInv h => cases h' with | genInv h' => exact hinj _ _ _ h h'
  | seq _ _ ih ih' => cases h' with | seq g g' => cases ih g; exact ih' g'
  | triL _ ih => cases h' with | triL g => exact ih g
  | triS _ ih => cases h' with | triS g => exact ih g
  | triF _ ih => cases h' with | triF g => exact ih g
  | onL => cases h'; rfl
  | onS _ ih => cases h' with | onS g => rw [ih g]
  | onF _ _ ih ih' => cases h' with | onF g g' => rw [ih g, ih' g']
  | loop _ _ ih => cases h' with | loop _ g => exact ih _ g
  | done _ ht ih =>
    rename_i z' h2
    cases h2 with
    | done g _ => exact ih g
    | step g hn _ _ => exact absurd (ih g ▸ ht) hn
  | step _ hn _ _ ih ih' =>
    rename_i z' h2
    cases h2 with
    | done g ht => exact absurd (ih g ▸ ht) hn
    | step g _ _ gi => cases ih g; exact ih' _ gi

theorem oneIter_det (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') {d : Bool} {a : OneProg} {x z z' : Tree}
    (h : OneIter G d a x z) (h' : OneIter G d a x z') : z = z' := by
  induction h using OneIter.rec (motive_1 := fun _ _ _ _ => True) with
  | done hr ht _ =>
    cases h' with
    | done g _ => exact oneRun_det hfun hinj hr g
    | step g hn _ _ => exact absurd (oneRun_det hfun hinj hr g ▸ ht) hn
  | step hr hn _ _ _ ih =>
    cases h' with
    | done g ht => exact absurd (oneRun_det hfun hinj hr g ▸ ht) hn
    | step g _ _ gi => cases oneRun_det hfun hinj hr g; exact ih gi
  | _ => trivial

mutual
/-- **If the atom keeps `SpineRel`, so does every program.** The atom must be a
partial injection, and both it and its inverse must map related trees to related
trees. -/
theorem one_spineRel (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x')
    (hG : ∀ x y x' y', G x y → G x' y' → SpineRel x x' → SpineRel y y')
    (hG' : ∀ x y x' y', G y x → G y' x' → SpineRel x x' → SpineRel y y') :
    ∀ {P : OneProg} {x y x' y' : Tree}, OneRun G P x y → OneRun G P x' y' →
      SpineRel x x' → SpineRel y y'
  | _, _, _, _, _, .gen h, h', hR => by cases h' with | gen h' => exact hG _ _ _ _ h h' hR
  | _, _, _, _, _, .genInv h, h', hR => by cases h' with | genInv h' => exact hG' _ _ _ _ h h' hR
  | _, _, _, _, _, .seq h₁ h₂, h', hR => by
      cases h' with
      | seq h₁' h₂' =>
        exact one_spineRel hfun hinj hG hG' h₂ h₂' (one_spineRel hfun hinj hG hG' h₁ h₁' hR)
  | _, _, _, _, _, .triL h, h', hR => by
      cases hR with
      | fork _ hR =>
        cases h' with | triL h' => exact one_spineRel hfun hinj hG hG' h h' (.fork _ hR)
  | _, _, _, _, _, .triS h, h', hR => by
      cases hR with
      | fork _ hR =>
        cases h' with | triS h' => exact one_spineRel hfun hinj hG hG' h h' (.fork _ hR)
  | _, _, _, _, _, .triF h, h', hR => by
      cases hR with
      | fork _ hR =>
        cases h' with | triF h' => exact one_spineRel hfun hinj hG hG' h h' (.fork _ hR)
  | _, _, _, _, _, .onL, h', hR => by
      cases hR with
      | leaf => cases h'; exact .leaf
      | leafStem => cases h'; exact .leafStem _
  | _, _, _, _, _, .onS h, h', hR => by
      cases hR with
      | stem hR =>
        cases h' with | onS h' => exact .stem (one_spineRel hfun hinj hG hG' h h' hR)
      | stemLeaf => cases h'; exact .stemLeaf _
  | _, _, _, _, _, .onF h₁ h₂, h', hR => by
      cases hR with
      | fork _ hR =>
        cases h' with
        | onF h₁' h₂' =>
          rw [oneRun_det hfun hinj h₁ h₁']
          exact .fork _ (one_spineRel hfun hinj hG hG' h₂ h₂' hR)
  | _, _, _, _, _, .loop _ hi, h', hR => by
      cases h' with | loop _ hi' => exact one_iterSpineRel hfun hinj hG hG' hi hi' hR

theorem one_iterSpineRel (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x')
    (hG : ∀ x y x' y', G x y → G x' y' → SpineRel x x' → SpineRel y y')
    (hG' : ∀ x y x' y', G y x → G y' x' → SpineRel x x' → SpineRel y y') :
    ∀ {d : Bool} {a : OneProg} {x z x' z' : Tree}, OneIter G d a x z → OneIter G d a x' z' →
      SpineRel x x' → SpineRel z z'
  | _, _, _, _, _, _, .done h _, .done h' _, hR => one_spineRel hfun hinj hG hG' h h' hR
  | _, _, _, _, _, _, .done h ht, .step h' hn _ _, hR =>
      absurd (((one_spineRel hfun hinj hG hG' h h' hR).tagged _).mp ht) hn
  | _, _, _, _, _, _, .step h hn _ _, .done h' ht, hR =>
      absurd (((one_spineRel hfun hinj hG hG' h h' hR).tagged _).mpr ht) hn
  | _, _, _, _, _, _, .step h _ _ hi, .step h' _ _ hi', hR =>
      one_iterSpineRel hfun hinj hG hG' hi hi' (one_spineRel hfun hinj hG hG' h h' hR)
end

/-- **An atom that keeps `SpineRel` cannot swap**: no program maps `(△, △)` to
itself and `(△, △△)` to `(△△, △)`. So a one-atom basis needs an atom that moves
information off the right spine. -/
theorem one_swap_needs (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x')
    (hG : ∀ x y x' y', G x y → G x' y' → SpineRel x x' → SpineRel y y')
    (hG' : ∀ x y x' y', G y x → G y' x' → SpineRel x x' → SpineRel y y') (P : OneProg) :
    ¬ (OneRun G P (fork leaf leaf) (fork leaf leaf) ∧
      OneRun G P (fork leaf (stem leaf)) (fork (stem leaf) leaf)) := fun ⟨h, h'⟩ => by
  have := one_spineRel hfun hinj hG hG' h h' (.fork _ (.leafStem _))
  cases this

end Spine

/-- The atom of this module does not keep `SpineRel` (in one direction or the
other), as it must not: `basisSwap` swaps. -/
theorem basis_not_spineRel :
    ¬ ((∀ x y x' y', basisG x y → basisG x' y' → SpineRel x x' → SpineRel y y') ∧
      (∀ x y x' y', basisG y x → basisG y' x' → SpineRel x x' → SpineRel y y')) := by
  rintro ⟨hG, hG'⟩
  refine one_swap_needs (fun x y y' (h : basisStep x = y) (h' : basisStep x = y') => h ▸ h')
    (fun x x' y (h : basisStep x = y) (h' : basisStep x' = y) => basisStep_inj (h.trans h'.symm))
    hG hG' basisSwap ⟨?_, ?_⟩
  · exact basis_swap_iff.2 ⟨_, _, rfl, rfl⟩
  · exact basis_swap_iff.2 ⟨_, _, rfl, rfl⟩

end RevCore
end TreeCalculus

/-
# The two-way tree calculus: `assoc` from `eval`

`RevAssoc` shows that without `eval` a fragment without `assoc` and `assocInv`
cannot re-associate trees (`asc_necessary`): a program reaches below the root only
through `on`, so it sees at most `P.ascOn` levels into a fork whose two parts both
differ. With `eval` that bound fails, because a program can build a code of any
depth with a counting loop and evaluate it. The answer changes: in the fragment
`aeOk` (every atom except `assoc` and `assocInv`, so with `eval`; every
constructor), one program computes `((u, v), w) ↦ (u, (v, w))` on all trees
(`ae_assoc`). Every program `eval` runs here is checked by `eval` itself to contain
no `assoc` or `assocInv`.

**Moving shapes up.** A `tri` keeps the shape of the left part. Packing the whole
state into the left part before the branch and unpacking it afterwards turns the
shape of a part into the shape of the whole: `aeLiftS` maps `(△c, r)` to `△(c, r)`
and leaves `((a, b), r)` alone, and `aeLiftR` does the same on the right. Chains
of these (`aeChain`) read the shape of any part at a fixed path. That gives
conditionals with entry and exit assertions (`aeIf`) and Janus loops whose tags
are computed from the state (`aeLoop`), among them a counting loop (`aeRep`).

**Probes.** `aeIter aeW n b` runs `b` at the node `n` steps down the left spine and
lifts a stem that `b` leaves there to the root, through every fork above it
(`ae_wpow_stem`); if `b` leaves a fork, nothing above changes (`ae_wpow_fork`).
Its code is built by a counting loop from a counter, evaluated, and the code of
the reversal that `eval` returns is removed by the reversal of a second counting
loop (`aeProbe`, `ae_probe`). So how deep a run reaches is set by data, not by the
program.

**Taking a tree apart.** `aeSer` walks the left spine of `(v, X)` with two probes.
At a stem it lifts the stem to the root, which removes it, and records `S`. At
`(△, X')` it turns the node into `△X'` and lifts that, and records `U`. At any
other fork it undoes the probe, records `D` and goes one level down; after a
removal it goes one level up. It stops after removing the fork of `(v, X)` itself.
From `((v, X), M)` it leaves `(X, aeHist v M)`: a history of items on top of `M`
that does not depend on `X` (`ae_walk`, `ae_ser`). Every step is a partial
injection because the history records it.

**Re-association.** `aeAssoc` runs `aeSer` on `((v, u), w)`, which takes `v` apart
and writes its history on top of `w`, giving `(u, aeHist v w)`; then it runs the
reversal of `aeSer` on `(△, aeHist v w)`, which builds `v` next to `w`
(`ae_assoc`). Nothing is moved across the tree: the history is written where `v`
has to go, and reversal reads it back there.

**Exactness and a compiler.** `aeAssocX` first checks that its input is a fork and
has exactly the runs of `assoc` (`ae_assocX_iff`). Replacing `assoc` by it and
`assocInv` by its reversal is exact on eval-free programs (`aeCompile_iff`,
`ae_assoc_definable`). With `tape_universal`, every function a reversible Turing
machine in standard form computes on trees is computed exactly by a program
without `assoc` and `assocInv` (`ae_universal`), on the cited and unformalised
grounds noted in `RevTape`.

So in the fragment without `assoc` and `assocInv`, `eval` is both necessary
(`ae_eval_necessary`, which is `asc_necessary`) and sufficient for re-association.

* `aeOk`, `aeRun`                 the fragment: every atom except `assoc`, `assocInv`
* `aeLiftS`, `aeLiftR`, `aeChain`, `aeTag`, `aeIf`, `aeLoop`, `aeRep`
                                  **the shape of a part becomes the shape of the whole;
                                  conditionals and loops that test it**
* `aeIter`, `aeW`, `ae_wpow_stem`, `ae_wpow_fork`, `aeProbe`, `ae_probe`
                                  **probes of any depth, built from a counter and run
                                  through `eval`**
* `aeLSig`, `aeStep`, `ae_step_S`, `ae_step_U`, `ae_step_D`, `aeTl`, `ae_walk`
                                  the walk down the left spine
* `aeSer`, `aeHist`, `ae_ser`     **a tree taken apart into a history on top of `M`**
* `aeAssoc`, `ae_assoc`, `ae_assoc_iff`, `ae_assoc_not_necessary`
                                  **`((u, v), w) ↦ (u, (v, w))` on all trees, without
                                  `assoc` and `assocInv`**
* `ae_eval_necessary`             without `eval` it is impossible (`asc_necessary`)
* `aeAssocX`, `ae_assocX_iff`, `aeCompile`, `aeCompile_iff`, `ae_assoc_definable`
                                  **`assoc` and `assocInv` are definable from `eval`:
                                  an exact compiler on eval-free programs**
* `ae_universal`                  with `tape_universal`: universality on trees without
                                  `assoc` and `assocInv`

**Not proved here.** The construction uses `loop` (the counting loops and the
walk). `RevEvalLoop` compiles loops into recursion through `eval`, but its calls
use `assoc`, so whether the fragment without `assoc`, `assocInv` and `loop`
re-associates trees is open. The compiler covers eval-free programs: a program
with `eval` can evaluate codes that contain `assoc`, which this fragment refuses.
Whether numerals can be re-associated without `eval` (left open in `RevAssoc`) is
not settled; the construction here uses `eval` on every input. Cost is not
measured; every step of the walk builds and runs codes whose size grows with the
depth of the node.
-/
import TreeCalculus.RevEvalLoop
import TreeCalculus.RevAssoc

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## The fragment -/

/-- Every atom except `assoc` and `assocInv`; `eval` is allowed. -/
def aeOk : Atom → Bool
  | .assoc | .assocInv => false
  | _ => true

theorem aeOk_rev (a : Atom) : aeOk a.rev = aeOk a := by cases a <;> rfl

/-- Runs in the fragment `aeOk`. -/
abbrev aeRun (P : Prog) (x y : Tree) : Prop := Run aeOk P x y

theorem aeRun_rev {P : Prog} {x y : Tree} (h : aeRun P x y) : aeRun P.rev y x := run_rev aeOk_rev h

/-! ## Basic gadgets -/

theorem ae_id (x : Tree) : aeRun idP x x := run_idP rfl rfl x

/-- `△ ↦ t`. -/
def aeK : Tree → Prog
  | leaf => idP
  | stem t => .seq (aeK t) (.atom .stem)
  | fork a b => .seq (.atom .unit) (.on (aeK a) (aeK b))

theorem ae_K : ∀ t : Tree, aeRun (aeK t) leaf t
  | leaf => ae_id _
  | stem t => .seq (ae_K t) (.stem _ rfl)
  | fork a b => .seq (.unit _ rfl) (.onF (ae_K a) (ae_K b))

/-- `x ↦ (C, x)`, without `assocInv`. -/
def aePush (C : Tree) : Prog := .seq (.atom .unit) (.on (aeK C) idP)

/-- `(C, x) ↦ x`. -/
def aePop (C : Tree) : Prog := (aePush C).rev

theorem ae_push (C x : Tree) : aeRun (aePush C) x (fork C x) :=
  .seq (.unit _ rfl) (.onF (ae_K C) (ae_id x))

theorem ae_pop (C x : Tree) : aeRun (aePop C) (fork C x) x := aeRun_rev (ae_push C x)

/-- `x ↦ (x, C)`. -/
def aePushR (C : Tree) : Prog := .seq (aePush C) (.atom .swap)

theorem ae_pushR (C x : Tree) : aeRun (aePushR C) x (fork x C) :=
  .seq (ae_push C x) (.swap _ _ rfl)

/-- `x ↦ (x, △)`. -/
def aePack : Prog := .seq (.atom .unit) (.atom .swap)
/-- `(x, △) ↦ x`. -/
def aeUnpack : Prog := .seq (.atom .swap) (.atom .unitInv)

theorem ae_pack (x : Tree) : aeRun aePack x (fork x leaf) := .seq (.unit _ rfl) (.swap _ _ rfl)
theorem ae_unpack (x : Tree) : aeRun aeUnpack (fork x leaf) x :=
  .seq (.swap _ _ rfl) (.unitInv _ rfl)

/-! ## Lifting a stem: the shape of a part becomes the shape of the whole

A `tri` keeps the shape of the left part. Packing the whole state into the left
part (`aePack`) and unpacking after the branch turns that into a change of the
shape of the whole state. -/

/-- `(△c, r) ↦ △(c, r)`, `((a, b), r) ↦ ((a, b), r)`. -/
def aeLiftS : Prog :=
  .seq (.tri idP (.seq (.on (.atom .stemInv) idP) (.seq aePack (.on (.atom .stem) idP))) aePack)
    aeUnpack

/-- `(l, △c) ↦ △(l, c)`, `(l, (a, b)) ↦ (l, (a, b))`. -/
def aeLiftR : Prog :=
  .seq (.atom .swap) (.seq (.tri idP
    (.seq (.on (.atom .stemInv) idP) (.seq (.atom .swap) (.seq aePack (.on (.atom .stem) idP))))
    (.seq (.atom .swap) aePack)) aeUnpack)

theorem ae_liftS_stem (c r : Tree) : aeRun aeLiftS (fork (stem c) r) (stem (fork c r)) :=
  .seq (.triS (.seq (.onF (.stemInv _ rfl) (ae_id _)) (.seq (ae_pack _)
    (.onF (.stem _ rfl) (ae_id _))))) (ae_unpack _)

theorem ae_liftS_fork (a b r : Tree) : aeRun aeLiftS (fork (fork a b) r) (fork (fork a b) r) :=
  .seq (.triF (ae_pack _)) (ae_unpack _)

theorem ae_liftR_stem (l c : Tree) : aeRun aeLiftR (fork l (stem c)) (stem (fork l c)) :=
  .seq (.swap _ _ rfl) (.seq (.triS (.seq (.onF (.stemInv _ rfl) (ae_id _))
    (.seq (.swap _ _ rfl) (.seq (ae_pack _) (.onF (.stem _ rfl) (ae_id _)))))) (ae_unpack _))

theorem ae_liftR_fork (l a b : Tree) : aeRun aeLiftR (fork l (fork a b)) (fork l (fork a b)) :=
  .seq (.swap _ _ rfl) (.seq (.triF (.seq (.swap _ _ rfl) (ae_pack _))) (ae_unpack _))

/-! ## Reading the shape of a part

`aeAt p Y` is the part of `Y` at the path `p` (`false` for left, `true` for
right). `aeChain p` lifts a stem at that place to the root, through `aeLiftS`
and `aeLiftR`, so that the shape (stem or fork) of the part becomes the shape of
the whole. -/

/-- The part at a path, if the path runs through forks. -/
def aeAt : List Bool → Tree → Option Tree
  | [], y => some y
  | false :: p, fork l _ => aeAt p l
  | true :: p, fork _ r => aeAt p r
  | _ :: _, _ => none

/-- The part at `p` is a stem. -/
def aeS (p : List Bool) (y : Tree) : Prop := ∃ c, aeAt p y = some (stem c)
/-- The part at `p` is a fork. -/
def aeF (p : List Bool) (y : Tree) : Prop := ∃ a b, aeAt p y = some (fork a b)

/-- Lift the shape of the part at `p` to the root. -/
def aeChain : List Bool → Prog
  | [] => idP
  | false :: p => .seq (.on (aeChain p) idP) aeLiftS
  | true :: p => .seq (.on idP (aeChain p)) aeLiftR

theorem ae_chain : ∀ (p : List Bool) (y : Tree),
    (aeS p y → ∃ c, aeRun (aeChain p) y (stem c)) ∧
      (aeF p y → ∃ a b, aeRun (aeChain p) y (fork a b))
  | [], y => by
    refine ⟨fun ⟨c, h⟩ => ?_, fun ⟨a, b, h⟩ => ?_⟩
    · cases h; exact ⟨c, ae_id _⟩
    · cases h; exact ⟨a, b, ae_id _⟩
  | false :: p, y => by
    cases y with
    | leaf => exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
    | stem _ => exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
    | fork l r =>
      refine ⟨fun hs => ?_, fun hf => ?_⟩
      · obtain ⟨c, hc⟩ := (ae_chain p l).1 hs
        exact ⟨_, .seq (.onF hc (ae_id r)) (ae_liftS_stem c r)⟩
      · obtain ⟨a, b, hc⟩ := (ae_chain p l).2 hf
        exact ⟨_, _, .seq (.onF hc (ae_id r)) (ae_liftS_fork a b r)⟩
  | true :: p, y => by
    cases y with
    | leaf => exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
    | stem _ => exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
    | fork l r =>
      refine ⟨fun hs => ?_, fun hf => ?_⟩
      · obtain ⟨c, hc⟩ := (ae_chain p r).1 hs
        exact ⟨_, .seq (.onF (ae_id l) hc) (ae_liftR_stem l c)⟩
      · obtain ⟨a, b, hc⟩ := (ae_chain p r).2 hf
        exact ⟨_, _, .seq (.onF (ae_id l) hc) (ae_liftR_fork l a b)⟩

/-! ## Tags

`aeTag p tS tF` puts `tS` in front of `y` when the part at `p` is a stem and `tF`
when it is a fork: `y ↦ (t, y)`. Its reversal removes such a tag. These are the
entry and exit assertions of the conditionals and loops below. -/

/-- On `(Q, R)`: `(tS, (Q, R))` if `Q` is a stem, `(tF, (Q, R))` if a fork. -/
def aeTagG (tS tF : Tree) : Prog :=
  .seq aeLiftS (.seq aePack (.seq (.tri idP (.on idP (aeK tS)) (.on idP (aeK tF)))
    (.seq (.atom .swap) (.on idP aeLiftS.rev))))

theorem ae_tagG_S (tS tF q R : Tree) :
    aeRun (aeTagG tS tF) (fork (stem q) R) (fork tS (fork (stem q) R)) :=
  .seq (ae_liftS_stem q R) (.seq (ae_pack _) (.seq (.triS (.onF (ae_id _) (ae_K tS)))
    (.seq (.swap _ _ rfl) (.onF (ae_id _) (aeRun_rev (ae_liftS_stem q R))))))

theorem ae_tagG_F (tS tF a b R : Tree) :
    aeRun (aeTagG tS tF) (fork (fork a b) R) (fork tF (fork (fork a b) R)) :=
  .seq (ae_liftS_fork a b R) (.seq (ae_pack _) (.seq (.triF (.onF (ae_id _) (ae_K tF)))
    (.seq (.swap _ _ rfl) (.onF (ae_id _) (aeRun_rev (ae_liftS_fork a b R))))))

/-- `y ↦ (Y', △)`, where `Y'` has the shape of the part at `p`. -/
def aeSig (p : List Bool) : Prog := .seq (aeChain p) aePack

/-- `y ↦ (tS, y)` if the part at `p` is a stem, `(tF, y)` if a fork. -/
def aeTag (p : List Bool) (tS tF : Tree) : Prog :=
  .seq (aeSig p) (.seq (aeTagG tS tF) (.on idP (aeSig p).rev))

theorem ae_tag_S {p : List Bool} {y : Tree} (h : aeS p y) (tS tF : Tree) :
    aeRun (aeTag p tS tF) y (fork tS y) := by
  obtain ⟨c, hc⟩ := (ae_chain p y).1 h
  have h1 : aeRun (aeSig p) y (fork (stem c) leaf) := .seq hc (ae_pack _)
  exact .seq h1 (.seq (ae_tagG_S tS tF c leaf) (.onF (ae_id _) (aeRun_rev h1)))

theorem ae_tag_F {p : List Bool} {y : Tree} (h : aeF p y) (tS tF : Tree) :
    aeRun (aeTag p tS tF) y (fork tF y) := by
  obtain ⟨a, b, hc⟩ := (ae_chain p y).2 h
  have h1 : aeRun (aeSig p) y (fork (fork a b) leaf) := .seq hc (ae_pack _)
  exact .seq h1 (.seq (ae_tagG_F tS tF a b leaf) (.onF (ae_id _) (aeRun_rev h1)))

/-! ## Conditionals -/

/-- The flags of a conditional. -/
def aeFS : Tree := stem leaf
def aeFF : Tree := fork leaf leaf

/-- `if` the part at `p₁` is a stem `then P else Q`, with an exit test on the part
at `p₂`. What is proved are the two sufficient runs `ae_if_S` and `ae_if_F`, under
their shape hypotheses. The conditional also has runs outside them: on a leaf the
tag machinery produces a third tag, and `aeIf [] [] P Q` maps `△` to `△` for every
`P` and `Q`. The main theorems do not depend on any converse. -/
def aeIf (p₁ p₂ : List Bool) (P Q : Prog) : Prog :=
  .seq (aeTag p₁ aeFS aeFF) (.seq (.tri idP (.on idP P) (.on idP Q)) (aeTag p₂ aeFS aeFF).rev)

theorem ae_if_S {p₁ p₂ : List Bool} {P Q : Prog} {y y' : Tree} (h₁ : aeS p₁ y)
    (hP : aeRun P y y')
    (h₂ : aeS p₂ y') : aeRun (aeIf p₁ p₂ P Q) y y' :=
  .seq (ae_tag_S h₁ _ _) (.seq (.triS (.onF (ae_id _) hP)) (aeRun_rev (ae_tag_S h₂ _ _)))

theorem ae_if_F {p₁ p₂ : List Bool} {P Q : Prog} {y y' : Tree} (h₁ : aeF p₁ y)
    (hQ : aeRun Q y y')
    (h₂ : aeF p₂ y') : aeRun (aeIf p₁ p₂ P Q) y y' :=
  .seq (ae_tag_F h₁ _ _) (.seq (.triF (.onF (ae_id _) hQ)) (aeRun_rev (ae_tag_F h₂ _ _)))

/-! ## Loops

`aeLoop ps pe C` iterates `C`. The proved contract (`ae_loop`) is sufficient, not
exact: a stem at `ps` on entry, forks at both tested paths in the interior states,
and a stem at `pe` on exit. Neither endpoint condition excludes the other, and
the leaf tag of `aeIf` also lets a leaf enter (e.g. `aeLoop [] [] stem` maps `△`
to `△△`). -/

/-- The middle tag of a loop. -/
def aeMid : Tree := fork leaf leaf

/-- Remove the tag, run `C`, tag the result. -/
def aeBody (ps pe : List Bool) (C : Prog) : Prog :=
  .seq (aeTag ps leaf aeMid).rev (.seq C (aeTag pe (stem leaf) aeMid))

/-- A Janus loop around `C`: start tag `△` when the part at `ps` is a stem, end tag
`△△` when the part at `pe` is a stem, `(△, △)` in between. -/
def aeLoop (ps pe : List Bool) (C : Prog) : Prog :=
  .seq (.atom .unit) (.seq (.loop false (aeBody ps pe C)) (aePop (stem leaf)))

/-- Runs of `C` from `y` to the last state `z`, every later state in the middle. -/
inductive aeIt (C : Prog) (ps pe : List Bool) : Tree → Tree → Prop where
  | done {y z} : aeRun C y z → aeS pe z → aeIt C ps pe y z
  | step {y y' z} : aeRun C y y' → aeF pe y' → aeF ps y' → aeIt C ps pe y' z →
      aeIt C ps pe y z

/-- Zero or more runs of `C` through middle states. -/
inductive aeStar (C : Prog) (ps pe : List Bool) : Tree → Tree → Prop where
  | refl (y) : aeStar C ps pe y y
  | step {y y' z} : aeRun C y y' → aeF pe y' → aeF ps y' → aeStar C ps pe y' z →
      aeStar C ps pe y z

theorem aeStar.trans {C : Prog} {ps pe : List Bool} {x y z : Tree} (h : aeStar C ps pe x y)
    (h' : aeStar C ps pe y z) : aeStar C ps pe x z := by
  induction h with
  | refl => exact h'
  | step h1 h2 h3 _ ih => exact .step h1 h2 h3 (ih h')

theorem aeStar.it {C : Prog} {ps pe : List Bool} {x y z : Tree} (h : aeStar C ps pe x y)
    (h' : aeIt C ps pe y z) : aeIt C ps pe x z := by
  induction h with
  | refl => exact h'
  | step h1 h2 h3 _ ih => exact .step h1 h2 h3 (ih h')

theorem aeStar.one {C : Prog} {ps pe : List Bool} {y y' : Tree} (h : aeRun C y y')
    (h₁ : aeF pe y')
    (h₂ : aeF ps y') : aeStar C ps pe y y' := .step h h₁ h₂ (.refl _)

theorem ae_iter {C : Prog} {ps pe : List Bool} {y z : Tree} (h : aeIt C ps pe y z) :
    (aeS ps y → Iter aeOk false (aeBody ps pe C) (fork leaf y) (fork (stem leaf) z)) ∧
    (aeF ps y → Iter aeOk false (aeBody ps pe C) (fork aeMid y) (fork (stem leaf) z)) := by
  induction h with
  | done hC hz =>
    exact ⟨fun hy => .done (.seq (aeRun_rev (ae_tag_S hy _ _)) (.seq hC (ae_tag_S hz _ _))) rfl,
      fun hy => .done (.seq (aeRun_rev (ae_tag_F hy _ _)) (.seq hC (ae_tag_S hz _ _))) rfl⟩
  | @step y y' z hC he hs _ ih =>
    have hn : ¬ Tagged (endTag false) (fork aeMid y') := by simp [Tagged, endTag, aeMid]
    have hn' : ¬ Tagged (startTag false) (fork aeMid y') := by simp [Tagged, startTag, aeMid]
    exact ⟨fun hy => .step (.seq (aeRun_rev (ae_tag_S hy _ _)) (.seq hC (ae_tag_F he _ _))) hn hn'
        (ih.2 hs),
      fun hy => .step (.seq (aeRun_rev (ae_tag_F hy _ _)) (.seq hC (ae_tag_F he _ _))) hn hn'
        (ih.2 hs)⟩

theorem ae_loop {C : Prog} {ps pe : List Bool} {y z : Tree} (hy : aeS ps y) (h : aeIt C ps pe y z) :
    aeRun (aeLoop ps pe C) y z :=
  .seq (.unit _ rfl) (.seq (.loop rfl ((ae_iter h).1 hy)) (ae_pop _ _))

/-! ## Counting loops

Counters are combs on a stem: `aeNum 0 = △△`, `aeNum (k + 1) = (△, aeNum k)`, so
that zero is a stem and every other value a fork. `aeRep W` runs `W` a counted
number of times, keeping the count:
`(aeNum (k + 1), (aeNum 0, X)) ↦ (aeNum 0, (aeNum (k + 1), W^(k+1) X))`. -/

/-- Counters. -/
def aeNum : Nat → Tree
  | 0 => stem leaf
  | k + 1 => fork leaf (aeNum k)

/-- Counted repetition of `W`, keeping the count. -/
def aeRep (W : Prog) : Prog :=
  aeLoop [true, false] [false] (.on (.atom .unitInv) (.on (.atom .unit) W))

theorem ae_rep {W : Prog} {f : Nat → Tree} (hW : ∀ j, aeRun W (f j) (f (j + 1))) (k : Nat) :
    aeRun (aeRep W) (fork (aeNum (k + 1)) (fork (aeNum 0) (f 0)))
      (fork (aeNum 0) (fork (aeNum (k + 1)) (f (k + 1)))) := by
  have core : ∀ i j, aeRun (.on (.atom .unitInv) (.on (.atom .unit) W))
      (fork (aeNum (i + 1)) (fork (aeNum j) (f j)))
      (fork (aeNum i) (fork (aeNum (j + 1)) (f (j + 1)))) :=
    fun i j => .onF (.unitInv _ rfl) (.onF (.unit _ rfl) (hW j))
  have key : ∀ i j, i + j = k →
      aeIt (.on (.atom .unitInv) (.on (.atom .unit) W)) [true, false] [false]
        (fork (aeNum (i + 1)) (fork (aeNum j) (f j)))
        (fork (aeNum 0) (fork (aeNum (k + 1)) (f (k + 1)))) := by
    intro i
    induction i with
    | zero =>
      intro j hj
      subst hj
      have := core 0 j
      simp only [Nat.zero_add] at this ⊢
      exact .done this ⟨leaf, rfl⟩
    | succ i ih =>
      intro j hj
      exact .step (core (i + 1) j) ⟨leaf, aeNum i, rfl⟩ ⟨leaf, aeNum j, rfl⟩
        (ih (j + 1) (by omega))
  exact ae_loop ⟨leaf, rfl⟩ (key k 0 (by omega))

/-! ## Probes: programs of unbounded depth, built from a counter

`aeW X = seq (on X idP) aeLiftS` runs `X` on the left part and lifts a stem from
there to the root. `aeIter aeW n b` runs `b` on the node `n` steps down the left
spine and brings a stem it leaves there up to the root. Its code is built by a
counting loop and evaluated; the code of the reversal that `eval` returns is
removed by the reversal of a second counting loop. -/

/-- `n`-fold application of a program transformer. -/
def aeIter (F : Prog → Prog) : Nat → Prog → Prog
  | 0, b => b
  | n + 1, b => F (aeIter F n b)

theorem aeIter_succ' (F : Prog → Prog) : ∀ n b, aeIter F (n + 1) b = aeIter F n (F b)
  | 0, _ => rfl
  | n + 1, b => by rw [aeIter, aeIter_succ' F n b]; rfl

/-- Run `X` on the left part, then lift a stem from there. -/
def aeW (X : Prog) : Prog := .seq (.on X idP) aeLiftS
/-- The shape of the reversal of `aeW X`. -/
def aeWR (X : Prog) : Prog := .seq aeLiftS.rev (.on X idP)

theorem aeW_rev (X : Prog) : (aeW X).rev = aeWR X.rev := rfl

theorem aeIter_rev : ∀ n b, (aeIter aeW n b).rev = aeIter aeWR n b.rev
  | 0, _ => rfl
  | n + 1, b => by rw [aeIter, aeW_rev, aeIter_rev n b]; rfl

theorem aeOk_idP : idP.allowed aeOk = true := rfl
theorem aeOk_liftS : aeLiftS.allowed aeOk = true := by decide
theorem aeOk_liftR : aeLiftR.allowed aeOk = true := by decide

theorem aeOk_iterW {b : Prog} (hb : b.allowed aeOk = true) :
    ∀ n, (aeIter aeW n b).allowed aeOk = true
  | 0 => hb
  | n + 1 => by
    simp only [aeIter, aeW, Prog.allowed, aeOk_iterW hb n, aeOk_idP, aeOk_liftS, Bool.and_self]

/-- The left spine with `V` at depth `ctx.length`; `ctx` lists the right parts
from the bottom up. -/
def aePlug : List Tree → Tree → Tree
  | [], V => V
  | r :: rs, V => aePlug rs (fork V r)

theorem aePlug_snoc : ∀ (l : List Tree) (H V : Tree), aePlug (l ++ [H]) V = fork (aePlug l V) H
  | [], _, _ => rfl
  | r :: rs, H, V => by simp only [List.cons_append, aePlug]; exact aePlug_snoc rs H (fork V r)

/-- A stem left at the bottom reaches the root. -/
theorem ae_wpow_stem : ∀ (ctx : List Tree) (b : Prog) (V V' : Tree), aeRun b V (stem V') →
    aeRun (aeIter aeW ctx.length b) (aePlug ctx V) (stem (aePlug ctx V'))
  | [], _, _, _, h => h
  | r :: rs, b, V, V', h => by
    rw [List.length_cons, aeIter_succ']
    exact ae_wpow_stem rs (aeW b) (fork V r) (fork V' r)
      (.seq (.onF h (ae_id r)) (ae_liftS_stem V' r))

/-- Without a stem at the bottom, nothing moves above it. -/
theorem ae_wpow_fork : ∀ (ctx : List Tree) (b : Prog) (V a c : Tree), aeRun b V (fork a c) →
    aeRun (aeIter aeW ctx.length b) (aePlug ctx V) (aePlug ctx (fork a c))
  | [], _, _, _, _, h => h
  | r :: rs, b, V, a, c, h => by
    rw [List.length_cons, aeIter_succ']
    exact ae_wpow_fork rs (aeW b) (fork V r) (fork a c) r
      (.seq (.onF h (ae_id r)) (ae_liftS_fork a c r))

/-- `code X ↦ code (aeW X)`. -/
def aeWrapC : Prog :=
  .seq (aePushR (code idP)) (.seq (aePush (tag 3))
    (.seq (aePushR (code aeLiftS)) (aePush (tag 1))))

/-- `code X ↦ code (aeWR X)`. -/
def aeWrapCR : Prog :=
  .seq (aePushR (code idP)) (.seq (aePush (tag 3))
    (.seq (aePush (code aeLiftS.rev)) (aePush (tag 1))))

theorem ae_wrapC (X : Prog) : aeRun aeWrapC (code X) (code (aeW X)) :=
  .seq (ae_pushR _ _) (.seq (ae_push _ _) (.seq (ae_pushR _ _) (ae_push _ _)))

theorem ae_wrapCR (X : Prog) : aeRun aeWrapCR (code X) (code (aeWR X)) :=
  .seq (ae_pushR _ _) (.seq (ae_push _ _) (.seq (ae_push _ _) (ae_push _ _)))

/-- `(aeNum (k + 1), Z) ↦ (aeNum (k + 1), (code (F^(k+1) b), Z))`, where `Wc` maps
`code X` to `code (F X)`. -/
def aeBuild (Wc : Prog) (c₀ : Tree) : Prog :=
  .seq (.on idP (aePush c₀)) (.seq (.on idP (aePush (aeNum 0)))
    (.seq (aeRep (.on Wc idP)) (aePop (aeNum 0))))

theorem ae_build {Wc : Prog} {F : Prog → Prog} (hW : ∀ X, aeRun Wc (code X) (code (F X)))
    (k : Nat) (b : Prog) (Z : Tree) :
    aeRun (aeBuild Wc (code b)) (fork (aeNum (k + 1)) Z)
      (fork (aeNum (k + 1)) (fork (code (aeIter F (k + 1) b)) Z)) :=
  .seq (.onF (ae_id _) (ae_push _ _)) (.seq (.onF (ae_id _) (ae_push _ _))
    (.seq (ae_rep (f := fun j => fork (code (aeIter F j b)) Z)
      (fun _ => .onF (hW _) (ae_id Z)) k) (ae_pop _ _)))

/-- Run `aeIter aeW n b` on `Z`, where `n` is the counter in front:
`(aeNum n, Z) ↦ (aeNum n, Z')`, for positive `n` (`ae_probe`, with `k + 1`); with
counter `0` there is no run. -/
def aeProbe (b : Prog) : Prog :=
  .seq (aeBuild aeWrapC (code b)) (.seq (.on idP (.atom .eval)) (aeBuild aeWrapCR (code b.rev)).rev)

theorem ae_probe {b : Prog} (hb : b.allowed aeOk = true) {k : Nat} {Z Z' : Tree}
    (h : aeRun (aeIter aeW (k + 1) b) Z Z') :
    aeRun (aeProbe b) (fork (aeNum (k + 1)) Z) (fork (aeNum (k + 1)) Z') := by
  have h1 := ae_build ae_wrapC k b Z
  have h3 := ae_build ae_wrapCR k b.rev Z'
  rw [← aeIter_rev] at h3
  exact .seq h1 (.seq (.onF (ae_id _) (.eval rfl (decode_code _) (aeOk_iterW hb _) h))
    (aeRun_rev h3))

/-! ## The two tests at a node

On the node `N` at the bottom of the probe: `idP` leaves a stem (so the probe
lifts it to the root, removing it from `N`) and leaves a fork. `aeLSig` turns
`(△, X)` into `△X` (so the probe removes the fork and its leaf) and marks every
other fork, `(p, X) ↦ (p, (△, X))`, so that nothing is lifted. -/

/-- `(△, X) ↦ (△, △X)`; `(p, X) ↦ (p, (△, X))` otherwise. -/
def aeLMark : Prog := .tri (.on idP (.atom .stem)) (.on idP (.atom .unit)) (.on idP (.atom .unit))

/-- `△(△, X) ↦ △X`; forks unchanged. -/
def aeLFix : Prog :=
  .seq aePack (.seq (.tri idP (.on (.on (.atom .unitInv) idP) idP) idP) aeUnpack)

/-- `(△, X) ↦ △X`; `(p, X) ↦ (p, (△, X))` for `p` a stem or a fork. -/
def aeLSig : Prog := .seq aeLMark (.seq aeLiftR aeLFix)

theorem aeOk_LSig : aeLSig.allowed aeOk = true := by decide

theorem ae_lsig_leaf (X : Tree) : aeRun aeLSig (fork leaf X) (stem X) :=
  .seq (.triL (.onF (ae_id _) (.stem _ rfl))) (.seq (ae_liftR_stem leaf X)
    (.seq (ae_pack _) (.seq (.triS (.onF (.onS (.unitInv _ rfl)) (ae_id _))) (ae_unpack _))))

theorem ae_lsig_stem (q X : Tree) : aeRun aeLSig (fork (stem q) X) (fork (stem q) (fork leaf X)) :=
  .seq (.triS (.onF (ae_id _) (.unit _ rfl))) (.seq (ae_liftR_fork _ _ _)
    (.seq (ae_pack _) (.seq (.triF (ae_id _)) (ae_unpack _))))

theorem ae_lsig_fork (a b X : Tree) :
    aeRun aeLSig (fork (fork a b) X) (fork (fork a b) (fork leaf X)) :=
  .seq (.triF (.onF (ae_id _) (.unit _ rfl))) (.seq (ae_liftR_fork _ _ _)
    (.seq (ae_pack _) (.seq (.triF (ae_id _)) (ae_unpack _))))

/-! ## The walk: taking a tree apart along its left spine

The walk keeps a counter `aeNum n` and the tree `Z = (T, H)`, where `H` is a
history of items. It looks at the node `N` at depth `n` on the left spine of `Z`:

* `N = △c`: the probe with `idP` lifts the stem to the root; it is popped and `S`
  recorded; the walk goes up (`n - 1`), now looking at the parent of `c`;
* `N = (△, X)`: the probe with `aeLSig` turns it into `△X` and lifts the stem; it
  is popped and `U` recorded; up;
* otherwise `N = (p, X)` with `p` a stem or a fork: the second probe is undone,
  `D` recorded, down (`n + 1`).

The nodes above the current one are forks, so a probe changes nothing above the
node it tests except to lift the stem it leaves there. The bottom item `aeE` is on
top of `H` only in the first state, and the counter is `0` only in the last. The
walk stops after removing the fork of `(v, X)` at depth `1`. -/

/-- The bottom of a history, and its items. -/
def aeE : Tree := stem leaf
def aeSit : Tree := fork (stem leaf) leaf
def aeUit : Tree := fork (fork leaf leaf) (stem leaf)
def aeDit : Tree := fork (fork leaf leaf) (fork leaf leaf)

/-- Paths in a walk state `(aeNum n, (T, H))`. -/
def aePZ : List Bool := [true]
def aePH : List Bool := [true, true, false]
def aePS : List Bool := [true, true, false, false]
def aePU : List Bool := [true, true, false, true]
def aePN : List Bool := [false]

/-- After a stem was lifted: pop it, record `S`, go up. -/
def aeASucc : Prog :=
  .seq (.on idP (.atom .stemInv))
    (.seq (.on idP (.on idP (aePush aeSit))) (.on (.atom .unitInv) idP))
/-- After `(△, X)` was lifted as `△X`: pop the stem, record `U`, go up. -/
def aeBSucc : Prog :=
  .seq (.on idP (.atom .stemInv))
    (.seq (.on idP (.on idP (aePush aeUit))) (.on (.atom .unitInv) idP))
/-- Neither: undo the second probe, record `D`, go down. -/
def aeBFail : Prog :=
  .seq (aeProbe aeLSig).rev (.seq (.on idP (.on idP (aePush aeDit))) (.on (.atom .unit) idP))

/-- One step of the walk. -/
def aeStep : Prog :=
  .seq (aeProbe idP) (aeIf aePZ aePS aeASucc
    (.seq (aeProbe aeLSig) (aeIf aePZ aePU aeBSucc aeBFail)))

/-- A walk state: depth `ictx.length + 1`, node `V`, history `H`. -/
def aeWS (ictx : List Tree) (H V : Tree) : Tree :=
  fork (aeNum (ictx.length + 1)) (fork (aePlug ictx V) H)

theorem aeWS_eq (ictx : List Tree) (H V : Tree) :
    aeWS ictx H V = fork (aeNum ((ictx ++ [H]).length)) (aePlug (ictx ++ [H]) V) := by
  simp [aeWS, aePlug_snoc]

/-- The node is a stem: record `S` and go up. -/
theorem ae_step_S (ictx : List Tree) (H c : Tree) :
    aeRun aeStep (aeWS ictx H (stem c))
      (fork (aeNum ictx.length) (fork (aePlug ictx c) (fork aeSit H))) := by
  have hA : aeRun (aeProbe idP) (aeWS ictx H (stem c))
      (fork (aeNum (ictx.length + 1)) (stem (fork (aePlug ictx c) H))) := by
    have := ae_wpow_stem (ictx ++ [H]) idP (stem c) c (ae_id _)
    rw [aePlug_snoc, aePlug_snoc] at this
    simp only [List.length_append, List.length_singleton] at this
    exact ae_probe aeOk_idP this
  refine .seq hA (ae_if_S ⟨_, rfl⟩ ?_ ⟨leaf, rfl⟩)
  exact .seq (.onF (ae_id _) (.stemInv _ rfl)) (.seq (.onF (ae_id _) (.onF (ae_id _) (ae_push _ _)))
    (.onF (.unitInv _ rfl) (ae_id _)))

/-- The node is `(△, X)`: record `U` and go up. -/
theorem ae_step_U (ictx : List Tree) (H X : Tree) :
    aeRun aeStep (aeWS ictx H (fork leaf X))
      (fork (aeNum ictx.length) (fork (aePlug ictx X) (fork aeUit H))) := by
  have hA : aeRun (aeProbe idP) (aeWS ictx H (fork leaf X)) (aeWS ictx H (fork leaf X)) := by
    have := ae_wpow_fork (ictx ++ [H]) idP (fork leaf X) leaf X (ae_id _)
    simp only [aeWS, List.length_append, List.length_singleton] at this ⊢
    rw [aePlug_snoc] at this
    exact ae_probe aeOk_idP this
  have hB : aeRun (aeProbe aeLSig) (aeWS ictx H (fork leaf X))
      (fork (aeNum (ictx.length + 1)) (stem (fork (aePlug ictx X) H))) := by
    have := ae_wpow_stem (ictx ++ [H]) aeLSig (fork leaf X) X (ae_lsig_leaf X)
    rw [aePlug_snoc, aePlug_snoc] at this
    simp only [List.length_append, List.length_singleton] at this
    exact ae_probe aeOk_LSig this
  have hBS : aeRun aeBSucc (fork (aeNum (ictx.length + 1)) (stem (fork (aePlug ictx X) H)))
      (fork (aeNum ictx.length) (fork (aePlug ictx X) (fork aeUit H))) :=
    .seq (.onF (ae_id _) (.stemInv _ rfl)) (.seq (.onF (ae_id _) (.onF (ae_id _) (ae_push _ _)))
      (.onF (.unitInv _ rfl) (ae_id _)))
  exact .seq hA (ae_if_F ⟨_, _, rfl⟩ (.seq hB (ae_if_S ⟨_, rfl⟩ hBS ⟨leaf, rfl⟩))
    ⟨leaf, leaf, rfl⟩)

/-- The node is `(p, X)` with `p` not a leaf: record `D` and go down. -/
theorem ae_step_D (ictx : List Tree) (H p X : Tree) (hp : p ≠ leaf) :
    aeRun aeStep (aeWS ictx H (fork p X)) (aeWS (X :: ictx) (fork aeDit H) p) := by
  have hA : aeRun (aeProbe idP) (aeWS ictx H (fork p X)) (aeWS ictx H (fork p X)) := by
    have := ae_wpow_fork (ictx ++ [H]) idP (fork p X) p X (ae_id _)
    simp only [aeWS, List.length_append, List.length_singleton] at this ⊢
    rw [aePlug_snoc] at this
    exact ae_probe aeOk_idP this
  have hL : aeRun aeLSig (fork p X) (fork p (fork leaf X)) := by
    cases p with
    | leaf => exact absurd rfl hp
    | stem q => exact ae_lsig_stem q X
    | fork a b => exact ae_lsig_fork a b X
  have hB : aeRun (aeProbe aeLSig) (aeWS ictx H (fork p X))
      (aeWS ictx H (fork p (fork leaf X))) := by
    have := ae_wpow_fork (ictx ++ [H]) aeLSig (fork p X) p (fork leaf X) hL
    simp only [aeWS, List.length_append, List.length_singleton] at this ⊢
    rw [aePlug_snoc, aePlug_snoc] at this
    exact ae_probe aeOk_LSig this
  have hBF : aeRun aeBFail (aeWS ictx H (fork p (fork leaf X)))
      (aeWS (X :: ictx) (fork aeDit H) p) :=
    .seq (aeRun_rev hB) (.seq (.onF (ae_id _) (.onF (ae_id _) (ae_push _ _)))
      (.onF (.unit _ rfl) (ae_id _)))
  exact .seq hA (ae_if_F ⟨_, _, rfl⟩
    (.seq hB (ae_if_F ⟨_, _, rfl⟩ hBF ⟨leaf, leaf, rfl⟩)) ⟨leaf, leaf, rfl⟩)

/-- The history the walk records below a node `(c, r)`. -/
def aeTl : Tree → Tree → Tree
  | leaf, H => H
  | stem c, H => aeTl c (fork aeSit (fork aeDit H))
  | fork p X, H => aeTl X (fork aeUit (aeTl p (fork aeDit H)))

/-- **The walk below a node.** Looking at `(c, r)`, the walk takes `c` apart and
comes back to `(△, r)`, through middle states only. -/
theorem ae_walk : ∀ (c r : Tree) (rs : List Tree) (H : Tree),
    aeStar aeStep aePH aePN (aeWS rs H (fork c r)) (aeWS rs (aeTl c H) (fork leaf r))
  | leaf, _, _, _ => .refl _
  | stem c, r, rs, H => by
    have h1 := ae_step_D rs H (stem c) r (by simp)
    have h2 := ae_step_S (r :: rs) (fork aeDit H) c
    exact .step h1 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.step h2 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩
      (ae_walk c r rs (fork aeSit (fork aeDit H))))
  | fork p X, r, rs, H => by
    have h1 := ae_step_D rs H (fork p X) r (by simp)
    have h2 := ae_walk p X (r :: rs) (fork aeDit H)
    have h3 := ae_step_U (r :: rs) (aeTl p (fork aeDit H)) X
    refine .step h1 ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (h2.trans (.step h3 ⟨_, _, rfl⟩ ?_
      (ae_walk X r rs (fork aeUit (aeTl p (fork aeDit H))))))
    exact ⟨_, _, rfl⟩

/-! ## Serialising a tree, and assoc -/

/-- `((v, X), M) ↦ (X, aeHist v M)`. -/
def aeSer : Prog :=
  .seq (.on idP (aePush aeE)) (.seq (aePush (aeNum 1))
    (.seq (aeLoop aePH aePN aeStep) (aePop (aeNum 0))))

/-- The history of `v` on top of `M`. -/
def aeHist (v M : Tree) : Tree := fork aeUit (aeTl v (fork aeE M))

/-- **Taking a tree apart.** The history depends on `v` and `M` only. -/
theorem ae_ser (v X M : Tree) : aeRun aeSer (fork (fork v X) M) (fork X (aeHist v M)) := by
  have hw := ae_walk v X [] (fork aeE M)
  have hu := ae_step_U [] (aeTl v (fork aeE M)) X
  have hit : aeIt aeStep aePH aePN (aeWS [] (fork aeE M) (fork v X))
      (fork (aeNum 0) (fork X (aeHist v M))) := hw.it (.done hu ⟨leaf, rfl⟩)
  exact .seq (.onF (ae_id _) (ae_push _ _)) (.seq (ae_push _ _)
    (.seq (ae_loop ⟨leaf, rfl⟩ hit) (ae_pop _ _)))

/-- **`assoc` without `assoc`.** Take `v` apart into a history on top of `w`, then
build it there with the reversed program. -/
def aeAssoc : Prog :=
  .seq (.on (.atom .swap) idP) (.seq aeSer (.seq (.on idP (.atom .unit))
    (.seq (.on idP aeSer.rev) (.on idP (.on aeUnpack idP)))))

/-- **Re-association**, on all trees, in the fragment without `assoc` and
`assocInv`. -/
theorem ae_assoc (u v w : Tree) : aeRun aeAssoc (fork (fork u v) w) (fork u (fork v w)) :=
  .seq (.onF (.swap _ _ rfl) (ae_id _)) (.seq (ae_ser v u w) (.seq (.onF (ae_id _) (.unit _ rfl))
    (.seq (.onF (ae_id _) (aeRun_rev (ae_ser v leaf w)))
      (.onF (ae_id _) (.onF (ae_unpack v) (ae_id w))))))

theorem aeAssoc_allowed : aeAssoc.allowed aeOk = true := by decide

/-- `aeAssoc` gives exactly the output of `assoc` on its inputs. -/
theorem ae_assoc_iff (u v w y : Tree) :
    aeRun aeAssoc (fork (fork u v) w) y ↔ y = fork u (fork v w) :=
  ⟨fun h => Run.det h (ae_assoc u v w), fun h => h ▸ ae_assoc u v w⟩

/-- **`assoc` is not necessary once `eval` is present.** In the fragment with every
atom except `assoc` and `assocInv` (so with `eval`, and with every constructor),
`aeAssoc` computes `((u, v), w) ↦ (u, (v, w))` on all trees. Without `eval` no
program of that fragment does (`asc_necessary`). -/
theorem ae_assoc_not_necessary :
    aeAssoc.allowed aeOk = true ∧
      ∀ u v w, aeRun aeAssoc (fork (fork u v) w) (fork u (fork v w)) :=
  ⟨aeAssoc_allowed, ae_assoc⟩

/-- In the fragment without `assoc` and `assocInv`, `eval` is what makes
re-association possible: no eval-free program of the fragment computes it. -/
theorem ae_eval_necessary (P : Prog) :
    ¬ ∀ u v w, Run (fun a => aeOk a && a != .eval) P (fork (fork u v) w) (fork u (fork v w)) :=
  asc_necessary rfl rfl rfl P

/-! ## Exactly `assoc`, and a compiler

`aeAssocX` first checks with two swaps that its input is a fork, so it has exactly
the runs of `assoc`. Replacing every `assoc` by `aeAssocX` and every `assocInv` by
its reversal turns an eval-free program into one without `assoc` and `assocInv`
with exactly the same runs. -/

/-- `aeAssoc` behind a check that the input is a fork. -/
def aeAssocX : Prog := .seq (.seq (.atom .swap) (.atom .swap)) aeAssoc

theorem aeAssocX_allowed : aeAssocX.allowed aeOk = true := by decide

theorem ae_assocX_iff (x y : Tree) : aeRun aeAssocX x y ↔ Run all (.atom .assoc) x y := by
  constructor
  · intro h
    cases h with
    | seq h1 h2 =>
      cases h1 with
      | seq g1 g2 =>
        cases g1 with
        | swap a w _ =>
          cases g2 with
          | swap _ _ _ =>
            have ha : ∃ u v, a = fork u v := by
              cases h2 with
              | seq k1 _ =>
                cases k1 with | onF k _ => cases k with | swap u v _ => exact ⟨u, v, rfl⟩
            obtain ⟨u, v, rfl⟩ := ha
            rw [Run.det h2 (ae_assoc u v w)]
            exact .assoc _ _ _ rfl
  · intro h
    cases h with
    | assoc u v w _ => exact .seq (.seq (.swap _ _ rfl) (.swap _ _ rfl)) (ae_assoc u v w)

/-- Replace `assoc` and `assocInv` by programs without them. -/
def aeCompile : Prog → Prog
  | .atom .assoc => aeAssocX
  | .atom .assocInv => aeAssocX.rev
  | .atom a => .atom a
  | .seq a b => .seq (aeCompile a) (aeCompile b)
  | .tri a b c => .tri (aeCompile a) (aeCompile b) (aeCompile c)
  | .on a b => .on (aeCompile a) (aeCompile b)
  | .loop d a => .loop d (aeCompile a)

theorem aeCompile_allowed : ∀ P : Prog, (aeCompile P).allowed aeOk = true
  | .atom a => by
    cases a with
    | assoc => exact aeAssocX_allowed
    | assocInv => rw [aeCompile, allowed_rev aeOk_rev]; exact aeAssocX_allowed
    | _ => rfl
  | .seq a b => by simp [aeCompile, Prog.allowed, aeCompile_allowed a, aeCompile_allowed b]
  | .tri a b c => by
    simp [aeCompile, Prog.allowed, aeCompile_allowed a, aeCompile_allowed b, aeCompile_allowed c]
  | .on a b => by simp [aeCompile, Prog.allowed, aeCompile_allowed a, aeCompile_allowed b]
  | .loop _ a => by simp [aeCompile, Prog.allowed, aeCompile_allowed a]

private theorem ae_atom_iff (a : Atom) (ha : a ≠ .assoc) (ha' : a ≠ .assocInv)
    (he : a ≠ .eval) (x y : Tree) : aeRun (.atom a) x y ↔ Run all (.atom a) x y := by
  constructor
  · exact fun h => h.mono fun _ _ => rfl
  · intro h
    cases h with
    | swap u v _ => exact .swap u v rfl
    | assoc => exact absurd rfl ha
    | assocInv => exact absurd rfl ha'
    | stem _ _ => exact .stem _ rfl
    | stemInv _ _ => exact .stemInv _ rfl
    | unit _ _ => exact .unit _ rfl
    | unitInv _ _ => exact .unitInv _ rfl
    | eval => exact absurd rfl he

/-- **The compiler is exact** on eval-free programs: `aeCompile P` has no `assoc`
or `assocInv` and has exactly the runs of `P` in the full calculus. -/
theorem aeCompile_iff : ∀ P : Prog, P.allowed okNoEval = true → ∀ x y : Tree,
    aeRun (aeCompile P) x y ↔ Run all P x y
  | .atom a, hP, x, y => by
    cases a with
    | assoc => exact ae_assocX_iff x y
    | assocInv =>
      show Run aeOk aeAssocX.rev x y ↔ Run all (Prog.atom .assoc).rev x y
      rw [run_rev_iff aeOk_rev, run_rev_iff all_rev]
      exact ae_assocX_iff y x
    | eval => simp [Prog.allowed, okNoEval] at hP
    | swap => exact ae_atom_iff _ (by decide) (by decide) (by decide) x y
    | stem => exact ae_atom_iff _ (by decide) (by decide) (by decide) x y
    | stemInv => exact ae_atom_iff _ (by decide) (by decide) (by decide) x y
    | unit => exact ae_atom_iff _ (by decide) (by decide) (by decide) x y
    | unitInv => exact ae_atom_iff _ (by decide) (by decide) (by decide) x y
  | .seq a b, hP, x, y => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP
    have ha := aeCompile_iff a hP.1
    have hb := aeCompile_iff b hP.2
    constructor
    · intro h
      cases h with | seq h1 h2 => exact .seq ((ha _ _).1 h1) ((hb _ _).1 h2)
    · intro h
      cases h with | seq h1 h2 => exact .seq ((ha _ _).2 h1) ((hb _ _).2 h2)
  | .tri a b c, hP, x, y => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP
    have ha := aeCompile_iff a hP.1.1
    have hb := aeCompile_iff b hP.1.2
    have hc := aeCompile_iff c hP.2
    constructor
    · intro h
      cases h with
      | triL h => exact .triL ((ha _ _).1 h)
      | triS h => exact .triS ((hb _ _).1 h)
      | triF h => exact .triF ((hc _ _).1 h)
    · intro h
      cases h with
      | triL h => exact .triL ((ha _ _).2 h)
      | triS h => exact .triS ((hb _ _).2 h)
      | triF h => exact .triF ((hc _ _).2 h)
  | .on a b, hP, x, y => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP
    have ha := aeCompile_iff a hP.1
    have hb := aeCompile_iff b hP.2
    constructor
    · intro h
      cases h with
      | onL => exact .onL
      | onS h => exact .onS ((ha _ _).1 h)
      | onF h h' => exact .onF ((ha _ _).1 h) ((hb _ _).1 h')
    · intro h
      cases h with
      | onL => exact .onL
      | onS h => exact .onS ((ha _ _).2 h)
      | onF h h' => exact .onF ((ha _ _).2 h) ((hb _ _).2 h')
  | .loop d a, hP, x, y => by
    have e : Run aeOk (aeCompile a) = Run all a :=
      funext fun u => funext fun v => propext (aeCompile_iff a hP u v)
    constructor
    · intro h
      cases h with
      | loop hx hi =>
        have hc := iter_iff_chain.1 hi
        rw [e] at hc
        exact .loop hx (iter_iff_chain.2 hc)
    · intro h
      cases h with
      | loop hx hi =>
        have hc := iter_iff_chain.1 hi
        rw [← e] at hc
        exact .loop hx (iter_iff_chain.2 hc)

/-- **`assoc` and `assocInv` are definable from `eval`.** For every eval-free
program `P`, `aeCompile P` is in the fragment without `assoc` and `assocInv` and
has exactly the runs of `P`. -/
theorem ae_assoc_definable (P : Prog) (hP : P.allowed okNoEval = true) :
    (aeCompile P).allowed aeOk = true ∧ ∀ x y, aeRun (aeCompile P) x y ↔ Run all P x y :=
  ⟨aeCompile_allowed P, aeCompile_iff P hP⟩

/-- **Universality without `assoc` and `assocInv`.** If a reversible Turing machine
in standard form computes `f` on codes of trees, `aeCompile (tapeProg M)` computes
`f` exactly in the fragment without `assoc` and `assocInv`. -/
theorem ae_universal (M : Rtm) (hM : M.WF) (f : Tree → Option Tree) (hf : M.Computes f) :
    (aeCompile (tapeProg M)).allowed aeOk = true ∧
      ∀ t y, aeRun (aeCompile (tapeProg M)) t y ↔ f t = some y :=
  ⟨aeCompile_allowed _, fun t y =>
    (aeCompile_iff _ (allowed_tapeProg M) t y).trans (tape_universal (ok := all) M hM f hf t y)⟩

end RevCore
end TreeCalculus

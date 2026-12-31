/-
# Reversible tree calculus: what is lost, and a history that keeps it

In this repo's convention the S rule is `△ (△ x) y z → x z (y z)`, K is
`△ △ y z → y`, and triage `△ (△ w x) y` keeps one of `w`, `x`, `y` according to
the shape of its argument. This module checks the picture "information is lost
only by erasure" against the rules, the evaluator `Eval` and disp's evaluator
`EvalD`/`EvalDisp`, counts what is erased, and gives a Bennett-style history
that makes evaluation injective.

**The rules (application terms `Tm`).** As a root rewrite the S rule is
injective (`s_root_inj`, `root_s_inj`); K and each triage case are not
(`root_k_collision`, `root_triage_collision`). In context the S rule is not
injective either: the position of the redex is lost (`sStep_not_inj`).

**The evaluator.** `Eval` is not injective in the argument for a fixed
program, through K (`eval_k_collision`) and through triage alone
(`eval_triage_collision`, `eval_not_inj_fixed_head`). In the erasure-free
fragment `EvalSO` (leaf, stem and S rules only) the argument is a proper
subtree of the result (`EvalSO.arg_below`), but the map `(program, argument) ↦
result` is still not injective (`evalSO_joint_collision`: `S △ △` on `z` and
`△ z` on `△ z` both give `△ z (△ z)`). The fragment does not terminate:
`divA divA`, with `divA` a 14-node tree, diverges using only leaf, stem and S
steps, and has no result in `Eval` or `EvalD` (`divA_diverges`).

**Counting erasures (disp's evaluator).** `EvalT a b r t` is `EvalD` with a
trace `t` recording, per rule, what it erased (K: the argument; triage: the two
branches not taken; the K-discard `sk`: the unevaluated application `y z`) and
the argument copied at each S step. From the trace: disp's count `dcount`
(`EvalT.evalDisp`: the run is `EvalDisp` at that count), erasures, erased volume,
copies, copied volume and the closure nodes consumed. `EvalE a b r n e v` is
disp's evaluation with count `n`, `e` erasures and erased volume `v`.

**A history.** `EvalH a b r h` keeps the trace minus the copied arguments (and,
for `sk`, minus the argument, which the first branch's history recovers).
`unrun h r` recomputes `(a, b)` by structural recursion on `h` (`EvalT.unrun`).

* `Root`, `sRedex`, `s_root_inj`, `root_s_inj`   the S rule is injective at the root
* `root_k_collision`, `root_triage_collision`   K and triage are not
* `SStep`, `sStep_not_inj`         in context, S steps are not injective (positions are lost)
* `eval_k_collision`, `triColl`, `eval_triage_collision`, `eval_not_inj_fixed_head`
                                   evaluation collides for a fixed program, through K or triage alone
* `EvalSO`, `EvalSO.eval`, `Below`, `EvalSO.arg_below`   the erasure-free fragment keeps its argument
* `evalSO_joint_collision`         but two erasure-free runs can meet
* `DivStep`, `DivSO`, `DivSO.no_eval`, `DivSO.no_evalD`, `zS`, `InZ`, `divA`, `divA_diverges`
                                   **the erasure-free fragment does not terminate**
* `Trace`, `EvalT`, `EvalT.evalD`, `evalD_trace`, `EvalT.det`   disp's evaluation with its trace
* `Trace.dcount`, `rules`, `erasures`, `evol`, `copies`, `cvol`, `burn`   the counts
* `EvalT.evalDisp`, `EvalE`, `evalE_iff`, `EvalE.det`   the trace carries disp's count exactly
* `Trace.erasures_le`              **erasures ≤ 2 · disp's count**, attained (triage)
* `Trace.erasures_le_evol`, `Trace.copies_le`, `Trace.dcount_le_rules`, `Trace.rules_le`
                                   erasures ≤ erased volume; copies ≤ count ≤ rules ≤ 3 · count + 1
* `EvalT.ledger`                   **|a| + |b| + copied volume = |r| + erased volume + consumed nodes**
* `EvalT.evalSO`, `EvalSO.trace`, `EvalT.erasure_free`   **erasure-free runs are the S-only runs;
                                   there count = copies and |r| + 2 · count = |a| + |b| + copied volume**
* `EvalT.copy_free`                copy-free runs: rules ≤ |a| + |b| + 1 and |r| + erased volume ≤ |a| + |b|
* `Trace.linear`                   a run with neither copies nor erasures is a single build
* `Hist`, `Trace.hist`, `Trace.hvol`, `Hist.size`, `EvalH`, `evalH_iff`   the history
* `unrun`, `EvalT.unrun`, `EvalH.inj`, `EvalH.det`   **`(a, b) ↦ (r, h)` is injective, with an
                                   explicit inverse**
* `Trace.hist_size`, `Trace.hvol_le`, `EvalT.hist_size`   **|h| = rules + kept volume, and
                                   n ≤ |h| ≤ 3 n + 1 + erased volume for disp's count n**
* `hist_needs_rules`               the rule record cannot be dropped: two erasure-free runs with
                                   distinct inputs meet

Not proved here. Whether a *fixed* program is injective on the erasure-free
fragment (`EvalSO a b r → EvalSO a b' r → b = b'`) is open: an exhaustive
search outside Lean (programs of at most 12 nodes, arguments of at most 7,
runs of at most 200 rule applications) found no counterexample, and the
obvious inductions fail because the joint map is not injective. The same is
open for a fixed argument (searched: programs of at most 10 nodes, arguments
of at most 6). So "the collisions of a fixed program come from erasure"
is proved only in the weak form that the erased material plus the rule record
determines the input (`EvalH.inj`); the rule record cannot be dropped
(`hist_needs_rules`), and I do not know whether, for a fixed program, the
erased material alone suffices. The history is for disp's evaluator `EvalD`
(with the K-discard); for `Eval` the same construction works without `sk` but
is not stated. Nothing here is about reduction in context beyond
`sStep_not_inj`, and nothing about the memo. The size bound counts tree nodes
and history nodes, not bits.
-/
import TreeCalculus.Disp

namespace TreeCalculus
namespace Tree
namespace Rev
open Tm

/-! ## Milestone 1: the rules as root rewrites on application terms -/

section Root
variable {α : Type u}

/-- One contraction at the root of an application term, one clause per rule
(the redex shapes of `Tm.Par`). -/
inductive Root : Tm α → Tm α → Prop where
  | k (y z : Tm α) : Root (L ∙ L ∙ y ∙ z) y
  | s (x y z : Tm α) : Root (L ∙ (L ∙ x) ∙ y ∙ z) (x ∙ z ∙ (y ∙ z))
  | tl (w x y : Tm α) : Root (L ∙ (L ∙ w ∙ x) ∙ y ∙ L) w
  | ts (w x y u : Tm α) : Root (L ∙ (L ∙ w ∙ x) ∙ y ∙ (L ∙ u)) (x ∙ u)
  | tf (w x y u v : Tm α) : Root (L ∙ (L ∙ w ∙ x) ∙ y ∙ (L ∙ u ∙ v)) (y ∙ u ∙ v)

/-- A root contraction is a parallel step of the development. -/
theorem Root.par {t t' : Tm α} (h : Root t t') : Par t t' := by
  cases h with
  | k y z => exact .k _ (Par.refl _)
  | s x y z => exact .s (Par.refl _) (Par.refl _) (Par.refl _)
  | tl w x y => exact .tl _ _ (Par.refl _)
  | ts w x y u => exact .ts _ _ (Par.refl _) (Par.refl _)
  | tf w x y u v => exact .tf _ _ (Par.refl _) (Par.refl _) (Par.refl _)

/-- The S redex with branches `x`, `y` and argument `z`. -/
def sRedex (x y z : Tm α) : Tm α := L ∙ (L ∙ x) ∙ y ∙ z

/-- **The S rule loses nothing.** Two S redexes with the same contractum are
the same redex: `(x, y, z) ↦ x z (y z)` is injective. -/
theorem s_root_inj {x y z x' y' z' : Tm α}
    (h : x ∙ z ∙ (y ∙ z) = x' ∙ z' ∙ (y' ∙ z')) : x = x' ∧ y = y' ∧ z = z' := by
  simp only [Tm.A.injEq] at h
  exact ⟨h.1.1, h.2.1, h.1.2⟩

/-- The same, read through `Root`: two root contractions of S redexes with a
common contractum start from the same term. -/
theorem root_s_inj {x y z x' y' z' r : Tm α} (h : Root (sRedex x y z) r)
    (h' : Root (sRedex x' y' z') r) : sRedex x y z = sRedex x' y' z' := by
  unfold sRedex at h h'
  cases h
  cases h'
  rfl

/-- **K erases.** Two distinct K redexes contract to the same term. -/
theorem root_k_collision :
    (L ∙ L ∙ L ∙ L : Tm α) ≠ L ∙ L ∙ L ∙ (L ∙ L) ∧
      Root (L ∙ L ∙ L ∙ L : Tm α) L ∧ Root (L ∙ L ∙ L ∙ (L ∙ L) : Tm α) L :=
  ⟨by simp, .k _ _, .k _ _⟩

/-- **Triage erases**, in each of its three cases: the two dropped branches can
be changed without changing the contractum. -/
theorem root_triage_collision :
    ((L ∙ (L ∙ L ∙ L) ∙ L ∙ L : Tm α) ≠ L ∙ (L ∙ L ∙ (L ∙ L)) ∙ L ∙ L ∧
      Root (L ∙ (L ∙ L ∙ L) ∙ L ∙ L : Tm α) L ∧ Root (L ∙ (L ∙ L ∙ (L ∙ L)) ∙ L ∙ L : Tm α) L)
    ∧ ((L ∙ (L ∙ L ∙ L) ∙ L ∙ (L ∙ L) : Tm α) ≠ L ∙ (L ∙ (L ∙ L) ∙ L) ∙ L ∙ (L ∙ L) ∧
      Root (L ∙ (L ∙ L ∙ L) ∙ L ∙ (L ∙ L) : Tm α) (L ∙ L) ∧
      Root (L ∙ (L ∙ (L ∙ L) ∙ L) ∙ L ∙ (L ∙ L) : Tm α) (L ∙ L))
    ∧ ((L ∙ (L ∙ L ∙ L) ∙ L ∙ (L ∙ L ∙ L) : Tm α) ≠ L ∙ (L ∙ (L ∙ L) ∙ L) ∙ L ∙ (L ∙ L ∙ L) ∧
      Root (L ∙ (L ∙ L ∙ L) ∙ L ∙ (L ∙ L ∙ L) : Tm α) (L ∙ L ∙ L) ∧
      Root (L ∙ (L ∙ (L ∙ L) ∙ L) ∙ L ∙ (L ∙ L ∙ L) : Tm α) (L ∙ L ∙ L)) :=
  ⟨⟨by simp, .tl _ _ _, .tl _ _ _⟩, ⟨by simp, .ts _ _ _ _, .ts _ _ _ _⟩,
    ⟨by simp, .tf _ _ _ _ _, .tf _ _ _ _ _⟩⟩

/-- One S contraction anywhere in a term. -/
inductive SStep : Tm α → Tm α → Prop where
  | root (x y z : Tm α) : SStep (sRedex x y z) (x ∙ z ∙ (y ∙ z))
  | appL {f f' : Tm α} (a : Tm α) : SStep f f' → SStep (f ∙ a) (f' ∙ a)
  | appR (f : Tm α) {a a' : Tm α} : SStep a a' → SStep (f ∙ a) (f ∙ a')

/-- **In context the S rule is not injective**: the contractum does not say
where the contracted redex was. With `c = L L (L L)`, the contractum of the S
redex `△ (△ △) △ △`, both `(S-redex) c` and `c (S-redex)` step to `c c`. A
reversible version of reduction in context has to record the position. -/
theorem sStep_not_inj :
    let c : Tm α := L ∙ L ∙ (L ∙ L)
    sRedex L L L ∙ c ≠ c ∙ sRedex L L L ∧
      SStep (sRedex L L L ∙ c) (c ∙ c) ∧ SStep (c ∙ sRedex L L L) (c ∙ c) := by
  refine ⟨by simp [sRedex], .appL _ (.root L L L), .appR _ (.root L L L)⟩

end Root

/-! ## Milestone 1: evaluation is not injective, even for a fixed program -/

/-- With the K closure `△ △ △` fixed, the arguments `△` and `△ △` give the same
result. -/
theorem eval_k_collision : Eval (fork leaf leaf) leaf leaf ∧ Eval (fork leaf leaf) (stem leaf) leaf :=
  ⟨.k _ _, .k _ _⟩

/-- The triage program used for the collision without K: on a leaf it answers
`△ △`, on `△ u` it answers `△ u`. -/
def triColl : Tree := fork (fork (stem leaf) leaf) leaf

/-- **A collision through triage alone.** `triColl` sends the distinct
arguments `△` and `△ △` to `△ △`, with no K step: the leaf case drops the
branches `△` and `△`, the stem case drops `△ △` and `△`. -/
theorem eval_triage_collision : Eval triColl leaf (stem leaf) ∧ Eval triColl (stem leaf) (stem leaf) :=
  ⟨.tleaf _ _ _, .tstem (.leaf _)⟩

/-- **Evaluation is not injective in the argument for a fixed program.** -/
theorem eval_not_inj_fixed_head : ∃ a b b' r, b ≠ b' ∧ Eval a b r ∧ Eval a b' r :=
  ⟨triColl, leaf, stem leaf, stem leaf, by simp, eval_triage_collision⟩

/-! ## The erasure-free fragment: leaf, stem and S only -/

/-- Evaluation by the leaf, stem and S rules alone. -/
inductive EvalSO : Tree → Tree → Tree → Prop where
  | leaf (z) : EvalSO leaf z (stem z)
  | stem (u z) : EvalSO (stem u) z (fork u z)
  | s {x y z xz yz r} :
      EvalSO x z xz → EvalSO y z yz → EvalSO xz yz r → EvalSO (fork (stem x) y) z r

theorem EvalSO.eval {a b r : Tree} (h : EvalSO a b r) : Eval a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | s _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3

/-- A head of the fragment is never a K closure. -/
theorem EvalSO.not_k {a b r : Tree} (h : EvalSO a b r) (w : Tree) : a ≠ fork Tree.leaf w := by
  cases h <;> simp

/-- `t` is a proper subtree of `s`. -/
inductive Below : Tree → Tree → Prop where
  | stem (t) : Below t (stem t)
  | forkL (t s) : Below t (fork t s)
  | forkR (t s) : Below s (fork t s)
  | trans {a b c} : Below a b → Below b c → Below a c

theorem Below.size_lt {a b : Tree} (h : Below a b) : size a < size b := by
  induction h with
  | stem t => simp [size]
  | forkL t s => simp [size]; omega
  | forkR t s => simp [size]; omega
  | trans _ _ ih1 ih2 => omega

/-- **Without erasure the argument survives**: in an erasure-free run the
argument is a proper subtree of the result. -/
theorem EvalSO.arg_below {a b r : Tree} (h : EvalSO a b r) : Below b r := by
  induction h with
  | leaf z => exact .stem z
  | stem u z => exact .forkR u z
  | s _ _ _ _ ih2 ih3 => exact .trans ih2 ih3

/-- **But two erasure-free runs can still meet**: `S △ △` applied to `z` and
`△ z` applied to `△ z` both give `△ z (△ z)`. Copying and building commute
with nothing recorded, so the pair `(program, argument)` is not determined by
the result even without erasure. -/
theorem evalSO_joint_collision (z : Tree) :
    fork (stem leaf) leaf ≠ stem z ∧
      EvalSO (fork (stem leaf) leaf) z (fork z (stem z)) ∧ EvalSO (stem z) (stem z) (fork z (stem z)) :=
  ⟨by simp, .s (.leaf z) (.leaf z) (.stem z (stem z)), .stem z (stem z)⟩


/-! ### The erasure-free fragment does not terminate -/

/-- One step of an erasure-free divergence: the head is an S closure, and
either its first branch diverges, or the first branch finishes erasure-free,
not on a K closure, and then either the second branch diverges or it finishes
erasure-free and the combination diverges. -/
def DivStep (P : Tree → Tree → Prop) : Tree → Tree → Prop
  | fork (stem x) y, z =>
    P x z ∨ ∃ xz, EvalSO x z xz ∧ (∀ w, xz ≠ fork leaf w) ∧
      (P y z ∨ ∃ yz, EvalSO y z yz ∧ P xz yz)
  | _, _ => False

/-- `a b` diverges using the leaf, stem and S rules only: some set of
applications containing `(a, b)` is closed under `DivStep`. -/
def DivSO (a b : Tree) : Prop :=
  ∃ P : Tree → Tree → Prop, P a b ∧ ∀ a b, P a b → DivStep P a b

/-- An erasure-free divergence has no result in `Eval`. -/
theorem DivSO.no_eval {a b : Tree} (h : DivSO a b) : ¬ ∃ r, Eval a b r := by
  obtain ⟨P, hab, hcl⟩ := h
  rintro ⟨r, hr⟩
  suffices ∀ a b r, Eval a b r → P a b → False from this a b r hr hab
  intro a b r hr
  induction hr with
  | leaf z => intro hp; exact hcl _ _ hp
  | stem u z => intro hp; exact hcl _ _ hp
  | k y z => intro hp; exact hcl _ _ hp
  | tleaf w x y => intro hp; exact hcl _ _ hp
  | tstem _ _ => intro hp; exact hcl _ _ hp
  | tfork _ _ _ _ => intro hp; exact hcl _ _ hp
  | s h1 h2 h3 ih1 ih2 ih3 =>
    intro hp
    rcases hcl _ _ hp with hx | ⟨xz', hx, _, hy | ⟨yz', hy, hc⟩⟩
    · exact ih1 hx
    · cases Eval.det hx.eval h1
      exact ih2 hy
    · cases Eval.det hx.eval h1
      cases Eval.det hy.eval h2
      exact ih3 hc

/-- An erasure-free divergence has no result in disp's evaluator either: the
K-discard never applies, since the first branch never answers a K closure. -/
theorem DivSO.no_evalD {a b : Tree} (h : DivSO a b) : ¬ ∃ r, EvalD a b r := by
  obtain ⟨P, hab, hcl⟩ := h
  rintro ⟨r, hr⟩
  suffices ∀ a b r, EvalD a b r → P a b → False from this a b r hr hab
  intro a b r hr
  induction hr with
  | leaf z => intro hp; exact hcl _ _ hp
  | stem u z => intro hp; exact hcl _ _ hp
  | k y z => intro hp; exact hcl _ _ hp
  | tleaf w x y => intro hp; exact hcl _ _ hp
  | tstem _ _ => intro hp; exact hcl _ _ hp
  | tfork _ _ _ _ => intro hp; exact hcl _ _ hp
  | sk h1 ih1 =>
    intro hp
    rcases hcl _ _ hp with hx | ⟨xz', hx, hnk, _⟩
    · exact ih1 hx
    · exact hnk _ (EvalD.det hx.eval.evalD h1)
  | s h1 _ h2 h3 ih1 ih2 ih3 =>
    intro hp
    rcases hcl _ _ hp with hx | ⟨xz', hx, _, hy | ⟨yz', hy, hc⟩⟩
    · exact ih1 hx
    · cases EvalD.det hx.eval.evalD h1
      exact ih2 hy
    · cases EvalD.det hx.eval.evalD h1
      cases EvalD.det hy.eval.evalD h2
      exact ih3 hc

/-- Five stems over a leaf. -/
def zS : Tree := stem (stem (stem (stem (stem leaf))))

/-- The family `stem zS`, `fork zS (stem zS)`, `fork zS (fork zS (stem zS))`, ... -/
inductive InZ : Tree → Prop where
  | base : InZ (stem zS)
  | next {d : Tree} : InZ d → InZ (fork zS d)

/-- The self-applied program: `divA = △ zS (△ zS)`, 14 nodes. -/
def divA : Tree := fork zS (stem zS)

/-- **The erasure-free fragment does not terminate.** `divA divA` diverges
using only the leaf, stem and S rules (no K, triage or K-discard step is ever
reached), and has no result in `Eval` or in disp's `EvalD`. The invariant:
for `d`, `c` in the family `InZ`, the run of `(△ zS d) (△ zS c)` needs the run
of `d (△ zS c)`, and, when `d = △ zS`, the run of `(△ zS c) (△ zS (△ zS c))`,
which is again of the same form. -/
theorem divA_diverges :
    DivSO divA divA ∧ (¬ ∃ r, Eval divA divA r) ∧ ¬ ∃ r, EvalD divA divA r := by
  have hd : DivSO divA divA := by
    refine ⟨fun a b => (∃ d c, a = fork zS d ∧ InZ d ∧ b = fork zS c ∧ InZ c) ∨
        (∃ c, InZ c ∧ a = fork (stem (stem (stem leaf))) (fork zS c) ∧ b = fork zS (fork zS c)),
      Or.inl ⟨_, _, rfl, .base, rfl, .base⟩, ?_⟩
    rintro a b (⟨d, c, rfl, hd, rfl, hc⟩ | ⟨c, hc, rfl, rfl⟩)
    · refine Or.inr ⟨_, .stem _ _, by simp, ?_⟩
      cases hd with
      | base =>
        refine Or.inr ⟨_, .stem _ _, Or.inr ⟨c, hc, rfl, rfl⟩⟩
      | next hd' =>
        exact Or.inl (Or.inl ⟨_, _, rfl, hd', rfl, hc⟩)
    · refine Or.inr ⟨_, .stem _ _, by simp, Or.inl (Or.inl ⟨_, _, rfl, hc, rfl, .next hc⟩)⟩
  exact ⟨hd, hd.no_eval, hd.no_evalD⟩

/-! ## Milestone 2: counting erasures in disp's evaluator -/

/-- The full record of a run of disp's evaluator `EvalD`: one node per rule,
holding what the rule dropped (K: the argument; triage: the two branches not
taken; the K-discard `sk`: the unevaluated application `y z`) and, at an S
step, the copied argument. -/
inductive Trace where
  | leaf
  | stem
  | k (z : Tree)
  | s (z : Tree) (t1 t2 t3 : Trace)
  | sk (y z : Tree) (t1 : Trace)
  | tl (x y : Tree)
  | ts (w y : Tree) (t1 : Trace)
  | tf (w x : Tree) (t1 t2 : Trace)
  deriving DecidableEq, Repr

/-- disp's evaluator `EvalD` with its trace. -/
inductive EvalT : Tree → Tree → Tree → Trace → Prop where
  | leaf (z) : EvalT leaf z (stem z) .leaf
  | stem (u z) : EvalT (stem u) z (fork u z) .stem
  | k (y z) : EvalT (fork leaf y) z y (.k z)
  | sk {x y z w t1} : EvalT x z (fork leaf w) t1 → EvalT (fork (stem x) y) z w (.sk y z t1)
  | s {x y z xz yz r t1 t2 t3} : EvalT x z xz t1 → (∀ w, xz ≠ fork leaf w) →
      EvalT y z yz t2 → EvalT xz yz r t3 → EvalT (fork (stem x) y) z r (.s z t1 t2 t3)
  | tl (w x y) : EvalT (fork (fork w x) y) leaf w (.tl x y)
  | ts {w x y u r t1} : EvalT x u r t1 → EvalT (fork (fork w x) y) (stem u) r (.ts w y t1)
  | tf {w x y u v yu r t1 t2} : EvalT y u yu t1 → EvalT yu v r t2 →
      EvalT (fork (fork w x) y) (fork u v) r (.tf w x t1 t2)

theorem EvalT.evalD {a b r : Tree} {t : Trace} (h : EvalT a b r t) : EvalD a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | sk _ ih => exact .sk ih
  | s _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tl w x y => exact .tleaf w x y
  | ts _ ih => exact .tstem ih
  | tf _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem evalD_trace {a b r : Tree} (h : EvalD a b r) : ∃ t, EvalT a b r t := by
  induction h with
  | leaf z => exact ⟨_, .leaf z⟩
  | stem u z => exact ⟨_, .stem u z⟩
  | k y z => exact ⟨_, .k y z⟩
  | sk _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .sk h⟩
  | s _ hne _ _ ih1 ih2 ih3 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    obtain ⟨_, h3⟩ := ih3
    exact ⟨_, .s h1 hne h2 h3⟩
  | tleaf w x y => exact ⟨_, .tl w x y⟩
  | tstem _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .ts h⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    exact ⟨_, .tf h1 h2⟩

/-- The trace is determined by the program and the argument. -/
theorem EvalT.det {a b r r' : Tree} {t t' : Trace} (h : EvalT a b r t) (h' : EvalT a b r' t') :
    r = r' ∧ t = t' := by
  induction h generalizing r' t' with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | sk _ ih =>
    cases h' with
    | sk h1 => obtain ⟨e, rfl⟩ := ih h1; cases e; exact ⟨rfl, rfl⟩
    | s h1 hne _ _ => exact absurd (ih h1).1.symm (hne _)
  | s _ hne _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1).1 (hne _)
    | s h1 _ h2 h3 =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      obtain ⟨rfl, rfl⟩ := ih2 h2
      obtain ⟨rfl, rfl⟩ := ih3 h3
      exact ⟨rfl, rfl⟩
  | tl w x y => cases h'; exact ⟨rfl, rfl⟩
  | ts _ ih => cases h' with | ts h1 => obtain ⟨rfl, rfl⟩ := ih h1; exact ⟨rfl, rfl⟩
  | tf _ _ ih1 ih2 =>
    cases h' with
    | tf h1 h2 =>
      obtain ⟨rfl, rfl⟩ := ih1 h1
      obtain ⟨rfl, rfl⟩ := ih2 h2
      exact ⟨rfl, rfl⟩

namespace Trace

/-- Whether the trace is a single K step, that is, the program was written as
a constant `△ △ v` (`EvalT.isK_iff`). -/
def isK : Trace → Bool
  | .k _ => true
  | _ => false

/-- disp's count, read off the trace: one per K, S, K-discard or triage
dispatch, where a branch written as a constant `△ △ v` costs nothing inside
an S step (`Tree.kc`). -/
def dcount : Trace → Nat
  | .leaf | .stem => 0
  | .k _ => 1
  | .s _ t1 t2 t3 => (if t1.isK then 0 else dcount t1) + (if t2.isK then 0 else dcount t2) + dcount t3 + 1
  | .sk _ _ t1 => (if t1.isK then 0 else dcount t1) + 1
  | .tl _ _ => 1
  | .ts _ _ t1 => dcount t1 + 1
  | .tf _ _ t1 t2 => dcount t1 + dcount t2 + 1

/-- The number of rule applications (every rule, leaf and stem included). -/
def rules : Trace → Nat
  | .leaf | .stem | .k _ | .tl _ _ => 1
  | .s _ t1 t2 t3 => rules t1 + rules t2 + rules t3 + 1
  | .sk _ _ t1 => rules t1 + 1
  | .ts _ _ t1 => rules t1 + 1
  | .tf _ _ t1 t2 => rules t1 + rules t2 + 1

/-- The number of erasures: a K step erases one tree, a triage step two, a
K-discard one (the unevaluated application). -/
def erasures : Trace → Nat
  | .leaf | .stem => 0
  | .k _ => 1
  | .s _ t1 t2 t3 => erasures t1 + erasures t2 + erasures t3
  | .sk _ _ t1 => erasures t1 + 1
  | .tl _ _ => 2
  | .ts _ _ t1 => erasures t1 + 2
  | .tf _ _ t1 t2 => erasures t1 + erasures t2 + 2

/-- The erased volume: the total size of what was erased (for a K-discard,
`|y| + |z|`). -/
def evol : Trace → Nat
  | .leaf | .stem => 0
  | .k z => size z
  | .s _ t1 t2 t3 => evol t1 + evol t2 + evol t3
  | .sk y z t1 => evol t1 + size y + size z
  | .tl x y => size x + size y
  | .ts w y t1 => evol t1 + size w + size y
  | .tf w x t1 t2 => evol t1 + evol t2 + size w + size x

/-- The number of copies: one per S step, the K-discard included (it copies
the argument into the application it then drops). -/
def copies : Trace → Nat
  | .leaf | .stem | .k _ | .tl _ _ => 0
  | .s _ t1 t2 t3 => copies t1 + copies t2 + copies t3 + 1
  | .sk _ _ t1 => copies t1 + 1
  | .ts _ _ t1 => copies t1
  | .tf _ _ t1 t2 => copies t1 + copies t2

/-- The copied volume: the size of the argument at each copy. -/
def cvol : Trace → Nat
  | .leaf | .stem | .k _ | .tl _ _ => 0
  | .s z t1 t2 t3 => cvol t1 + cvol t2 + cvol t3 + size z
  | .sk _ z t1 => cvol t1 + size z
  | .ts _ _ t1 => cvol t1
  | .tf _ _ t1 t2 => cvol t1 + cvol t2

/-- The nodes of closures consumed by the rules (the `△ △`, `△ (△ x)` and
`△ (△ w x)` of the redex): 2 for K and S, 4 for a K-discard (the S closure and
the K closure it answers), 3 for triage. -/
def burn : Trace → Nat
  | .leaf | .stem => 0
  | .k _ => 2
  | .s _ t1 t2 t3 => burn t1 + burn t2 + burn t3 + 2
  | .sk _ _ t1 => burn t1 + 4
  | .tl _ _ => 3
  | .ts _ _ t1 => burn t1 + 3
  | .tf _ _ t1 t2 => burn t1 + burn t2 + 3

end Trace

theorem EvalT.isK_iff {a b r : Tree} {t : Trace} (h : EvalT a b r t) : t.isK = isKLit a := by
  cases h <;> rfl

/-- **The trace carries disp's count.** -/
theorem EvalT.evalDisp {a b r : Tree} {t : Trace} (h : EvalT a b r t) : EvalDisp a b r t.dcount := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | @sk x y z w t1 h1 ih =>
    have e := h1.isK_iff
    have := EvalDisp.sk (y := y) ih
    simp only [Trace.dcount, kc, e] at this ⊢
    exact this
  | s h1 hne h2 _ ih1 ih2 ih3 =>
    have e1 := h1.isK_iff
    have e2 := h2.isK_iff
    have := EvalDisp.s ih1 hne ih2 ih3
    simp only [Trace.dcount, kc, e1, e2] at this ⊢
    exact this
  | tl w x y => exact .tleaf w x y
  | ts _ ih => exact .tstem ih
  | tf _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- disp's evaluation with erasure count `e` and erased volume `v`, beside its
step count `n`. -/
def EvalE (a b r : Tree) (n e v : Nat) : Prop :=
  ∃ t, EvalT a b r t ∧ t.dcount = n ∧ t.erasures = e ∧ t.evol = v

/-- `EvalE` is `EvalDisp` with two more determined counts. -/
theorem evalE_iff {a b r : Tree} {n : Nat} : (∃ e v, EvalE a b r n e v) ↔ EvalDisp a b r n := by
  constructor
  · rintro ⟨e, v, t, h, rfl, -, -⟩
    exact h.evalDisp
  · intro h
    obtain ⟨t, ht⟩ := evalD_trace h.evalD
    have := (EvalDisp.det ht.evalDisp h).2
    exact ⟨_, _, t, ht, this, rfl, rfl⟩

theorem EvalE.det {a b r r' : Tree} {n e v n' e' v' : Nat} (h : EvalE a b r n e v)
    (h' : EvalE a b r' n' e' v') : r = r' ∧ n = n' ∧ e = e' ∧ v = v' := by
  obtain ⟨t, ht, rfl, rfl, rfl⟩ := h
  obtain ⟨t', ht', rfl, rfl, rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := ht.det ht'
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem size_pos' (t : Tree) : 1 ≤ size t := by cases t <;> simp [size]

namespace Trace

/-- A branch's share of disp's count inside an S step, bounded through the
bound on the branch itself. -/
theorem kc_share {f : Trace → Nat} {c fK : Nat} (t : Trace) (h : f t ≤ c * t.dcount + fK)
    (hk : ∀ z, f (.k z) ≤ fK) : f t ≤ c * (if t.isK then 0 else t.dcount) + fK := by
  cases t <;> simp [isK] at * <;> first | exact hk _ | omega

/-- **Erasures are at most twice disp's count.** Each counted dispatch erases
at most two trees: triage drops two branches, and an S step may additionally
pay nothing for up to two K steps (`Tree.kc`), each erasing one tree. -/
theorem erasures_le (t : Trace) : t.erasures ≤ 2 * t.dcount := by
  induction t with
  | leaf | stem => simp [erasures, dcount]
  | k z => simp [erasures, dcount]
  | s z t1 t2 t3 ih1 ih2 ih3 =>
    have a1 := kc_share (f := erasures) (c := 2) (fK := 1) t1 (by omega) (fun _ => by simp [erasures])
    have a2 := kc_share (f := erasures) (c := 2) (fK := 1) t2 (by omega) (fun _ => by simp [erasures])
    simp only [erasures, dcount]; omega
  | sk y z t1 ih1 =>
    have a1 := kc_share (f := erasures) (c := 2) (fK := 1) t1 (by omega) (fun _ => by simp [erasures])
    simp only [erasures, dcount]; omega
  | tl x y => simp [erasures, dcount]
  | ts w y t1 ih1 => simp only [erasures, dcount]; omega
  | tf w x t1 t2 ih1 ih2 => simp only [erasures, dcount]; omega

/-- Every erased tree has at least one node. -/
theorem erasures_le_evol (t : Trace) : t.erasures ≤ t.evol := by
  induction t with
  | leaf | stem => simp [erasures, evol]
  | k z => simp [erasures, evol, size_pos']
  | s z t1 t2 t3 ih1 ih2 ih3 => simp only [erasures, evol]; omega
  | sk y z t1 ih1 => have := size_pos' y; simp only [erasures, evol]; omega
  | tl x y => have := size_pos' x; have := size_pos' y; simp only [erasures, evol]; omega
  | ts w y t1 ih1 => have := size_pos' w; have := size_pos' y; simp only [erasures, evol]; omega
  | tf w x t1 t2 ih1 ih2 =>
    have := size_pos' w; have := size_pos' x; simp only [erasures, evol]; omega

/-- **Copies are at most disp's count**: each copy is an S step, and every S
step is counted. -/
theorem copies_le (t : Trace) : t.copies ≤ t.dcount := by
  induction t with
  | leaf | stem | k _ | tl _ _ => simp [copies, dcount]
  | s z t1 t2 t3 ih1 ih2 ih3 =>
    have a1 := kc_share (f := copies) (c := 1) (fK := 0) t1 (by simpa using ih1) (fun _ => by simp [copies])
    have a2 := kc_share (f := copies) (c := 1) (fK := 0) t2 (by simpa using ih2) (fun _ => by simp [copies])
    simp only [copies, dcount]; omega
  | sk y z t1 ih1 =>
    have a1 := kc_share (f := copies) (c := 1) (fK := 0) t1 (by simpa using ih1) (fun _ => by simp [copies])
    simp only [copies, dcount]; omega
  | ts w y t1 ih1 => simp only [copies, dcount]; omega
  | tf w x t1 t2 ih1 ih2 => simp only [copies, dcount]; omega

/-- disp's count never exceeds the number of rule applications. -/
theorem dcount_le_rules (t : Trace) : t.dcount ≤ t.rules := by
  induction t with
  | leaf | stem | k _ | tl _ _ => simp [rules, dcount]
  | s z t1 t2 t3 ih1 ih2 ih3 =>
    simp only [rules, dcount]; split <;> split <;> omega
  | sk y z t1 ih1 => simp only [rules, dcount]; split <;> omega
  | ts w y t1 ih1 => simp only [rules, dcount]; omega
  | tf w x t1 t2 ih1 ih2 => simp only [rules, dcount]; omega

/-- **The free rules are few**: leaf and stem builds and K steps that disp
does not count are leaves of the run, so all rules number at most
`3 n + 1` for disp's count `n`. -/
theorem rules_le (t : Trace) : t.rules ≤ 3 * t.dcount + 1 := by
  induction t with
  | leaf | stem | k _ | tl _ _ => simp [rules, dcount]
  | s z t1 t2 t3 ih1 ih2 ih3 =>
    have a1 := kc_share (f := rules) (c := 3) (fK := 1) t1 (by omega) (fun _ => by simp [rules])
    have a2 := kc_share (f := rules) (c := 3) (fK := 1) t2 (by omega) (fun _ => by simp [rules])
    simp only [rules, dcount]; omega
  | sk y z t1 ih1 =>
    have a1 := kc_share (f := rules) (c := 3) (fK := 1) t1 (by omega) (fun _ => by simp [rules])
    simp only [rules, dcount]; omega
  | ts w y t1 ih1 => simp only [rules, dcount]; omega
  | tf w x t1 t2 ih1 ih2 => simp only [rules, dcount]; omega

end Trace

/-- **The ledger.** In every run, the nodes that go in (program, argument
and the copies made) are the nodes that come out (the result) plus the nodes
erased plus the closure nodes the rules consume. Exact, for every run of
`EvalD`. -/
theorem EvalT.ledger {a b r : Tree} {t : Trace} (h : EvalT a b r t) :
    size a + size b + t.cvol = size r + t.evol + t.burn := by
  induction h with
  | leaf z => simp [size, Trace.cvol, Trace.evol, Trace.burn]; omega
  | stem u z => simp [size, Trace.cvol, Trace.evol, Trace.burn]; omega
  | k y z => simp [size, Trace.cvol, Trace.evol, Trace.burn]; omega
  | sk _ ih => simp only [size, Trace.cvol, Trace.evol, Trace.burn] at ih ⊢; omega
  | s _ _ _ _ ih1 ih2 ih3 => simp only [size, Trace.cvol, Trace.evol, Trace.burn] at ih1 ih2 ih3 ⊢; omega
  | tl w x y => simp [size, Trace.cvol, Trace.evol, Trace.burn]; omega
  | ts _ ih => simp only [size, Trace.cvol, Trace.evol, Trace.burn] at ih ⊢; omega
  | tf _ _ ih1 ih2 => simp only [size, Trace.cvol, Trace.evol, Trace.burn] at ih1 ih2 ⊢; omega

namespace Trace

/-- In a trace without erasure every counted step is a copy, and only S
closures are consumed. -/
theorem erasure_free (t : Trace) (h : t.erasures = 0) :
    t.dcount = t.copies ∧ t.burn = 2 * t.copies ∧ t.evol = 0 := by
  induction t with
  | leaf | stem => simp [dcount, copies, burn, evol]
  | k _ | tl _ _ => simp [erasures] at h
  | sk _ _ _ _ | ts _ _ _ _ | tf _ _ _ _ _ _ => simp [erasures] at h
  | s z t1 t2 t3 ih1 ih2 ih3 =>
    simp only [erasures] at h
    obtain ⟨a1, b1, c1⟩ := ih1 (by omega)
    obtain ⟨a2, b2, c2⟩ := ih2 (by omega)
    obtain ⟨a3, b3, c3⟩ := ih3 (by omega)
    have k1 : t1.isK = false := by cases t1 <;> simp_all [isK, erasures]
    have k2 : t2.isK = false := by cases t2 <;> simp_all [isK, erasures]
    simp only [dcount, copies, burn, evol, k1, k2]; simp; omega

/-- Without copies, the rules applied are at most the closure nodes consumed,
plus one. -/
theorem copy_free (t : Trace) (h : t.copies = 0) : t.cvol = 0 ∧ t.rules ≤ t.burn + 1 := by
  induction t with
  | leaf | stem | k _ | tl _ _ => simp [cvol, rules, burn]
  | s _ _ _ _ _ _ _ | sk _ _ _ _ => simp [copies] at h
  | ts w y t1 ih1 =>
    simp only [copies] at h
    obtain ⟨a1, b1⟩ := ih1 h
    exact ⟨by simp [cvol, a1], by simp only [rules, burn]; omega⟩
  | tf w x t1 t2 ih1 ih2 =>
    simp only [copies] at h
    obtain ⟨a1, b1⟩ := ih1 (by omega)
    obtain ⟨a2, b2⟩ := ih2 (by omega)
    exact ⟨by simp [cvol, a1, a2], by simp only [rules, burn]; omega⟩

/-- Without copies and without erasures, a run is one build. -/
theorem linear (t : Trace) (hc : t.copies = 0) (he : t.erasures = 0) : t = .leaf ∨ t = .stem := by
  cases t <;> simp_all [copies, erasures]

end Trace

/-- **The erasure-free runs are the runs of the leaf, stem and S rules.** -/
theorem EvalT.evalSO {a b r : Tree} {t : Trace} (h : EvalT a b r t) (he : t.erasures = 0) :
    EvalSO a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k _ _ | sk _ _ | tl _ _ _ | ts _ _ | tf _ _ _ _ => simp [Trace.erasures] at he
  | s _ _ _ _ ih1 ih2 ih3 =>
    simp only [Trace.erasures] at he
    exact .s (ih1 (by omega)) (ih2 (by omega)) (ih3 (by omega))

theorem EvalSO.trace {a b r : Tree} (h : EvalSO a b r) : ∃ t, EvalT a b r t ∧ t.erasures = 0 := by
  induction h with
  | leaf z => exact ⟨_, .leaf z, rfl⟩
  | stem u z => exact ⟨_, .stem u z, rfl⟩
  | s _ _ h3 ih1 ih2 ih3 =>
    obtain ⟨t1, h1, e1⟩ := ih1
    obtain ⟨t2, h2, e2⟩ := ih2
    obtain ⟨t3, h3', e3⟩ := ih3
    exact ⟨_, .s h1 (h3.not_k) h2 h3', by simp [Trace.erasures, e1, e2, e3]⟩

/-- **An erasure-free run is an S-only run whose count is its number of
copies**, and its ledger reads: result size plus twice disp's count equals
program size plus argument size plus copied volume. -/
theorem EvalT.erasure_free {a b r : Tree} {t : Trace} (h : EvalT a b r t) (he : t.erasures = 0) :
    EvalSO a b r ∧ t.dcount = t.copies ∧ size r + 2 * t.dcount = size a + size b + t.cvol := by
  obtain ⟨e1, e2, e3⟩ := t.erasure_free he
  have := h.ledger
  exact ⟨h.evalSO he, e1, by omega⟩

/-- **A copy-free run is short and does not grow** (compare
`Tree.affine_linear`, which bounds `EvalC`'s count by `2 (|a| + |b|) + 1`):
all its rule applications number at most `|a| + |b| + 1`, and the result
together with what was erased is no larger than the input. -/
theorem EvalT.copy_free {a b r : Tree} {t : Trace} (h : EvalT a b r t) (hc : t.copies = 0) :
    t.rules ≤ size a + size b + 1 ∧ size r + t.evol ≤ size a + size b := by
  obtain ⟨e1, e2⟩ := t.copy_free hc
  have := h.ledger
  omega

/-! ### Examples: the counts are not vacuous -/

/-- A triage step erases two trees and is counted once: the bound
`erasures ≤ 2 · count` is attained. -/
example : EvalE triColl leaf (stem leaf) 1 2 2 := ⟨_, .tl _ _ _, rfl, rfl, rfl⟩

/-- A K-discard whose first branch is written `△ △ (△ △ △)`: disp counts one
step, and two trees are erased: the argument `z`, by the K step that disp does
not count, and the unevaluated application `△ z`, by the discard. -/
example (z : Tree) :
    EvalE (fork (stem (fork leaf (fork leaf leaf))) leaf) z leaf 1 2 (size z + 1 + size z) :=
  ⟨_, .sk (.k _ _), rfl, rfl, by simp [Trace.evol, size]⟩

/-- An erasure-free run: `S △ △` on `z` is one counted copy; its ledger reads
`(2 |z| + 2) + 2 = 4 + |z| + |z|`, the last `|z|` being the copied volume. -/
example (z : Tree) : EvalE (fork (stem leaf) leaf) z (fork z (stem z)) 1 0 0 :=
  ⟨_, .s (.leaf z) (by simp) (.leaf z) (.stem z (stem z)), rfl, rfl, rfl⟩

/-! ## Milestone 3: a history that makes the run injective -/

/-- A Bennett-style history: which rule was applied at each node of the run,
and what each erasing rule discarded. Nothing is kept from S steps but their
shape; from a K-discard only the unevaluated branch `y` is kept (the argument
is recovered from the first branch). -/
inductive Hist where
  | leaf
  | stem
  | k (z : Tree)
  | s (h1 h2 h3 : Hist)
  | sk (y : Tree) (h1 : Hist)
  | tl (x y : Tree)
  | ts (w y : Tree) (h1 : Hist)
  | tf (w x : Tree) (h1 h2 : Hist)
  deriving DecidableEq, Repr

/-- The history of a trace: forget the copied arguments. -/
def Trace.hist : Trace → Hist
  | .leaf => .leaf
  | .stem => .stem
  | .k z => .k z
  | .s _ t1 t2 t3 => .s t1.hist t2.hist t3.hist
  | .sk y _ t1 => .sk y t1.hist
  | .tl x y => .tl x y
  | .ts w y t1 => .ts w y t1.hist
  | .tf w x t1 t2 => .tf w x t1.hist t2.hist

/-- The volume a trace's history keeps: the erased volume, except that a
K-discard keeps `y` and not `z`. -/
def Trace.hvol : Trace → Nat
  | .leaf | .stem => 0
  | .k z => size z
  | .s _ t1 t2 t3 => hvol t1 + hvol t2 + hvol t3
  | .sk y _ t1 => hvol t1 + size y
  | .tl x y => size x + size y
  | .ts w y t1 => hvol t1 + size w + size y
  | .tf w x t1 t2 => hvol t1 + hvol t2 + size w + size x

/-- The size of a history: one node per rule, plus the trees it keeps. -/
def Hist.size : Hist → Nat
  | .leaf | .stem => 1
  | .k z => Tree.size z + 1
  | .s h1 h2 h3 => size h1 + size h2 + size h3 + 1
  | .sk y h1 => size h1 + Tree.size y + 1
  | .tl x y => Tree.size x + Tree.size y + 1
  | .ts w y h1 => size h1 + Tree.size w + Tree.size y + 1
  | .tf w x h1 h2 => size h1 + size h2 + Tree.size w + Tree.size x + 1

/-- disp's evaluation with its history. -/
def EvalH (a b r : Tree) (h : Hist) : Prop := ∃ t, EvalT a b r t ∧ t.hist = h

theorem evalH_iff {a b r : Tree} : (∃ h, EvalH a b r h) ↔ EvalD a b r :=
  ⟨fun ⟨_, _, ht, _⟩ => ht.evalD, fun hd => let ⟨t, ht⟩ := evalD_trace hd; ⟨_, t, ht, rfl⟩⟩

/-- **Running backwards.** From the result and the history, recover the
program and the argument, by structural recursion on the history. The S case
un-copies: the argument recovered from the two branches must agree. -/
def unrun : Hist → Tree → Option (Tree × Tree)
  | .leaf, stem z => some (leaf, z)
  | .stem, fork u z => some (stem u, z)
  | .k z, y => some (fork leaf y, z)
  | .s h1 h2 h3, r =>
    match unrun h3 r with
    | some (xz, yz) =>
      match unrun h1 xz, unrun h2 yz with
      | some (x, z), some (y, z') => if z = z' then some (fork (stem x) y, z) else none
      | _, _ => none
    | none => none
  | .sk y h1, w =>
    match unrun h1 (fork leaf w) with
    | some (x, z) => some (fork (stem x) y, z)
    | none => none
  | .tl x y, w => some (fork (fork w x) y, leaf)
  | .ts w y h1, r =>
    match unrun h1 r with
    | some (x, u) => some (fork (fork w x) y, stem u)
    | none => none
  | .tf w x h1 h2, r =>
    match unrun h2 r with
    | some (yu, v) =>
      match unrun h1 yu with
      | some (y, u) => some (fork (fork w x) y, fork u v)
      | none => none
    | none => none
  | _, _ => none

theorem EvalT.unrun {a b r : Tree} {t : Trace} (h : EvalT a b r t) : unrun t.hist r = some (a, b) := by
  induction h with
  | leaf z => rfl
  | stem u z => rfl
  | k y z => rfl
  | sk _ ih => simp [Trace.hist, Rev.unrun, ih]
  | s _ _ _ _ ih1 ih2 ih3 => simp [Trace.hist, Rev.unrun, ih1, ih2, ih3]
  | tl w x y => rfl
  | ts _ ih => simp [Trace.hist, Rev.unrun, ih]
  | tf _ _ ih1 ih2 => simp [Trace.hist, Rev.unrun, ih1, ih2]

/-- **The Bennett embedding is injective.** The map `(a, b) ↦ (r, h)` of disp's
evaluator with its history is injective: `unrun h r` returns the input. -/
theorem EvalH.inj {a b a' b' r : Tree} {h : Hist} (H : EvalH a b r h) (H' : EvalH a' b' r h) :
    a = a' ∧ b = b' := by
  obtain ⟨t, ht, rfl⟩ := H
  obtain ⟨t', ht', e⟩ := H'
  have h1 := ht.unrun
  have h2 := ht'.unrun
  rw [e, h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact h2

/-- The history is determined by the input. -/
theorem EvalH.det {a b r r' : Tree} {h h' : Hist} (H : EvalH a b r h) (H' : EvalH a b r' h') :
    r = r' ∧ h = h' := by
  obtain ⟨t, ht, rfl⟩ := H
  obtain ⟨t', ht', rfl⟩ := H'
  obtain ⟨rfl, rfl⟩ := ht.det ht'
  exact ⟨rfl, rfl⟩

theorem Trace.hist_size (t : Trace) : t.hist.size = t.rules + t.hvol := by
  induction t with
  | leaf | stem => rfl
  | k z => simp [hist, Hist.size, rules, hvol]; omega
  | s z t1 t2 t3 ih1 ih2 ih3 => simp only [hist, Hist.size, rules, hvol, ih1, ih2, ih3]; omega
  | sk y z t1 ih1 => simp only [hist, Hist.size, rules, hvol, ih1]; omega
  | tl x y => simp [hist, Hist.size, rules, hvol]; omega
  | ts w y t1 ih1 => simp only [hist, Hist.size, rules, hvol, ih1]; omega
  | tf w x t1 t2 ih1 ih2 => simp only [hist, Hist.size, rules, hvol, ih1, ih2]; omega

theorem Trace.hvol_le (t : Trace) : t.hvol ≤ t.evol := by
  induction t with
  | leaf | stem | k _ | tl _ _ => simp [hvol, evol]
  | s z t1 t2 t3 ih1 ih2 ih3 => simp only [hvol, evol]; omega
  | sk y z t1 ih1 => simp only [hvol, evol]; omega
  | ts w y t1 ih1 => simp only [hvol, evol]; omega
  | tf w x t1 t2 ih1 ih2 => simp only [hvol, evol]; omega

/-- **The history costs one node per rule plus the kept volume**: for a run
of `EvalD` with history `t.hist`, disp count `n` and erased volume `v`, the
history has exactly `rules + hvol` nodes (`hvol ≤ v`), and
`n ≤ |h| ≤ 3 n + 1 + v`. -/
theorem EvalT.hist_size {a b r : Tree} {t : Trace} {n : Nat} (h : EvalT a b r t)
    (hn : EvalDisp a b r n) :
    t.hist.size = t.rules + t.hvol ∧ n ≤ t.hist.size ∧ t.hist.size ≤ 3 * n + 1 + t.evol := by
  obtain ⟨-, rfl⟩ := EvalDisp.det h.evalDisp hn
  have e := t.hist_size
  have := t.rules_le
  have := t.dcount_le_rules
  have := t.hvol_le
  exact ⟨e, by omega, by omega⟩

/-- **The rule record cannot be dropped.** Two erasure-free runs (nothing to
record but the rules) with distinct inputs and the same result: any injective
record must tell them apart by the rules used. -/
theorem hist_needs_rules :
    ∃ a b a' b' r t t', (a, b) ≠ (a', b') ∧ EvalT a b r t ∧ EvalT a' b' r t' ∧
      t.erasures = 0 ∧ t'.erasures = 0 := by
  refine ⟨fork (stem leaf) leaf, leaf, stem leaf, stem leaf, fork leaf (stem leaf), _, _, by simp,
    .s (.leaf _) (by simp) (.leaf _) (.stem _ _), .stem _ _, rfl, rfl⟩

/-- Non-vacuity: boolean negation's two runs, their histories, and the way back. -/
example : EvalH notT ff tt (.tl (fork leaf leaf) leaf) ∧ unrun (.tl (fork leaf leaf) leaf) tt = some (notT, ff) :=
  ⟨⟨_, .tl _ _ _, rfl⟩, rfl⟩

example : EvalH notT tt ff (.ts (stem leaf) leaf (.k leaf)) ∧
    unrun (.ts (stem leaf) leaf (.k leaf)) ff = some (notT, tt) :=
  ⟨⟨_, .ts (.k _ _), rfl⟩, rfl⟩

end Rev
end Tree
end TreeCalculus

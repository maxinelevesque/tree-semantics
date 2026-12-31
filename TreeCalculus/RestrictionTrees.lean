/-
# The restriction category of tree-computable partial maps

The tree model: objects `1`, `D` and their finite products, elements of
products being forks; maps the partial maps computed by a tree under strict
eager evaluation `Tree.Eval` on the elements of their domain; restriction the
domain of definition. Each operation is computed by an explicit tree whose
graph is known exactly: `compT` for composition, `rstT` for restriction,
`pairT` for pairing, and `caseT`, a triage, for the coproduct structure of the
tree object. So this is a cartesian restriction category with a tree object
(`TreeMap`, through `TreeCalculus.RestrictionPar`).

Equality of maps `D ⇀ D` is Kleene equality of trees, which is `Tree.BehEq`.
`D` is a Turing object: every object is a retract of `D`, and application
followed by a retraction is universal, with the curried closures as indices.
The run graphs of a well-formed first-order program are computed by trees
(`Tree.fo_exact`), so the tree model satisfies the iteration axiom, the
interpretation of a program is its evaluation relation, and by
`Tree.exact_correspondence` every map `D ⇀ D` is the interpretation of a
program.

disp evaluates with the K-discard (`Tree.EvalD`). Every partial map computed by
a tree under `EvalD` is computed by a tree under `Eval`, exactly; the converse
is `Tree.eval_interpreterD` (TreeCalculus/RestrictionDisp.lean), so the two give
the same category (`Restriction.Par.treeTD_eq`). The operations above cannot
simply be reused: the composition tree is not a composition under `EvalD`.

* `Tree.compT_iff`, `Tree.pairT_iff`, `Tree.rstT_iff`, `Tree.appT_iff`, `Tree.caseT_leaf`,
  `Tree.caseT_stem`, `Tree.caseT_fork`    exact graphs of the combinators
* `treeK`, `TrackedBy`, `treeT`, **`TreeMap`**   the tree model
* `ofTree`, `eq_ofTree`, `KleeneEq`, `behEq_iff_kleeneEq`
* **`ofTree_eq_iff`**                     two trees give the same map iff they are Kleene equal
* `rst_ofTree`, `comp_ofTree`, `total_ofTree_iff`
* `incl`, `retr`, `tau`, `index`, **`tau_universal`**
* **`tree_isTuringObject`**, `tree_isTuringCat`   the tree model is a Turing category
* **`evalD_exact`**, `trackedBy_evalD`    `EvalD`-computable maps are `Eval`-computable
* `compT_evalD_not_strict`                the composition tree discards a divergent factor
                                          under `EvalD`
* **`tree_hasLeastSolutions`**, **`tree_leastSol_iff`**, **`tree_interp_iff`**
                                          the iteration axiom, and adequacy for `Tree.Run`
* **`tree_full`**                         every map `D ⇀ D` interprets a first-order program
* `pt_rel`                                points of `D` are trees
* `loop_sols_differ`                      solutions are not unique without leastness

That trees under `EvalD` give the same category is proved in
TreeCalculus/RestrictionDisp.lean (an exact compiler under `EvalD`,
`Tree.fo_exactD`). Not proved here: coproducts other than `D × X`.
-/
import TreeCalculus.RestrictionPar

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Trees whose graphs are known exactly -/

theorem idT_iff {a b : Tree} : Eval idT a b ↔ b = a :=
  ⟨fun h => h.det (idT_eval a), fun h => h ▸ idT_eval a⟩

theorem leaf_iff {a b : Tree} : Eval leaf a b ↔ b = stem a :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ Eval.leaf a⟩

theorem const_iff {c a b : Tree} : Eval (fork leaf c) a b ↔ b = c :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ Eval.k c a⟩

theorem fstT_iff {a b r : Tree} : Eval fstT (fork a b) r ↔ r = a :=
  ⟨fun h => h.det (fstT_eval a b), fun h => h ▸ fstT_eval a b⟩

theorem sndT_iff {a b r : Tree} : Eval sndT (fork a b) r ↔ r = b :=
  ⟨fun h => h.det (sndT_eval a b), fun h => h ▸ sndT_eval a b⟩

/-- **Composition is exact.** -/
theorem compT_iff {f g a c : Tree} : Eval (compT g f) a c ↔ ∃ b, Eval f a b ∧ Eval g b c := by
  constructor
  · intro h
    have h' := lam_spec_conv h
    cases h' with
    | app h1 h2 h3 =>
      cases h1
      cases h2 with
      | app h4 h5 h6 =>
        cases h4; cases h5
        exact ⟨_, h6, h3⟩
  · rintro ⟨b, h1, h2⟩
    exact compT_eval h1 h2

/-- **Pairing is exact.** -/
theorem pairT_iff {f g a d : Tree} :
    Eval (pairT f g) a d ↔ ∃ b c, Eval f a b ∧ Eval g a c ∧ d = fork b c := by
  constructor
  · intro h
    have h' := lam_spec_conv h
    cases h' with
    | app h1 h2 h3 =>
      cases h1 with
      | app h4 h5 h6 =>
        cases h4
        cases h5 with
        | app h7 h8 h9 =>
          cases h7; cases h8
          cases h6
          cases h2 with
          | app h10 h11 h12 =>
            cases h10; cases h11
            cases h3
            exact ⟨_, _, h9, h12, rfl⟩
  · rintro ⟨b, c, h1, h2, rfl⟩
    exact pairT_eval h1 h2

/-- The restriction of a tree: its argument, where the tree is defined. -/
def rstT (f : Tree) : Tree :=
  lam ρ0 (.app (.app (.const kT) (.var none)) (.app (.const f) (.var none)))

theorem rstT_iff {f a b : Tree} : Eval (rstT f) a b ↔ b = a ∧ ∃ c, Eval f a c := by
  constructor
  · intro h
    have h' := lam_spec_conv h
    cases h' with
    | app h1 h2 h3 =>
      cases h1 with
      | app h4 h5 h6 =>
        cases h4; cases h5
        cases h6
        cases h2 with
        | app h7 h8 h9 =>
          cases h7; cases h8
          cases h3
          exact ⟨rfl, _, h9⟩
  · rintro ⟨rfl, c, hc⟩
    exact lam_spec (Ev.app (Ev.app (.const _) (.var none) (Eval.stem _ _))
      (Ev.app (.const _) (.var none) hc) (Eval.k _ _))

theorem curryT_iff {t z m : Tree} : Eval (curryT t) z m ↔ m = curryAt t z :=
  ⟨fun h => h.det (curry_eval t z), fun h => h ▸ curry_eval t z⟩

/-- Uncurried application. -/
def appT : Tree :=
  lam ρ0 (.app (.app (.const fstT) (.var none)) (.app (.const sndT) (.var none)))

theorem appT_iff {a b r : Tree} : Eval appT (fork a b) r ↔ Eval a b r := by
  constructor
  · intro h
    have h' := lam_spec_conv h
    cases h' with
    | app h1 h2 h3 =>
      cases h1 with
      | app h4 h5 h6 =>
        cases h4; cases h5
        cases h2 with
        | app h7 h8 h9 =>
          cases h7; cases h8
          rw [fstT_iff.mp h6, sndT_iff.mp h9] at h3
          exact h3
  · intro h
    exact lam_spec (Ev.app (Ev.app (.const _) (.var none) (fstT_eval a b))
      (Ev.app (.const _) (.var none) (sndT_eval a b)) h)

/-- `((u, v), x) ↦ (v, (u, x))`. -/
def rearrT : Tree := pairT (compT sndT fstT) (pairT (compT fstT fstT) sndT)

theorem rearrT_eval (u v x : Tree) : Eval rearrT (fork (fork u v) x) (fork v (fork u x)) :=
  pairT_eval (compT_eval (fstT_eval _ _) (sndT_eval _ _))
    (pairT_eval (compT_eval (fstT_eval _ _) (fstT_eval _ _)) (sndT_eval _ _))

/-- Case analysis on the first component of a pair, by triage. On `(d, x)` it
runs `t0` on `x`, `t1` on `(u, x)` when `d = stem u`, and `t2` on `(v, (u, x))`
when `d = fork u v`. -/
def caseT (t0 t1 t2 : Tree) : Tree :=
  lam ρ0 (.app (.app (.const (fork (fork t0 (curryT t1)) (curryT (curryT (compT t2 rearrT)))))
    (.app (.const fstT) (.var none))) (.app (.const sndT) (.var none)))

theorem caseT_iff {t0 t1 t2 d x r : Tree} :
    Eval (caseT t0 t1 t2) (fork d x) r ↔
      ∃ m, Eval (fork (fork t0 (curryT t1)) (curryT (curryT (compT t2 rearrT)))) d m ∧
        Eval m x r := by
  constructor
  · intro h
    have h' := lam_spec_conv h
    cases h' with
    | app h1 h2 h3 =>
      cases h1 with
      | app h4 h5 h6 =>
        cases h4
        cases h5 with
        | app h7 h8 h9 =>
          cases h7; cases h8
          cases h2 with
          | app h10 h11 h12 =>
            cases h10; cases h11
            rw [fstT_iff.mp h9] at h6
            rw [sndT_iff.mp h12] at h3
            exact ⟨_, h6, h3⟩
  · rintro ⟨m, h1, h2⟩
    exact lam_spec (Ev.app (Ev.app (.const _) (Ev.app (.const _) (.var none) (fstT_eval d x)) h1)
      (Ev.app (.const _) (.var none) (sndT_eval d x)) h2)

theorem caseT_leaf {t0 t1 t2 x r : Tree} : Eval (caseT t0 t1 t2) (fork leaf x) r ↔ Eval t0 x r := by
  rw [caseT_iff]
  constructor
  · rintro ⟨m, h1, h2⟩
    cases h1
    exact h2
  · intro h
    exact ⟨_, Eval.tleaf _ _ _, h⟩

theorem caseT_stem {t0 t1 t2 u x r : Tree} :
    Eval (caseT t0 t1 t2) (fork (stem u) x) r ↔ Eval t1 (fork u x) r := by
  rw [caseT_iff]
  constructor
  · rintro ⟨m, h1, h2⟩
    cases h1 with
    | tstem h1 =>
      rw [curryT_iff.mp h1] at h2
      exact (curry_beta _ _ _ _).mp h2
  · intro h
    exact ⟨_, Eval.tstem (curry_eval t1 u), (curry_beta _ _ _ _).mpr h⟩

theorem caseT_fork {t0 t1 t2 u v x r : Tree} :
    Eval (caseT t0 t1 t2) (fork (fork u v) x) r ↔ Eval t2 (fork v (fork u x)) r := by
  rw [caseT_iff]
  constructor
  · rintro ⟨m, h1, h2⟩
    cases h1 with
    | tfork h1 h3 =>
      rw [curryT_iff.mp h1] at h3
      have h4 := (curry_beta _ _ _ _).mp h3
      rw [curryT_iff.mp h4] at h2
      obtain ⟨q, hq, h5⟩ := compT_iff.mp ((curry_beta _ _ _ _).mp h2)
      rw [hq.det (rearrT_eval u v x)] at h5
      exact h5
  · intro h
    exact ⟨_, Eval.tfork (curry_eval _ u) ((curry_beta _ _ _ _).mpr (curry_eval _ _)),
      (curry_beta _ _ _ _).mpr (compT_eval (rearrT_eval u v x) h)⟩

end Tree

namespace Restriction
namespace Par

open Tree RCat CartRCat TreeCat

/-! ## The tree model -/

/-- Finite trees as a carrier: every element is a tree. -/
abbrev treeK : Carrier where
  N := Tree
  lf := leaf
  st := stem
  fk := fork
  D _ := True
  fk_inj h := by cases h; exact ⟨rfl, rfl⟩
  lf_ne_fk _ _ h := by cases h
  D_lf := trivial
  D_st _ := trivial
  D_fk _ _ := trivial
  D_cases {d} _ := by
    cases d with
    | leaf => exact .inl rfl
    | stem u => exact .inr (.inl ⟨u, trivial, rfl⟩)
    | fork u v => exact .inr (.inr ⟨u, v, trivial, trivial, rfl⟩)
  st_inj _ _ h := by cases h; rfl
  st_ne_lf _ h := by cases h
  st_ne_fk _ _ _ h := by cases h

/-- A relation is tracked on `X` by an evaluator `E` when one tree computes it,
under `E`, on the elements of `X`. -/
def TrackedBy (E : Tree → Tree → Tree → Prop) (X : Ob) (rel : Tree → Tree → Prop) : Prop :=
  ∃ t, ∀ a, X.Mem treeK a → ∀ b, rel a b ↔ E t a b

theorem mem_prod_tree {X Y : Ob} {a b : Tree} :
    (Ob.prod X Y).Mem treeK (fork a b) ↔ X.Mem treeK a ∧ Y.Mem treeK b :=
  Ob.mem_prod (K := treeK)

/-- The maps computed by trees under `Tree.Eval`. -/
def treeT : Tracking treeK where
  Trk := TrackedBy Eval
  trk_id X := ⟨idT, fun a _ b => by
    show X.Mem treeK a ∧ b = a ↔ _
    rw [idT_iff]
    exact ⟨fun h => h.2, fun h => ⟨by assumption, h⟩⟩⟩
  trk_comp := fun {_ _ _ _} ⟨tf, hf⟩ ⟨tg, hg⟩ hcod => ⟨compT tg tf, fun a ha c => by
    rw [compT_iff]
    constructor
    · rintro ⟨b, h1, h2⟩
      exact ⟨b, (hf a ha b).mp h1, (hg b (hcod a b h1) c).mp h2⟩
    · rintro ⟨b, h1, h2⟩
      have h1' := (hf a ha b).mpr h1
      exact ⟨b, h1', (hg b (hcod a b h1') c).mpr h2⟩⟩
  trk_rst := fun {X _} ⟨tf, hf⟩ => ⟨rstT tf, fun a ha b => by
    rw [rstT_iff]
    constructor
    · rintro ⟨_, rfl, c, hc⟩
      exact ⟨rfl, c, (hf _ ha c).mp hc⟩
    · rintro ⟨rfl, c, hc⟩
      exact ⟨ha, rfl, c, (hf b ha c).mpr hc⟩⟩
  trk_bang X := ⟨fork leaf leaf, fun a ha b => by
    rw [const_iff]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩⟩
  trk_fst X Y := ⟨fstT, fun p hp a => by
    obtain ⟨u, v, rfl, hu, hv⟩ := hp
    rw [fstT_iff]
    constructor
    · rintro ⟨_, b, e⟩
      exact (treeK.fk_inj e).1.symm
    · rintro rfl
      exact ⟨mem_prod_tree.mpr ⟨hu, hv⟩, v, rfl⟩⟩
  trk_snd X Y := ⟨sndT, fun p hp b => by
    obtain ⟨u, v, rfl, hu, hv⟩ := hp
    rw [sndT_iff]
    constructor
    · rintro ⟨_, a, e⟩
      exact (treeK.fk_inj e).2.symm
    · rintro rfl
      exact ⟨mem_prod_tree.mpr ⟨hu, hv⟩, u, rfl⟩⟩
  trk_pair := fun {_ _ _} ⟨tf, hf⟩ ⟨tg, hg⟩ => ⟨pairT tf tg, fun z hz p => by
    rw [pairT_iff]
    constructor
    · rintro ⟨a, b, h1, h2, rfl⟩
      exact ⟨a, b, (hf z hz a).mp h1, (hg z hz b).mp h2, rfl⟩
    · rintro ⟨a, b, h1, h2, rfl⟩
      exact ⟨a, b, (hf z hz a).mpr h1, (hg z hz b).mpr h2, rfl⟩⟩
  trk_lf := ⟨idT, fun a ha b => by
    show a = leaf ∧ b = leaf ↔ _
    rw [idT_iff]
    have ha' : a = leaf := ha
    subst ha'
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩⟩
  trk_st := ⟨leaf, fun a _ b => by
    rw [leaf_iff]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩⟩
  trk_fk := ⟨idT, fun p hp c => by
    rw [idT_iff]
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩⟩
  trk_case := fun {X _ _ _} ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ => ⟨caseT t0 t1 t2, fun p hp r => by
    obtain ⟨d, x, rfl, _, hx⟩ := hp
    cases d with
    | leaf =>
      rw [caseT_leaf]
      exact (caseRel_lf (K := treeK)).trans (h0 x hx r)
    | stem u =>
      rw [caseT_stem]
      exact (caseRel_st (K := treeK) trivial).trans
        (h1 _ (mem_prod_tree.mpr ⟨trivial, hx⟩) r)
    | fork u v =>
      rw [caseT_fork]
      exact (caseRel_fk (K := treeK) trivial trivial).trans
        (h2 _ (mem_prod_tree.mpr ⟨trivial, mem_prod_tree.mpr ⟨trivial, hx⟩⟩) r)⟩

/-- **The tree model**: objects `1`, `D` and their products, maps the partial
maps computed by trees, restriction the domain of definition. -/
abbrev TreeMap : Type := Obj treeT

example : TreeCat TreeMap := inferInstance

/-! ### Equality of maps is Kleene equality -/

/-- The map `D ⇀ D` computed by a tree. -/
def ofTree (t : Tree) : PMap treeT .tree .tree where
  rel := Eval t
  dom _ := trivial
  cod _ := trivial
  fn h h' := h.det h'
  trk := ⟨t, fun _ _ _ => Iff.rfl⟩

/-- Every map `D ⇀ D` is computed by a tree. -/
theorem eq_ofTree (f : PMap treeT .tree .tree) : ∃ t, f = ofTree t := by
  obtain ⟨t, ht⟩ := f.trk
  exact ⟨t, PMap.ext fun a b => ht a trivial b⟩

/-- Kleene equality of trees read as partial functions: defined at the same
arguments, and equal where defined. -/
def KleeneEq (t s : Tree) : Prop :=
  ∀ v, ((∃ r, Eval t v r) ↔ (∃ r, Eval s v r)) ∧ ∀ r r', Eval t v r → Eval s v r' → r = r'

/-- Equality of eager graphs is Kleene equality, since evaluation is deterministic. -/
theorem behEq_iff_kleeneEq {t s : Tree} : BehEq t s ↔ KleeneEq t s := by
  constructor
  · intro h v
    exact ⟨⟨fun ⟨r, hr⟩ => ⟨r, (h v r).mp hr⟩, fun ⟨r, hr⟩ => ⟨r, (h v r).mpr hr⟩⟩,
      fun r r' h1 h2 => ((h v r).mp h1).det h2⟩
  · intro h v r
    constructor
    · intro h1
      obtain ⟨r', h2⟩ := (h v).1.mp ⟨r, h1⟩
      rw [(h v).2 r r' h1 h2]
      exact h2
    · intro h2
      obtain ⟨r', h1⟩ := (h v).1.mpr ⟨r, h2⟩
      rw [← (h v).2 r' r h1 h2]
      exact h1

/-- **Two trees give the same map exactly when they are Kleene equal.** -/
theorem ofTree_eq_iff {t s : Tree} : ofTree t = ofTree s ↔ KleeneEq t s :=
  ⟨fun h => behEq_iff_kleeneEq.mp fun v r => PMap.rel_congr h v r,
   fun h => PMap.ext (behEq_iff_kleeneEq.mpr h)⟩

/-- Restriction is the domain of definition, and is computed by a tree. -/
theorem rst_ofTree (t : Tree) : RCat.rst (C := TreeMap) (ofTree t) = ofTree (rstT t) :=
  PMap.ext fun a b => by
    show True ∧ b = a ∧ (∃ c, Eval t a c) ↔ Eval (rstT t) a b
    rw [rstT_iff]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem comp_ofTree (t s : Tree) :
    RCat.comp (C := TreeMap) (ofTree t) (ofTree s) = ofTree (compT s t) :=
  PMap.ext fun _ _ => compT_iff.symm

theorem total_ofTree_iff {t : Tree} : Total (C := TreeMap) (ofTree t) ↔ ∀ v, ∃ r, Eval t v r :=
  total_iff.trans ⟨fun h v => h v trivial, fun h v _ => h v⟩

/-! ### Trees form a Turing object -/

/-- Total projections, `leaf` off the pairs. -/
def fst' : Tree → Tree
  | fork a _ => a
  | _ => leaf

def snd' : Tree → Tree
  | fork _ b => b
  | _ => leaf

def fst'T : Tree := fork (fork leaf (fork leaf leaf)) (stem leaf)

def snd'T : Tree := fork (fork leaf (fork leaf leaf)) (fork leaf idT)

theorem fst'T_eval : ∀ t, Eval fst'T t (fst' t)
  | leaf => Eval.tleaf _ _ _
  | stem _ => Eval.tstem (Eval.k _ _)
  | fork _ _ => Eval.tfork (Eval.stem _ _) (Eval.k _ _)

theorem snd'T_eval : ∀ t, Eval snd'T t (snd' t)
  | leaf => Eval.tleaf _ _ _
  | stem _ => Eval.tstem (Eval.k _ _)
  | fork _ v => Eval.tfork (Eval.k _ _) (idT_eval v)

/-- Push an arbitrary tree into an object. -/
def norm : Ob → Tree → Tree
  | .one, _ => leaf
  | .tree, t => t
  | .prod X Y, t => fork (norm X (fst' t)) (norm Y (snd' t))

def normT : Ob → Tree
  | .one => fork leaf leaf
  | .tree => idT
  | .prod X Y => pairT (compT (normT X) fst'T) (compT (normT Y) snd'T)

theorem normT_eval : ∀ (X : Ob) (t : Tree), Eval (normT X) t (norm X t)
  | .one, _ => Eval.k _ _
  | .tree, t => idT_eval t
  | .prod X Y, t => pairT_eval (compT_eval (fst'T_eval t) (normT_eval X _))
      (compT_eval (snd'T_eval t) (normT_eval Y _))

theorem norm_mem : ∀ (X : Ob) (t : Tree), X.Mem treeK (norm X t)
  | .one, _ => rfl
  | .tree, _ => trivial
  | .prod X Y, _ => mem_prod_tree.mpr ⟨norm_mem X _, norm_mem Y _⟩

theorem norm_of_mem : ∀ (X : Ob) (t : Tree), X.Mem treeK t → norm X t = t
  | .one, _, h => h.symm
  | .tree, _, _ => rfl
  | .prod X Y, _, ⟨a, b, e, ha, hb⟩ => by
    subst e
    show fork (norm X a) (norm Y b) = fork a b
    rw [norm_of_mem X a ha, norm_of_mem Y b hb]

/-- The inclusion of an object into `D`. -/
def incl (X : Ob) : PMap treeT X .tree where
  rel a b := X.Mem treeK a ∧ b = a
  dom h := h.1
  cod _ := trivial
  fn h h' := h.2.trans h'.2.symm
  trk := ⟨idT, fun a ha b => by
    rw [idT_iff]
    exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩⟩

/-- The retraction of `D` onto an object; it is total. -/
def retr (X : Ob) : PMap treeT .tree X where
  rel a b := b = norm X a
  dom _ := trivial
  cod h := h ▸ norm_mem X _
  fn h h' := h.trans h'.symm
  trk := ⟨normT X, fun a _ _ => ⟨fun h => h ▸ normT_eval X a, fun h => h.det (normT_eval X a)⟩⟩

theorem incl_retr (X : Ob) : RCat.comp (C := TreeMap) (incl X) (retr X) = RCat.ide (C := TreeMap) X :=
  PMap.ext fun a c => by
    constructor
    · rintro ⟨_, ⟨ha, rfl⟩, rfl⟩
      exact ⟨ha, norm_of_mem X _ ha⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨_, ⟨ha, rfl⟩, (norm_of_mem X _ ha).symm⟩

/-- The universal application `D × X ⇀ Y`: apply, then retract onto `Y`. -/
def tau (X Y : Ob) : PMap treeT (.prod .tree X) Y where
  rel p c := (Ob.prod .tree X).Mem treeK p ∧ ∃ a x b, p = fork a x ∧ Eval a x b ∧ c = norm Y b
  dom h := h.1
  cod := fun ⟨_, _, _, _, _, _, hc⟩ => hc ▸ norm_mem Y _
  fn := fun ⟨_, a, x, b, e, h1, h2⟩ ⟨_, a', x', b', e', h1', h2'⟩ => by
    cases e.symm.trans e'
    rw [h2, h2', h1.det h1']
  trk := ⟨compT (normT Y) appT, fun p hp c => by
    obtain ⟨a, x, rfl, ha, hx⟩ := hp
    rw [compT_iff]
    constructor
    · rintro ⟨_, a', x', b, e, h1, rfl⟩
      cases e
      exact ⟨b, appT_iff.mpr h1, normT_eval Y b⟩
    · rintro ⟨b, h1, h2⟩
      exact ⟨mem_prod_tree.mpr ⟨ha, hx⟩, a, x, b, rfl, appT_iff.mp h1, h2.det (normT_eval Y b)⟩⟩

/-- On `D × D → D` the universal application is application. -/
theorem tau_tree_rel {a x c : Tree} : (tau .tree .tree).rel (fork a x) c ↔ Eval a x c := by
  constructor
  · rintro ⟨_, a', x', b, e, h1, rfl⟩
    cases e
    exact h1
  · intro h
    exact ⟨mem_prod_tree.mpr ⟨trivial, trivial⟩, a, x, c, rfl, h, rfl⟩

/-- The index of a map `Z × X ⇀ Y` computed by `t`: its curried closures. -/
def index (t : Tree) (Z : Ob) : PMap treeT Z .tree where
  rel z m := Z.Mem treeK z ∧ m = curryAt t z
  dom h := h.1
  cod _ := trivial
  fn h h' := h.2.trans h'.2.symm
  trk := ⟨curryT t, fun z hz m => by
    rw [curryT_iff]
    exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩⟩

/-- **Universality.** Every map `Z × X ⇀ Y` is `(h × 1) ; τ` for a total `h`. -/
theorem tau_universal {Z X Y : Ob} (f : PMap treeT (.prod Z X) Y) :
    ∃ h : PMap treeT Z .tree, Total (C := TreeMap) h ∧
      f = RCat.comp (C := TreeMap)
        (CartRCat.pair (C := TreeMap) (RCat.comp (C := TreeMap) CartRCat.fst h) CartRCat.snd)
        (tau X Y) := by
  obtain ⟨t, ht⟩ := f.trk
  refine ⟨index t Z, total_iff.mpr fun z hz => ⟨_, hz, rfl⟩, PMap.ext fun p c => ?_⟩
  constructor
  · intro hf
    have hp := f.dom hf
    obtain ⟨z, x, rfl, hz, hx⟩ := hp
    refine ⟨fork (curryAt t z) x,
      ⟨curryAt t z, x, ⟨z, rel_fst.mpr ⟨hz, hx, rfl⟩, hz, rfl⟩, rel_snd.mpr ⟨hz, hx, rfl⟩, rfl⟩,
      mem_prod_tree.mpr ⟨trivial, hx⟩, curryAt t z, x, c, rfl,
      (curry_beta _ _ _ _).mpr ((ht _ (f.dom hf) c).mp hf), (norm_of_mem Y c (f.cod hf)).symm⟩
  · rintro ⟨q, ⟨a, b, ⟨z', hfst, hidx⟩, hsnd, rfl⟩, htau⟩
    obtain ⟨z, x, rfl, hz, hx⟩ := hfst.1
    obtain ⟨_, _, rfl⟩ := rel_fst.mp hfst
    obtain ⟨_, rfl⟩ := hidx
    obtain ⟨_, _, rfl⟩ := rel_snd.mp hsnd
    obtain ⟨_, a', x', b', e, hev, rfl⟩ := htau
    cases e
    have hf := (ht _ (mem_prod_tree.mpr ⟨hz, hx⟩) b').mpr ((curry_beta _ _ _ _).mp hev)
    rw [norm_of_mem Y b' (f.cod hf)]
    exact hf

/-- **`D` is a Turing object, so the tree model is a Turing category.** -/
theorem tree_isTuringObject : IsTuringObject (C := TreeMap) Ob.tree :=
  ⟨fun X => ⟨incl X, retr X, incl_retr X⟩, fun X Y => ⟨tau X Y, fun _ f => tau_universal f⟩⟩

theorem tree_isTuringCat : IsTuringCat TreeMap := ⟨_, tree_isTuringObject⟩

/-! ### disp's evaluator -/

/-- **Every graph of disp's evaluator is a graph of strict evaluation.** For
every tree `e` some tree computes, under `Eval`, exactly what `e` computes
under `EvalD`. This is `Tree.evalD_interpreter`, with the sides swapped. -/
theorem evalD_exact (e : Tree) : ∃ C : Tree, ∀ a b, Eval C a b ↔ EvalD e a b := by
  obtain ⟨C, hC⟩ := evalD_interpreter e
  exact ⟨C, fun a b => (hC a b).symm⟩

/-- So the maps tracked under disp's evaluator are maps of the tree model. -/
theorem trackedBy_evalD {X : Ob} {rel : Tree → Tree → Prop} (h : TrackedBy EvalD X rel) :
    TrackedBy Eval X rel := by
  obtain ⟨e, he⟩ := h
  obtain ⟨C, hC⟩ := evalD_exact e
  exact ⟨C, fun a ha b => (he a ha b).trans (hC a b).symm⟩

/-- The composition tree is not a composition under disp's evaluator: with a
constant second factor it discards a divergent first factor. -/
theorem compT_evalD_not_strict :
    EvalD (compT (fork leaf leaf) omegaT) omegaT leaf
      ∧ ¬ ∃ r, Eval (compT (fork leaf leaf) omegaT) omegaT r := by
  refine ⟨EvalD.sk (EvalD.k _ _), ?_⟩
  rintro ⟨r, h⟩
  obtain ⟨b, hb, _⟩ := compT_iff.mp h
  exact omegaT_div b hb.evalD

/-! ### First-order programs in the tree model -/

theorem encE_tree : ∀ env : List Tree, encE treeK env = encEnv env
  | [] => rfl
  | v :: vs => congrArg (fork v) (encE_tree vs)

theorem runC_iff_run {P : List FO} {env : List treeK.N} {e : FO} {r : treeK.N} :
    RunC treeK P env e r ↔ Run P env e r := by
  constructor
  · intro h
    induction h with
    | var hv => exact .var hv
    | leaf => exact .leaf
    | stem _ ih => exact .stem ih
    | fork _ _ ih1 ih2 => exact .fork ih1 ih2
    | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
    | caseStem _ _ _ ih ih1 => exact .caseStem ih ih1
    | caseFork _ _ _ _ ih ih2 => exact .caseFork ih ih2
    | call _ hP _ ih ihb => exact .call ih hP ihb
  · intro h
    induction h with
    | var hv => exact .var hv
    | leaf => exact .leaf
    | stem _ ih => exact .stem ih
    | fork _ _ ih1 ih2 => exact .fork ih1 ih2
    | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
    | caseStem _ _ ih ih1 => exact .caseStem ih trivial ih1
    | caseFork _ _ ih ih2 => exact .caseFork ih trivial trivial ih2
    | call _ hP _ ih ihb => exact .call ih hP ihb

/-- The run graphs of a well-formed program are computed by trees
(`Tree.fo_exact`). -/
theorem runRel_tracked {P : List FO} (hP : WFP P) (f : Nat) : treeT.Trk .tree (runRel treeK P f) := by
  obtain ⟨x, hx⟩ := fo_exact P hP
  cases hf : P[f]? with
  | none =>
    obtain ⟨d, hd⟩ := exists_divergent
    refine ⟨d, fun a _ b => ⟨?_, fun h => absurd h (hd a b)⟩⟩
    rintro ⟨_, body, hb, _⟩
    rw [hf] at hb
    cases hb
  | some body =>
    obtain ⟨C, _, hC⟩ := hx f body hf
    refine ⟨C, fun a _ r => ⟨?_, fun h => ⟨trivial, body, hf, runC_iff_run.mpr ((hC a r).mpr h)⟩⟩⟩
    rintro ⟨_, body', hb', hrun⟩
    rw [hf] at hb'
    cases hb'
    exact (hC a r).mp (runC_iff_run.mp hrun)

/-- **The tree model satisfies the iteration axiom.** -/
theorem tree_hasLeastSolutions : HasLeastSolutions TreeMap :=
  hasLeastSolutions fun _ hP f => runRel_tracked hP f

/-- **Adequacy in the tree model.** For a well-formed program, the least
solution of its equations is its evaluation relation `Tree.Run`. -/
theorem tree_leastSol_iff {P : List FO} (hP : WFP P) {φ : Nat → PMap treeT .tree .tree}
    (hφ : IsLeastSol (C := TreeMap) P φ) (f : Nat) (a r : Tree) :
    (φ f).rel a r ↔ ∃ body, P[f]? = some body ∧ Run P [a] body r := by
  rw [IsLeastSol.rel_iff hP (runRel_tracked hP) hφ f a r]
  exact ⟨fun ⟨_, body, hb, h⟩ => ⟨body, hb, runC_iff_run.mp h⟩,
    fun ⟨body, hb, h⟩ => ⟨trivial, body, hb, runC_iff_run.mpr h⟩⟩

/-- **Adequacy for expressions.** On a well-scoped expression, the interpretation
through the least solution relates an environment to `r` exactly when the
program evaluates the expression to `r` in that environment. -/
theorem tree_interp_iff {P : List FO} (hP : WFP P) {φ : Nat → PMap treeT .tree .tree}
    (hφ : IsLeastSol (C := TreeMap) P φ) {e : FO} {env : List Tree} (hwf : WFE P.length e env.length)
    (r : Tree) : (interp (C := TreeMap) φ e env.length).rel (encEnv env) r ↔ Run P env e r := by
  rw [IsLeastSol.unique hφ (runSol_isLeastSol hP (runRel_tracked hP)), ← encE_tree]
  constructor
  · intro h
    exact runC_iff_run.mp (run_of_rel_interp (runRel_tracked hP) e env r hwf (fun _ _ => trivial) h)
  · intro h
    exact rel_interp_of_run (φ := runSol P (runRel_tracked hP))
      (fun _ body a r hb _ hrun _ => ⟨trivial, body, hb, hrun⟩)
      (runC_iff_run.mpr h) (fun _ _ => trivial)

/-- **Every map `D ⇀ D` of the tree model is the interpretation of a
first-order program** (by `Tree.exact_correspondence`), and every program's
interpretation is a map of the tree model by construction. -/
theorem tree_full (g : PMap treeT .tree .tree) :
    ∃ P : List FO, WFP P ∧ ∀ φ, IsLeastSol (C := TreeMap) P φ → φ 1 = g := by
  obtain ⟨t, rfl⟩ := eq_ofTree g
  obtain ⟨P, main, hP, h1, hrun⟩ := (exact_correspondence (Eval t)).mp ⟨t, fun _ _ => Iff.rfl⟩
  refine ⟨P, hP, fun φ hφ => PMap.ext fun a r => ?_⟩
  rw [tree_leastSol_iff hP hφ 1 a r, h1]
  exact ⟨fun ⟨_, hb, h⟩ => by cases hb; exact (hrun a r).mpr h,
    fun h => ⟨main, rfl, (hrun a r).mp h⟩⟩

/-- The points of `D` in the tree model are the trees: the abstract soundness
theorem `TreeCat.interp_sound` reads, in the tree model, as the familiar
statement about graphs. -/
theorem pt_rel : ∀ t s : Tree, (pt (C := TreeMap) t).rel leaf s ↔ s = t
  | .leaf, s => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  | .stem t, s => by
    constructor
    · rintro ⟨b, hb, _, rfl⟩
      rw [(pt_rel t b).mp hb]
    · rintro rfl
      exact ⟨t, (pt_rel t t).mpr rfl, trivial, rfl⟩
  | .fork t u, s => by
    constructor
    · rintro ⟨_, ⟨a, b, ha, hb, rfl⟩, _, rfl⟩
      rw [(pt_rel t a).mp ha, (pt_rel u b).mp hb]
    · rintro rfl
      exact ⟨_, ⟨t, u, (pt_rel t t).mpr rfl, (pt_rel u u).mpr rfl, rfl⟩,
        mem_prod_tree.mpr ⟨trivial, trivial⟩, rfl⟩

/-- **Leastness cannot be dropped.** The equations of `f x = f x` have
different solutions in the tree model: the identity and the empty map. -/
theorem loop_sols_differ :
    ∃ φ ψ : Nat → PMap treeT .tree .tree, IsSol (C := TreeMap) loopProg φ ∧
      IsSol (C := TreeMap) loopProg ψ ∧ φ 0 ≠ ψ 0 := by
  obtain ⟨d, hd⟩ := exists_divergent
  refine ⟨fun _ => ofTree idT, fun _ => ofTree d, loopProg_sol _, loopProg_sol _, fun h => ?_⟩
  exact hd leaf leaf ((PMap.rel_congr h leaf leaf).mp (idT_eval leaf))

/-! ### Concrete checks of the combinators, by evaluation -/

example : ap 40 appT (fork notT ff) = some tt := by decide
example : ap 60 (caseT (fork leaf leaf) fstT sndT) (fork (stem tt) ff) = some tt := by decide
example : ap 60 (caseT (fork leaf leaf) fstT sndT) (fork (fork tt ff) leaf) =
    some (fork tt leaf) := by decide

end Par
end Restriction
end TreeCalculus

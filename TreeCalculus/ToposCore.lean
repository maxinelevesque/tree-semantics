import TreeCalculus.Tripos

namespace TreeCalculus

universe u v

/-! ## The term model is the free tree algebra

This is the classification of the bare five-rule theory in the algebraic
sense: its models are the tree algebras, convertibility is validity in all of
them, and the syntactic model is the free one. -/

/-- A homomorphism of tree algebras. -/
structure TreeHom (A : Type u) (B : Type v) [TreeAlgebra A] [TreeAlgebra B] where
  fn : A → B
  map_node : fn TreeAlgebra.node = TreeAlgebra.node
  map_app : ∀ a b, fn (TreeAlgebra.app a b) = TreeAlgebra.app (fn a) (fn b)

namespace Tm
open TreeAlgebra
variable {α : Type u}

/-- The extension of an assignment of variables to the term model. -/
def lift {A : Type v} [TreeAlgebra A] (ρ : α → A) : TermModel α → A :=
  Quotient.lift (s := (convTheory α).setoid) (interp ρ) (fun _ _ h => Conv.interp_eq ρ h)

theorem lift_cls {A : Type v} [TreeAlgebra A] (ρ : α → A) (t : Tm α) :
    lift ρ ((convTheory α).cls t) = interp ρ t := rfl

/-- The extension is a homomorphism. -/
def liftHom {A : Type v} [TreeAlgebra A] (ρ : α → A) : TreeHom (TermModel α) A where
  fn := lift ρ
  map_node := rfl
  map_app := by
    intro a b
    induction a using Quotient.ind
    induction b using Quotient.ind
    rfl

/-- **Freeness.** A homomorphism out of the term model is determined by its
values on the variables. -/
theorem lift_unique {A : Type v} [TreeAlgebra A] (ρ : α → A) (h : TreeHom (TermModel α) A)
    (hv : ∀ x, h.fn ((convTheory α).cls (V x)) = ρ x) : ∀ q, h.fn q = lift ρ q := by
  intro q
  induction q using Quotient.ind with
  | _ t =>
    show h.fn ((convTheory α).cls t) = interp ρ t
    induction t with
    | L => exact h.map_node
    | V x => exact hv x
    | A f a ihf iha =>
      show h.fn ((convTheory α).cls (f ∙ a)) = interp ρ f ⬝ interp ρ a
      rw [← ihf, ← iha]
      exact (congrArg h.fn (Theory.cls_app _ f a)).trans (h.map_app _ _)

/-- **The closed term model is the initial tree algebra.** -/
theorem termModel_initial {A : Type v} [TreeAlgebra A] (h1 h2 : TreeHom (TermModel Empty) A) :
    h1.fn = h2.fn := by
  funext q
  rw [lift_unique (fun x => nomatch x) h1 (fun x => nomatch x),
      lift_unique (fun x => nomatch x) h2 (fun x => nomatch x)]

/-! ## Eager evaluation never copies a redex

A step is a value step when every argument of the contracted rule is a tree,
that is, a normal form. Evaluation on trees is simulated by value steps
alone, so the argument that the S rule duplicates is always a normal form. -/

/-- One reduction step in which the contracted redex has only trees as
arguments. -/
inductive StepV : Tm α → Tm α → Prop where
  | k (y z : Tree) : StepV (L ∙ L ∙ Tree.toTm y ∙ Tree.toTm z) (Tree.toTm y)
  | s (x y z : Tree) :
      StepV (L ∙ (L ∙ Tree.toTm x) ∙ Tree.toTm y ∙ Tree.toTm z)
        (Tree.toTm x ∙ Tree.toTm z ∙ (Tree.toTm y ∙ Tree.toTm z))
  | tl (w x y : Tree) :
      StepV (L ∙ (L ∙ Tree.toTm w ∙ Tree.toTm x) ∙ Tree.toTm y ∙ L) (Tree.toTm w)
  | ts (w x y u : Tree) :
      StepV (L ∙ (L ∙ Tree.toTm w ∙ Tree.toTm x) ∙ Tree.toTm y ∙ (L ∙ Tree.toTm u))
        (Tree.toTm x ∙ Tree.toTm u)
  | tf (w x y u v : Tree) :
      StepV (L ∙ (L ∙ Tree.toTm w ∙ Tree.toTm x) ∙ Tree.toTm y
          ∙ (L ∙ Tree.toTm u ∙ Tree.toTm v))
        (Tree.toTm y ∙ Tree.toTm u ∙ Tree.toTm v)
  | appL {f f' : Tm α} (a : Tm α) : StepV f f' → StepV (f ∙ a) (f' ∙ a)
  | appR (f : Tm α) {a a' : Tm α} : StepV a a' → StepV (f ∙ a) (f ∙ a')

/-- A value step is a step of the calculus. -/
theorem StepV.par {t t' : Tm α} (h : StepV t t') : Par t t' := by
  induction h with
  | k y z => exact .k _ (Par.refl _)
  | s x y z => exact .s (Par.refl _) (Par.refl _) (Par.refl _)
  | tl w x y => exact .tl _ _ (Par.refl _)
  | ts w x y u => exact .ts _ _ (Par.refl _) (Par.refl _)
  | tf w x y u v => exact .tf _ _ (Par.refl _) (Par.refl _) (Par.refl _)
  | appL a _ ih => exact .app ih (Par.refl a)
  | appR f _ ih => exact .app (Par.refl f) ih

/-- Sequences of value steps. -/
inductive RedV : Tm α → Tm α → Prop where
  | refl (t) : RedV t t
  | tail {a b c} : RedV a b → StepV b c → RedV a c

theorem RedV.trans {a b c : Tm α} (h1 : RedV a b) (h2 : RedV b c) : RedV a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact .tail ih hs

theorem RedV.appL {f f' : Tm α} (a : Tm α) (h : RedV f f') : RedV (f ∙ a) (f' ∙ a) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (.appL a hs)

theorem RedV.appR (f : Tm α) {a a' : Tm α} (h : RedV a a') : RedV (f ∙ a) (f ∙ a') := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (.appR f hs)

end Tm

namespace Tree
open Tm

/-- **Evaluation uses value steps only.** In particular every argument that
the S rule copies is a tree, hence a normal form. -/
theorem Eval.redV {α : Type u} {a b c : Tree} (h : Eval a b c) :
    RedV (toTm a ∙ toTm b : Tm α) (toTm c) := by
  induction h with
  | leaf z => exact .refl _
  | stem u z => exact .refl _
  | k y z => exact .tail (.refl _) (.k y z)
  | @s x y z xz yz r _ _ _ ih1 ih2 ih3 =>
    exact (RedV.tail (.refl _) (.s x y z)).trans
      (((RedV.appL _ ih1).trans (RedV.appR _ ih2)).trans ih3)
  | tleaf w x y => exact .tail (.refl _) (.tl w x y)
  | @tstem w x y u r _ ih => exact (RedV.tail (.refl _) (.ts w x y u)).trans ih
  | @tfork w x y u v yu r _ _ ih1 ih2 =>
    exact (RedV.tail (.refl _) (.tf w x y u v)).trans ((RedV.appL _ ih1).trans ih2)

namespace Asm

/-- **Modest means discrete.** An assembly is modest exactly when every
morphism into it from the codiscrete two-element assembly is constant. -/
theorem modest_iff_discrete (X : Asm) :
    Modest X ↔ ∀ f : Hom (nabla Bool) X, f.fn true = f.fn false := by
  constructor
  · intro hX f
    obtain ⟨e, he⟩ := f.tracked
    obtain ⟨b, hb, h1⟩ := he true leaf trivial
    obtain ⟨b', hb', h2⟩ := he false leaf trivial
    cases hb.det hb'
    exact hX _ _ b h1 h2
  · intro h x y a hx hy
    let f : Hom (nabla Bool) X :=
      ⟨fun (b : Bool) => cond b x y, fork leaf a, fun (b : Bool) _ _ => by
        refine ⟨a, Eval.k _ _, ?_⟩
        cases b
        · exact hy
        · exact hx⟩
    exact h f

end Asm
end Tree


/-! ## The realizability topos as a category

The first half of the tripos-to-topos construction. An object is a set with
an equality predicate valued in sets of trees. A morphism is a functional
relation, taken up to mutual entailment. Identity and composition are
defined, and the category laws are proved. The topos structure itself
(finite limits, exponentials, a subobject classifier) is not constructed. -/

namespace Tree
open Expr

theorem compT_eval {f g a b c : Tree} (h1 : Eval f a b) (h2 : Eval g b c) :
    Eval (compT g f) a c :=
  lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) h1) h2)

/-- Run two trees on the same input and pair the results. -/
def pairT (f g : Tree) : Tree :=
  lam ρ0 (consE (.app (.const f) (.var none)) (.app (.const g) (.var none)))

theorem pairT_eval {f g a b c : Tree} (h1 : Eval f a b) (h2 : Eval g a c) :
    Eval (pairT f g) a (fork b c) :=
  lam_spec (consE_ev (Ev.app (.const _) (Ev.var none) h1) (Ev.app (.const _) (Ev.var none) h2))

/-- An object of the realizability topos: a set with a symmetric and
transitive equality valued in sets of realizers. -/
structure RObj where
  carrier : Type
  E : carrier → carrier → Tree → Prop
  sym : ∃ s, ∀ x y a, E x y a → ∃ b, Eval s a b ∧ E y x b
  trans : ∃ t, ∀ x y z a b, E x y a → E y z b → ∃ c, Eval t (fork a b) c ∧ E x z c

namespace RObj

/-- A functional relation between objects: strict, relational, single-valued
and total, each witnessed by a tree. -/
structure FRel (X Y : RObj) where
  F : X.carrier → Y.carrier → Tree → Prop
  strict : ∃ e, ∀ x y a, F x y a → ∃ p q, Eval e a (fork p q) ∧ X.E x x p ∧ Y.E y y q
  rel : ∃ e, ∀ x x' y y' a b c, X.E x x' a → Y.E y y' b → F x y c →
      ∃ d, Eval e (fork a (fork b c)) d ∧ F x' y' d
  sv : ∃ e, ∀ x y y' a b, F x y a → F x y' b → ∃ c, Eval e (fork a b) c ∧ Y.E y y' c
  tot : ∃ e, ∀ x a, X.E x x a → ∃ b y, Eval e a b ∧ F x y b

/-- Two functional relations are the same morphism when each entails the other. -/
def FRel.Equiv {X Y : RObj} (F G : FRel X Y) : Prop :=
  (∃ e, ∀ x y a, F.F x y a → ∃ b, Eval e a b ∧ G.F x y b)
  ∧ (∃ e, ∀ x y a, G.F x y a → ∃ b, Eval e a b ∧ F.F x y b)

theorem FRel.Equiv.refl {X Y : RObj} (F : FRel X Y) : F.Equiv F :=
  ⟨⟨idT, fun _ _ a h => ⟨a, idT_eval a, h⟩⟩, ⟨idT, fun _ _ a h => ⟨a, idT_eval a, h⟩⟩⟩

theorem FRel.Equiv.symm {X Y : RObj} {F G : FRel X Y} (h : F.Equiv G) : G.Equiv F :=
  ⟨h.2, h.1⟩

theorem FRel.Equiv.trans {X Y : RObj} {F G H : FRel X Y} (h1 : F.Equiv G) (h2 : G.Equiv H) :
    F.Equiv H := by
  obtain ⟨⟨e1, he1⟩, ⟨e1', he1'⟩⟩ := h1
  obtain ⟨⟨e2, he2⟩, ⟨e2', he2'⟩⟩ := h2
  refine ⟨⟨compT e2 e1, fun x y a h => ?_⟩, ⟨compT e1' e2', fun x y a h => ?_⟩⟩
  · obtain ⟨b, hb, hG⟩ := he1 x y a h
    obtain ⟨c, hc, hH⟩ := he2 x y b hG
    exact ⟨c, compT_eval hb hc, hH⟩
  · obtain ⟨b, hb, hG⟩ := he2' x y a h
    obtain ⟨c, hc, hF⟩ := he1' x y b hG
    exact ⟨c, compT_eval hb hc, hF⟩

/-- The identity morphism: the equality predicate itself. -/
def idRel (X : RObj) : FRel X X where
  F := X.E
  strict := by
    obtain ⟨s, hs⟩ := X.sym
    obtain ⟨t, ht⟩ := X.trans
    refine ⟨pairT (compT t (pairT idT s)) (compT t (pairT s idT)), fun x y a h => ?_⟩
    obtain ⟨a', hsa, hyx⟩ := hs x y a h
    obtain ⟨p, hp, hxx⟩ := ht x y x a a' h hyx
    obtain ⟨q, hq, hyy⟩ := ht y x y a' a hyx h
    exact ⟨p, q, pairT_eval (compT_eval (pairT_eval (idT_eval a) hsa) hp)
      (compT_eval (pairT_eval hsa (idT_eval a)) hq), hxx, hyy⟩
  rel := by
    obtain ⟨s, hs⟩ := X.sym
    obtain ⟨t, ht⟩ := X.trans
    refine ⟨compT t (pairT (compT s fstT)
      (compT t (pairT (compT sndT sndT) (compT fstT sndT)))), ?_⟩
    intro x x' y y' a b c ha hb hc
    obtain ⟨sa, hsa, hx'x⟩ := hs x x' a ha
    obtain ⟨cb, hcb, hxy'⟩ := ht x y y' c b hc hb
    obtain ⟨d, hd, hx'y'⟩ := ht x' x y' sa cb hx'x hxy'
    exact ⟨d, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hsa)
      (compT_eval (pairT_eval (compT_eval (sndT_eval _ _) (sndT_eval _ _))
        (compT_eval (sndT_eval _ _) (fstT_eval _ _))) hcb)) hd, hx'y'⟩
  sv := by
    obtain ⟨s, hs⟩ := X.sym
    obtain ⟨t, ht⟩ := X.trans
    refine ⟨compT t (pairT (compT s fstT) sndT), fun x y y' a b ha hb => ?_⟩
    obtain ⟨sa, hsa, hyx⟩ := hs x y a ha
    obtain ⟨c, hc, hyy'⟩ := ht y x y' sa b hyx hb
    exact ⟨c, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hsa) (sndT_eval _ _)) hc, hyy'⟩
  tot := ⟨idT, fun x a h => ⟨a, x, idT_eval a, h⟩⟩

/-- Composition: `x` is related to `z` when some `y` is related to both. -/
def comp {X Y Z : RObj} (G : FRel Y Z) (F : FRel X Y) : FRel X Z where
  F := fun x z c => ∃ y a b, c = fork a b ∧ F.F x y a ∧ G.F y z b
  strict := by
    obtain ⟨eF, hF⟩ := F.strict
    obtain ⟨eG, hG⟩ := G.strict
    refine ⟨pairT (compT fstT (compT eF fstT)) (compT sndT (compT eG sndT)), ?_⟩
    rintro x z c ⟨y, a, b, rfl, ha, hb⟩
    obtain ⟨p, q, hpq, hxx, _⟩ := hF x y a ha
    obtain ⟨p', q', hpq', _, hzz⟩ := hG y z b hb
    exact ⟨p, q', pairT_eval (compT_eval (compT_eval (fstT_eval _ _) hpq) (fstT_eval _ _))
      (compT_eval (compT_eval (sndT_eval _ _) hpq') (sndT_eval _ _)), hxx, hzz⟩
  rel := by
    obtain ⟨eF, hF⟩ := F.strict
    obtain ⟨rF, hrF⟩ := F.rel
    obtain ⟨rG, hrG⟩ := G.rel
    let getA := fstT
    let getB := compT fstT sndT
    let getC := compT fstT (compT sndT sndT)
    let getD := compT sndT (compT sndT sndT)
    let getQ := compT sndT (compT eF getC)
    refine ⟨pairT (compT rF (pairT getA (pairT getQ getC)))
      (compT rG (pairT getQ (pairT getB getD))), ?_⟩
    rintro x x' z z' a b cd ha hb ⟨y, c, d, rfl, hc, hd⟩
    obtain ⟨p, q, hpq, _, hyy⟩ := hF x y c hc
    obtain ⟨c', hc', hFc'⟩ := hrF x x' y y a q c ha hyy hc
    obtain ⟨d', hd', hGd'⟩ := hrG y y z z' q b d hyy hb hd
    have eA : Eval getA (fork a (fork b (fork c d))) a := fstT_eval _ _
    have eB : Eval getB (fork a (fork b (fork c d))) b :=
      compT_eval (sndT_eval _ _) (fstT_eval _ _)
    have eC : Eval getC (fork a (fork b (fork c d))) c :=
      compT_eval (compT_eval (sndT_eval _ _) (sndT_eval _ _)) (fstT_eval _ _)
    have eD : Eval getD (fork a (fork b (fork c d))) d :=
      compT_eval (compT_eval (sndT_eval _ _) (sndT_eval _ _)) (sndT_eval _ _)
    have eQ : Eval getQ (fork a (fork b (fork c d))) q :=
      compT_eval (compT_eval eC hpq) (sndT_eval _ _)
    exact ⟨fork c' d', pairT_eval (compT_eval (pairT_eval eA (pairT_eval eQ eC)) hc')
      (compT_eval (pairT_eval eQ (pairT_eval eB eD)) hd'), y, c', d', rfl, hFc', hGd'⟩
  sv := by
    obtain ⟨vF, hvF⟩ := F.sv
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨eG, hG⟩ := G.strict
    obtain ⟨rG, hrG⟩ := G.rel
    obtain ⟨vG, hvG⟩ := G.sv
    let getA := compT fstT fstT
    let getB := compT sndT fstT
    let getA' := compT fstT sndT
    let getB' := compT sndT sndT
    let e2T := compT sY (compT vF (pairT getA getA'))
    let qT := compT sndT (compT eG getB')
    refine ⟨compT vG (pairT getB (compT rG (pairT e2T (pairT qT getB')))), ?_⟩
    rintro x z z' i j ⟨y, a, b, rfl, ha, hb⟩ ⟨y', a', b', rfl, ha', hb'⟩
    obtain ⟨e1, he1, hyy'⟩ := hvF x y y' a a' ha ha'
    obtain ⟨e2, he2, hy'y⟩ := hsY y y' e1 hyy'
    obtain ⟨p', q', hpq', _, hz'z'⟩ := hG y' z' b' hb'
    obtain ⟨b'', hb'', hGyz'⟩ := hrG y' y z' z' e2 q' b' hy'y hz'z' hb'
    obtain ⟨r, hr, hzz'⟩ := hvG y z z' b b'' hb hGyz'
    have eA : Eval getA (fork (fork a b) (fork a' b')) a :=
      compT_eval (fstT_eval _ _) (fstT_eval _ _)
    have eB : Eval getB (fork (fork a b) (fork a' b')) b :=
      compT_eval (fstT_eval _ _) (sndT_eval _ _)
    have eA' : Eval getA' (fork (fork a b) (fork a' b')) a' :=
      compT_eval (sndT_eval _ _) (fstT_eval _ _)
    have eB' : Eval getB' (fork (fork a b) (fork a' b')) b' :=
      compT_eval (sndT_eval _ _) (sndT_eval _ _)
    have eE2 : Eval e2T (fork (fork a b) (fork a' b')) e2 :=
      compT_eval (compT_eval (pairT_eval eA eA') he1) he2
    have eQ : Eval qT (fork (fork a b) (fork a' b')) q' :=
      compT_eval (compT_eval eB' hpq') (sndT_eval _ _)
    exact ⟨r, compT_eval (pairT_eval eB
      (compT_eval (pairT_eval eE2 (pairT_eval eQ eB')) hb'')) hr, hzz'⟩
  tot := by
    obtain ⟨tF, htF⟩ := F.tot
    obtain ⟨eF, hF⟩ := F.strict
    obtain ⟨tG, htG⟩ := G.tot
    refine ⟨pairT tF (compT tG (compT sndT (compT eF tF))), fun x a ha => ?_⟩
    obtain ⟨c, y, hc, hFc⟩ := htF x a ha
    obtain ⟨p, q, hpq, _, hyy⟩ := hF x y c hFc
    obtain ⟨d, z, hd, hGd⟩ := htG y q hyy
    exact ⟨fork c d, z, pairT_eval hc
      (compT_eval (compT_eval (compT_eval hc hpq) (sndT_eval _ _)) hd), y, c, d, rfl, hFc, hGd⟩

/-- **Right unit law.** -/
theorem comp_id {X Y : RObj} (F : FRel X Y) : (comp F (idRel X)).Equiv F := by
  obtain ⟨sX, hsX⟩ := X.sym
  obtain ⟨eF, hF⟩ := F.strict
  obtain ⟨rF, hrF⟩ := F.rel
  constructor
  · refine ⟨compT rF (pairT (compT sX fstT) (pairT (compT sndT (compT eF sndT)) sndT)), ?_⟩
    rintro x z c ⟨y, a, b, rfl, ha, hb⟩
    obtain ⟨sa, hsa, hyx⟩ := hsX x y a ha
    obtain ⟨p, q, hpq, _, hzz⟩ := hF y z b hb
    obtain ⟨d, hd, hFd⟩ := hrF y x z z sa q b hyx hzz hb
    exact ⟨d, compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hsa)
      (pairT_eval (compT_eval (compT_eval (sndT_eval _ _) hpq) (sndT_eval _ _))
        (sndT_eval _ _))) hd, hFd⟩
  · refine ⟨pairT (compT fstT eF) idT, fun x z c hc => ?_⟩
    obtain ⟨p, q, hpq, hxx, _⟩ := hF x z c hc
    exact ⟨fork p c, pairT_eval (compT_eval hpq (fstT_eval _ _)) (idT_eval c),
      x, p, c, rfl, hxx, hc⟩

/-- **Left unit law.** -/
theorem id_comp {X Y : RObj} (F : FRel X Y) : (comp (idRel Y) F).Equiv F := by
  obtain ⟨eF, hF⟩ := F.strict
  obtain ⟨rF, hrF⟩ := F.rel
  constructor
  · refine ⟨compT rF (pairT (compT fstT (compT eF fstT)) (pairT sndT fstT)), ?_⟩
    rintro x z c ⟨y, a, b, rfl, ha, hb⟩
    obtain ⟨p, q, hpq, hxx, _⟩ := hF x y a ha
    obtain ⟨d, hd, hFd⟩ := hrF x x y z p b a hxx hb ha
    exact ⟨d, compT_eval (pairT_eval (compT_eval (compT_eval (fstT_eval _ _) hpq) (fstT_eval _ _))
      (pairT_eval (sndT_eval _ _) (fstT_eval _ _))) hd, hFd⟩
  · refine ⟨pairT idT (compT sndT eF), fun x z c hc => ?_⟩
    obtain ⟨p, q, hpq, _, hzz⟩ := hF x z c hc
    exact ⟨fork c q, pairT_eval (idT_eval c) (compT_eval hpq (sndT_eval _ _)),
      z, c, q, rfl, hc, hzz⟩

/-- **Associativity.** -/
theorem comp_assoc {W X Y Z : RObj} (H : FRel Y Z) (G : FRel X Y) (F : FRel W X) :
    (comp (comp H G) F).Equiv (comp H (comp G F)) := by
  constructor
  · refine ⟨pairT (pairT fstT (compT fstT sndT)) (compT sndT sndT), ?_⟩
    rintro w z i ⟨x, a, j, rfl, ha, ⟨y, b, c, rfl, hb, hc⟩⟩
    exact ⟨fork (fork a b) c,
      pairT_eval (pairT_eval (fstT_eval _ _) (compT_eval (sndT_eval _ _) (fstT_eval _ _)))
        (compT_eval (sndT_eval _ _) (sndT_eval _ _)),
      y, fork a b, c, rfl, ⟨x, a, b, rfl, ha, hb⟩, hc⟩
  · refine ⟨pairT (compT fstT fstT) (pairT (compT sndT fstT) sndT), ?_⟩
    rintro w z i ⟨y, j, c, rfl, ⟨x, a, b, rfl, ha, hb⟩, hc⟩
    exact ⟨fork a (fork b c),
      pairT_eval (compT_eval (fstT_eval _ _) (fstT_eval _ _))
        (pairT_eval (compT_eval (fstT_eval _ _) (sndT_eval _ _)) (sndT_eval _ _)),
      x, a, fork b c, rfl, ha, ⟨y, b, c, rfl, hb, hc⟩⟩

/-- **Composition respects equality of morphisms.** -/
theorem comp_congr {X Y Z : RObj} {F F' : FRel X Y} {G G' : FRel Y Z}
    (hF : F.Equiv F') (hG : G.Equiv G') : (comp G F).Equiv (comp G' F') := by
  obtain ⟨⟨e1, he1⟩, ⟨e1', he1'⟩⟩ := hF
  obtain ⟨⟨e2, he2⟩, ⟨e2', he2'⟩⟩ := hG
  constructor
  · refine ⟨pairT (compT e1 fstT) (compT e2 sndT), ?_⟩
    rintro x z c ⟨y, a, b, rfl, ha, hb⟩
    obtain ⟨a', ha', hFa'⟩ := he1 x y a ha
    obtain ⟨b', hb', hGb'⟩ := he2 y z b hb
    exact ⟨fork a' b', pairT_eval (compT_eval (fstT_eval _ _) ha')
      (compT_eval (sndT_eval _ _) hb'), y, a', b', rfl, hFa', hGb'⟩
  · refine ⟨pairT (compT e1' fstT) (compT e2' sndT), ?_⟩
    rintro x z c ⟨y, a, b, rfl, ha, hb⟩
    obtain ⟨a', ha', hFa'⟩ := he1' x y a ha
    obtain ⟨b', hb', hGb'⟩ := he2' y z b hb
    exact ⟨fork a' b', pairT_eval (compT_eval (fstT_eval _ _) ha')
      (compT_eval (sndT_eval _ _) hb'), y, a', b', rfl, hFa', hGb'⟩

/-- Every assembly is an object: two elements are equal, with realizer `a`,
when they are the same element and `a` realizes it. -/
def ofAsm (X : Asm) : RObj where
  carrier := X.carrier
  E := fun x y a => x = y ∧ X.real x a
  sym := ⟨idT, by rintro x y a ⟨rfl, ha⟩; exact ⟨a, idT_eval a, rfl, ha⟩⟩
  trans := ⟨fstT, by rintro x y z a b ⟨rfl, ha⟩ ⟨rfl, _⟩; exact ⟨a, fstT_eval _ _, rfl, ha⟩⟩

/-- The object of truth values: sets of trees, equal when each entails the other. -/
def omega : RObj where
  carrier := Tree → Prop
  E := fun p q c => ∃ a b, c = fork a b
    ∧ (∀ r, p r → ∃ r', Eval a r r' ∧ q r') ∧ (∀ r, q r → ∃ r', Eval b r r' ∧ p r')
  sym := ⟨pairT sndT fstT, by
    rintro p q c ⟨a, b, rfl, h1, h2⟩
    exact ⟨fork b a, pairT_eval (sndT_eval _ _) (fstT_eval _ _), b, a, rfl, h2, h1⟩⟩
  trans := by
    -- the composite realizers are built from the components of the input pair
    let fwd : Expr (Option (Option Empty)) :=
      .app (.app (.const fstT) (.app (.const sndT) (.var (some none))))
        (.app (.app (.const fstT) (.app (.const fstT) (.var (some none)))) (.var none))
    let bwd : Expr (Option (Option Empty)) :=
      .app (.app (.const sndT) (.app (.const fstT) (.var (some none))))
        (.app (.app (.const sndT) (.app (.const sndT) (.var (some none)))) (.var none))
    refine ⟨lam ρ0 (consE (abs fwd) (abs bwd)), ?_⟩
    rintro p q r i j ⟨a, b, rfl, h1, h2⟩ ⟨a', b', rfl, h3, h4⟩
    refine ⟨_, lam_spec (consE_ev (lam_ev _ _) (lam_ev _ _)), _, _, rfl, ?_, ?_⟩
    · intro t ht
      obtain ⟨t1, ht1, hq⟩ := h1 t ht
      obtain ⟨t2, ht2, hr⟩ := h3 t1 hq
      exact ⟨t2, lam_spec (Ev.app
        (Ev.app (.const _) (Ev.app (.const _) (Ev.var (some none)) (sndT_eval _ _)) (fstT_eval _ _))
        (Ev.app (Ev.app (.const _) (Ev.app (.const _) (Ev.var (some none)) (fstT_eval _ _))
          (fstT_eval _ _)) (Ev.var none) ht1) ht2), hr⟩
    · intro t ht
      obtain ⟨t1, ht1, hq⟩ := h4 t ht
      obtain ⟨t2, ht2, hp⟩ := h2 t1 hq
      exact ⟨t2, lam_spec (Ev.app
        (Ev.app (.const _) (Ev.app (.const _) (Ev.var (some none)) (fstT_eval _ _)) (sndT_eval _ _))
        (Ev.app (Ev.app (.const _) (Ev.app (.const _) (Ev.var (some none)) (sndT_eval _ _))
          (sndT_eval _ _)) (Ev.var none) ht1) ht2), hp⟩

end RObj
end Tree


/-! ## The lazy-tree theory is the largest sensible theory -/

namespace Tm
open PT TreeAlgebra
variable {α : Type u}

open TreeAlgebra in
/-- The separation lemma for sensible theories: only the identification of
divergent terms is used. -/
theorem separate_sensible (T : Theory α)
    (hsens : ∀ t s : Tm α, ¬ HNF t → ¬ HNF s → T.rel t s) :
    ∀ (d : PT) (t s : Tm α), T.rel t s → Approx d t → ¬ Approx d s →
      ¬ IsNontrivial T.Model := by
  intro d
  induction d with
  | bot => intro t s _ _ hns _; exact hns (.bot _)
  | leaf =>
    intro t s hrel hd hns hA
    cases hd with
    | leaf ht =>
      have et : T.cls t = △ := T.cls_eq.mpr (T.conv ht.conv)
      have ets : T.cls t = T.cls s := T.cls_eq.mpr hrel
      cases Classical.em (HNF s) with
      | inl hs =>
        rcases hs with hs | ⟨u, hs⟩ | ⟨u, v, hs⟩
        · exact hns (.leaf hs)
        · have es : T.cls s = △ ⬝ T.cls u := T.cls_eq.mpr (T.conv hs.conv)
          exact leaf_ne_stem hA _ (et.symm.trans (ets.trans es))
        · have es : T.cls s = △ ⬝ T.cls u ⬝ T.cls v := T.cls_eq.mpr (T.conv hs.conv)
          exact leaf_ne_fork hA _ _ (et.symm.trans (ets.trans es))
      | inr hs =>
        have eo : T.cls s = T.cls omega := T.cls_eq.mpr (hsens _ _ hs omega_not_hnf)
        have hf : Factorable (fix swap : T.Model) := by
          rw [← cls_omega T]
          exact .inl (eo.symm.trans (ets.symm.trans et))
        exact fixedPoint_swap_not_factorable hA (fix_eq swap) hf
  | stem d ih =>
    intro t s hrel hd hns hA
    cases hd with
    | @stem _ _ u ht hu =>
      have et : T.cls t = △ ⬝ T.cls u := T.cls_eq.mpr (T.conv ht.conv)
      have ets : T.cls t = T.cls s := T.cls_eq.mpr hrel
      cases Classical.em (HNF s) with
      | inl hs =>
        rcases hs with hs | ⟨u2, hs⟩ | ⟨u2, v2, hs⟩
        · have es : T.cls s = △ := T.cls_eq.mpr (T.conv hs.conv)
          exact leaf_ne_stem hA _ (es.symm.trans (ets.symm.trans et))
        · have es : T.cls s = △ ⬝ T.cls u2 := T.cls_eq.mpr (T.conv hs.conv)
          have e : T.cls u = T.cls u2 := stem_inj (et.symm.trans (ets.trans es))
          exact ih u u2 (T.cls_eq.mp e) hu (fun h => hns (.stem hs h)) hA
        · have es : T.cls s = △ ⬝ T.cls u2 ⬝ T.cls v2 := T.cls_eq.mpr (T.conv hs.conv)
          exact stem_ne_fork hA _ _ _ (et.symm.trans (ets.trans es))
      | inr hs =>
        have eo : T.cls s = T.cls omega := T.cls_eq.mpr (hsens _ _ hs omega_not_hnf)
        have hf : Factorable (fix swap : T.Model) := by
          rw [← cls_omega T]
          exact .inr (.inl ⟨_, eo.symm.trans (ets.symm.trans et)⟩)
        exact fixedPoint_swap_not_factorable hA (fix_eq swap) hf
  | fork d e ihd ihe =>
    intro t s hrel hd hns hA
    cases hd with
    | @fork _ _ _ u v ht hu hv =>
      have et : T.cls t = △ ⬝ T.cls u ⬝ T.cls v := T.cls_eq.mpr (T.conv ht.conv)
      have ets : T.cls t = T.cls s := T.cls_eq.mpr hrel
      cases Classical.em (HNF s) with
      | inl hs =>
        rcases hs with hs | ⟨u2, hs⟩ | ⟨u2, v2, hs⟩
        · have es : T.cls s = △ := T.cls_eq.mpr (T.conv hs.conv)
          exact leaf_ne_fork hA _ _ (es.symm.trans (ets.symm.trans et))
        · have es : T.cls s = △ ⬝ T.cls u2 := T.cls_eq.mpr (T.conv hs.conv)
          exact stem_ne_fork hA _ _ _ (es.symm.trans (ets.symm.trans et))
        · have es : T.cls s = △ ⬝ T.cls u2 ⬝ T.cls v2 := T.cls_eq.mpr (T.conv hs.conv)
          obtain ⟨e1, e2⟩ := fork_inj (et.symm.trans (ets.trans es))
          cases Classical.em (Approx d u2) with
          | inl h1 =>
            exact ihe v v2 (T.cls_eq.mp e2) hv (fun h => hns (.fork hs h1 h)) hA
          | inr h1 => exact ihd u u2 (T.cls_eq.mp e1) hu h1 hA
      | inr hs =>
        have eo : T.cls s = T.cls omega := T.cls_eq.mpr (hsens _ _ hs omega_not_hnf)
        have hf : Factorable (fix swap : T.Model) := by
          rw [← cls_omega T]
          exact .inr (.inr ⟨_, _, eo.symm.trans (ets.symm.trans et)⟩)
        exact fixedPoint_swap_not_factorable hA (fix_eq swap) hf


/-- **Every consistent sensible theory is sound for lazy normal forms.** If a
theory identifies all terms without a head normal form and does not identify
everything, then any two terms it relates have the same lazy normal form. -/
theorem sensible_le_bt (T : Theory α)
    (hsens : ∀ t s : Tm α, ¬ HNF t → ¬ HNF s → T.rel t s)
    (hcons : ∃ a b : Tm α, ¬ T.rel a b) {t s : Tm α} (h : T.rel t s) : BTeq t s := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨a, b, hab⟩ := hcons
  have hA : IsNontrivial T.Model := ⟨T.cls a, T.cls b, fun e => hab (T.cls_eq.mp e)⟩
  obtain ⟨d, hd⟩ := Classical.not_forall.mp hne
  cases Classical.em (Approx d t) with
  | inl h1 =>
    have h2 : ¬ Approx d s := fun h2 => hd ⟨fun _ => h2, fun _ => h1⟩
    exact separate_sensible T hsens d t s h h1 h2 hA
  | inr h1 =>
    have h2 : Approx d s := Classical.byContradiction fun h2 =>
      hd ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    exact separate_sensible T hsens d s t (T.symm h) h2 h1 hA

/-- **Uniqueness.** The lazy-tree theory is the only consistent sensible
theory that contains the lazy-tree theory, and it contains every other
consistent sensible theory: it is the largest one. -/
theorem bt_unique_largest (T : Theory α)
    (hsens : ∀ t s : Tm α, ¬ HNF t → ¬ HNF s → T.rel t s)
    (hcons : ∃ a b : Tm α, ¬ T.rel a b) (hBT : ∀ t s, BTeq t s → T.rel t s) :
    ∀ t s, T.rel t s ↔ BTeq t s :=
  fun t s => ⟨sensible_le_bt T hsens hcons, hBT t s⟩

end Tm


/-! ## Eager evaluation against lazy meaning

Eager results are always correct for the lazy-tree model. A term means a
finite tree exactly when it reduces to it. Two programs with the same lazy
meaning can differ only in whether eager evaluation terminates, never in its
answer; and for typed programs they cannot differ at all. -/

namespace Tm
open TreeAlgebra PT
variable {α : Type u}

theorem interp_toTm {A : Type v} [TreeAlgebra A] (ρ : α → A) :
    ∀ t : Tree, interp ρ (Tree.toTm t) = Tree.embed t
  | .leaf => rfl
  | .stem t => by
    show △ ⬝ interp ρ (Tree.toTm t) = △ ⬝ Tree.embed t
    rw [interp_toTm ρ t]
  | .fork t s => by
    show △ ⬝ interp ρ (Tree.toTm t) ⬝ interp ρ (Tree.toTm s) = △ ⬝ Tree.embed t ⬝ Tree.embed s
    rw [interp_toTm ρ t, interp_toTm ρ s]

/-- Reduction preserves lazy meaning. -/
theorem den_red {t s : Tm α} (h : Red t s) : den t = den s :=
  Conv.interp_eq (fun _ => Lazy.bot) h.conv

/-- Distinct trees have distinct lazy meanings. -/
theorem den_toTm_injective {r r' : Tree}
    (h : den (Tree.toTm r : Tm α) = den (Tree.toTm r' : Tm α)) : r = r' := by
  unfold den at h
  rw [interp_toTm, interp_toTm] at h
  exact Tree.embed_injective Lazy.nontrivial r r' h

/-- A tree as a partial tree with no undefined parts. -/
def ofTree : Tree → PT
  | .leaf => .leaf
  | .stem t => .stem (ofTree t)
  | .fork t s => .fork (ofTree t) (ofTree s)

theorem approx_ofTree : ∀ r : Tree, Approx (ofTree r) (Tree.toTm r : Tm α)
  | .leaf => .leaf (.refl _)
  | .stem t => .stem (.refl _) (approx_ofTree t)
  | .fork t s => .fork (.refl _) (approx_ofTree t) (approx_ofTree s)

theorem red_of_approx_ofTree : ∀ (r : Tree) {t : Tm α}, Approx (ofTree r) t → Red t (Tree.toTm r)
  | .leaf, _, h => by cases h with | leaf ht => exact ht
  | .stem r, _, h => by
    cases h with
    | stem ht hu => exact ht.trans (Red.app (.refl _) (red_of_approx_ofTree r hu))
  | .fork r s, _, h => by
    cases h with
    | fork ht hu hv =>
      exact ht.trans (Red.app (Red.app (.refl _) (red_of_approx_ofTree r hu))
        (red_of_approx_ofTree s hv))

/-- **Adequacy for values.** A term has the lazy meaning of a finite tree
exactly when it reduces to that tree. -/
theorem den_eq_tree_iff (t : Tm α) (r : Tree) :
    den t = den (Tree.toTm r : Tm α) ↔ Red t (Tree.toTm r) := by
  constructor
  · intro h
    exact red_of_approx_ofTree r (((den_eq_iff t _).mp h _).mpr (approx_ofTree r))
  · exact den_red

end Tm

namespace Tree
open Tm Expr

/-- **Eager results are correct for the lazy model.** -/
theorem Eval.den {α : Type u} {a b r : Tree} (h : Eval a b r) :
    Tm.den (toTm a ∙ toTm b : Tm α) = Tm.den (toTm r : Tm α) :=
  den_red h.red

/-- An expression in an environment, as a closed term. -/
def Expr.tm {V : Type} (ρ : V → Tree) : Expr V → Tm Empty
  | .var x => toTm (ρ x)
  | .const t => toTm t
  | .app p q => Expr.tm ρ p ∙ Expr.tm ρ q

theorem Expr.Ev.red {V : Type} {ρ : V → Tree} {e : Expr V} {r : Tree} (h : Ev ρ e r) :
    Red (Expr.tm ρ e) (toTm r) := by
  induction h with
  | var x => exact .refl _
  | const t => exact .refl _
  | app _ _ h3 ih1 ih2 => exact (Red.app ih1 ih2).trans h3.red

/-- **Same meaning, same answer.** If two expressions have the same lazy
meaning and both have eager values, the values are equal. A rewrite that
preserves meaning can change whether eager evaluation terminates, but never
what it returns. -/
theorem same_meaning_same_value {V W : Type} {ρ : V → Tree} {ρ' : W → Tree}
    {e : Expr V} {e' : Expr W} {r r' : Tree} (h : Ev ρ e r) (h' : Ev ρ' e' r')
    (hden : Tm.den (Expr.tm ρ e) = Tm.den (Expr.tm ρ' e')) : r = r' := by
  have e1 : Tm.den (Expr.tm ρ e) = Tm.den (toTm r : Tm Empty) := den_red h.red
  have e2 : Tm.den (Expr.tm ρ' e') = Tm.den (toTm r' : Tm Empty) := den_red h'.red
  exact den_toTm_injective (e1.symm.trans (hden.trans e2))

/-- **The gap is real.** Some application has the lazy meaning of a tree and
no eager value. -/
theorem lazy_value_no_eager_value :
    ∃ f v : Tree, Tm.den (toTm f ∙ toTm v : Tm Empty) = Tm.den (toTm leaf : Tm Empty)
      ∧ ¬ ∃ r, Eval f v r := by
  obtain ⟨f, v, hred, hno⟩ := eager_incomplete
  exact ⟨f, v, (den_eq_tree_iff _ leaf).mpr hred, hno⟩

/-- **Types close the gap.** Two closed typed expressions with the same lazy
meaning have the same eager value, and both have one. -/
theorem typed_same_meaning {e e' : Expr Empty} {A B : Ty} (h : HasType Γ0 e A)
    (h' : HasType Γ0 e' B) (hden : Tm.den (Expr.tm ρ0 e) = Tm.den (Expr.tm ρ0 e')) :
    ∃ r, Ev ρ0 e r ∧ Ev ρ0 e' r := by
  obtain ⟨r, hr, _⟩ := h.terminates
  obtain ⟨r', hr', _⟩ := h'.terminates
  cases same_meaning_same_value hr hr' hden
  exact ⟨r, hr, hr'⟩

/-- For a closed typed expression, the lazy meaning is its eager value. -/
theorem typed_den {e : Expr Empty} {A : Ty} (h : HasType Γ0 e A) :
    ∃ r, Ev ρ0 e r ∧ Tm.den (Expr.tm ρ0 e) = Tm.den (toTm r : Tm Empty) := by
  obtain ⟨r, hr, _⟩ := h.terminates
  exact ⟨r, hr, den_red hr.red⟩

end Tree


/-! ## Finite products in the realizability topos -/

namespace Tree
namespace RObj
open Expr

/-- Solve an evaluation goal for a tree built from pairing, composition and
projections, using hypotheses for the given trees. -/
macro "ev" : tactic => `(tactic| repeat (first
  | assumption
  | exact fstT_eval _ _
  | exact sndT_eval _ _
  | exact idT_eval _
  | exact Eval.k _ _
  | apply pairT_eval
  | apply compT_eval))

/-- The terminal object. -/
def one : RObj where
  carrier := Unit
  E := fun _ _ _ => True
  sym := ⟨idT, fun _ _ a _ => ⟨a, idT_eval a, trivial⟩⟩
  trans := ⟨fstT, fun _ _ _ a _ _ _ => ⟨a, fstT_eval _ _, trivial⟩⟩

/-- The morphism to the terminal object. -/
def toOne (X : RObj) : FRel X one where
  F := fun x _ a => X.E x x a
  strict := ⟨pairT idT idT, fun x _ a h => ⟨a, a, by ev, h, trivial⟩⟩
  rel := by
    obtain ⟨s, hs⟩ := X.sym
    obtain ⟨t, ht⟩ := X.trans
    refine ⟨compT t (pairT (compT s fstT) fstT), fun x x' _ _ a b c ha _ _ => ?_⟩
    obtain ⟨sa, hsa, hx'x⟩ := hs x x' a ha
    obtain ⟨d, hd, hx'x'⟩ := ht x' x x' sa a hx'x ha
    exact ⟨d, by ev, hx'x'⟩
  sv := ⟨idT, fun _ _ _ a b _ _ => ⟨fork a b, idT_eval _, trivial⟩⟩
  tot := ⟨idT, fun x a h => ⟨a, (), idT_eval a, h⟩⟩

/-- **The terminal object is terminal.** -/
theorem toOne_unique {X : RObj} (G : FRel X one) : G.Equiv (toOne X) := by
  obtain ⟨eG, hG⟩ := G.strict
  obtain ⟨tG, htG⟩ := G.tot
  constructor
  · refine ⟨compT fstT eG, fun x _ a h => ?_⟩
    obtain ⟨p, q, hpq, hxx, _⟩ := hG x _ a h
    exact ⟨p, by ev, hxx⟩
  · refine ⟨tG, fun x _ a h => ?_⟩
    obtain ⟨b, y, hb, hGb⟩ := htG x a h
    exact ⟨b, hb, hGb⟩

/-- Binary products. -/
def prod (X Y : RObj) : RObj where
  carrier := X.carrier × Y.carrier
  E := fun p p' c => ∃ a b, c = fork a b ∧ X.E p.1 p'.1 a ∧ Y.E p.2 p'.2 b
  sym := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨sY, hsY⟩ := Y.sym
    refine ⟨pairT (compT sX fstT) (compT sY sndT), ?_⟩
    rintro p p' c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨a', ha', hXa'⟩ := hsX _ _ a ha
    obtain ⟨b', hb', hYb'⟩ := hsY _ _ b hb
    exact ⟨fork a' b', by ev, a', b', rfl, hXa', hYb'⟩
  trans := by
    obtain ⟨tX, htX⟩ := X.trans
    obtain ⟨tY, htY⟩ := Y.trans
    refine ⟨pairT (compT tX (pairT (compT fstT fstT) (compT fstT sndT)))
      (compT tY (pairT (compT sndT fstT) (compT sndT sndT))), ?_⟩
    rintro p p' p'' c c' ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    obtain ⟨u, hu, hXu⟩ := htX _ _ _ a a' ha ha'
    obtain ⟨v, hv, hYv⟩ := htY _ _ _ b b' hb hb'
    exact ⟨fork u v, by ev, u, v, rfl, hXu, hYv⟩

/-- The first projection. -/
def fstR (X Y : RObj) : FRel (prod X Y) X where
  F := fun p x c => ∃ a b, c = fork a b ∧ X.E p.1 x a ∧ Y.E p.2 p.2 b
  strict := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨pairT (pairT (compT tX (pairT fstT (compT sX fstT))) sndT)
      (compT tX (pairT (compT sX fstT) fstT)), ?_⟩
    rintro p x c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨sa, hsa, hxp⟩ := hsX _ _ a ha
    obtain ⟨u, hu, hpp⟩ := htX _ _ _ a sa ha hxp
    obtain ⟨v, hv, hxx⟩ := htX _ _ _ sa a hxp ha
    exact ⟨fork u b, v, by ev, ⟨u, b, rfl, hpp, hb⟩, hxx⟩
  rel := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨tY, htY⟩ := Y.trans
    refine ⟨pairT
      (compT tX (pairT (compT sX (compT fstT fstT))
        (compT tX (pairT (compT fstT (compT sndT sndT)) (compT fstT sndT)))))
      (compT tY (pairT (compT sY (compT sndT fstT)) (compT sndT fstT))), ?_⟩
    rintro p p' x x' c1 c2 c3 ⟨a1, b1, rfl, ha1, hb1⟩ hc2 ⟨a, b, rfl, ha, hb⟩
    obtain ⟨sa1, hsa1, hp'p⟩ := hsX _ _ a1 ha1
    obtain ⟨u, hu, hpx'⟩ := htX _ _ _ a c2 ha hc2
    obtain ⟨w, hw, hp'x'⟩ := htX _ _ _ sa1 u hp'p hpx'
    obtain ⟨sb1, hsb1, hq'q⟩ := hsY _ _ b1 hb1
    obtain ⟨v, hv, hq'q'⟩ := htY _ _ _ sb1 b1 hq'q hb1
    exact ⟨fork w v, by ev, w, v, rfl, hp'x', hq'q'⟩
  sv := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨compT tX (pairT (compT sX (compT fstT fstT)) (compT fstT sndT)), ?_⟩
    rintro p x x' c c' ⟨a, b, rfl, ha, _⟩ ⟨a', b', rfl, ha', _⟩
    obtain ⟨sa, hsa, hxp⟩ := hsX _ _ a ha
    obtain ⟨u, hu, hxx'⟩ := htX _ _ _ sa a' hxp ha'
    exact ⟨u, by ev, hxx'⟩
  tot := ⟨idT, by rintro p c ⟨a, b, rfl, ha, hb⟩; exact ⟨fork a b, p.1, idT_eval _, a, b, rfl, ha, hb⟩⟩

/-- The second projection. -/
def sndR (X Y : RObj) : FRel (prod X Y) Y where
  F := fun p y c => ∃ a b, c = fork a b ∧ X.E p.1 p.1 a ∧ Y.E p.2 y b
  strict := by
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨tY, htY⟩ := Y.trans
    refine ⟨pairT (pairT fstT (compT tY (pairT sndT (compT sY sndT))))
      (compT tY (pairT (compT sY sndT) sndT)), ?_⟩
    rintro p y c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨sb, hsb, hyp⟩ := hsY _ _ b hb
    obtain ⟨u, hu, hpp⟩ := htY _ _ _ b sb hb hyp
    obtain ⟨v, hv, hyy⟩ := htY _ _ _ sb b hyp hb
    exact ⟨fork a u, v, by ev, ⟨a, u, rfl, ha, hpp⟩, hyy⟩
  rel := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨tY, htY⟩ := Y.trans
    refine ⟨pairT
      (compT tX (pairT (compT sX (compT fstT fstT)) (compT fstT fstT)))
      (compT tY (pairT (compT sY (compT sndT fstT))
        (compT tY (pairT (compT sndT (compT sndT sndT)) (compT fstT sndT))))), ?_⟩
    rintro p p' y y' c1 c2 c3 ⟨a1, b1, rfl, ha1, hb1⟩ hc2 ⟨a, b, rfl, ha, hb⟩
    obtain ⟨sa1, hsa1, hp'p⟩ := hsX _ _ a1 ha1
    obtain ⟨w, hw, hp'p'⟩ := htX _ _ _ sa1 a1 hp'p ha1
    obtain ⟨sb1, hsb1, hq'q⟩ := hsY _ _ b1 hb1
    obtain ⟨u, hu, hqy'⟩ := htY _ _ _ b c2 hb hc2
    obtain ⟨v, hv, hq'y'⟩ := htY _ _ _ sb1 u hq'q hqy'
    exact ⟨fork w v, by ev, w, v, rfl, hp'p', hq'y'⟩
  sv := by
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨tY, htY⟩ := Y.trans
    refine ⟨compT tY (pairT (compT sY (compT sndT fstT)) (compT sndT sndT)), ?_⟩
    rintro p y y' c c' ⟨a, b, rfl, _, hb⟩ ⟨a', b', rfl, _, hb'⟩
    obtain ⟨sb, hsb, hyp⟩ := hsY _ _ b hb
    obtain ⟨u, hu, hyy'⟩ := htY _ _ _ sb b' hyp hb'
    exact ⟨u, by ev, hyy'⟩
  tot := ⟨idT, by rintro p c ⟨a, b, rfl, ha, hb⟩; exact ⟨fork a b, p.2, idT_eval _, a, b, rfl, ha, hb⟩⟩

/-- Pairing of two morphisms. -/
def pairR {X Y Z : RObj} (F : FRel Z X) (G : FRel Z Y) : FRel Z (prod X Y) where
  F := fun z p c => ∃ a b, c = fork a b ∧ F.F z p.1 a ∧ G.F z p.2 b
  strict := by
    obtain ⟨eF, hF⟩ := F.strict
    obtain ⟨eG, hG⟩ := G.strict
    refine ⟨pairT (compT fstT (compT eF fstT))
      (pairT (compT sndT (compT eF fstT)) (compT sndT (compT eG sndT))), ?_⟩
    rintro z p c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨u, v, huv, hzz, hxx⟩ := hF _ _ a ha
    obtain ⟨u', v', huv', _, hyy⟩ := hG _ _ b hb
    exact ⟨u, fork v v', by ev, hzz, v, v', rfl, hxx, hyy⟩
  rel := by
    obtain ⟨rF, hrF⟩ := F.rel
    obtain ⟨rG, hrG⟩ := G.rel
    refine ⟨pairT
      (compT rF (pairT fstT (pairT (compT fstT (compT fstT sndT)) (compT fstT (compT sndT sndT)))))
      (compT rG (pairT fstT (pairT (compT sndT (compT fstT sndT)) (compT sndT (compT sndT sndT))))),
      ?_⟩
    rintro z z' p p' c1 c2 c3 hc1 ⟨a2, b2, rfl, ha2, hb2⟩ ⟨a, b, rfl, ha, hb⟩
    obtain ⟨u, hu, hFu⟩ := hrF _ _ _ _ c1 a2 a hc1 ha2 ha
    obtain ⟨v, hv, hGv⟩ := hrG _ _ _ _ c1 b2 b hc1 hb2 hb
    exact ⟨fork u v, by ev, u, v, rfl, hFu, hGv⟩
  sv := by
    obtain ⟨vF, hvF⟩ := F.sv
    obtain ⟨vG, hvG⟩ := G.sv
    refine ⟨pairT (compT vF (pairT (compT fstT fstT) (compT fstT sndT)))
      (compT vG (pairT (compT sndT fstT) (compT sndT sndT))), ?_⟩
    rintro z p p' c c' ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    obtain ⟨u, hu, hXu⟩ := hvF _ _ _ a a' ha ha'
    obtain ⟨v, hv, hYv⟩ := hvG _ _ _ b b' hb hb'
    exact ⟨fork u v, by ev, u, v, rfl, hXu, hYv⟩
  tot := by
    obtain ⟨tF, htF⟩ := F.tot
    obtain ⟨tG, htG⟩ := G.tot
    refine ⟨pairT tF tG, fun z a ha => ?_⟩
    obtain ⟨u, x, hu, hFu⟩ := htF z a ha
    obtain ⟨v, y, hv, hGv⟩ := htG z a ha
    exact ⟨fork u v, (x, y), by ev, u, v, rfl, hFu, hGv⟩

end RObj
end Tree


namespace Tree
namespace RObj
open Expr

/-- **First projection of a pairing.** -/
theorem fst_pair {X Y Z : RObj} (F : FRel Z X) (G : FRel Z Y) :
    (comp (fstR X Y) (pairR F G)).Equiv F := by
  obtain ⟨eF, hF⟩ := F.strict
  obtain ⟨rF, hrF⟩ := F.rel
  obtain ⟨tG, htG⟩ := G.tot
  obtain ⟨eG, hG⟩ := G.strict
  constructor
  · refine ⟨compT rF (pairT (compT fstT (compT eF (compT fstT fstT)))
      (pairT (compT fstT sndT) (compT fstT fstT))), ?_⟩
    rintro z x c ⟨p, c1, c2, rfl, ⟨a, b, rfl, ha, _⟩, ⟨a2, b2, rfl, ha2, _⟩⟩
    obtain ⟨u, v, huv, hzz, _⟩ := hF _ _ a ha
    obtain ⟨d, hd, hFd⟩ := hrF _ _ _ _ u a2 a hzz ha2 ha
    exact ⟨d, by ev, hFd⟩
  · refine ⟨pairT (pairT idT (compT tG (compT fstT eF)))
      (pairT (compT sndT eF) (compT sndT (compT eG (compT tG (compT fstT eF))))), ?_⟩
    intro z x a ha
    obtain ⟨u, v, huv, hzz, hxx⟩ := hF _ _ a ha
    obtain ⟨b, y, hb, hGb⟩ := htG z u hzz
    obtain ⟨u', v', huv', _, hyy⟩ := hG _ _ b hGb
    exact ⟨fork (fork a b) (fork v v'), by ev, (x, y), fork a b, fork v v', rfl,
      ⟨a, b, rfl, ha, hGb⟩, ⟨v, v', rfl, hxx, hyy⟩⟩

/-- **Second projection of a pairing.** -/
theorem snd_pair {X Y Z : RObj} (F : FRel Z X) (G : FRel Z Y) :
    (comp (sndR X Y) (pairR F G)).Equiv G := by
  obtain ⟨eG, hG⟩ := G.strict
  obtain ⟨rG, hrG⟩ := G.rel
  obtain ⟨tF, htF⟩ := F.tot
  obtain ⟨eF, hF⟩ := F.strict
  constructor
  · refine ⟨compT rG (pairT (compT fstT (compT eG (compT sndT fstT)))
      (pairT (compT sndT sndT) (compT sndT fstT))), ?_⟩
    rintro z y c ⟨p, c1, c2, rfl, ⟨a, b, rfl, _, hb⟩, ⟨a2, b2, rfl, _, hb2⟩⟩
    obtain ⟨u, v, huv, hzz, _⟩ := hG _ _ b hb
    obtain ⟨d, hd, hGd⟩ := hrG _ _ _ _ u b2 b hzz hb2 hb
    exact ⟨d, by ev, hGd⟩
  · refine ⟨pairT (pairT (compT tF (compT fstT eG)) idT)
      (pairT (compT sndT (compT eF (compT tF (compT fstT eG)))) (compT sndT eG)), ?_⟩
    intro z y b hb
    obtain ⟨u, v, huv, hzz, hyy⟩ := hG _ _ b hb
    obtain ⟨a, x, ha, hFa⟩ := htF z u hzz
    obtain ⟨u', v', huv', _, hxx⟩ := hF _ _ a hFa
    exact ⟨fork (fork a b) (fork v' v), by ev, (x, y), fork a b, fork v' v, rfl,
      ⟨a, b, rfl, hFa, hb⟩, ⟨v', v, rfl, hxx, hyy⟩⟩

/-- Pairing respects equality of morphisms. -/
theorem pair_congr {X Y Z : RObj} {F F' : FRel Z X} {G G' : FRel Z Y}
    (hF : F.Equiv F') (hG : G.Equiv G') : (pairR F G).Equiv (pairR F' G') := by
  obtain ⟨⟨e1, he1⟩, ⟨e1', he1'⟩⟩ := hF
  obtain ⟨⟨e2, he2⟩, ⟨e2', he2'⟩⟩ := hG
  constructor
  · refine ⟨pairT (compT e1 fstT) (compT e2 sndT), ?_⟩
    rintro z p c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨a', ha', hFa'⟩ := he1 _ _ a ha
    obtain ⟨b', hb', hGb'⟩ := he2 _ _ b hb
    exact ⟨fork a' b', by ev, a', b', rfl, hFa', hGb'⟩
  · refine ⟨pairT (compT e1' fstT) (compT e2' sndT), ?_⟩
    rintro z p c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨a', ha', hFa'⟩ := he1' _ _ a ha
    obtain ⟨b', hb', hGb'⟩ := he2' _ _ b hb
    exact ⟨fork a' b', by ev, a', b', rfl, hFa', hGb'⟩

/-- Every morphism into a product is the pairing of its two components. -/
theorem pair_eta {X Y Z : RObj} (K : FRel Z (prod X Y)) :
    K.Equiv (pairR (comp (fstR X Y) K) (comp (sndR X Y) K)) := by
  obtain ⟨eK, hK⟩ := K.strict
  obtain ⟨rK, hrK⟩ := K.rel
  obtain ⟨vK, hvK⟩ := K.sv
  obtain ⟨tY, htY⟩ := Y.trans
  constructor
  · refine ⟨pairT (pairT idT (compT sndT eK)) (pairT idT (compT sndT eK)), ?_⟩
    intro z p c hc
    obtain ⟨u, w, huw, _, wa, wb, rfl, hwa, hwb⟩ := hK _ _ c hc
    exact ⟨fork (fork c (fork wa wb)) (fork c (fork wa wb)), by ev,
      fork c (fork wa wb), fork c (fork wa wb), rfl,
      ⟨p, c, fork wa wb, rfl, hc, wa, wb, rfl, hwa, hwb⟩,
      ⟨p, c, fork wa wb, rfl, hc, wa, wb, rfl, hwa, hwb⟩⟩
  · refine ⟨compT rK (pairT (compT fstT (compT eK (compT fstT fstT)))
      (pairT (pairT (compT fstT (compT sndT fstT))
          (compT tY (pairT (compT sndT (compT vK (pairT (compT fstT fstT) (compT fstT sndT))))
            (compT sndT (compT sndT sndT)))))
        (compT fstT fstT))), ?_⟩
    rintro z p c ⟨i, j, rfl, ⟨p1, c1, w1, rfl, hc1, a1, b1, rfl, ha1, _⟩,
      ⟨p2, c2, w2, rfl, hc2, a2, b2, rfl, _, hb2⟩⟩
    obtain ⟨u, w, huw, hzz, _⟩ := hK _ _ c1 hc1
    obtain ⟨e12, he12, ea, eb, rfl, _, heb⟩ := hvK _ _ _ c1 c2 hc1 hc2
    obtain ⟨q2, hq2, hYq2⟩ := htY _ _ _ eb b2 heb hb2
    obtain ⟨d, hd, hKd⟩ := hrK z z p1 p u (fork a1 q2) c1 hzz ⟨a1, q2, rfl, ha1, hYq2⟩ hc1
    exact ⟨d, by ev, hKd⟩

/-- **The universal property of the product.** -/
theorem pair_unique {X Y Z : RObj} {F : FRel Z X} {G : FRel Z Y} (K : FRel Z (prod X Y))
    (h1 : (comp (fstR X Y) K).Equiv F) (h2 : (comp (sndR X Y) K).Equiv G) :
    K.Equiv (pairR F G) :=
  (pair_eta K).trans (pair_congr h1 h2)

end RObj
end Tree


/-! ## The object of truth values classifies strict predicates -/

namespace Tree
namespace RObj
open Expr

/-- Apply the result of one tree to the result of another. -/
def apT (f g : Tree) : Tree :=
  lam ρ0 (.app (.app (.const f) (.var none)) (.app (.const g) (.var none)))

theorem apT_eval {f g i u v w : Tree} (h1 : Eval f i u) (h2 : Eval g i v) (h3 : Eval u v w) :
    Eval (apT f g) i w :=
  lam_spec (Ev.app (Ev.app (.const _) (Ev.var none) h1) (Ev.app (.const _) (Ev.var none) h2) h3)

/-- As `ev`, also handling application and the creation of closures. -/
macro "ev'" : tactic => `(tactic| repeat (first
  | assumption
  | exact fstT_eval _ _
  | exact sndT_eval _ _
  | exact idT_eval _
  | exact Eval.k _ _
  | exact curry_eval _ _
  | apply pairT_eval
  | apply compT_eval
  | apply apT_eval))

/-- The tree `a` turns realizers of `p` into realizers of `q`. -/
def Imp (a : Tree) (p q : Tree → Prop) : Prop := ∀ r, p r → ∃ r', Eval a r r' ∧ q r'

theorem Imp.id (p : Tree → Prop) : Imp idT p p := fun r hr => ⟨r, idT_eval r, hr⟩

theorem omega_E_iff (p q : Tree → Prop) (c : Tree) :
    omega.E p q c ↔ ∃ a b, c = fork a b ∧ Imp a p q ∧ Imp b q p := Iff.rfl

/-- A strict predicate on an object: it implies existence and respects equality. -/
structure SPred (X : RObj) where
  P : X.carrier → Tree → Prop
  strict : ∃ e, ∀ x a, P x a → ∃ b, Eval e a b ∧ X.E x x b
  rel : ∃ e, ∀ x y a b, P x a → X.E x y b → ∃ c, Eval e (fork a b) c ∧ P y c

def SPred.Equiv {X : RObj} (P Q : SPred X) : Prop :=
  (∃ e, ∀ x a, P.P x a → ∃ b, Eval e a b ∧ Q.P x b)
  ∧ (∃ e, ∀ x a, Q.P x a → ∃ b, Eval e a b ∧ P.P x b)

/-- The characteristic morphism of a strict predicate. -/
def chi {X : RObj} (P : SPred X) : FRel X omega where
  F := fun x p c => ∃ e a b, c = fork e (fork a b) ∧ X.E x x e
    ∧ Imp a p (P.P x) ∧ Imp b (P.P x) p
  strict := by
    refine ⟨pairT fstT (fork leaf (fork idT idT)), ?_⟩
    rintro x p c ⟨e, a, b, rfl, he, _, _⟩
    exact ⟨e, fork idT idT, by ev', he, idT, idT, rfl, Imp.id p, Imp.id p⟩
  rel := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    obtain ⟨rP, hrP⟩ := P.rel
    refine ⟨pairT (compT tX (pairT (compT sX fstT) fstT))
      (pairT
        (curryT (compT rP (pairT
          (apT (compT (compT fstT (compT sndT (compT sndT sndT))) fstT)
            (apT (compT (compT sndT (compT fstT sndT)) fstT) sndT))
          (compT fstT fstT))))
        (curryT (apT (compT (compT fstT (compT fstT sndT)) fstT)
          (apT (compT (compT sndT (compT sndT (compT sndT sndT))) fstT)
            (compT rP (pairT sndT (compT sX (compT fstT fstT)))))))), ?_⟩
    rintro x x' p p' c1 c2 c3 hc1 ⟨f, g, rfl, hf, hg⟩ ⟨e, a, b, rfl, he, ha, hb⟩
    obtain ⟨sc1, hsc1, hx'x⟩ := hsX _ _ c1 hc1
    obtain ⟨e', he', hx'x'⟩ := htX _ _ _ sc1 c1 hx'x hc1
    refine ⟨_, by ev', e', _, _, rfl, hx'x', ?_, ?_⟩
    · intro r hr
      obtain ⟨r1, hr1, hp⟩ := hg r hr
      obtain ⟨r2, hr2, hPx⟩ := ha r1 hp
      obtain ⟨r3, hr3, hPx'⟩ := hrP _ _ r2 c1 hPx hc1
      exact ⟨r3, (curry_beta _ _ _ _).mpr (by ev'), hPx'⟩
    · intro r hr
      obtain ⟨r1, hr1, hPx⟩ := hrP _ _ r sc1 hr hx'x
      obtain ⟨r2, hr2, hp⟩ := hb r1 hPx
      obtain ⟨r3, hr3, hp'⟩ := hf r2 hp
      exact ⟨r3, (curry_beta _ _ _ _).mpr (by ev'), hp'⟩
  sv := by
    refine ⟨pairT
      (curryT (apT (compT (compT sndT (compT sndT sndT)) fstT)
        (apT (compT (compT fstT (compT sndT fstT)) fstT) sndT)))
      (curryT (apT (compT (compT sndT (compT sndT fstT)) fstT)
        (apT (compT (compT fstT (compT sndT sndT)) fstT) sndT))), ?_⟩
    rintro x p p' c c' ⟨e, a, b, rfl, _, ha, hb⟩ ⟨e', a', b', rfl, _, ha', hb'⟩
    refine ⟨_, by ev', _, _, rfl, ?_, ?_⟩
    · intro r hr
      obtain ⟨r1, hr1, hPx⟩ := ha r hr
      obtain ⟨r2, hr2, hp'⟩ := hb' r1 hPx
      exact ⟨r2, (curry_beta _ _ _ _).mpr (by ev'), hp'⟩
    · intro r hr
      obtain ⟨r1, hr1, hPx⟩ := ha' r hr
      obtain ⟨r2, hr2, hp⟩ := hb r1 hPx
      exact ⟨r2, (curry_beta _ _ _ _).mpr (by ev'), hp⟩
  tot := by
    refine ⟨pairT idT (fork leaf (fork idT idT)), fun x e he => ?_⟩
    exact ⟨fork e (fork idT idT), P.P x, by ev', e, idT, idT, rfl, he,
      Imp.id _, Imp.id _⟩

/-- The strict predicate classified by a morphism into the object of truth
values: the points sent to an inhabited set of realizers. -/
def pred {X : RObj} (χ : FRel X omega) : SPred X where
  P := fun x c => ∃ p a r, c = fork a r ∧ χ.F x p a ∧ p r
  strict := by
    obtain ⟨eχ, hχ⟩ := χ.strict
    refine ⟨compT fstT (compT eχ fstT), ?_⟩
    rintro x c ⟨p, a, r, rfl, ha, _⟩
    obtain ⟨u, w, huw, hxx, _⟩ := hχ _ _ a ha
    exact ⟨u, by ev', hxx⟩
  rel := by
    obtain ⟨eχ, hχ⟩ := χ.strict
    obtain ⟨rχ, hrχ⟩ := χ.rel
    refine ⟨pairT (compT rχ (pairT sndT
      (pairT (compT sndT (compT eχ (compT fstT fstT))) (compT fstT fstT)))) (compT sndT fstT), ?_⟩
    rintro x y c b ⟨p, a, r, rfl, ha, hr⟩ hb
    obtain ⟨u, w, huw, _, hpp⟩ := hχ _ _ a ha
    obtain ⟨a', ha', hχy⟩ := hrχ _ _ _ _ b w a hb hpp ha
    exact ⟨fork a' r, by ev', p, a', r, rfl, hχy, hr⟩

/-- **A strict predicate is recovered from its characteristic morphism.** -/
theorem pred_chi {X : RObj} (P : SPred X) : (pred (chi P)).Equiv P := by
  obtain ⟨eP, heP⟩ := P.strict
  constructor
  · refine ⟨apT (compT fstT (compT sndT fstT)) sndT, ?_⟩
    rintro x c ⟨p, i, r, rfl, ⟨e, a, b, rfl, _, ha, _⟩, hr⟩
    obtain ⟨r', hr', hPx⟩ := ha r hr
    exact ⟨r', by ev', hPx⟩
  · refine ⟨pairT (pairT eP (fork leaf (fork idT idT))) idT, fun x r hr => ?_⟩
    obtain ⟨e, he, hxx⟩ := heP x r hr
    exact ⟨fork (fork e (fork idT idT)) r, by ev', P.P x, _, r, rfl,
      ⟨e, idT, idT, rfl, hxx, Imp.id _, Imp.id _⟩, hr⟩

/-- **A morphism into the object of truth values is recovered from the
predicate it classifies.** -/
theorem chi_pred {X : RObj} (χ : FRel X omega) : (chi (pred χ)).Equiv χ := by
  obtain ⟨eχ, hχ⟩ := χ.strict
  obtain ⟨rχ, hrχ⟩ := χ.rel
  obtain ⟨vχ, hvχ⟩ := χ.sv
  obtain ⟨tχ, htχ⟩ := χ.tot
  constructor
  · refine ⟨compT rχ (pairT fstT (pairT
      (pairT
        (curryT (apT (compT (compT sndT sndT) fstT) (pairT (compT tχ (compT fstT fstT)) sndT)))
        (curryT (apT
          (compT sndT (compT vχ (pairT (compT tχ (compT fstT fstT))
            (compT fstT (apT (compT (compT fstT sndT) fstT) sndT)))))
          (compT sndT (apT (compT (compT fstT sndT) fstT) sndT)))))
      (compT tχ fstT))), ?_⟩
    rintro x p c ⟨e, a, b, rfl, he, ha, hb⟩
    obtain ⟨c0, p0, hc0, hχ0⟩ := htχ x e he
    have hW : omega.E p0 p (fork
        (curryAt (apT (compT (compT sndT sndT) fstT) (pairT (compT tχ (compT fstT fstT)) sndT))
          (fork e (fork a b)))
        (curryAt (apT
          (compT sndT (compT vχ (pairT (compT tχ (compT fstT fstT))
            (compT fstT (apT (compT (compT fstT sndT) fstT) sndT)))))
          (compT sndT (apT (compT (compT fstT sndT) fstT) sndT)))
          (fork e (fork a b)))) := by
      refine ⟨_, _, rfl, ?_, ?_⟩
      · intro r hr
        obtain ⟨r', hr', hp⟩ := hb (fork c0 r) ⟨p0, c0, r, rfl, hχ0, hr⟩
        exact ⟨r', (curry_beta _ _ _ _).mpr (by ev'), hp⟩
      · intro r hr
        obtain ⟨j, hj, p1, a1, r1, rfl, hχ1, hr1⟩ := ha r hr
        obtain ⟨w, hw, f, g, rfl, _, hg⟩ := hvχ _ _ _ c0 a1 hχ0 hχ1
        obtain ⟨r2, hr2, hp0⟩ := hg r1 hr1
        exact ⟨r2, (curry_beta _ _ _ _).mpr (by ev'), hp0⟩
    obtain ⟨d, hd, hχd⟩ := hrχ _ _ _ _ e _ c0 he hW hχ0
    exact ⟨d, by ev', hχd⟩
  · refine ⟨pairT (compT fstT eχ) (pairT (curryT idT)
      (curryT (apT (compT fstT (compT vχ (pairT (compT fstT sndT) fstT))) (compT sndT sndT)))),
      ?_⟩
    intro x p c hc
    obtain ⟨u, w, huw, hxx, _⟩ := hχ _ _ c hc
    refine ⟨_, by ev', u, _, _, rfl, hxx, ?_, ?_⟩
    · intro r hr
      exact ⟨fork c r, (curry_beta _ _ _ _).mpr (idT_eval _), p, c, r, rfl, hc, hr⟩
    · rintro j ⟨p1, a1, r1, rfl, hχ1, hr1⟩
      obtain ⟨w', hw', f, g, rfl, hf, _⟩ := hvχ _ _ _ a1 c hχ1 hc
      obtain ⟨r2, hr2, hp⟩ := hf r1 hr1
      exact ⟨r2, (curry_beta _ _ _ _).mpr (by ev'), hp⟩

end RObj
end Tree


namespace Tree
namespace RObj
open Expr

/-- Classification respects equality of morphisms. -/
theorem pred_congr {X : RObj} {χ χ' : FRel X omega} (h : χ.Equiv χ') :
    (pred χ).Equiv (pred χ') := by
  obtain ⟨⟨e1, he1⟩, ⟨e2, he2⟩⟩ := h
  constructor
  · refine ⟨pairT (compT e1 fstT) sndT, ?_⟩
    rintro x c ⟨p, a, r, rfl, ha, hr⟩
    obtain ⟨a', ha', hχ'⟩ := he1 _ _ a ha
    exact ⟨fork a' r, by ev', p, a', r, rfl, hχ', hr⟩
  · refine ⟨pairT (compT e2 fstT) sndT, ?_⟩
    rintro x c ⟨p, a, r, rfl, ha, hr⟩
    obtain ⟨a', ha', hχ⟩ := he2 _ _ a ha
    exact ⟨fork a' r, by ev', p, a', r, rfl, hχ, hr⟩

theorem chi_congr_half {X : RObj} {P P' : SPred X}
    (h1 : ∃ e, ∀ x a, P.P x a → ∃ b, Eval e a b ∧ P'.P x b)
    (h2 : ∃ e, ∀ x a, P'.P x a → ∃ b, Eval e a b ∧ P.P x b) :
    ∃ e, ∀ x p a, (chi P).F x p a → ∃ b, Eval e a b ∧ (chi P').F x p b := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  refine ⟨pairT fstT (pairT
    (curryT (compT e1 (apT (compT (compT fstT sndT) fstT) sndT)))
    (curryT (apT (compT (compT sndT sndT) fstT) (compT e2 sndT)))), ?_⟩
  rintro x p c ⟨e, a, b, rfl, he, ha, hb⟩
  refine ⟨_, by ev', e, _, _, rfl, he, ?_, ?_⟩
  · intro r hr
    obtain ⟨r1, hr1, hPx⟩ := ha r hr
    obtain ⟨r2, hr2, hP'x⟩ := he1 _ r1 hPx
    exact ⟨r2, (curry_beta _ _ _ _).mpr (by ev'), hP'x⟩
  · intro r hr
    obtain ⟨r1, hr1, hPx⟩ := he2 _ r hr
    obtain ⟨r2, hr2, hp⟩ := hb r1 hPx
    exact ⟨r2, (curry_beta _ _ _ _).mpr (by ev'), hp⟩

/-- Characteristic morphisms respect equivalence of predicates. -/
theorem chi_congr {X : RObj} {P P' : SPred X} (h : P.Equiv P') : (chi P).Equiv (chi P') :=
  ⟨chi_congr_half h.1 h.2, chi_congr_half h.2 h.1⟩

/-- **Classification.** Morphisms into the object of truth values, up to
equality, correspond exactly to strict predicates, up to equivalence: `chi`
and `pred` are mutually inverse and both respect the equivalences. -/
theorem classification {X : RObj} :
    (∀ P : SPred X, (pred (chi P)).Equiv P) ∧ (∀ χ : FRel X omega, (chi (pred χ)).Equiv χ)
    ∧ (∀ P P' : SPred X, P.Equiv P' → (chi P).Equiv (chi P'))
    ∧ (∀ χ χ' : FRel X omega, χ.Equiv χ' → (pred χ).Equiv (pred χ')) :=
  ⟨pred_chi, chi_pred, fun _ _ => chi_congr, fun _ _ => pred_congr⟩

end RObj
end Tree


end TreeCalculus

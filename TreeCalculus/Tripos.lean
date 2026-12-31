import TreeCalculus.Typed

namespace TreeCalculus

universe u v

/-! ## The realizability tripos over trees

Predicates on a set, valued in sets of realizers, ordered by realizable
entailment. They form a tripos: each fibre is a Heyting prealgebra,
reindexing has both adjoints, and there is a generic predicate. By the
tripos-to-topos construction this presents the realizability topos. -/

namespace Tree
open Expr

/-- A realizability predicate on `X`: each point has a set of realizers. -/
def RPred (X : Type) : Type := X → Tree → Prop

/-- Entailment relative to an application: one element turns realizers of
`φ` into realizers of `ψ`, uniformly in the point. -/
def Entails (App : Tree → Tree → Tree → Prop) {X : Type} (φ ψ : RPred X) : Prop :=
  ∃ e, ∀ x a, φ x a → ∃ b, App e a b ∧ ψ x b

/-- **The tripos of the tree calculus is the tripos of the Kleene algebra.**
The two entailment relations coincide on every set, so the two
realizability toposes are the same. -/
theorem entails_iff_kleene {X : Type} (φ ψ : RPred X) :
    Entails Eval φ ψ ↔ Entails KApp φ ψ := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨r, hr⟩ := eval_to_kleene
    obtain ⟨m, _, hm⟩ := hr e
    exact ⟨m, fun x a ha => by
      obtain ⟨b, hb, hψ⟩ := he x a ha
      exact ⟨b, hm a b hb, hψ⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨u, hu⟩ := exists_universal
    obtain ⟨m, _, hm⟩ := hu p
    exact ⟨m, fun x a ha => by
      obtain ⟨b, hb, hψ⟩ := hp x a ha
      exact ⟨b, (hm a b).mp hb, hψ⟩⟩

/-- Entailment over the tree calculus. -/
abbrev Ent {X : Type} (φ ψ : RPred X) : Prop := Entails Eval φ ψ

theorem Ent.refl {X : Type} (φ : RPred X) : Ent φ φ :=
  ⟨idT, fun _ a ha => ⟨a, idT_eval a, ha⟩⟩

theorem Ent.trans {X : Type} {φ ψ χ : RPred X} (h1 : Ent φ ψ) (h2 : Ent ψ χ) : Ent φ χ := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨compT g f, fun x a ha => ?_⟩
  obtain ⟨b, hb, hψ⟩ := hf x a ha
  obtain ⟨c, hc, hχ⟩ := hg x b hψ
  exact ⟨c, lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) hb) hc), hχ⟩

/-! ### The Heyting structure of each fibre -/

def rtop {X : Type} : RPred X := fun _ _ => True
def rbot {X : Type} : RPred X := fun _ _ => False
def rand {X : Type} (φ ψ : RPred X) : RPred X :=
  fun x c => ∃ a b, c = fork a b ∧ φ x a ∧ ψ x b
def ror {X : Type} (φ ψ : RPred X) : RPred X :=
  fun x c => (∃ a, c = fork leaf a ∧ φ x a) ∨ (∃ b, c = fork (stem leaf) b ∧ ψ x b)
def rimp {X : Type} (φ ψ : RPred X) : RPred X :=
  fun x e => ∀ a, φ x a → ∃ b, Eval e a b ∧ ψ x b

theorem ent_top {X : Type} (φ : RPred X) : Ent φ rtop :=
  ⟨idT, fun _ a _ => ⟨a, idT_eval a, trivial⟩⟩

theorem bot_ent {X : Type} (φ : RPred X) : Ent rbot φ :=
  ⟨leaf, fun _ _ h => False.elim h⟩

theorem and_left {X : Type} (φ ψ : RPred X) : Ent (rand φ ψ) φ :=
  ⟨fstT, by rintro x c ⟨a, b, rfl, ha, _⟩; exact ⟨a, fstT_eval _ _, ha⟩⟩

theorem and_right {X : Type} (φ ψ : RPred X) : Ent (rand φ ψ) ψ :=
  ⟨sndT, by rintro x c ⟨a, b, rfl, _, hb⟩; exact ⟨b, sndT_eval _ _, hb⟩⟩

theorem and_intro {X : Type} {χ φ ψ : RPred X} (h1 : Ent χ φ) (h2 : Ent χ ψ) :
    Ent χ (rand φ ψ) := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨lam ρ0 (consE (.app (.const f) (.var none)) (.app (.const g) (.var none))),
    fun x c hc => ?_⟩
  obtain ⟨a, ha, hφ⟩ := hf x c hc
  obtain ⟨b, hb, hψ⟩ := hg x c hc
  exact ⟨fork a b, lam_spec (consE_ev (Ev.app (.const _) (Ev.var none) ha)
    (Ev.app (.const _) (Ev.var none) hb)), a, b, rfl, hφ, hψ⟩

theorem or_inl {X : Type} (φ ψ : RPred X) : Ent φ (ror φ ψ) :=
  ⟨stem leaf, fun _ a ha => ⟨fork leaf a, Eval.stem _ _, .inl ⟨a, rfl, ha⟩⟩⟩

theorem or_inr {X : Type} (φ ψ : RPred X) : Ent ψ (ror φ ψ) :=
  ⟨stem (stem leaf), fun _ b hb => ⟨fork (stem leaf) b, Eval.stem _ _, .inr ⟨b, rfl, hb⟩⟩⟩

theorem or_elim {X : Type} {φ ψ χ : RPred X} (h1 : Ent φ χ) (h2 : Ent ψ χ) :
    Ent (ror φ ψ) χ := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨lam ρ0 (.app (.app (tri (.const f) (.const (fork leaf g)) (.const leaf))
    (.app (.const fstT) (.var none))) (.app (.const sndT) (.var none))), fun x c hc => ?_⟩
  rcases hc with ⟨a, rfl, ha⟩ | ⟨b, rfl, hb⟩
  · obtain ⟨r, hr, hχ⟩ := hf x a ha
    exact ⟨r, lam_spec (Ev.app
      (Ev.app (tri_ev (.const _) (.const _) (.const _))
        (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) (Eval.tleaf _ _ _))
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hr), hχ⟩
  · obtain ⟨r, hr, hχ⟩ := hg x b hb
    exact ⟨r, lam_spec (Ev.app
      (Ev.app (tri_ev (.const _) (.const _) (.const _))
        (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) (Eval.tstem (Eval.k _ _)))
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hr), hχ⟩

/-- **Implication is right adjoint to conjunction.** -/
theorem imp_adj {X : Type} (χ φ ψ : RPred X) : Ent (rand χ φ) ψ ↔ Ent χ (rimp φ ψ) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨curryT e, fun x c hc => ⟨curryAt e c, curry_eval e c, fun a ha => ?_⟩⟩
    obtain ⟨b, hb, hψ⟩ := he x (fork c a) ⟨c, a, rfl, hc, ha⟩
    exact ⟨b, (curry_beta _ _ _ _).mpr hb, hψ⟩
  · rintro ⟨g, hg⟩
    refine ⟨uncurryT g, ?_⟩
    rintro x p ⟨c, a, rfl, hc, ha⟩
    obtain ⟨m, hm, himp⟩ := hg x c hc
    obtain ⟨b, hb, hψ⟩ := himp a ha
    exact ⟨b, lam_spec (Ev.app
      (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) (fstT_eval _ _)) hm)
      (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hb), hψ⟩

/-! ### Reindexing and its adjoints -/

/-- Reindexing along a function. It preserves all the connectives on the nose. -/
def reindex {X Y : Type} (f : X → Y) (ψ : RPred Y) : RPred X := fun x => ψ (f x)

theorem reindex_mono {X Y : Type} (f : X → Y) {ψ ψ' : RPred Y} (h : Ent ψ ψ') :
    Ent (reindex f ψ) (reindex f ψ') := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x a ha => he (f x) a ha⟩

/-- Existential quantification along `f`. -/
def rex {X Y : Type} (f : X → Y) (φ : RPred X) : RPred Y :=
  fun y a => ∃ x, f x = y ∧ φ x a

/-- Universal quantification along `f`. A realizer is a function of a dummy
argument, so that it exists uniformly even over an empty fibre. -/
def rall {X Y : Type} (f : X → Y) (φ : RPred X) : RPred Y :=
  fun y e => ∀ x, f x = y → ∀ c : Tree, ∃ b, Eval e c b ∧ φ x b

/-- **Existential quantification is left adjoint to reindexing.** -/
theorem ex_adj {X Y : Type} (f : X → Y) (φ : RPred X) (ψ : RPred Y) :
    Ent (rex f φ) ψ ↔ Ent φ (reindex f ψ) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, fun x a ha => he (f x) a ⟨x, rfl, ha⟩⟩
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    rintro y a ⟨x, rfl, ha⟩
    exact he x a ha

/-- **Universal quantification is right adjoint to reindexing.** -/
theorem all_adj {X Y : Type} (f : X → Y) (φ : RPred X) (ψ : RPred Y) :
    Ent (reindex f ψ) φ ↔ Ent ψ (rall f φ) := by
  constructor
  · rintro ⟨e, he⟩
    let dE : Expr (Option (Option Empty)) := .app (.const e) (.var (some none))
    refine ⟨lam ρ0 (abs dE), fun y a ha =>
      ⟨lam (ext ρ0 a) dE, lam_spec (lam_ev _ _), ?_⟩⟩
    rintro x rfl c
    obtain ⟨b, hb, hφ⟩ := he x a ha
    exact ⟨b, lam_spec (Ev.app (.const _) (Ev.var (some none)) hb), hφ⟩
  · rintro ⟨g, hg⟩
    refine ⟨lam ρ0 (.app (.app (.const g) (.var none)) (.const leaf)), fun x a ha => ?_⟩
    obtain ⟨m, hm, hall⟩ := hg (f x) a ha
    obtain ⟨b, hb, hφ⟩ := hall x rfl leaf
    exact ⟨b, lam_spec (Ev.app (Ev.app (.const _) (Ev.var none) hm) (.const _) hb), hφ⟩

/-- **Beck–Chevalley for ∃.** Quantifying then reindexing equals reindexing
then quantifying, across a pullback square. -/
theorem ex_beck_chevalley {X Y Z : Type} (f : X → Y) (g : Z → Y) (φ : RPred X) (z : Z)
    (a : Tree) :
    reindex g (rex f φ) z a
      ↔ rex (fun p : {p : X × Z // f p.1 = g p.2} => p.1.2)
          (reindex (fun p : {p : X × Z // f p.1 = g p.2} => p.1.1) φ) z a := by
  constructor
  · rintro ⟨x, hx, ha⟩
    exact ⟨⟨(x, z), hx⟩, rfl, ha⟩
  · rintro ⟨⟨⟨x, z'⟩, hp⟩, rfl, ha⟩
    exact ⟨x, hp, ha⟩

/-- **Beck–Chevalley for ∀.** -/
theorem all_beck_chevalley {X Y Z : Type} (f : X → Y) (g : Z → Y) (φ : RPred X) (z : Z)
    (e : Tree) :
    reindex g (rall f φ) z e
      ↔ rall (fun p : {p : X × Z // f p.1 = g p.2} => p.1.2)
          (reindex (fun p : {p : X × Z // f p.1 = g p.2} => p.1.1) φ) z e := by
  constructor
  · rintro h ⟨⟨x, z'⟩, hp⟩ rfl c
    exact h x hp c
  · intro h x hx c
    exact h ⟨(x, z), hx⟩ rfl c

/-- The generic predicate, on the set of all sets of realizers. -/
def generic : RPred (Tree → Prop) := fun S a => S a

/-- **Every predicate is a reindexing of the generic one.** -/
theorem generic_spec {X : Type} (φ : RPred X) : reindex φ generic = φ := rfl

/-! ### The logic: excluded middle holds exactly for decidable properties of code -/

/-- The predicate on trees realized at `t` by `t` itself: knowing the code. -/
def codeOf : RPred Tree := fun t a => a = t

/-- A property of trees as a predicate with no computational content. -/
def propOf (P : Tree → Prop) : RPred Tree := fun t _ => P t

/-- **Excluded middle and decidability.** Given the code of `t`, the logic
proves `P t ∨ ¬ P t` exactly when some tree decides `P`. -/
theorem lem_iff_decidable (P : Tree → Prop) :
    Ent codeOf (ror (propOf P) (rimp (propOf P) rbot))
      ↔ ∃ d, ∀ t, (P t → Eval d t tt) ∧ (¬ P t → Eval d t ff) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨lam ρ0 (.app (.const isLeafT) (.app (.const fstT) (.app (.const e) (.var none)))),
      fun t => ⟨fun hP => ?_, fun hP => ?_⟩⟩
    · obtain ⟨b, hb, h⟩ := he t t rfl
      rcases h with ⟨a, rfl, _⟩ | ⟨m, rfl, hm⟩
      · exact lam_spec (Ev.app (.const _)
          (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) hb) (fstT_eval _ _))
          (Eval.tleaf _ _ _))
      · obtain ⟨_, _, hf⟩ := hm leaf hP
        exact False.elim hf
    · obtain ⟨b, hb, h⟩ := he t t rfl
      rcases h with ⟨a, rfl, ha⟩ | ⟨m, rfl, _⟩
      · exact absurd ha hP
      · exact lam_spec (Ev.app (.const _)
          (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) hb) (fstT_eval _ _))
          (Eval.tstem (Eval.k _ _)))
  · rintro ⟨d, hd⟩
    refine ⟨lam ρ0 (consE (.app (.const (fork (fork (stem leaf) (fork leaf leaf)) leaf))
      (.app (.const d) (.var none))) (.const leaf)), ?_⟩
    rintro t a rfl
    cases Classical.em (P a) with
    | inl hP =>
      exact ⟨fork leaf leaf, lam_spec (consE_ev
        (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) ((hd a).1 hP))
          (Eval.tstem (Eval.k _ _))) (.const _)), .inl ⟨leaf, rfl, hP⟩⟩
    | inr hP =>
      exact ⟨fork (stem leaf) leaf, lam_spec (consE_ev
        (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) ((hd a).2 hP))
          (Eval.tleaf _ _ _)) (.const _)),
        .inr ⟨leaf, rfl, fun _ h => absurd h hP⟩⟩

/-- **The logic is not Boolean.** Excluded middle fails for the property
"applied to a leaf, the result is a leaf", which depends only on behaviour. -/
theorem lem_fails :
    ¬ Ent codeOf (ror (propOf fun t => Eval t leaf leaf)
        (rimp (propOf fun t => Eval t leaf leaf) rbot)) := by
  intro h
  obtain ⟨d, hd⟩ := (lem_iff_decidable _).mp h
  have hne : ∀ t, Eval d t tt → Eval d t ff → False := fun t h1 h2 => by cases h1.det h2
  have htot : ∀ t, Eval d t tt ∨ Eval d t ff := fun t =>
    (Classical.em (Eval t leaf leaf)).elim (fun h => .inl ((hd t).1 h))
      (fun h => .inr ((hd t).2 h))
  have hin : ∀ t, Eval d t tt → Eval t leaf leaf := fun t h =>
    Classical.byContradiction fun hn => hne t h ((hd t).2 hn)
  have hext : ∀ t s, BehEq t s → (Eval d t tt ↔ Eval d s tt) := fun t s hb =>
    ⟨fun h => (hd s).1 ((hb leaf leaf).mp (hin t h)),
     fun h => (hd t).1 ((hb leaf leaf).mpr (hin s h))⟩
  cases rice d htot hext with
  | inl h =>
    have := hin leaf (h leaf)
    cases this
  | inr h => exact hne _ ((hd (fork leaf leaf)).1 (Eval.k _ _)) (h _)

end Tree


/-! ## Assemblies over trees

The category of assemblies: sets whose elements carry realizers, and
functions that are tracked by a tree. It has finite limits, exponentials and
a natural numbers object. Partitioned assemblies are projective, they are
closed under finite limits, and every assembly is covered by one. These are
the hypotheses under which assemblies are the regular completion, and the
realizability topos the exact completion, of the partitioned assemblies. -/

namespace Tree
open Expr

/-- An assembly: a set, with a nonempty set of realizers for each element. -/
structure Asm where
  carrier : Type
  real : carrier → Tree → Prop
  inhab : ∀ x, ∃ a, real x a

namespace Asm

/-- The tree `e` tracks the function `f`. -/
def Tracks (X Y : Asm) (e : Tree) (f : X.carrier → Y.carrier) : Prop :=
  ∀ x a, X.real x a → ∃ b, Eval e a b ∧ Y.real (f x) b

/-- A morphism of assemblies: a function that some tree tracks. -/
structure Hom (X Y : Asm) where
  fn : X.carrier → Y.carrier
  tracked : ∃ e, Tracks X Y e fn

theorem Hom.ext {X Y : Asm} {f g : Hom X Y} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; cases h; rfl

def id (X : Asm) : Hom X X :=
  ⟨fun x => x, idT, fun _ a ha => ⟨a, idT_eval a, ha⟩⟩

def comp {X Y Z : Asm} (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨fun x => g.fn (f.fn x), by
    obtain ⟨e1, h1⟩ := f.tracked
    obtain ⟨e2, h2⟩ := g.tracked
    refine ⟨compT e2 e1, fun x a ha => ?_⟩
    obtain ⟨b, hb, hY⟩ := h1 x a ha
    obtain ⟨c, hc, hZ⟩ := h2 _ b hY
    exact ⟨c, lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) hb) hc), hZ⟩⟩

theorem comp_id {X Y : Asm} (f : Hom X Y) : comp f (id X) = f := rfl
theorem id_comp {X Y : Asm} (f : Hom X Y) : comp (id Y) f = f := rfl
theorem comp_assoc {W X Y Z : Asm} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X) :
    comp (comp h g) f = comp h (comp g f) := rfl

/-! ### Finite limits -/

/-- The terminal assembly. -/
def one : Asm := ⟨Unit, fun _ a => a = leaf, fun _ => ⟨leaf, rfl⟩⟩

def toOne (X : Asm) : Hom X one :=
  ⟨fun _ => (), fork leaf leaf, fun _ _ _ => ⟨leaf, Eval.k _ _, rfl⟩⟩

theorem toOne_unique {X : Asm} (f g : Hom X one) : f = g := Hom.ext (funext fun _ => rfl)

/-- Binary products. -/
def prod (X Y : Asm) : Asm :=
  ⟨X.carrier × Y.carrier,
   fun p c => ∃ a b, c = fork a b ∧ X.real p.1 a ∧ Y.real p.2 b,
   fun p => by
     obtain ⟨a, ha⟩ := X.inhab p.1
     obtain ⟨b, hb⟩ := Y.inhab p.2
     exact ⟨fork a b, a, b, rfl, ha, hb⟩⟩

def fst (X Y : Asm) : Hom (prod X Y) X :=
  ⟨fun p => p.1, fstT, by rintro p c ⟨a, b, rfl, ha, _⟩; exact ⟨a, fstT_eval _ _, ha⟩⟩

def snd (X Y : Asm) : Hom (prod X Y) Y :=
  ⟨fun p => p.2, sndT, by rintro p c ⟨a, b, rfl, _, hb⟩; exact ⟨b, sndT_eval _ _, hb⟩⟩

def pair {X Y Z : Asm} (f : Hom Z X) (g : Hom Z Y) : Hom Z (prod X Y) :=
  ⟨fun z => (f.fn z, g.fn z), by
    obtain ⟨e1, h1⟩ := f.tracked
    obtain ⟨e2, h2⟩ := g.tracked
    refine ⟨lam ρ0 (consE (.app (.const e1) (.var none)) (.app (.const e2) (.var none))),
      fun z c hc => ?_⟩
    obtain ⟨a, ha, hX⟩ := h1 z c hc
    obtain ⟨b, hb, hY⟩ := h2 z c hc
    exact ⟨fork a b, lam_spec (consE_ev (Ev.app (.const _) (Ev.var none) ha)
      (Ev.app (.const _) (Ev.var none) hb)), a, b, rfl, hX, hY⟩⟩

theorem fst_pair {X Y Z : Asm} (f : Hom Z X) (g : Hom Z Y) : comp (fst X Y) (pair f g) = f := rfl
theorem snd_pair {X Y Z : Asm} (f : Hom Z X) (g : Hom Z Y) : comp (snd X Y) (pair f g) = g := rfl

theorem pair_unique {X Y Z : Asm} {f : Hom Z X} {g : Hom Z Y} {h : Hom Z (prod X Y)}
    (h1 : comp (fst X Y) h = f) (h2 : comp (snd X Y) h = g) : h = pair f g := by
  subst h1 h2
  exact Hom.ext rfl

/-- Equalizers. -/
def eqz {X Y : Asm} (f g : Hom X Y) : Asm :=
  ⟨{x : X.carrier // f.fn x = g.fn x}, fun x a => X.real x.1 a, fun x => X.inhab x.1⟩

def eqzMap {X Y : Asm} (f g : Hom X Y) : Hom (eqz f g) X :=
  ⟨fun x => x.1, idT, fun _ a ha => ⟨a, idT_eval a, ha⟩⟩

theorem eqz_cond {X Y : Asm} (f g : Hom X Y) : comp f (eqzMap f g) = comp g (eqzMap f g) :=
  Hom.ext (funext fun x => x.2)

def eqzLift {X Y Z : Asm} {f g : Hom X Y} (h : Hom Z X) (hh : comp f h = comp g h) :
    Hom Z (eqz f g) :=
  ⟨fun z => ⟨h.fn z, congrFun (congrArg Hom.fn hh) z⟩, h.tracked⟩

theorem eqzLift_spec {X Y Z : Asm} {f g : Hom X Y} (h : Hom Z X) (hh : comp f h = comp g h) :
    comp (eqzMap f g) (eqzLift h hh) = h := rfl

theorem eqzLift_unique {X Y Z : Asm} {f g : Hom X Y} (h : Hom Z X) (hh : comp f h = comp g h)
    (k : Hom Z (eqz f g)) (hk : comp (eqzMap f g) k = h) : k = eqzLift h hh := by
  subst hk
  exact Hom.ext rfl

/-! ### Exponentials -/

/-- The exponential: tracked functions, realized by their trackers. -/
def exp (X Y : Asm) : Asm :=
  ⟨Hom X Y, fun h e => Tracks X Y e h.fn, fun h => h.tracked⟩

def ev (X Y : Asm) : Hom (prod (exp X Y) X) Y :=
  ⟨fun p => p.1.fn p.2,
   lam ρ0 (.app (.app (.const fstT) (.var none)) (.app (.const sndT) (.var none))), by
     rintro p c ⟨e, a, rfl, he, ha⟩
     obtain ⟨b, hb, hY⟩ := he p.2 a ha
     exact ⟨b, lam_spec (Ev.app (Ev.app (.const _) (Ev.var none) (fstT_eval _ _))
       (Ev.app (.const _) (Ev.var none) (sndT_eval _ _)) hb), hY⟩⟩

def curry {X Y Z : Asm} (f : Hom (prod Z X) Y) : Hom Z (exp X Y) :=
  ⟨fun z => ⟨fun x => f.fn (z, x), by
      obtain ⟨e, he⟩ := f.tracked
      obtain ⟨c, hc⟩ := Z.inhab z
      refine ⟨curryAt e c, fun x a ha => ?_⟩
      obtain ⟨b, hb, hY⟩ := he (z, x) (fork c a) ⟨c, a, rfl, hc, ha⟩
      exact ⟨b, (curry_beta _ _ _ _).mpr hb, hY⟩⟩, by
    obtain ⟨e, he⟩ := f.tracked
    refine ⟨curryT e, fun z c hc => ⟨curryAt e c, curry_eval e c, fun x a ha => ?_⟩⟩
    obtain ⟨b, hb, hY⟩ := he (z, x) (fork c a) ⟨c, a, rfl, hc, ha⟩
    exact ⟨b, (curry_beta _ _ _ _).mpr hb, hY⟩⟩

/-- **The universal property of the exponential.** -/
theorem ev_curry {X Y Z : Asm} (f : Hom (prod Z X) Y) :
    comp (ev X Y) (pair (comp (curry f) (fst Z X)) (snd Z X)) = f := rfl

theorem curry_unique {X Y Z : Asm} (f : Hom (prod Z X) Y) (g : Hom Z (exp X Y))
    (hg : comp (ev X Y) (pair (comp g (fst Z X)) (snd Z X)) = f) : g = curry f := by
  subst hg
  exact Hom.ext rfl

/-! ### Natural numbers -/

/-- The natural numbers object: each number is realized by its numeral. -/
def nno : Asm := ⟨Nat, fun n a => a = num n, fun n => ⟨num n, rfl⟩⟩

def zero : Hom one nno :=
  ⟨fun _ => (0 : Nat), fork leaf leaf, fun _ _ _ => ⟨leaf, Eval.k _ _, rfl⟩⟩

def succ : Hom nno nno :=
  ⟨fun (n : Nat) => n + 1, leaf, by rintro (n : Nat) a rfl; exact ⟨num (n + 1), Eval.leaf _, rfl⟩⟩

/-- The function defined by iteration. -/
def iterFn {X : Asm} (x0 : Hom one X) (s : Hom X X) : Nat → X.carrier
  | 0 => x0.fn ()
  | n + 1 => s.fn (iterFn x0 s n)

def natRec {X : Asm} (x0 : Hom one X) (s : Hom X X) : Hom nno X :=
  ⟨iterFn x0 s, by
    obtain ⟨e0, h0⟩ := x0.tracked
    obtain ⟨es, hs⟩ := s.tracked
    obtain ⟨a0, ha0, hX0⟩ := h0 () leaf rfl
    obtain ⟨it, hit0, hit1, _⟩ := cata a0 es leaf
    have key : ∀ n, ∃ b, Eval it (num n) b ∧ X.real (iterFn x0 s n) b := by
      intro n
      induction n with
      | zero => exact ⟨a0, hit0, hX0⟩
      | succ n ih =>
        obtain ⟨b, hb, hXb⟩ := ih
        obtain ⟨c, hc, hXc⟩ := hs _ b hXb
        exact ⟨c, hit1 _ _ _ hb hc, hXc⟩
    refine ⟨it, ?_⟩
    rintro n a rfl
    exact key n⟩

theorem natRec_zero {X : Asm} (x0 : Hom one X) (s : Hom X X) :
    comp (natRec x0 s) zero = x0 := Hom.ext (funext fun u => by cases u; rfl)

theorem natRec_succ {X : Asm} (x0 : Hom one X) (s : Hom X X) :
    comp (natRec x0 s) succ = comp s (natRec x0 s) := Hom.ext (funext fun _ => rfl)

/-- **The natural numbers object is universal.** -/
theorem natRec_unique {X : Asm} (x0 : Hom one X) (s : Hom X X) (h : Hom nno X)
    (h0 : comp h zero = x0) (h1 : comp h succ = comp s h) : h = natRec x0 s := by
  apply Hom.ext
  funext n
  show h.fn n = iterFn x0 s n
  induction n with
  | zero => exact congrFun (congrArg Hom.fn h0) ()
  | succ n ih =>
    have e : h.fn (n + 1) = s.fn (h.fn n) := congrFun (congrArg Hom.fn h1) n
    show h.fn (n + 1) = s.fn (iterFn x0 s n)
    rw [e, ih]

/-! ### Sets inside assemblies -/

/-- The codiscrete assembly on a set: every tree realizes every element. -/
def nabla (S : Type) : Asm := ⟨S, fun _ _ => True, fun _ => ⟨leaf, trivial⟩⟩

/-- **Global sections are left adjoint to `nabla`.** Every function into a
set is a morphism into its codiscrete assembly, in exactly one way. -/
def toNabla {X : Asm} {S : Type} (f : X.carrier → S) : Hom X (nabla S) :=
  ⟨f, idT, fun _ a _ => ⟨a, idT_eval a, trivial⟩⟩

theorem toNabla_fn {X : Asm} {S : Type} (f : X.carrier → S) : (toNabla f).fn = f := rfl

theorem toNabla_unique {X : Asm} {S : Type} (g : Hom X (nabla S)) : g = toNabla g.fn :=
  Hom.ext rfl

/-! ### Partitioned assemblies and projectivity -/

/-- An assembly is partitioned when each element has exactly one realizer. -/
def Partitioned (X : Asm) : Prop := ∀ x a b, X.real x a → X.real x b → a = b

/-- An assembly is modest when a realizer determines the element. -/
def Modest (X : Asm) : Prop := ∀ x y a, X.real x a → X.real y a → x = y

/-- A cover: a surjection along which realizers can be lifted by a tree. -/
def IsCover {X Y : Asm} (f : Hom X Y) : Prop :=
  ∃ s, ∀ y b, Y.real y b → ∃ x a, f.fn x = y ∧ Eval s b a ∧ X.real x a

/-- The canonical partitioned assembly over `X`: elements with a chosen
realizer. -/
def cov (X : Asm) : Asm :=
  ⟨{p : X.carrier × Tree // X.real p.1 p.2}, fun p b => b = p.1.2, fun p => ⟨p.1.2, rfl⟩⟩

def covMap (X : Asm) : Hom (cov X) X :=
  ⟨fun p => p.1.1, idT, by rintro p b rfl; exact ⟨p.1.2, idT_eval _, p.2⟩⟩

theorem cov_partitioned (X : Asm) : Partitioned (cov X) := by
  rintro p a b rfl rfl
  rfl

/-- **Enough projectives.** Every assembly is covered by a partitioned one. -/
theorem covMap_cover (X : Asm) : IsCover (covMap X) :=
  ⟨idT, fun y b hb => ⟨⟨(y, b), hb⟩, b, rfl, idT_eval b, rfl⟩⟩

/-- **Partitioned assemblies are projective.** A morphism from a partitioned
assembly lifts along any cover. -/
theorem partitioned_projective {Q X Y : Asm} (hQ : Partitioned Q) (f : Hom X Y)
    (hf : IsCover f) (g : Hom Q Y) : ∃ h : Hom Q X, comp f h = g := by
  obtain ⟨e, he⟩ := g.tracked
  obtain ⟨s, hs⟩ := hf
  have key : ∀ q, ∃ x, f.fn x = g.fn q
      ∧ ∀ a, Q.real q a → ∃ c, Eval (compT s e) a c ∧ X.real x c := by
    intro q
    obtain ⟨a0, ha0⟩ := Q.inhab q
    obtain ⟨b, hb, hY⟩ := he q a0 ha0
    obtain ⟨x, c, hfx, hsc, hX⟩ := hs _ b hY
    refine ⟨x, hfx, fun a ha => ?_⟩
    cases hQ q a a0 ha ha0
    exact ⟨c, lam_spec (Ev.app (.const _) (Ev.app (.const _) (Ev.var none) hb) hsc), hX⟩
  exact ⟨⟨fun q => Classical.choose (key q), compT s e,
      fun q a ha => (Classical.choose_spec (key q)).2 a ha⟩,
    Hom.ext (funext fun q => (Classical.choose_spec (key q)).1)⟩

/-- **Partitioned assemblies are closed under finite limits.** -/
theorem one_partitioned : Partitioned one := by
  rintro _ a b rfl rfl
  rfl

theorem prod_partitioned {X Y : Asm} (hX : Partitioned X) (hY : Partitioned Y) :
    Partitioned (prod X Y) := by
  rintro p c d ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
  rw [hX _ _ _ ha ha', hY _ _ _ hb hb']

theorem eqz_partitioned {X Y : Asm} (hX : Partitioned X) (f g : Hom X Y) :
    Partitioned (eqz f g) :=
  fun x a b ha hb => hX x.1 a b ha hb

theorem nno_partitioned : Partitioned nno := by
  rintro n a b rfl rfl
  rfl

end Asm
end Tree


/-! ## Behaviours inside assemblies: modest sets, and code as a projective cover -/

namespace Tree
namespace Asm
open Expr

/-- The assembly of a partial equivalence relation: its equivalence classes,
each realized by its members. -/
def ofPER (R : PER) : Asm :=
  ⟨{S : Tree → Prop // ∃ a, R.rel a a ∧ ∀ b, S b ↔ R.rel a b},
   fun S a => S.1 a,
   fun S => by
     obtain ⟨a, ha, h⟩ := S.2
     exact ⟨a, (h a).mpr ha⟩⟩

/-- The class of a tree. -/
def cls (R : PER) (a : Tree) (h : R.rel a a) : (ofPER R).carrier :=
  ⟨fun b => R.rel a b, a, h, fun _ => Iff.rfl⟩

theorem cls_of_real {R : PER} (S : (ofPER R).carrier) {a : Tree} (ha : S.1 a) :
    ∃ h, S = cls R a h := by
  obtain ⟨a0, h00, hS⟩ := S.2
  have h0a : R.rel a0 a := (hS a).mp ha
  have haa : R.rel a a := R.trans (R.symm h0a) h0a
  refine ⟨haa, Subtype.ext (funext fun b => propext ?_)⟩
  rw [hS b]
  exact ⟨fun h => R.trans (R.symm h0a) h, fun h => R.trans h0a h⟩

/-- Assemblies of partial equivalence relations are modest. -/
theorem ofPER_modest (R : PER) : Modest (ofPER R) := by
  intro x y a hx hy
  obtain ⟨h1, rfl⟩ := cls_of_real x hx
  obtain ⟨h2, rfl⟩ := cls_of_real y hy
  rfl

/-- **Full and faithful.** Two trees are equal in the function type `R → S`
exactly when they track one and the same morphism of assemblies. -/
theorem per_hom_iff (R S : PER) (e e' : Tree) :
    (R.arrow S).rel e e'
      ↔ ∃ h : Hom (ofPER R) (ofPER S), Tracks _ _ e h.fn ∧ Tracks _ _ e' h.fn := by
  constructor
  · intro hrel
    have key : ∀ C : (ofPER R).carrier, ∃ D : (ofPER S).carrier,
        (∀ a, C.1 a → ∃ b, Eval e a b ∧ D.1 b) ∧ (∀ a, C.1 a → ∃ b, Eval e' a b ∧ D.1 b) := by
      intro C
      obtain ⟨a0, h00, hC⟩ := C.2
      obtain ⟨c, d, hc, hd, hcd⟩ := hrel a0 a0 h00
      refine ⟨cls S c (S.trans hcd (S.symm hcd)), fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨c2, d2, hc2, hd2, h2⟩ := hrel a a0 (R.symm ((hC a).mp ha))
        cases hd2.det hd
        exact ⟨c2, hc2, S.trans hcd (S.symm h2)⟩
      · obtain ⟨c1, d1, hc1, hd1, h1⟩ := hrel a0 a ((hC a).mp ha)
        cases hc1.det hc
        exact ⟨d1, hd1, h1⟩
    exact ⟨⟨fun C => Classical.choose (key C),
        e, fun C a ha => (Classical.choose_spec (key C)).1 a ha⟩,
      fun C a ha => (Classical.choose_spec (key C)).1 a ha,
      fun C a ha => (Classical.choose_spec (key C)).2 a ha⟩
  · rintro ⟨h, h1, h2⟩ a a' haa'
    have haa : R.rel a a := R.trans haa' (R.symm haa')
    obtain ⟨c, hc, hDc⟩ := h1 (cls R a haa) a haa
    obtain ⟨d, hd, hDd⟩ := h2 (cls R a haa) a' haa'
    obtain ⟨c0, _, hD⟩ := (h.fn (cls R a haa)).2
    exact ⟨c, d, hc, hd, S.trans (S.symm ((hD c).mp hDc)) ((hD d).mp hDd)⟩

/-- The partial equivalence relation of a modest assembly. -/
def perOf (X : Asm) (hX : Modest X) : PER where
  rel := fun a b => ∃ x, X.real x a ∧ X.real x b
  symm := by rintro a b ⟨x, ha, hb⟩; exact ⟨x, hb, ha⟩
  trans := by
    rintro a b c ⟨x, ha, hb⟩ ⟨y, hb', hc⟩
    cases hX x y b hb hb'
    exact ⟨x, ha, hc⟩

/-- **Essentially surjective.** Every modest assembly is isomorphic to the
assembly of a partial equivalence relation. So the partial equivalence
relations are exactly the modest sets. -/
theorem modest_iso (X : Asm) (hX : Modest X) :
    ∃ (f : Hom X (ofPER (perOf X hX))) (g : Hom (ofPER (perOf X hX)) X),
      comp g f = id X ∧ comp f g = id _ := by
  have hto : ∀ x : X.carrier, ∃ a, (perOf X hX).rel a a
      ∧ ∀ b, X.real x b ↔ (perOf X hX).rel a b := by
    intro x
    obtain ⟨a, ha⟩ := X.inhab x
    refine ⟨a, ⟨x, ha, ha⟩, fun b => ⟨fun hb => ⟨x, ha, hb⟩, ?_⟩⟩
    rintro ⟨y, hya, hyb⟩
    cases hX x y a ha hya
    exact hyb
  have hfrom : ∀ S : (ofPER (perOf X hX)).carrier, ∃ x, ∀ b, S.1 b ↔ X.real x b := by
    intro S
    obtain ⟨a, ⟨x, hxa, _⟩, hS⟩ := S.2
    refine ⟨x, fun b => ?_⟩
    rw [hS b]
    constructor
    · rintro ⟨y, hya, hyb⟩
      cases hX x y a hxa hya
      exact hyb
    · intro hb
      exact ⟨x, hxa, hb⟩
  let f : Hom X (ofPER (perOf X hX)) :=
    ⟨fun x => ⟨fun b => X.real x b, hto x⟩, idT, fun x a ha => ⟨a, idT_eval a, ha⟩⟩
  let g : Hom (ofPER (perOf X hX)) X :=
    ⟨fun S => Classical.choose (hfrom S), idT,
      fun S a ha => ⟨a, idT_eval a, (Classical.choose_spec (hfrom S) a).mp ha⟩⟩
  refine ⟨f, g, Hom.ext (funext fun x => ?_), Hom.ext (funext fun S => ?_)⟩
  · obtain ⟨a, ha⟩ := X.inhab x
    have h := (Classical.choose_spec (hfrom (f.fn x)) a).mp ha
    exact hX _ _ a h ha
  · exact Subtype.ext (funext fun b => propext (Classical.choose_spec (hfrom S) b).symm)

/-- **Code is a projective cover of behaviour.** The assembly of `□R` is
partitioned, and its map to the assembly of `R` is a cover. -/
theorem box_cover (R : PER) :
    ∃ h : Hom (ofPER R.box) (ofPER R), Partitioned (ofPER R.box) ∧ IsCover h := by
  obtain ⟨h, h1, _⟩ := (per_hom_iff R.box R idT idT).mp (box_T R)
  refine ⟨h, ?_, idT, ?_⟩
  · intro S a b ha hb
    obtain ⟨a0, _, hS⟩ := S.2
    exact ((hS a).mp ha).1.symm.trans ((hS b).mp hb).1
  · intro y b hb
    obtain ⟨hbb, rfl⟩ := cls_of_real y hb
    refine ⟨cls R.box b ⟨rfl, hbb⟩, b, ?_, idT_eval b, rfl, hbb⟩
    obtain ⟨b', hb', hreal⟩ := h1 (cls R.box b ⟨rfl, hbb⟩) b ⟨rfl, hbb⟩
    cases hb'.det (idT_eval b)
    exact ofPER_modest R _ _ b hreal hbb

/-! ### Images: every morphism is a cover followed by an injection -/

/-- The image of a morphism. -/
def im {X Y : Asm} (f : Hom X Y) : Asm :=
  ⟨{y : Y.carrier // ∃ x, f.fn x = y}, fun y a => ∃ x, f.fn x = y.1 ∧ X.real x a,
   fun y => by
     obtain ⟨x, hx⟩ := y.2
     obtain ⟨a, ha⟩ := X.inhab x
     exact ⟨a, x, hx, ha⟩⟩

def toIm {X Y : Asm} (f : Hom X Y) : Hom X (im f) :=
  ⟨fun x => ⟨f.fn x, x, rfl⟩, idT, fun x a ha => ⟨a, idT_eval a, x, rfl, ha⟩⟩

def imMap {X Y : Asm} (f : Hom X Y) : Hom (im f) Y :=
  ⟨fun y => y.1, by
    obtain ⟨e, he⟩ := f.tracked
    refine ⟨e, ?_⟩
    rintro y a ⟨x, hx, ha⟩
    obtain ⟨b, hb, hY⟩ := he x a ha
    refine ⟨b, hb, ?_⟩
    show Y.real y.1 b
    rw [← hx]
    exact hY⟩

/-- **Image factorization.** -/
theorem im_factor {X Y : Asm} (f : Hom X Y) :
    IsCover (toIm f) ∧ (∀ y y' : (im f).carrier, (imMap f).fn y = (imMap f).fn y' → y = y')
      ∧ comp (imMap f) (toIm f) = f := by
  refine ⟨⟨idT, ?_⟩, fun y y' h => Subtype.ext h, rfl⟩
  rintro y a ⟨x, hx, ha⟩
  exact ⟨x, a, Subtype.ext hx, idT_eval a, ha⟩

end Asm
end Tree


/-! ## Further facts about assemblies -/

namespace Tree
namespace Asm
open Expr

/-- **Partitioned assemblies have weak exponentials.** A morphism out of a
product with a partitioned assembly factors through the partitioned cover of
the exponential. The factorization is not unique: that is the weak function
space of the code level. -/
theorem weak_exponential {X Y Z : Asm} (hZ : Partitioned Z) (f : Hom (prod Z X) Y) :
    ∃ g : Hom Z (cov (exp X Y)),
      comp (ev X Y) (pair (comp (comp (covMap (exp X Y)) g) (fst Z X)) (snd Z X)) = f := by
  obtain ⟨g, hg⟩ := partitioned_projective hZ (covMap (exp X Y)) (covMap_cover _) (curry f)
  refine ⟨g, ?_⟩
  rw [hg]
  exact ev_curry f

/-- **Every function on the numbers in the model is computable.** A morphism
from the natural numbers object to itself is computed by a first-order
program. -/
theorem nno_hom_computable (h : Hom nno nno) :
    ∃ (P : List FO) (main : FO), P[1]? = some main
      ∧ ∀ n : Nat, Run P [num n] main (num (h.fn n)) := by
  obtain ⟨e, he⟩ := h.tracked
  obtain ⟨P, main, hP, hrun⟩ := representable_definable e
  refine ⟨P, main, hP, fun n => ?_⟩
  obtain ⟨b, hb, hreal⟩ := he n (num n) rfl
  have e' : b = num (h.fn n) := hreal
  subst e'
  exact (hrun _ _).mpr hb

/-- The assembly of trees, each realized by itself. -/
def trees : Asm := ⟨Tree, fun t a => a = t, fun t => ⟨t, rfl⟩⟩

/-- The assembly of booleans. -/
def bools : Asm := ⟨Bool, fun b a => a = (if b then tt else ff), fun _ => ⟨_, rfl⟩⟩

/-- The characteristic function of "applied to a leaf, the result is a leaf". -/
noncomputable def chi (t : Tree) : Bool :=
  @decide (Eval t leaf leaf) (Classical.propDecidable _)

theorem chi_true {t : Tree} (h : Eval t leaf leaf) : chi t = true := by
  simp [chi, h]

theorem chi_false {t : Tree} (h : ¬ Eval t leaf leaf) : chi t = false := by
  simp [chi, h]

/-- **Assemblies are not sets.** Some function between underlying sets is
not a morphism: no tree tracks it. -/
theorem not_all_tracked : ¬ ∃ e, Tracks trees bools e chi := by
  rintro ⟨e, he⟩
  apply lem_fails
  apply (lem_iff_decidable _).mpr
  refine ⟨e, fun t => ⟨fun hP => ?_, fun hP => ?_⟩⟩
  · obtain ⟨b, hb, hreal⟩ := he t t rfl
    have h' : b = (if chi t then tt else ff) := hreal
    rw [chi_true hP] at h'
    have h'' : b = tt := h'
    subst h''
    exact hb
  · obtain ⟨b, hb, hreal⟩ := he t t rfl
    have h' : b = (if chi t then tt else ff) := hreal
    rw [chi_false hP] at h'
    have h'' : b = ff := h'
    subst h''
    exact hb

end Asm
end Tree

namespace Tree

/-- **Witness extraction for a computation predicate.** If `e` realizes that a
function on the numbers is computed on every numeral, the logic realizes the
existence of a tree computing it, namely `e` itself. This is one specific
entailment, not the internal axiom scheme usually called Church's thesis. -/
theorem church_thesis :
    Ent (X := Nat → Nat) (fun f e => ∀ n, Eval e (num n) (num (f n)))
      (rex (fun p : (Nat → Nat) × Tree => p.1)
        (fun p a => a = p.2 ∧ ∀ n, Eval p.2 (num n) (num (p.1 n)))) :=
  ⟨idT, fun f e he => ⟨e, idT_eval e, (f, e), rfl, rfl, he⟩⟩

end Tree


end TreeCalculus

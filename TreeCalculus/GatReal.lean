/-
# Generalized algebraic theories: models whose elements are programs

Models over the universe of trees (`Model Tree`, and `GrModel Tree` for the
realized one) in which the elements of the sorts are programs and equality is
extensional equality of programs.

**Categories of programs between types** (`grCat`). Objects are the codes, as
trees, of the types of the typed calculus `Tree.Ty` (booleans, numbers,
functions, pairs, code `□`); two objects are equal when their codes are.
A morphism from `A` to `B` is a tree that sends related inputs in `⟦A⟧` to
related outputs in `⟦B⟧` (the partial equivalence relation `⟦A⟧ → ⟦B⟧` of
`PER.arrow`), and two morphisms are equal when they are related by it: they
send every element of `⟦A⟧` to equal elements of `⟦B⟧`, whatever their code.
The identity is the tree `idT`, composition is the tree `compT g f` that runs
`f` and then `g`. Every derivable equation of the theory of categories holds
(by `Model.sound`), e.g. `id ∘ (id ∘ f) = f` (`grCat_idId`).

**A category with families of simple types** (`grCwF`). A model of the CwF
fragment `Examples.CwF.pres`: contexts are codes of types (a context is read
as the type of its environments), substitutions `Sub Γ Δ` and terms
`Tm Γ A` are trees in `⟦Γ⟧ → ⟦Δ⟧` and `⟦Γ⟧ → ⟦A⟧`, compared extensionally;
`Γ.A` is the code of the product `Γ × A`, `p` and `q` are the projections
`fstT` and `sndT`, `⟨σ, t⟩` is `pairT σ t`, substitution in terms is
`compT`. Types do *not* depend on the context here: `Ty Γ` is the set of
codes for every `Γ`, and `A[σ] = A`. (A CwF with dependent types over trees
is `grDCwF` in `GatRealCwF`.)

**Programs as realizers** (`grCodeCat`). The category of programs as a
realized model (`GrModel`) whose realizers carry the programs: an object is
realized by its code, an equality `f = g` of morphisms by the pair `fork f g`.
The realizer of composition builds the program `compT g f` from `f` and `g`
(`grCompBuild`). By soundness with realizers, the derivation of
`id ∘ (id ∘ f) = f` becomes a tree that builds, from the codes of `A`, `B` and
the program `f`, the programs of both sides (`grCodeCat_idId`).

* `grCode`, `grDecode`, `grEl`, `grEl_code`   codes of types as trees, and their meaning
* `grArrow_comp_id`, `grArrow_id_comp`, `grArrow_assoc`, `grArrow_pair`, `grArrow_fst_pair`,
  `grArrow_snd_pair`              the laws of `compT`, `idT`, `pairT` up to extensional equality
* `grCat`, **`grCat_isModel`**   types and programs form a model of the theory of categories
* **`grCat_idId`**               **`(A → B) f f → (A → B) (idT ∘ (idT ∘ f)) f`**, by soundness
* `grCwF`, **`grCwF_isModel`**   simple types and programs form a model of the CwF fragment
* `grCat_realized`, `grCwF_realized`   both are realized models (with trivial realizers)
* `grCompBuild`, `grCompBuild_eval`   a tree that builds `compT g f` from `fork f g`
* `grCodeCat`, **`grCodeCat_isRModel`**   the category of programs as a proof-relevant realized
                                  model of the (dependently sorted) theory of categories
* **`grCodeCat_idId`**           **the tree extracted from the derivation `Cat.idId` maps
                                  `fork ⌜A⌝ (fork ⌜B⌝ (fork (fork f f) △))` to
                                  `fork (compT idT (compT idT f)) f`**

Not proved here. Objects of the category models are codes of `Tree.Ty`, not
arbitrary partial equivalence relations on trees; no model is claimed to be
free or initial in any sense. In `grCodeCat`, realizers carry programs but not
proofs that they are extensionally equal: that is the Prop-level part of the
realized equality.
-/
import TreeCalculus.GatRealSound
import TreeCalculus.GatExamples

namespace TreeCalculus
namespace Gat

open Tree

/-! ## Codes of types -/

/-- The code of a type of `Tree.Ty`, as a tree. -/
def grCode : Tree.Ty → Tree
  | .bool => .leaf
  | .nat => .stem .leaf
  | .arr A B => .fork .leaf (.fork (grCode A) (grCode B))
  | .prod A B => .fork (.stem .leaf) (.fork (grCode A) (grCode B))
  | .box A => .fork (.stem (.stem .leaf)) (grCode A)

/-- Decoding a tree as a type, when it is a code. -/
def grDecode : Tree → Option Tree.Ty
  | .leaf => some .bool
  | .stem .leaf => some .nat
  | .fork .leaf (.fork a b) => match grDecode a, grDecode b with
    | some A, some B => some (.arr A B)
    | _, _ => none
  | .fork (.stem .leaf) (.fork a b) => match grDecode a, grDecode b with
    | some A, some B => some (.prod A B)
    | _, _ => none
  | .fork (.stem (.stem .leaf)) a => (grDecode a).map .box
  | _ => none

@[simp] theorem grDecode_code : ∀ A : Tree.Ty, grDecode (grCode A) = some A
  | .bool => rfl
  | .nat => rfl
  | .arr A B => by simp [grCode, grDecode, grDecode_code A, grDecode_code B]
  | .prod A B => by simp [grCode, grDecode, grDecode_code A, grDecode_code B]
  | .box A => by simp [grCode, grDecode, grDecode_code A]

theorem grCode_injective {A B : Tree.Ty} (h : grCode A = grCode B) : A = B := by
  have := congrArg grDecode h
  simpa using this

/-- The empty type. -/
def grEmpty : PER := ⟨fun _ _ => False, fun h => h, fun h _ => h⟩

/-- The meaning of a code: the PER of the type it codes (empty if it codes
none). The models of `GatRealCwF` use it only at codes of types: there a type
must return a code at every environment (`grIsCode`), so a tree coding no type
is not read as an extra empty type. -/
def grEl (c : Tree) : PER :=
  match grDecode c with
  | some A => A.den
  | none => grEmpty

@[simp] theorem grEl_code (A : Tree.Ty) : grEl (grCode A) = A.den := by
  simp [grEl]

/-- The code of a product. -/
def grProdCode (g a : Tree) : Tree := .fork (.stem .leaf) (.fork g a)

@[simp] theorem grProdCode_code (G A : Tree.Ty) :
    grProdCode (grCode G) (grCode A) = grCode (.prod G A) := rfl

/-! ## Laws of the program combinators, up to extensional equality -/

theorem grArrow_comp_id {R S : PER} {f f' : Tree} (h : (R.arrow S).rel f f') :
    (R.arrow S).rel (compT f idT) f' := by
  intro x x' hx
  obtain ⟨c, d, h1, h2, h3⟩ := h x x' hx
  exact ⟨c, d, compT_eval (idT_eval x) h1, h2, h3⟩

theorem grArrow_id_comp {R S : PER} {f f' : Tree} (h : (R.arrow S).rel f f') :
    (R.arrow S).rel (compT idT f) f' := by
  intro x x' hx
  obtain ⟨c, d, h1, h2, h3⟩ := h x x' hx
  exact ⟨c, d, compT_eval h1 (idT_eval c), h2, h3⟩

theorem grArrow_assoc {R S T U : PER} {f g h : Tree} (hf : (R.arrow S).rel f f)
    (hg : (S.arrow T).rel g g) (hh : (T.arrow U).rel h h) :
    (R.arrow U).rel (compT h (compT g f)) (compT (compT h g) f) := by
  intro x x' hx
  obtain ⟨c1, d1, e1, e1', r1⟩ := hf x x' hx
  obtain ⟨c2, d2, e2, e2', r2⟩ := hg c1 d1 r1
  obtain ⟨c3, d3, e3, e3', r3⟩ := hh c2 d2 r2
  exact ⟨c3, d3, compT_eval (compT_eval e1 e2) e3, compT_eval e1' (compT_eval e2' e3'), r3⟩

theorem grArrow_pair {R S T : PER} {s s' t t' : Tree} (hs : (R.arrow S).rel s s')
    (ht : (R.arrow T).rel t t') : (R.arrow (S.prod T)).rel (pairT s t) (pairT s' t') := by
  intro x x' hx
  obtain ⟨c, d, h1, h2, h3⟩ := hs x x' hx
  obtain ⟨c', d', h1', h2', h3'⟩ := ht x x' hx
  exact ⟨_, _, pairT_eval h1 h1', pairT_eval h2 h2', c, c', d, d', rfl, rfl, h3, h3'⟩

theorem grArrow_fst_pair {R S T : PER} {s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : (R.arrow T).rel t t) : (R.arrow S).rel (compT fstT (pairT s t)) s := by
  intro x x' hx
  obtain ⟨c, d, h1, h2, h3⟩ := hs x x' hx
  obtain ⟨c', _, h1', -, -⟩ := ht x x (R.trans hx (R.symm hx))
  exact ⟨c, d, compT_eval (pairT_eval h1 h1') (fstT_eval _ _), h2, h3⟩

theorem grArrow_snd_pair {R S T : PER} {s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : (R.arrow T).rel t t) : (R.arrow T).rel (compT sndT (pairT s t)) t := by
  intro x x' hx
  obtain ⟨c, d, h1, h2, h3⟩ := ht x x' hx
  obtain ⟨c', _, h1', -, -⟩ := hs x x (R.trans hx (R.symm hx))
  exact ⟨c, d, compT_eval (pairT_eval h1' h1) (sndT_eval _ _), h2, h3⟩

/-! ## Unfolding related environments -/

theorem grArgsRel_cons {V : Type} [Inhabited V] (M : Model V) (A : Srt) (Δ : Ctx)
    (η xs ys : List V) :
    M.argsRel (A :: Δ) η xs ys ↔ ∃ x xs' y ys', xs = x :: xs' ∧ ys = y :: ys' ∧
      M.srel A η x y ∧ M.argsRel Δ η xs' ys' := by
  cases xs with
  | nil => cases ys <;> simp [Model.argsRel]
  | cons x xs =>
    cases ys with
    | nil => simp [Model.argsRel]
    | cons y ys =>
      rw [Model.argsRel_cons_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨x, xs, y, ys, rfl, rfl, h1, h2⟩
      · rintro ⟨x', xs', y', ys', h1, h2, h3, h4⟩
        cases h1; cases h2
        exact ⟨h3, h4⟩

theorem grArgsRel_nil {V : Type} [Inhabited V] (M : Model V) (η xs ys : List V) :
    M.argsRel [] η xs ys ↔ xs = [] ∧ ys = [] := by
  cases xs <;> cases ys <;> simp [Model.argsRel]

theorem grArgsRel_cons_diag {V : Type} [Inhabited V] (M : Model V) (A : Srt) (Δ : Ctx)
    (η xs : List V) :
    M.argsRel (A :: Δ) η xs xs ↔ ∃ x xs', xs = x :: xs' ∧ M.srel A η x x ∧ M.argsRel Δ η xs' xs' := by
  cases xs with
  | nil => simp [Model.argsRel]
  | cons x xs =>
    rw [Model.argsRel_cons_cons]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x, xs, rfl, h1, h2⟩
    · rintro ⟨x', xs', h1, h3, h4⟩
      cases h1
      exact ⟨h3, h4⟩

theorem grArgsRel_nil_diag {V : Type} [Inhabited V] (M : Model V) (η xs : List V) :
    M.argsRel [] η xs xs ↔ xs = [] := by
  cases xs <;> simp [Model.argsRel]

/-! ## The category of types and programs -/

/-- Relations of the category model: sort `0` (objects) is equality of codes,
sort `1` (`Hom a b`) is extensional equality in `⟦a⟧ → ⟦b⟧`. -/
def grCatRel : Nat → List Tree → Tree → Tree → Prop
  | 0, _, x, y => x = y ∧ ∃ A, x = grCode A
  | 1, as, f, g => ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).rel f g
  | _ + 2, _, _, _ => False

/-- Operations of the category model: `id` is `idT`, `g ∘ f` is `compT g f`. -/
def grCatOp : Nat → List Tree → Tree
  | 2, _ => idT
  | 3, as => compT (as.getD 4 .leaf) (as.getD 3 .leaf)
  | _, _ => .leaf

/-- **The category of types of `Tree.Ty` and programs between them.** -/
def grCat : Model Tree := ⟨grCatRel, grCatOp⟩

@[simp] theorem grCat_rel0 (as : List Tree) (x y : Tree) :
    grCat.rel 0 as x y ↔ x = y ∧ ∃ A, x = grCode A := Iff.rfl
@[simp] theorem grCat_rel1 (as : List Tree) (f g : Tree) :
    grCat.rel 1 as f g ↔ ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).rel f g :=
  Iff.rfl
@[simp] theorem grCat_op2 (as : List Tree) : grCat.op 2 as = idT := rfl
@[simp] theorem grCat_op3 (as : List Tree) :
    grCat.op 3 as = compT (as.getD 4 .leaf) (as.getD 3 .leaf) := rfl

theorem grCatRel_symm : ∀ {S : Nat} {as : List Tree} {x y : Tree},
    grCatRel S as x y → grCatRel S as y x
  | 0, _, _, _, ⟨rfl, hc⟩ => ⟨rfl, hc⟩
  | 1, as, _, _, h => ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).symm h
  | _ + 2, _, _, _, h => absurd h (by simp [grCatRel])

theorem grCatRel_trans : ∀ {S : Nat} {as : List Tree} {x y z : Tree},
    grCatRel S as x y → grCatRel S as y z → grCatRel S as x z
  | 0, _, _, _, _, ⟨rfl, hc⟩, ⟨rfl, _⟩ => ⟨rfl, hc⟩
  | 1, as, _, _, _, h1, h2 =>
    ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).trans h1 h2
  | _ + 2, _, _, _, _, h, _ => absurd h (by simp [grCatRel])

/-- **Types and programs form a model of the theory of categories**: the
unit laws and associativity hold up to extensional equality, and identity
and composition respect it. -/
theorem grCat_isModel : grCat.IsModel Examples.Cat.pres where
  symm := fun _ _ _ _ h => grCatRel_symm h
  trans := fun _ _ _ _ _ h1 h2 => grCatRel_trans h1 h2
  decl := by
    intro k D hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [Examples.Cat.pres] at hk <;> subst hk
    · -- objects
      intro ρ ρ' _ x y
      exact Iff.rfl
    · -- `Hom a b`
      intro ρ ρ' hρ x y
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
      obtain ⟨rfl, -⟩ := ha
      obtain ⟨rfl, -⟩ := hb
      exact Iff.rfl
    · -- identities
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      simp [Model.srel, Examples.Cat.Hom]
      exact id_typed _
    · -- composition
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨a, _, a', _, rfl, rfl, -, b, _, b', _, rfl, rfl, -, c, _, c', _, rfl, rfl, -,
        f, _, f', _, rfl, rfl, hf, g, _, g', _, rfl, rfl, hg, rfl, rfl⟩ := hρ
      simp [Model.srel, Examples.Cat.Hom] at hf hg ⊢
      exact comp_typed hf hg
    · -- `f ∘ id = f`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨a, _, rfl, -, b, _, rfl, -, f, _, rfl, hf, rfl⟩ := hρ
      simp [Model.srel, Examples.Cat.Hom, Examples.Cat.comp, Examples.Cat.idt] at hf ⊢
      exact grArrow_comp_id hf
    · -- `id ∘ f = f`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨a, _, rfl, -, b, _, rfl, -, f, _, rfl, hf, rfl⟩ := hρ
      simp [Model.srel, Examples.Cat.Hom, Examples.Cat.comp, Examples.Cat.idt] at hf ⊢
      exact grArrow_id_comp hf
    · -- associativity
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨a, _, rfl, -, b, _, rfl, -, c, _, rfl, -, d, _, rfl, -,
        f, _, rfl, hf, g, _, rfl, hg, h, _, rfl, hh, rfl⟩ := hρ
      simp [Model.srel, Examples.Cat.Hom, Examples.Cat.comp] at hf hg hh ⊢
      exact grArrow_assoc hf hg hh

/-- **`id ∘ (id ∘ f) = f` for programs**, as an instance of soundness: the
derivation `Examples.Cat.idId` of the theory of categories, read in `grCat`,
says that for every program `f` from `⟦A⟧` to `⟦B⟧` the program
`compT idT (compT idT f)` is extensionally equal to `f`. -/
theorem grCat_idId (A B : Tree.Ty) (f : Tree) (hf : (A.den.arrow B.den).rel f f) :
    (A.den.arrow B.den).rel (compT idT (compT idT f)) f := by
  have H := Model.sound_of_WF Examples.Cat.pres_wf grCat_isModel Examples.Cat.idId_derivable
  have hρ : grCat.envRel Examples.Cat.Γf [grCode A, grCode B, f] [grCode A, grCode B, f] := by
    simp only [Model.envRel, Examples.Cat.Γf, Model.argsRel_cons_cons, Model.argsRel_nil_nil,
      and_true]
    refine ⟨⟨rfl, A, rfl⟩, ⟨rfl, B, rfl⟩, ?_⟩
    simp [Model.srel, Examples.Cat.Hom]
    exact hf
  have := H _ hρ
  simpa [Model.srel, Examples.Cat.lhs, Examples.Cat.comp, Examples.Cat.idt,
    Examples.Cat.Hom] using this

/-! ## A category with families of simple types -/

/-- Relations of the CwF model: contexts (`0`) and types (`2`) are codes,
compared by identity; substitutions (`1`) and terms (`3`) are programs,
compared extensionally. -/
def grCwFRel : Nat → List Tree → Tree → Tree → Prop
  | 0, _, x, y => x = y ∧ ∃ A, x = grCode A
  | 1, as, f, g => ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).rel f g
  | 2, _, x, y => x = y ∧ ∃ A, x = grCode A
  | 3, as, f, g => ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).rel f g
  | _ + 4, _, _, _ => False

/-- Operations of the CwF model (arguments as in `Examples.CwF.pres`). -/
def grCwFOp : Nat → List Tree → Tree
  | 4, _ => idT
  | 5, as => compT (as.getD 4 .leaf) (as.getD 3 .leaf)
  | 9, as => as.getD 2 .leaf
  | 12, as => compT (as.getD 3 .leaf) (as.getD 4 .leaf)
  | 14, as => grProdCode (as.getD 0 .leaf) (as.getD 1 .leaf)
  | 15, _ => fstT
  | 16, _ => sndT
  | 17, as => pairT (as.getD 3 .leaf) (as.getD 4 .leaf)
  | _, _ => .leaf

/-- **The CwF of simple types and programs.** -/
def grCwF : Model Tree := ⟨grCwFRel, grCwFOp⟩

@[simp] theorem grCwF_rel0 (as : List Tree) (x y : Tree) :
    grCwF.rel 0 as x y ↔ x = y ∧ ∃ A, x = grCode A := Iff.rfl
@[simp] theorem grCwF_rel1 (as : List Tree) (f g : Tree) :
    grCwF.rel 1 as f g ↔ ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).rel f g :=
  Iff.rfl
@[simp] theorem grCwF_rel2 (as : List Tree) (x y : Tree) :
    grCwF.rel 2 as x y ↔ x = y ∧ ∃ A, x = grCode A := Iff.rfl
@[simp] theorem grCwF_rel3 (as : List Tree) (f g : Tree) :
    grCwF.rel 3 as f g ↔ ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).rel f g :=
  Iff.rfl
@[simp] theorem grCwF_op4 (as : List Tree) : grCwF.op 4 as = idT := rfl
@[simp] theorem grCwF_op5 (as : List Tree) :
    grCwF.op 5 as = compT (as.getD 4 .leaf) (as.getD 3 .leaf) := rfl
@[simp] theorem grCwF_op9 (as : List Tree) : grCwF.op 9 as = as.getD 2 .leaf := rfl
@[simp] theorem grCwF_op12 (as : List Tree) :
    grCwF.op 12 as = compT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
@[simp] theorem grCwF_op14 (as : List Tree) :
    grCwF.op 14 as = grProdCode (as.getD 0 .leaf) (as.getD 1 .leaf) := rfl
@[simp] theorem grCwF_op15 (as : List Tree) : grCwF.op 15 as = fstT := rfl
@[simp] theorem grCwF_op16 (as : List Tree) : grCwF.op 16 as = sndT := rfl
@[simp] theorem grCwF_op17 (as : List Tree) :
    grCwF.op 17 as = pairT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl

theorem grCwFRel_symm : ∀ {S : Nat} {as : List Tree} {x y : Tree},
    grCwFRel S as x y → grCwFRel S as y x
  | 0, _, _, _, ⟨rfl, hc⟩ => ⟨rfl, hc⟩
  | 1, as, _, _, h => ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).symm h
  | 2, _, _, _, ⟨rfl, hc⟩ => ⟨rfl, hc⟩
  | 3, as, _, _, h => ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).symm h
  | _ + 4, _, _, _, h => absurd h (by simp [grCwFRel])

theorem grCwFRel_trans : ∀ {S : Nat} {as : List Tree} {x y z : Tree},
    grCwFRel S as x y → grCwFRel S as y z → grCwFRel S as x z
  | 0, _, _, _, _, ⟨rfl, hc⟩, ⟨rfl, _⟩ => ⟨rfl, hc⟩
  | 1, as, _, _, _, h1, h2 =>
    ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).trans h1 h2
  | 2, _, _, _, _, ⟨rfl, hc⟩, ⟨rfl, _⟩ => ⟨rfl, hc⟩
  | 3, as, _, _, _, h1, h2 =>
    ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).trans h1 h2
  | _ + 4, _, _, _, _, h, _ => absurd h (by simp [grCwFRel])

/-- Unfold the CwF syntax and the model. -/
macro "gr_cwf_simp" : tactic => `(tactic| simp [Model.srel, Examples.CwF.Con, Examples.CwF.Sub,
  Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.idS, Examples.CwF.compS, Examples.CwF.tySub,
  Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS, Examples.CwF.qS, Examples.CwF.pair,
  Tree.Ty.den] at *)

/-- **Simple types and programs form a model of the CwF fragment** (all twenty
declarations of `Examples.CwF.pres`, including both β-laws of comprehension
and functoriality of substitution in types). -/
theorem grCwF_isModel : grCwF.IsModel Examples.CwF.pres where
  symm := fun _ _ _ _ h => grCwFRel_symm h
  trans := fun _ _ _ _ _ h1 h2 => grCwFRel_trans h1 h2
  decl := by
    intro k D hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      <;> simp [Examples.CwF.pres] at hk <;> subst hk
    · -- 0 `Con`
      intro ρ ρ' _ x y
      exact Iff.rfl
    · -- 1 `Sub Γ Δ`
      intro ρ ρ' hρ x y
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, d, _, d', _, rfl, rfl, hd, rfl, rfl⟩ := hρ
      obtain ⟨rfl, -⟩ := hg
      obtain ⟨rfl, -⟩ := hd
      exact Iff.rfl
    · -- 2 `Ty Γ`
      intro ρ ρ' _ x y
      exact Iff.rfl
    · -- 3 `Tm Γ A`
      intro ρ ρ' hρ x y
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      obtain ⟨rfl, -⟩ := hg
      obtain ⟨rfl, -⟩ := ha
      exact Iff.rfl
    · -- 4 `id`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gr_cwf_simp
      exact id_typed _
    · -- 5 composition
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, t, _, t', _, rfl, rfl, -,
        s, _, s', _, rfl, rfl, hs, u, _, u', _, rfl, rfl, hu, rfl, rfl⟩ := hρ
      gr_cwf_simp
      exact comp_typed hs hu
    · -- 6 `σ ∘ id = σ`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gr_cwf_simp
      exact grArrow_comp_id hs
    · -- 7 `id ∘ σ = σ`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gr_cwf_simp
      exact grArrow_id_comp hs
    · -- 8 associativity
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨a, _, rfl, -, b, _, rfl, -, c, _, rfl, -, d, _, rfl, -,
        f, _, rfl, hf, g, _, rfl, hg, h, _, rfl, hh, rfl⟩ := hρ
      gr_cwf_simp
      exact grArrow_assoc hf hg hh
    · -- 9 `A[σ]`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gr_cwf_simp
      exact ha
    · -- 10 `A[id] = A`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, rfl⟩ := hρ
      gr_cwf_simp
      exact ha
    · -- 11 `A[τ ∘ σ] = A[τ][σ]`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha,
        s, _, rfl, -, t, _, rfl, -, rfl⟩ := hρ
      gr_cwf_simp
      exact ha
    · -- 12 `t[σ]`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -,
        t, _, t', _, rfl, rfl, ht, s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gr_cwf_simp
      exact comp_typed hs ht
    · -- 13 `t[id] = t`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
      gr_cwf_simp
      exact grArrow_comp_id ht
    · -- 14 `Γ.A`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      obtain ⟨rfl, G, rfl⟩ := hg
      obtain ⟨rfl, A, rfl⟩ := ha
      gr_cwf_simp
      exact ⟨_, rfl⟩
    · -- 15 `p`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      obtain ⟨rfl, G, rfl⟩ := hg
      obtain ⟨rfl, A, rfl⟩ := ha
      gr_cwf_simp
      exact fst_typed _ _
    · -- 16 `q`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      obtain ⟨rfl, G, rfl⟩ := hg
      obtain ⟨rfl, A, rfl⟩ := ha
      gr_cwf_simp
      exact snd_typed _ _
    · -- 17 `⟨σ, t⟩`
      intro ρ ρ' hρ
      simp only [Model.envRel, Examples.CwF.pairCtx, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, hd, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      obtain ⟨rfl, D, rfl⟩ := hd
      obtain ⟨rfl, A, rfl⟩ := ha
      gr_cwf_simp
      exact grArrow_pair hs ht
    · -- 18 `p ∘ ⟨σ, t⟩ = σ`
      intro ρ hρ
      simp only [Model.envRel, Examples.CwF.pairCtx, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, hd, a, _, rfl, ha, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      obtain ⟨-, D, rfl⟩ := hd
      obtain ⟨-, A, rfl⟩ := ha
      gr_cwf_simp
      exact grArrow_fst_pair hs ht
    · -- 19 `q[⟨σ, t⟩] = t`
      intro ρ hρ
      simp only [Model.envRel, Examples.CwF.pairCtx, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, hd, a, _, rfl, ha, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      obtain ⟨-, D, rfl⟩ := hd
      obtain ⟨-, A, rfl⟩ := ha
      gr_cwf_simp
      exact grArrow_snd_pair hs ht

/-! ## Both are realized models -/

/-- The category of programs, as a realized model (trivial realizers). -/
theorem grCat_realized : (Model.grToR grCat).IsRModel Examples.Cat.pres :=
  Model.grToR_isRModel grCat_isModel

/-- The CwF of simple types, as a realized model (trivial realizers). -/
theorem grCwF_realized : (Model.grToR grCwF).IsRModel Examples.CwF.pres :=
  Model.grToR_isRModel grCwF_isModel

/-! ## A proof-relevant realized model: realizers are programs

The category of programs again, now as a realized model whose realizers
carry the programs themselves: an object is realized by its code, and an
equality `f = g` of morphisms by the pair `fork f g` of the two programs.
The realizer of composition must then *build* the program `compT g f` from
`f` and `g`; `grCompBuild` does this. Soundness with realizers turns every
derivation of an equation of the theory of categories into a tree that, from
the codes of the objects and the programs in the environment, builds the
programs of both sides (`grCodeCat_idId`). -/

/-- **Building the composite.** On `fork f g` this tree returns the tree
`compT g f` (the closure that runs `f`, then `g`), by assembling its nodes. -/
def grCompBuild : Tree :=
  Expr.lam ρ0 (consE (.app (.const .leaf) (consE (.const .leaf) (.app (.const sndT) (.var none))))
    (consE (.app (.const .leaf) (consE (.const .leaf) (.app (.const fstT) (.var none))))
      (.const (.fork (.stem (.stem .leaf)) .leaf))))

theorem grCompBuild_eval (f g : Tree) : Eval grCompBuild (.fork f g) (compT g f) :=
  Expr.lam_spec (consE_ev
    (Expr.Ev.app (.const _) (consE_ev (.const _)
      (Expr.Ev.app (.const _) (Expr.Ev.var none) (sndT_eval _ _))) (Eval.leaf _))
    (consE_ev (Expr.Ev.app (.const _) (consE_ev (.const _)
      (Expr.Ev.app (.const _) (Expr.Ev.var none) (fstT_eval _ _))) (Eval.leaf _)) (.const _)))

/-- Realized equality of the code model: objects are realized by their code,
an equality `f = g` in `Hom a b` by the pair `fork f g`. -/
def grCodeCatE : Nat → List Tree → Tree → Tree → Tree → Prop
  | 0, _, x, y, r => x = y ∧ (∃ A, x = grCode A) ∧ r = x
  | 1, as, f, g, r =>
    ((grEl (as.getD 0 .leaf)).arrow (grEl (as.getD 1 .leaf))).rel f g ∧ r = .fork f g
  | _ + 2, _, _, _, _ => False

/-- Symmetry: identity on codes, swap on pairs of programs. -/
def grCodeSymR : Nat → Tree
  | 0 => idT
  | 1 => pairT sndT fstT
  | _ + 2 => idT

/-- Transitivity: on pairs of programs, `fork (fork f g) (fork g h) ↦ fork f h`. -/
def grCodeTransR : Nat → Tree
  | 0 => fstT
  | 1 => pairT (compT fstT fstT) (compT sndT sndT)
  | _ + 2 => fstT

/-- The realizers of the declarations of `Examples.Cat.pres`: transports are
trivial (equal objects are identical), identities are the constant pair
`fork idT idT`, and composition and the three laws build the programs of
both sides with `grCompBuild` from the programs projected out of the
realizer of the environment. -/
def grCodeDeclR : Nat → Tree
  | 0 => .fork sndT sndT
  | 1 => .fork sndT sndT
  | 2 => .fork .leaf (.fork idT idT)
  | 3 => pairT (compT grCompBuild (pairT (compT fstT (grProjT 3)) (compT fstT (grProjT 4))))
      (compT grCompBuild (pairT (compT sndT (grProjT 3)) (compT sndT (grProjT 4))))
  | 4 => pairT (compT grCompBuild (pairT (.fork .leaf idT) (compT fstT (grProjT 2))))
      (compT fstT (grProjT 2))
  | 5 => pairT (compT grCompBuild (pairT (compT fstT (grProjT 2)) (.fork .leaf idT)))
      (compT fstT (grProjT 2))
  | _ + 6 => pairT
      (compT grCompBuild (pairT
        (compT grCompBuild (pairT (compT fstT (grProjT 4)) (compT fstT (grProjT 5))))
        (compT fstT (grProjT 6))))
      (compT grCompBuild (pairT (compT fstT (grProjT 4))
        (compT grCompBuild (pairT (compT fstT (grProjT 5)) (compT fstT (grProjT 6))))))

/-- **The category of programs with programs as realizers.** -/
def grCodeCat : GrModel Tree where
  E := grCodeCatE
  op := grCatOp
  symR := grCodeSymR
  transR := grCodeTransR
  declR := grCodeDeclR

theorem grCodeCatE_symm : ∀ {S : Nat} {as : List Tree} {x y a : Tree},
    grCodeCatE S as x y a → ∃ b, Eval (grCodeSymR S) a b ∧ grCodeCatE S as y x b
  | 0, _, _, _, _, ⟨rfl, hc, rfl⟩ => ⟨_, idT_eval _, rfl, hc, rfl⟩
  | 1, _, _, _, _, ⟨h, rfl⟩ => ⟨_, pairT_eval (sndT_eval _ _) (fstT_eval _ _), PER.symm _ h, rfl⟩
  | _ + 2, _, _, _, _, h => absurd h (by simp [grCodeCatE])

theorem grCodeCatE_trans : ∀ {S : Nat} {as : List Tree} {x y z a b : Tree},
    grCodeCatE S as x y a → grCodeCatE S as y z b →
    ∃ c, Eval (grCodeTransR S) (.fork a b) c ∧ grCodeCatE S as x z c
  | 0, _, _, _, _, _, _, ⟨rfl, hc, rfl⟩, ⟨rfl, _, rfl⟩ => ⟨_, fstT_eval _ _, rfl, hc, rfl⟩
  | 1, _, _, _, _, _, _, ⟨h1, rfl⟩, ⟨h2, rfl⟩ =>
    ⟨_, pairT_eval (compT_eval (fstT_eval _ _) (fstT_eval _ _))
      (compT_eval (sndT_eval _ _) (sndT_eval _ _)), PER.trans _ h1 h2, rfl⟩
  | _ + 2, _, _, _, _, _, _, h, _ => absurd h (by simp [grCodeCatE])

/-- **The code model is a realized model of the theory of categories**, a
dependently sorted theory, with realizers that carry programs. -/
theorem grCodeCat_isRModel : grCodeCat.IsRModel Examples.Cat.pres where
  symm := fun _ _ _ _ _ h => grCodeCatE_symm h
  trans := fun _ _ _ _ _ _ _ h1 h2 => grCodeCatE_trans h1 h2
  decl := by
    intro k D hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [Examples.Cat.pres] at hk <;> subst hk
    · -- objects
      exact ⟨fun _ _ _ _ _ _ a ha => ⟨a, sndT_eval _ a, ha⟩,
        fun _ _ _ _ _ _ a ha => ⟨a, sndT_eval _ a, ha⟩⟩
    · -- `Hom a b`: transport along equal objects
      refine ⟨fun η η' r hr x y a ha => ?_, fun η η' r hr x y a ha => ?_⟩
      all_goals
        rw [GrModel.argsE_cons] at hr
        obtain ⟨a0, _, a0', _, _, _, rfl, rfl, rfl, ⟨rfl, -, -⟩, hr⟩ := hr
        rw [GrModel.argsE_cons] at hr
        obtain ⟨a1, _, a1', _, _, _, rfl, rfl, rfl, ⟨rfl, -, -⟩, hr⟩ := hr
        rw [GrModel.argsE_nil] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨a, sndT_eval _ a, ha⟩
    · -- identities
      intro η η' r _
      exact ⟨.fork idT idT, Eval.k _ _, id_typed _, rfl⟩
    · -- composition
      intro η η' r hr
      obtain ⟨b3, hb3, h3⟩ := grCodeCat.argsE_get hr (i := 3)
        (A := Examples.Cat.Hom (Examples.v 0) (Examples.v 1)) rfl
      obtain ⟨b4, hb4, h4⟩ := grCodeCat.argsE_get hr (i := 4)
        (A := Examples.Cat.Hom (Examples.v 1) (Examples.v 2)) rfl
      obtain ⟨hf, rfl⟩ := h3
      obtain ⟨hg, rfl⟩ := h4
      exact ⟨_, pairT_eval
        (compT_eval (pairT_eval (compT_eval hb3 (fstT_eval _ _)) (compT_eval hb4 (fstT_eval _ _)))
          (grCompBuild_eval _ _))
        (compT_eval (pairT_eval (compT_eval hb3 (sndT_eval _ _)) (compT_eval hb4 (sndT_eval _ _)))
          (grCompBuild_eval _ _)), comp_typed hf hg, rfl⟩
    · -- `f ∘ id = f`
      intro η e he
      obtain ⟨b2, hb2, h2⟩ := grCodeCat.argsE_get he (i := 2)
        (A := Examples.Cat.Hom (Examples.v 0) (Examples.v 1)) rfl
      obtain ⟨hf, rfl⟩ := h2
      exact ⟨_, pairT_eval (compT_eval (pairT_eval (Eval.k _ _) (compT_eval hb2 (fstT_eval _ _)))
        (grCompBuild_eval _ _)) (compT_eval hb2 (fstT_eval _ _)), grArrow_comp_id hf, rfl⟩
    · -- `id ∘ f = f`
      intro η e he
      obtain ⟨b2, hb2, h2⟩ := grCodeCat.argsE_get he (i := 2)
        (A := Examples.Cat.Hom (Examples.v 0) (Examples.v 1)) rfl
      obtain ⟨hf, rfl⟩ := h2
      exact ⟨_, pairT_eval (compT_eval (pairT_eval (compT_eval hb2 (fstT_eval _ _)) (Eval.k _ _))
        (grCompBuild_eval _ _)) (compT_eval hb2 (fstT_eval _ _)), grArrow_id_comp hf, rfl⟩
    · -- associativity
      intro η e he
      obtain ⟨b4, hb4, h4⟩ := grCodeCat.argsE_get he (i := 4)
        (A := Examples.Cat.Hom (Examples.v 0) (Examples.v 1)) rfl
      obtain ⟨b5, hb5, h5⟩ := grCodeCat.argsE_get he (i := 5)
        (A := Examples.Cat.Hom (Examples.v 1) (Examples.v 2)) rfl
      obtain ⟨b6, hb6, h6⟩ := grCodeCat.argsE_get he (i := 6)
        (A := Examples.Cat.Hom (Examples.v 2) (Examples.v 3)) rfl
      obtain ⟨hf, rfl⟩ := h4
      obtain ⟨hg, rfl⟩ := h5
      obtain ⟨hh, rfl⟩ := h6
      have eF := compT_eval hb4 (fstT_eval _ _)
      have eG := compT_eval hb5 (fstT_eval _ _)
      have eH := compT_eval hb6 (fstT_eval _ _)
      exact ⟨_, pairT_eval
        (compT_eval (pairT_eval (compT_eval (pairT_eval eF eG) (grCompBuild_eval _ _)) eH)
          (grCompBuild_eval _ _))
        (compT_eval (pairT_eval eF (compT_eval (pairT_eval eG eH) (grCompBuild_eval _ _)))
          (grCompBuild_eval _ _)),
        grArrow_assoc hf hg hh, rfl⟩

/-- **The realizer extracted from a derivation builds programs.** The
derivation `Examples.Cat.idId` of `a b : Ob, f : Hom a b ⊢ id ∘ (id ∘ f) = f`,
read in the code model by `realize`, is a tree that takes the realizer of an
environment (the codes of `A` and `B` and the pair `fork f f`) and returns the
pair of programs `fork (idT ∘ (idT ∘ f)) f`: the program of each side. -/
theorem grCodeCat_idId (A B : Tree.Ty) (f : Tree) (hf : (A.den.arrow B.den).rel f f) :
    Eval (grCodeCat.realize Examples.Cat.pres
      (.tmEq Examples.Cat.Γf Examples.Cat.lhs (Examples.v 2)
        (Examples.Cat.Hom (Examples.v 0) (Examples.v 1)))
      Examples.Cat.idId)
      (.fork (grCode A) (.fork (grCode B) (.fork (.fork f f) .leaf)))
      (.fork (compT idT (compT idT f)) f) := by
  have henv : grCodeCat.argsE Examples.Cat.Γf [grCode A, grCode B, f] [grCode A, grCode B, f]
      [grCode A, grCode B, f] (.fork (grCode A) (.fork (grCode B) (.fork (.fork f f) .leaf))) := by
    simp only [Examples.Cat.Γf]
    rw [GrModel.argsE_cons_cons, GrModel.argsE_cons_cons, GrModel.argsE_cons_cons,
      GrModel.argsE_nil]
    refine ⟨⟨rfl, ⟨A, rfl⟩, rfl⟩, ⟨rfl, ⟨B, rfl⟩, rfl⟩, ⟨?_, rfl⟩, rfl, rfl⟩
    show ((grEl (grCode A)).arrow (grEl (grCode B))).rel f f
    rw [grEl_code, grEl_code]
    exact hf
  obtain ⟨b, hb, hE⟩ := GrModel.realize_tmEq Examples.Cat.pres_scoped grCodeCat_isRModel
    Examples.Cat.idId_check _ _ henv
  obtain ⟨-, rfl⟩ := hE
  exact hb

end Gat
end TreeCalculus

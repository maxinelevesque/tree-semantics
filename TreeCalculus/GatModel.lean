/-
# Generalized algebraic theories: models and soundness

Models of a GAT presentation over an untyped universe, and soundness:
every derivable judgement holds in every model.

**Models with partial equivalence relations.** A `Model V` interprets each
sort symbol, at a list of argument values in `V`, as a relation on `V`, and
each operation symbol as a function from lists of values to values. Terms are
evaluated untyped (`Model.ev`; a variable outside the environment is
`default`), and a sort expression denotes the relation of its symbol at the
values of its arguments (`srel`). A context relates environments entrywise,
the `i`-th entries by its `i`-th sort evaluated at the left environment
(`envRel`). `IsModel P M` asks two things, and these are the only properties
of the target that the soundness proof uses:
* every relation is symmetric and transitive, a partial equivalence relation
  whose domain is the set of elements of the sort and which is their equality;
* every declaration holds (`DeclHolds`): sort symbols and operations respect
  related arguments, an axiom relates its two sides at every environment in
  the domain of its context, a sort axiom equates the two relations there.

A judgement holds (`Holds`) when: a sort gives the same relation at related
environments; a term maps related environments to related values; an
equation relates its two sides, and a sort equation equates its relations, at
every environment in the domain of the context.

**Models in sets.** A `SetModel V` interprets each sort symbol at argument
values as a subset of `V`. It is the model whose relations are equality on the
subsets (`toModel`), and soundness reads (`gat_sound`): a derivable
`Γ ⊢ t = u : A` gives `⟦t⟧ρ = ⟦u⟧ρ ∈ ⟦A⟧ρ` for every `ρ ∈ ⟦Γ⟧`, a derivable
`Γ ⊢ t : A` gives `⟦t⟧ρ ∈ ⟦A⟧ρ`, and a derivable `Γ ⊢ A = B` gives
`⟦A⟧ρ = ⟦B⟧ρ`.

Soundness is stated for scoped presentations (every declaration mentions only
the variables of its own context), which is decidable (`Pres.scoped`);
well-formed presentations are scoped (`Pres.scoped_of_WF`), which gives the
`_of_WF` versions.

* `Model`, `Model.ev`, `Model.srel`, `Model.argsRel`, `Model.envRel`   interpretation
* `Model.ev_subst`, `Model.srel_subst`, `Model.argsRel_subst`   substitution is evaluation at the
                                  values of the substitution, on scoped syntax
* `Model.DeclHolds`, **`Model.IsModel`**, `Model.Holds`
* **`Model.sound`**, `Model.sound_of_WF`   every derivable judgement holds in every model
* `SetModel`, `SetModel.inSort`, `SetModel.inCtx`, `SetModel.IsModel`, `SetModel.Holds`
* `SetModel.toModel`, `SetModel.toModel_isModel`   a model in sets is a model with equality relations
* **`SetModel.gat_sound`**, `SetModel.gat_sound_of_WF`   soundness in sets

Not proved here. Completeness (the term model, initiality: proved later, in
`GatTermModel` and `GatTermInit`, for term and equation judgements of
well-formed presentations); the categorical
semantics of GATs (contextual categories, categories with families) and its
relation to these untyped models; the interpretation in the realizability
topos. Objects there (`RObj`) have proof-relevant equality, realized by trees,
on a Lean carrier, so an interpretation there needs trees realizing symmetry,
transitivity and the model conditions uniformly, which these `Prop`-valued
relations do not track; the soundness proof is an induction on derivations,
which is the shape such realizers would be built in. All carriers of a model
lie in the one type `V`.
-/
import TreeCalculus.GatCore

namespace TreeCalculus
namespace Gat

universe u

/-! ## Models with partial equivalence relations -/

/-- **A model over a universe `V`.** Every sort symbol `S`, at a list of
argument values, is a relation `rel S as` on `V` (a partial equivalence
relation in a model: its domain is the set of elements, and it is their
equality), and every operation symbol is a function `op f` from lists of
values to values. The interpretation is untyped: only the behaviour on
arguments of the right sorts matters. -/
structure Model (V : Type u) where
  rel : Nat → List V → V → V → Prop
  op : Nat → List V → V

namespace Model

variable {V : Type u} [Inhabited V]

mutual
/-- The value of a term in an environment: `var i` is the `i`-th entry. -/
def ev (M : Model V) (ρ : List V) : Tm → V
  | .var i => ρ.getD i default
  | .op f ts => M.op f (evL M ρ ts)
/-- The values of a list of terms. -/
def evL (M : Model V) (ρ : List V) : List Tm → List V
  | [] => []
  | t :: ts => ev M ρ t :: evL M ρ ts
end

variable (M : Model V)

theorem evL_eq_map (ρ : List V) : ∀ ts, M.evL ρ ts = ts.map (M.ev ρ)
  | [] => by simp [evL]
  | t :: ts => by simp [evL, evL_eq_map ρ ts]

@[simp] theorem ev_var (ρ : List V) (i : Nat) : M.ev ρ (.var i) = ρ.getD i default := by
  simp [ev]

@[simp] theorem ev_op (ρ : List V) (f : Nat) (ts : List Tm) :
    M.ev ρ (.op f ts) = M.op f (M.evL ρ ts) := by
  simp [ev]

@[simp] theorem evL_nil (ρ : List V) : M.evL ρ [] = [] := by simp [evL]

@[simp] theorem evL_cons (ρ : List V) (t : Tm) (ts : List Tm) :
    M.evL ρ (t :: ts) = M.ev ρ t :: M.evL ρ ts := by simp [evL]

@[simp] theorem evL_length (ρ : List V) (ts : List Tm) : (M.evL ρ ts).length = ts.length := by
  simp [evL_eq_map]

/-- The relation interpreting a sort expression in an environment. -/
def srel (A : Srt) (ρ : List V) : V → V → Prop := M.rel A.sym (M.evL ρ A.args)

/-- `argsRel Δ η xs ys`: the lists `xs`, `ys` have the length of `Δ`, and
their `i`-th entries are related by the `i`-th sort of `Δ` evaluated at `η`. -/
def argsRel : Ctx → List V → List V → List V → Prop
  | [], _, [], [] => True
  | A :: Δ, η, x :: xs, y :: ys => M.srel A η x y ∧ argsRel Δ η xs ys
  | _, _, _, _ => False

/-- Related environments of a context: `argsRel Γ ρ ρ ρ'`. Each entry is
related to its counterpart by its sort, evaluated at the left environment. -/
def envRel (Γ : Ctx) (ρ ρ' : List V) : Prop := M.argsRel Γ ρ ρ ρ'

@[simp] theorem argsRel_nil_nil (η : List V) : M.argsRel [] η [] [] := by simp [argsRel]

@[simp] theorem argsRel_cons_cons (A : Srt) (Δ : Ctx) (η : List V) (x y : V) (xs ys : List V) :
    M.argsRel (A :: Δ) η (x :: xs) (y :: ys) ↔ M.srel A η x y ∧ M.argsRel Δ η xs ys := by
  simp [argsRel]

theorem argsRel_length {η : List V} : ∀ {Δ : Ctx} {xs ys : List V},
    M.argsRel Δ η xs ys → xs.length = Δ.length ∧ ys.length = Δ.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    have := argsRel_length ((M.argsRel_cons_cons _ _ _ _ _ _ _).1 h).2
    simp [this.1, this.2]
  | [], _ :: _, [], h => by simp [argsRel] at h
  | [], _ :: _, _ :: _, h => by simp [argsRel] at h
  | [], [], _ :: _, h => by simp [argsRel] at h
  | _ :: _, [], [], h => by simp [argsRel] at h
  | _ :: _, [], _ :: _, h => by simp [argsRel] at h
  | _ :: _, _ :: _, [], h => by simp [argsRel] at h

theorem argsRel_get {η : List V} : ∀ {Δ : Ctx} {xs ys : List V} {i : Nat} {A : Srt},
    M.argsRel Δ η xs ys → Δ[i]? = some A → M.srel A η (xs.getD i default) (ys.getD i default)
  | [], _, _, _, _, _, hA => by simp at hA
  | _ :: _, x :: xs, y :: ys, 0, A, h, hA => by
    simp at hA; subst hA
    simpa using ((M.argsRel_cons_cons _ _ _ _ _ _ _).1 h).1
  | _ :: Δ, x :: xs, y :: ys, i + 1, A, h, hA => by
    simp at hA
    simpa using argsRel_get ((M.argsRel_cons_cons _ _ _ _ _ _ _).1 h).2 hA
  | _ :: _, [], [], _, _, h, _ => by simp [argsRel] at h
  | _ :: _, [], _ :: _, _, _, h, _ => by simp [argsRel] at h
  | _ :: _, _ :: _, [], _, _, h, _ => by simp [argsRel] at h

/-! ### Substitution is evaluation in the substituted environment -/

theorem getD_evL (ρ : List V) : ∀ (σ : List Tm) (i : Nat) (x : Tm), i < σ.length →
    (M.evL ρ σ).getD i default = M.ev ρ (σ.getD i x)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by simp
  | _ :: σ, i + 1, x, h => by
    simpa using getD_evL ρ σ i x (by simpa using h)

mutual
/-- **Substitution lemma**: substituting `σ` and evaluating at `ρ` is
evaluating at the values of `σ`, for terms in scope of `σ`. -/
theorem ev_subst (ρ : List V) (σ : List Tm) : ∀ t : Tm, t.scoped σ.length = true →
    M.ev ρ (t.subst σ) = M.ev (M.evL ρ σ) t
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    rw [Tm.subst_var, ev_var, getD_evL M ρ σ i (.var i) h]
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    simp only [Tm.subst, ev_op]
    rw [evL_substL ρ σ ts h]
theorem evL_substL (ρ : List V) (σ : List Tm) : ∀ ts : List Tm, Tm.scopedL σ.length ts = true →
    M.evL ρ (Tm.substL σ ts) = M.evL (M.evL ρ σ) ts
  | [], _ => by simp [Tm.substL]
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [Tm.substL, evL_cons]
    rw [ev_subst ρ σ t h.1, evL_substL ρ σ ts h.2]
end

theorem srel_subst (ρ : List V) (σ : List Tm) (A : Srt) (h : A.scoped σ.length = true) :
    M.srel (A.subst σ) ρ = M.srel A (M.evL ρ σ) := by
  simp only [srel, Srt.subst]
  rw [evL_substL M ρ σ A.args h]

theorem argsRel_subst (ρ : List V) (σ : List Tm) : ∀ (Δ : Ctx) (xs ys : List V),
    Ctx.scoped σ.length Δ = true →
    (M.argsRel (Δ.map (Srt.subst σ)) ρ xs ys ↔ M.argsRel Δ (M.evL ρ σ) xs ys)
  | [], xs, ys, _ => by cases xs <;> cases ys <;> simp [argsRel]
  | A :: Δ, xs, ys, h => by
    simp only [Ctx.scoped, List.all_cons, Bool.and_eq_true] at h
    cases xs with
    | nil => cases ys <;> simp [argsRel]
    | cons x xs =>
      cases ys with
      | nil => simp [argsRel]
      | cons y ys =>
        simp only [List.map_cons, argsRel_cons_cons]
        rw [srel_subst M ρ σ A h.1, argsRel_subst ρ σ Δ xs ys h.2]

/-! ### Model conditions and soundness -/

/-- What a declaration asks of a model, the `k`-th declaration being `D`:
* an operation sends related arguments to related results;
* a sort symbol sends related arguments to the same relation;
* an axiom `Δ ⊢ l = r : A` relates the values of `l` and `r` at every
  environment in the domain of `Δ`;
* a sort axiom `Δ ⊢ A = B` makes the two relations equal there. -/
def DeclHolds (k : Nat) : Decl → Prop
  | .sort Δ => ∀ ρ ρ', M.envRel Δ ρ ρ' → ∀ x y, M.rel k ρ x y ↔ M.rel k ρ' x y
  | .op Δ B => ∀ ρ ρ', M.envRel Δ ρ ρ' → M.srel B ρ (M.op k ρ) (M.op k ρ')
  | .ax Δ l r A => ∀ ρ, M.envRel Δ ρ ρ → M.srel A ρ (M.ev ρ l) (M.ev ρ r)
  | .sortAx Δ A B => ∀ ρ, M.envRel Δ ρ ρ → ∀ x y, M.srel A ρ x y ↔ M.srel B ρ x y

/-- **`M` is a model of `P`**: every relation is a partial equivalence
relation (symmetric and transitive), and every declaration holds. -/
structure IsModel (P : Pres) (M : Model V) : Prop where
  symm : ∀ S as x y, M.rel S as x y → M.rel S as y x
  trans : ∀ S as x y z, M.rel S as x y → M.rel S as y z → M.rel S as x z
  decl : ∀ k D, P[k]? = some D → M.DeclHolds k D

/-- What a judgement says in a model.
* `Γ ⊢ A`: related environments give the same relation;
* `Γ ⊢ t : A`: related environments give related values;
* `Γ ⊢ t = u : A`, `Γ ⊢ A = B`: at every environment in the domain of `Γ`,
  the values are related, the relations are equal;
* `args`, `argsEq`: the same, entrywise;
* telescopes carry no condition.

This is the weak reading: it asks a judgement's content, not its
presuppositions (that a sort's arguments are well typed, that a context is
well formed). The standard reading, which asks both, is `HoldsWF` in
`GatHoldsWF`; it implies this one and makes every judgement form except sort
equations complete. -/
def Holds : Judgement → Prop
  | .tele _ _ => True
  | .sort Γ A => ∀ ρ ρ', M.envRel Γ ρ ρ' → ∀ x y, M.srel A ρ x y ↔ M.srel A ρ' x y
  | .tm Γ t A => ∀ ρ ρ', M.envRel Γ ρ ρ' → M.srel A ρ (M.ev ρ t) (M.ev ρ' t)
  | .tmEq Γ t u A => ∀ ρ, M.envRel Γ ρ ρ → M.srel A ρ (M.ev ρ t) (M.ev ρ u)
  | .sortEq Γ A B => ∀ ρ, M.envRel Γ ρ ρ → ∀ x y, M.srel A ρ x y ↔ M.srel B ρ x y
  | .args Γ σ ts Δ => ∀ ρ ρ', M.envRel Γ ρ ρ' →
      M.argsRel (Δ.map (Srt.subst σ)) ρ (M.evL ρ ts) (M.evL ρ' ts)
  | .argsEq Γ σ ss ts Δ => ∀ ρ, M.envRel Γ ρ ρ →
      M.argsRel (Δ.map (Srt.subst σ)) ρ (M.evL ρ ss) (M.evL ρ ts)

variable {M}

/-- Related lists are related to themselves on the left. -/
theorem argsRel_left {P : Pres} (hM : M.IsModel P) {η : List V} : ∀ {Δ : Ctx} {xs ys : List V},
    M.argsRel Δ η xs ys → M.argsRel Δ η xs xs
  | [], [], [], _ => by simp
  | A :: Δ, x :: xs, y :: ys, h => by
    rw [M.argsRel_cons_cons] at h ⊢
    exact ⟨hM.trans _ _ _ _ _ h.1 (hM.symm _ _ _ _ h.1), argsRel_left hM h.2⟩
  | [], _ :: _, [], h => by simp [argsRel] at h
  | [], _ :: _, _ :: _, h => by simp [argsRel] at h
  | [], [], _ :: _, h => by simp [argsRel] at h
  | _ :: _, [], [], h => by simp [argsRel] at h
  | _ :: _, [], _ :: _, h => by simp [argsRel] at h
  | _ :: _, _ :: _, [], h => by simp [argsRel] at h

/-- From a premise `args Γ σ σ Δ` (or `argsEq`) and an environment: `σ` has
the length of `Δ`. -/
theorem len_of_argsRel {Δ : Ctx} {σ : List Tm} {η xs : List V} {ys : List V}
    (h : M.argsRel (Δ.map (Srt.subst σ)) η xs ys) (hx : xs.length = σ.length) :
    σ.length = Δ.length := by
  have := (M.argsRel_length h).1
  simpa [hx] using this

/-- **Soundness for models with partial equivalence relations**: in a scoped
presentation, every derivable judgement holds in every model. -/
theorem sound {P : Pres} (hP : P.scoped = true) (hM : M.IsModel P) {J : Judgement}
    (h : Derivable P J) : M.Holds J := by
  induction h with
  | teleNil => trivial
  | teleCons _ _ _ _ => trivial
  | @sortSym Γ S Δ σ hS _ ih =>
    intro ρ ρ' hρ x y
    have h1 := ih ρ ρ' hρ
    have hlen := len_of_argsRel h1 (M.evL_length ρ σ)
    have hD : Ctx.scoped σ.length Δ = true := by
      have := Pres.scoped_get hP hS
      simp only [Decl.scoped] at this
      rw [hlen]; exact this
    rw [M.argsRel_subst ρ σ Δ _ _ hD] at h1
    exact hM.decl S _ hS _ _ h1 x y
  | @var Γ i A _ hi _ =>
    intro ρ ρ' hρ
    simp only [ev_var]
    exact M.argsRel_get hρ hi
  | @op Γ f Δ B σ hf _ ih =>
    intro ρ ρ' hρ
    have h1 := ih ρ ρ' hρ
    have hlen := len_of_argsRel h1 (M.evL_length ρ σ)
    have hD := Pres.scoped_get hP hf
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    rw [← hlen] at hD
    rw [M.argsRel_subst ρ σ Δ _ _ hD.1] at h1
    rw [M.srel_subst ρ σ B hD.2, ev_op, ev_op]
    exact hM.decl f _ hf _ _ h1
  | conv _ _ ih1 ih2 =>
    intro ρ ρ' hρ
    exact (ih2 ρ (argsRel_left hM hρ) _ _).1 (ih1 ρ ρ' hρ)
  | refl _ ih =>
    intro ρ hρ
    exact ih ρ ρ hρ
  | symm _ ih =>
    intro ρ hρ
    exact hM.symm _ _ _ _ (ih ρ hρ)
  | trans _ _ ih1 ih2 =>
    intro ρ hρ
    exact hM.trans _ _ _ _ _ (ih1 ρ hρ) (ih2 ρ hρ)
  | convEq _ _ ih1 ih2 =>
    intro ρ hρ
    exact (ih2 ρ hρ _ _).1 (ih1 ρ hρ)
  | @opCong Γ f Δ B σ τ hf _ ih =>
    intro ρ hρ
    have h1 := ih ρ hρ
    have hlen := len_of_argsRel h1 (M.evL_length ρ σ)
    have hD := Pres.scoped_get hP hf
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    rw [← hlen] at hD
    rw [M.argsRel_subst ρ σ Δ _ _ hD.1] at h1
    rw [M.srel_subst ρ σ B hD.2, ev_op, ev_op]
    exact hM.decl f _ hf _ _ h1
  | @ax Γ k Δ l r A σ hk _ ih =>
    intro ρ hρ
    have h1 := ih ρ ρ hρ
    have hlen := len_of_argsRel h1 (M.evL_length ρ σ)
    have hD := Pres.scoped_get hP hk
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    rw [← hlen] at hD
    rw [M.argsRel_subst ρ σ Δ _ _ hD.1.1.1] at h1
    rw [M.srel_subst ρ σ A hD.2, M.ev_subst ρ σ l hD.1.1.2, M.ev_subst ρ σ r hD.1.2]
    exact hM.decl k _ hk _ h1
  | sortRefl _ _ =>
    intro ρ _ x y
    exact Iff.rfl
  | sortSymm _ ih =>
    intro ρ hρ x y
    exact (ih ρ hρ x y).symm
  | sortTrans _ _ ih1 ih2 =>
    intro ρ hρ x y
    exact (ih1 ρ hρ x y).trans (ih2 ρ hρ x y)
  | @sortCong Γ S Δ σ τ hS _ ih =>
    intro ρ hρ x y
    have h1 := ih ρ hρ
    have hlen := len_of_argsRel h1 (M.evL_length ρ σ)
    have hD : Ctx.scoped σ.length Δ = true := by
      have := Pres.scoped_get hP hS
      simp only [Decl.scoped] at this
      rw [hlen]; exact this
    rw [M.argsRel_subst ρ σ Δ _ _ hD] at h1
    exact hM.decl S _ hS _ _ h1 x y
  | @sortAx Γ k Δ A B σ hk _ ih =>
    intro ρ hρ x y
    have h1 := ih ρ ρ hρ
    have hlen := len_of_argsRel h1 (M.evL_length ρ σ)
    have hD := Pres.scoped_get hP hk
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    rw [← hlen] at hD
    rw [M.argsRel_subst ρ σ Δ _ _ hD.1.1] at h1
    rw [M.srel_subst ρ σ A hD.1.2, M.srel_subst ρ σ B hD.2]
    exact hM.decl k _ hk _ h1 x y
  | argsNil _ _ =>
    intro ρ ρ' _
    simp
  | argsCons _ _ ih1 ih2 =>
    intro ρ ρ' hρ
    simp only [List.map_cons, evL_cons, argsRel_cons_cons]
    exact ⟨ih1 ρ ρ' hρ, ih2 ρ ρ' hρ⟩
  | argsEqNil _ _ =>
    intro ρ _
    simp
  | argsEqCons _ _ ih1 ih2 =>
    intro ρ hρ
    simp only [List.map_cons, evL_cons, argsRel_cons_cons]
    exact ⟨ih1 ρ hρ, ih2 ρ hρ⟩

/-- Soundness for well-formed presentations (`Pres.scoped_of_WF`). -/
theorem sound_of_WF {P : Pres} (hP : P.WF) (hM : M.IsModel P) {J : Judgement}
    (h : Derivable P J) : M.Holds J :=
  sound (Pres.scoped_of_WF hP) hM h

end Model

/-! ## Models in sets -/

/-- **A model in sets over a universe `V`**: every sort symbol at a list of
argument values is a subset `mem S as` of `V`, every operation symbol a
function on lists of values. A set-valued model whose carriers all lie in one
set `V` has this form. A model with carriers in different sets fits only
through embeddings into a common `V` that keep the sort equalities it
satisfies: a sort axiom `A = B` asks the two subsets to be equal, so equal
carriers must land on the same subset. The union of the carriers, when they
are subsets of one ambient set, does this; a tagged disjoint union does not
(two sorts with `A = B` interpreted by the same singleton become two different
singletons after tagging, and the axiom fails). -/
structure SetModel (V : Type u) where
  mem : Nat → List V → V → Prop
  op : Nat → List V → V

namespace SetModel

variable {V : Type u} [Inhabited V] (N : SetModel V)

/-- The model whose relations are equality restricted to the subsets. -/
def toModel : Model V where
  rel S as x y := x = y ∧ N.mem S as x
  op := N.op

/-- The value of a term. -/
abbrev ev (ρ : List V) (t : Tm) : V := N.toModel.ev ρ t

/-- Membership in the interpretation of a sort expression. -/
def inSort (A : Srt) (ρ : List V) (x : V) : Prop := N.mem A.sym (N.toModel.evL ρ A.args) x

/-- `argsIn Δ η xs`: the `i`-th entry of `xs` is in the `i`-th sort of `Δ`
evaluated at `η`. -/
def argsIn : Ctx → List V → List V → Prop
  | [], _, [] => True
  | A :: Δ, η, x :: xs => N.inSort A η x ∧ argsIn Δ η xs
  | _, _, _ => False

/-- The environments of a context: `ρ ∈ ⟦Γ⟧`. -/
def inCtx (Γ : Ctx) (ρ : List V) : Prop := N.argsIn Γ ρ ρ

theorem argsRel_iff (η : List V) : ∀ (Δ : Ctx) (xs ys : List V),
    N.toModel.argsRel Δ η xs ys ↔ xs = ys ∧ N.argsIn Δ η xs
  | [], [], [] => by simp [argsIn]
  | [], [], _ :: _ => by simp [Model.argsRel, argsIn]
  | [], _ :: _, [] => by simp [Model.argsRel, argsIn]
  | [], _ :: _, _ :: _ => by simp [Model.argsRel, argsIn]
  | _ :: _, [], [] => by simp [Model.argsRel, argsIn]
  | _ :: _, [], _ :: _ => by simp [Model.argsRel, argsIn]
  | _ :: _, _ :: _, [] => by simp [Model.argsRel, argsIn]
  | A :: Δ, x :: xs, y :: ys => by
    rw [Model.argsRel_cons_cons, argsRel_iff η Δ xs ys]
    show ((x = y ∧ N.inSort A η x) ∧ (xs = ys ∧ N.argsIn Δ η xs)) ↔
      (x :: xs = y :: ys ∧ (N.inSort A η x ∧ N.argsIn Δ η xs))
    rw [List.cons.injEq]
    exact Iff.intro (fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩)
      (fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩)

theorem envRel_iff (Γ : Ctx) (ρ ρ' : List V) :
    N.toModel.envRel Γ ρ ρ' ↔ ρ = ρ' ∧ N.inCtx Γ ρ :=
  N.argsRel_iff ρ Γ ρ ρ'

/-- What a declaration asks of a model in sets:
* an operation maps the environments of its context into its result sort;
* an axiom `Δ ⊢ l = r : A` holds at every environment of `Δ`, with the common
  value in `A`;
* a sort axiom makes the two subsets equal at every environment;
* sort declarations ask nothing. -/
def DeclHolds (k : Nat) : Decl → Prop
  | .sort _ => True
  | .op Δ B => ∀ ρ, N.inCtx Δ ρ → N.inSort B ρ (N.op k ρ)
  | .ax Δ l r A => ∀ ρ, N.inCtx Δ ρ → N.inSort A ρ (N.ev ρ l) ∧ N.ev ρ l = N.ev ρ r
  | .sortAx Δ A B => ∀ ρ, N.inCtx Δ ρ → ∀ x, N.inSort A ρ x ↔ N.inSort B ρ x

/-- **`N` is a model of `P` in sets.** -/
def IsModel (P : Pres) (N : SetModel V) : Prop := ∀ k D, P[k]? = some D → N.DeclHolds k D

/-- What a judgement says in a model in sets. -/
def Holds : Judgement → Prop
  | .tele _ _ => True
  | .sort _ _ => True
  | .tm Γ t A => ∀ ρ, N.inCtx Γ ρ → N.inSort A ρ (N.ev ρ t)
  | .tmEq Γ t u A => ∀ ρ, N.inCtx Γ ρ → N.inSort A ρ (N.ev ρ t) ∧ N.ev ρ t = N.ev ρ u
  | .sortEq Γ A B => ∀ ρ, N.inCtx Γ ρ → ∀ x, N.inSort A ρ x ↔ N.inSort B ρ x
  | .args Γ σ ts Δ => ∀ ρ, N.inCtx Γ ρ → N.argsIn (Δ.map (Srt.subst σ)) ρ (N.toModel.evL ρ ts)
  | .argsEq Γ σ ss ts Δ => ∀ ρ, N.inCtx Γ ρ →
      N.argsIn (Δ.map (Srt.subst σ)) ρ (N.toModel.evL ρ ss) ∧
        N.toModel.evL ρ ss = N.toModel.evL ρ ts

variable {N}

theorem toModel_isModel {P : Pres} (hN : N.IsModel P) : N.toModel.IsModel P where
  symm := by
    intro S as x y h
    obtain ⟨rfl, h⟩ := h
    exact And.intro rfl h
  trans := by
    intro S as x y z h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, _⟩ := h2
    exact And.intro rfl h1
  decl := by
    intro k D hk
    have h := hN k D hk
    cases D with
    | sort Δ =>
      intro ρ ρ' hρ x y
      obtain ⟨rfl, _⟩ := (N.envRel_iff Δ ρ ρ').1 hρ
      exact Iff.rfl
    | op Δ B =>
      intro ρ ρ' hρ
      obtain ⟨rfl, hin⟩ := (N.envRel_iff Δ ρ ρ').1 hρ
      exact And.intro rfl (h ρ hin)
    | ax Δ l r A =>
      intro ρ hρ
      obtain ⟨_, hρ⟩ := (N.envRel_iff Δ ρ ρ).1 hρ
      obtain ⟨h1, h2⟩ := h ρ hρ
      exact And.intro h2 h1
    | sortAx Δ A B =>
      intro ρ hρ x y
      obtain ⟨_, hρ⟩ := (N.envRel_iff Δ ρ ρ).1 hρ
      show (x = y ∧ N.inSort A ρ x) ↔ (x = y ∧ N.inSort B ρ x)
      rw [h ρ hρ x]

/-- **Soundness in sets** (`gat_sound`): in a scoped presentation, every
derivable judgement holds in every model in sets. In particular a derivable
equation `Γ ⊢ t = u : A` gives `⟦t⟧ρ = ⟦u⟧ρ ∈ ⟦A⟧ρ` for every `ρ ∈ ⟦Γ⟧`. -/
theorem gat_sound {P : Pres} (hP : P.scoped = true) (hN : N.IsModel P) {J : Judgement}
    (h : Derivable P J) : N.Holds J := by
  have H := Model.sound hP (toModel_isModel hN) h
  have hR : ∀ Γ ρ, N.inCtx Γ ρ → N.toModel.envRel Γ ρ ρ :=
    fun Γ ρ hρ => (N.envRel_iff Γ ρ ρ).2 ⟨rfl, hρ⟩
  cases J with
  | tele => trivial
  | sort => trivial
  | tm Γ t A =>
    intro ρ hρ
    obtain ⟨_, h2⟩ := H ρ ρ (hR Γ ρ hρ)
    exact h2
  | tmEq Γ t u A =>
    intro ρ hρ
    obtain ⟨h1, h2⟩ := H ρ (hR Γ ρ hρ)
    exact ⟨h2, h1⟩
  | sortEq Γ A B =>
    intro ρ hρ x
    have := H ρ (hR Γ ρ hρ) x x
    constructor
    · intro hx
      obtain ⟨_, hy⟩ := this.1 (And.intro rfl hx)
      exact hy
    · intro hx
      obtain ⟨_, hy⟩ := this.2 (And.intro rfl hx)
      exact hy
  | args Γ σ ts Δ =>
    intro ρ hρ
    exact ((N.argsRel_iff ρ _ _ _).1 (H ρ ρ (hR Γ ρ hρ))).2
  | argsEq Γ σ ss ts Δ =>
    intro ρ hρ
    obtain ⟨h1, h2⟩ := (N.argsRel_iff ρ _ _ _).1 (H ρ (hR Γ ρ hρ))
    exact ⟨h2, h1⟩

/-- `gat_sound` for well-formed presentations. -/
theorem gat_sound_of_WF {P : Pres} (hP : P.WF) (hN : N.IsModel P) {J : Judgement}
    (h : Derivable P J) : N.Holds J :=
  gat_sound (Pres.scoped_of_WF hP) hN h

end SetModel

end Gat
end TreeCalculus

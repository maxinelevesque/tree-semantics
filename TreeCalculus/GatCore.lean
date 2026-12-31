/-
# Generalized algebraic theories: syntax, derivations and a checker

Cartmell's generalized algebraic theories (GATs) present dependently sorted
algebraic theories: a sort may depend on terms, as `Hom (a b : Ob)` does in
the theory of categories. This module gives GAT presentations as finite
first-order data, Cartmell's derivability relation, explicit derivation
trees, and a checker that decides by structural recursion whether a tree
derives a judgement. Derivability is exactly the existence of an accepted
tree (`derivable_iff_check`). It is the first phase of internalizing GATs in
tree calculus: everything here is first-order data over natural numbers and
lists, and the checker is a structural recursion of the kind that `fo_exact`
compiles to a tree (not done here).

**Representation.** Terms have de Bruijn *levels* and no binders: `var i` is
the `i`-th variable of the context counting from the left, so a term or sort
in a context is unchanged in every extension of it. A context is a list of
sorts, the `i`-th mentioning only the variables before it. A presentation is
a list of declarations: sort symbols with an argument context, operation
symbols with an argument context and a result sort, term axioms and sort
axioms, each in its own context. A symbol or axiom is named by its position
in the list, so a declaration may use the ones before it. A symbol applied
to a list `σ` of terms is instantiated by simultaneous substitution
(`Tm.subst σ`, `Srt.subst σ`), on terms and on sorts alike.

**Judgements and rules.** Besides Cartmell's five forms (context, sort, term,
term equality, sort equality) there are telescopes and the entrywise forms
`args Γ σ ts Δ` (`Γ ⊢ tᵢ : Δᵢ[σ]` for every `i`) and `argsEq`, so that every
rule has finitely many premises and a derivation is a plain tree.
`args Γ σ σ Δ` says that `σ` is a substitution from `Γ` to `Δ` *when `Δ` is
a well-formed context*; the rules do not ask for `ctx Δ`, so on its own it
only types each `σᵢ` at `Δᵢ[σ]` (`IsSubst` adds `ctx Δ`). The rules
(`Derivable`) are Cartmell's: contexts built one sort at a time, sort and
operation symbols applied to substitutions, variables, conversion along sort
equalities, reflexivity, symmetry and transitivity, congruence for every
symbol, and instances of the axioms under substitutions.

**The checker.** A `Deriv` node names a rule and records only what the goal
does not determine: the source sort of a conversion, the middle term or sort
of a transitivity, the axiom and the substitution of an instance. `check P J d`
recurses structurally on `d`; its side conditions are syntactic equalities and
lookups in `P`. `checkPres` checks a presentation, each declaration against the
ones before it, given derivations of its conditions.

* `Tm`, `Srt`, `Ctx`, `Decl`, `Pres`    syntax; symbols are positions in the presentation
* `Tm.subst`, `Srt.subst`, `Tm.scoped`, `Pres.scoped`, `Tm.beq`, `Srt.beq`
                                  substitution, scope, Boolean equality
* `Judgement`, **`Derivable`**    the judgements and Cartmell's rules
* `IsSubst`                       `σ` is a substitution `Γ → Δ`: `ctx Δ` and `args Γ σ σ Δ`
* `Deriv`, **`check`**            derivation trees and the checker
* **`check_sound`**, **`check_complete`**, **`derivable_iff_check`**
                                  **`Derivable P J ↔ ∃ d, check P J d = true`**
* `Decl.WF`, `Pres.WF`            well-formed presentations: each declaration is well formed over
                                  the ones before it
* `checkDecl`, **`checkPres`**, `checkPres_sound`, `checkPres_complete`
                                  **`Pres.WF P ↔ ∃ dss, checkPres P dss = true`** (both directions)
* `Derivable.scoped`, **`Pres.scoped_of_WF`**   in a scoped presentation every derivable judgement
                                  is scoped; well-formed presentations are scoped
* `synthTm`, `synthArgs`, `ctxD`, `sortD`, `tmD`, `argsD`, `reflD`, `axD`, `eqsD`, `autoPres`
                                  an untrusted elaborator: it builds derivation trees of typing
                                  judgements by inferring sorts syntactically, and its output is
                                  only ever used through `check`

Not proved here. The usual metatheory of GATs: admissibility of weakening and
of substitution, the presupposition lemma (`Γ ⊢ t : A` gives `Γ ⊢ A` and
`⊢ Γ`), uniqueness of sorts up to sort equality, and agreement with other
formulations of the rules (with a context-equality judgement, or with named
variables). The checker verifies a supplied tree; nothing here searches for
derivations, and equality in a GAT is undecidable in general (already for
finitely presented algebraic theories). The checker is a Lean function, not
yet a first-order program or a tree.
-/

namespace TreeCalculus
namespace Gat

/-! ## Syntax -/

/-- Terms of a generalized algebraic theory. Variables are de Bruijn *levels*:
`var i` is the `i`-th variable of the context counting from the left, so a
term in a context is also a term, unchanged, in every extension of it. An
operation symbol is the position of its declaration in the presentation. -/
inductive Tm where
  | var : Nat → Tm
  | op : Nat → List Tm → Tm
  deriving Repr, Inhabited

/-- Sort expressions: a sort symbol (the position of its declaration) applied
to argument terms, one for each entry of the symbol's argument context. -/
structure Srt where
  sym : Nat
  args : List Tm
  deriving Repr, Inhabited

/-- Contexts: a list of sorts, the `i`-th being the sort of `var i`. The
`i`-th sort may mention `var 0`, …, `var (i-1)`. -/
abbrev Ctx := List Srt

/-- Declarations. A presentation is a list of them, and a symbol is named by
the position of its declaration.
* `sort Δ`: a sort symbol with argument context `Δ`, as `Hom (a b : Ob)`;
* `op Δ B`: an operation symbol with argument context `Δ` and result sort
  `B` in context `Δ`;
* `ax Δ l r A`: the term equation `Δ ⊢ l = r : A`;
* `sortAx Δ A B`: the sort equation `Δ ⊢ A = B`. -/
inductive Decl where
  | sort (Δ : Ctx)
  | op (Δ : Ctx) (B : Srt)
  | ax (Δ : Ctx) (l r : Tm) (A : Srt)
  | sortAx (Δ : Ctx) (A B : Srt)
  deriving Repr, Inhabited

/-- A presentation of a generalized algebraic theory: a finite list of
declarations. -/
abbrev Pres := List Decl

/-! ## Substitution, scope, equality -/

mutual
/-- Simultaneous substitution: `var i` becomes the `i`-th entry of `σ`.
(A variable outside `σ` is left alone; this never happens for well-scoped
terms, `Tm.scoped`.) -/
def Tm.subst (σ : List Tm) : Tm → Tm
  | .var i => σ.getD i (.var i)
  | .op f ts => .op f (Tm.substL σ ts)
/-- Substitution in a list of terms. -/
def Tm.substL (σ : List Tm) : List Tm → List Tm
  | [] => []
  | t :: ts => t.subst σ :: Tm.substL σ ts
end

/-- Substitution in a sort expression. -/
def Srt.subst (σ : List Tm) (A : Srt) : Srt := ⟨A.sym, Tm.substL σ A.args⟩

theorem Tm.substL_eq_map (σ : List Tm) : ∀ ts, Tm.substL σ ts = ts.map (Tm.subst σ)
  | [] => rfl
  | t :: ts => by simp [Tm.substL, Tm.substL_eq_map σ ts]

@[simp] theorem Tm.subst_var (σ : List Tm) (i : Nat) : (Tm.var i).subst σ = σ.getD i (.var i) := by
  simp [Tm.subst]

@[simp] theorem Tm.subst_op (σ : List Tm) (f : Nat) (ts : List Tm) :
    (Tm.op f ts).subst σ = .op f (ts.map (Tm.subst σ)) := by
  simp [Tm.subst, Tm.substL_eq_map]

mutual
/-- `t.scoped n`: every variable of `t` is below `n`. -/
def Tm.scoped (n : Nat) : Tm → Bool
  | .var i => decide (i < n)
  | .op _ ts => Tm.scopedL n ts
/-- Scope of a list of terms. -/
def Tm.scopedL (n : Nat) : List Tm → Bool
  | [] => true
  | t :: ts => t.scoped n && Tm.scopedL n ts
end

/-- Scope of a sort expression. -/
def Srt.scoped (n : Nat) (A : Srt) : Bool := Tm.scopedL n A.args

/-- Scope of a context: every entry mentions only variables below `n`. -/
def Ctx.scoped (n : Nat) (Γ : Ctx) : Bool := Γ.all (Srt.scoped n)

/-- A declaration is scoped when everything in it lives in its own context. -/
def Decl.scoped : Decl → Bool
  | .sort Δ => Ctx.scoped Δ.length Δ
  | .op Δ B => Ctx.scoped Δ.length Δ && B.scoped Δ.length
  | .ax Δ l r A => Ctx.scoped Δ.length Δ && l.scoped Δ.length && r.scoped Δ.length &&
      A.scoped Δ.length
  | .sortAx Δ A B => Ctx.scoped Δ.length Δ && A.scoped Δ.length && B.scoped Δ.length

/-- A presentation is scoped when each of its declarations is. -/
def Pres.scoped (P : Pres) : Bool := P.all Decl.scoped

theorem Pres.scoped_get {P : Pres} (hP : P.scoped = true) {k : Nat} {D : Decl}
    (h : P[k]? = some D) : D.scoped = true :=
  List.all_eq_true.1 hP D (List.mem_of_getElem? h)

theorem Tm.scopedL_iff (n : Nat) : ∀ ts, Tm.scopedL n ts = true ↔ ∀ t ∈ ts, t.scoped n = true
  | [] => by simp [Tm.scopedL]
  | t :: ts => by simp [Tm.scopedL, Tm.scopedL_iff n ts]

mutual
/-- Boolean equality of terms, by structural recursion. -/
def Tm.beq : Tm → Tm → Bool
  | .var i, .var j => i == j
  | .op f ts, .op g us => f == g && Tm.beqL ts us
  | _, _ => false
/-- Boolean equality of lists of terms. -/
def Tm.beqL : List Tm → List Tm → Bool
  | [], [] => true
  | t :: ts, u :: us => t.beq u && Tm.beqL ts us
  | _, _ => false
end

mutual
theorem Tm.beq_iff : ∀ (a b : Tm), a.beq b = true ↔ a = b
  | .var i, .var j => by simp [Tm.beq]
  | .op f ts, .op g us => by simp [Tm.beq, Tm.beqL_iff ts us]
  | .var _, .op _ _ => by simp [Tm.beq]
  | .op _ _, .var _ => by simp [Tm.beq]
theorem Tm.beqL_iff : ∀ (a b : List Tm), Tm.beqL a b = true ↔ a = b
  | [], [] => by simp [Tm.beqL]
  | t :: ts, u :: us => by simp [Tm.beqL, Tm.beq_iff t u, Tm.beqL_iff ts us]
  | [], _ :: _ => by simp [Tm.beqL]
  | _ :: _, [] => by simp [Tm.beqL]
end

instance : DecidableEq Tm := fun a b => decidable_of_iff _ (Tm.beq_iff a b)

/-- Boolean equality of sort expressions. -/
def Srt.beq (A B : Srt) : Bool := A.sym == B.sym && Tm.beqL A.args B.args

theorem Srt.beq_iff (A B : Srt) : A.beq B = true ↔ A = B := by
  cases A; cases B; simp [Srt.beq, Tm.beqL_iff]

instance : DecidableEq Srt := fun a b => decidable_of_iff _ (Srt.beq_iff a b)

@[simp] theorem Tm.beq_self (t : Tm) : t.beq t = true := (Tm.beq_iff t t).2 rfl
@[simp] theorem Srt.beq_self (A : Srt) : A.beq A = true := (Srt.beq_iff A A).2 rfl
@[simp] theorem Tm.beq_eq (a b : Tm) : a.beq b = true ↔ a = b := Tm.beq_iff a b
@[simp] theorem Srt.beq_eq (A B : Srt) : A.beq B = true ↔ A = B := Srt.beq_iff A B

/-! ## Judgements and derivability -/

/-- The judgement forms. Besides Cartmell's five (well-formed context, sort,
term, term equality, sort equality) there are three auxiliary ones, so that
every rule has finitely many premises:
* `tele Γ Δ`: `Δ` is a telescope over `Γ` (each entry is a sort in `Γ` extended
  by the entries before it); `ctx Γ` is `tele [] Γ`;
* `args Γ σ ts Δ`: `Γ ⊢ tᵢ : Δᵢ[σ]` for every `i`. For a well-formed context
  `Δ`, `args Γ σ σ Δ` says that `σ` is a substitution (context morphism)
  `Γ → Δ`. No rule asks that `Δ` be a context: `args` is derivable for a list
  `Δ` whose entries refer forward (`Δ = [F (var 1), O]`, say), where it is
  only a list of typings, not a context morphism. `IsSubst` packages the
  intended notion;
* `argsEq Γ σ ss ts Δ`: `Γ ⊢ sᵢ = tᵢ : Δᵢ[σ]` for every `i`. -/
inductive Judgement where
  | tele (Γ Δ : Ctx)
  | sort (Γ : Ctx) (A : Srt)
  | tm (Γ : Ctx) (t : Tm) (A : Srt)
  | tmEq (Γ : Ctx) (t u : Tm) (A : Srt)
  | sortEq (Γ : Ctx) (A B : Srt)
  | args (Γ : Ctx) (σ ts : List Tm) (Δ : Ctx)
  | argsEq (Γ : Ctx) (σ ss ts : List Tm) (Δ : Ctx)
  deriving Repr, Inhabited

/-- `Γ` is a well-formed context. -/
abbrev Judgement.ctx (Γ : Ctx) : Judgement := .tele [] Γ

/-- **Derivability** in a presentation `P`, Cartmell's rules for generalized
algebraic theories:
* telescopes and contexts are built one sort at a time;
* a sort symbol or operation symbol applies to a substitution for its
  argument context, and the result sort of an operation is instantiated by it;
* variables, with a well-formed context;
* conversion of terms and term equalities along sort equalities;
* reflexivity, symmetry, transitivity, for terms and for sorts;
* congruence for operation and sort symbols;
* instances of the axioms under a substitution. -/
inductive Derivable (P : Pres) : Judgement → Prop where
  | teleNil {Γ} : Derivable P (.tele Γ [])
  | teleCons {Γ A Δ} : Derivable P (.sort Γ A) → Derivable P (.tele (Γ ++ [A]) Δ) →
      Derivable P (.tele Γ (A :: Δ))
  | sortSym {Γ S Δ σ} : P[S]? = some (.sort Δ) → Derivable P (.args Γ σ σ Δ) →
      Derivable P (.sort Γ ⟨S, σ⟩)
  | var {Γ i A} : Derivable P (.ctx Γ) → Γ[i]? = some A → Derivable P (.tm Γ (.var i) A)
  | op {Γ f Δ B σ} : P[f]? = some (.op Δ B) → Derivable P (.args Γ σ σ Δ) →
      Derivable P (.tm Γ (.op f σ) (B.subst σ))
  | conv {Γ t A B} : Derivable P (.tm Γ t A) → Derivable P (.sortEq Γ A B) →
      Derivable P (.tm Γ t B)
  | refl {Γ t A} : Derivable P (.tm Γ t A) → Derivable P (.tmEq Γ t t A)
  | symm {Γ t u A} : Derivable P (.tmEq Γ t u A) → Derivable P (.tmEq Γ u t A)
  | trans {Γ t u v A} : Derivable P (.tmEq Γ t u A) → Derivable P (.tmEq Γ u v A) →
      Derivable P (.tmEq Γ t v A)
  | convEq {Γ t u A B} : Derivable P (.tmEq Γ t u A) → Derivable P (.sortEq Γ A B) →
      Derivable P (.tmEq Γ t u B)
  | opCong {Γ f Δ B σ τ} : P[f]? = some (.op Δ B) → Derivable P (.argsEq Γ σ σ τ Δ) →
      Derivable P (.tmEq Γ (.op f σ) (.op f τ) (B.subst σ))
  | ax {Γ : Ctx} {k : Nat} {Δ : Ctx} {l r : Tm} {A : Srt} {σ : List Tm} : P[k]? = some (.ax Δ l r A) → Derivable P (.args Γ σ σ Δ) →
      Derivable P (.tmEq Γ (l.subst σ) (r.subst σ) (A.subst σ))
  | sortRefl {Γ A} : Derivable P (.sort Γ A) → Derivable P (.sortEq Γ A A)
  | sortSymm {Γ A B} : Derivable P (.sortEq Γ A B) → Derivable P (.sortEq Γ B A)
  | sortTrans {Γ A B C} : Derivable P (.sortEq Γ A B) → Derivable P (.sortEq Γ B C) →
      Derivable P (.sortEq Γ A C)
  | sortCong {Γ S Δ σ τ} : P[S]? = some (.sort Δ) → Derivable P (.argsEq Γ σ σ τ Δ) →
      Derivable P (.sortEq Γ ⟨S, σ⟩ ⟨S, τ⟩)
  | sortAx {Γ : Ctx} {k : Nat} {Δ : Ctx} {A B : Srt} {σ : List Tm} : P[k]? = some (.sortAx Δ A B) → Derivable P (.args Γ σ σ Δ) →
      Derivable P (.sortEq Γ (A.subst σ) (B.subst σ))
  | argsNil {Γ σ} : Derivable P (.ctx Γ) → Derivable P (.args Γ σ [] [])
  | argsCons {Γ σ t ts A Δ} : Derivable P (.tm Γ t (A.subst σ)) →
      Derivable P (.args Γ σ ts Δ) → Derivable P (.args Γ σ (t :: ts) (A :: Δ))
  | argsEqNil {Γ σ} : Derivable P (.ctx Γ) → Derivable P (.argsEq Γ σ [] [] [])
  | argsEqCons {Γ σ s t ss ts A Δ} : Derivable P (.tmEq Γ s t (A.subst σ)) →
      Derivable P (.argsEq Γ σ ss ts Δ) → Derivable P (.argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ))

/-- **`σ` is a substitution `Γ → Δ`**: `Δ` is a well-formed context and
`Γ ⊢ σᵢ : Δᵢ[σ]` for every `i`. The rules use the second half alone as the
premise of symbol and axiom instances; there `Δ` is the argument context of a
declaration, a context whenever the presentation is well formed. -/
def IsSubst (P : Pres) (Γ : Ctx) (σ : List Tm) (Δ : Ctx) : Prop :=
  Derivable P (.ctx Δ) ∧ Derivable P (.args Γ σ σ Δ)

/-! ## Derivation trees and the checker -/

/-- **Derivation trees.** One constructor per rule; a node records only what
the goal judgement does not determine: the source sort of a conversion, the
middle term of a transitivity, the middle sort of a sort transitivity, and the
axiom and substitution of an axiom instance. -/
inductive Deriv where
  | teleNil
  | teleCons (dA dΔ : Deriv)
  | sortSym (dσ : Deriv)
  | var (dΓ : Deriv)
  | op (dσ : Deriv)
  | conv (A : Srt) (dt dAB : Deriv)
  | refl (dt : Deriv)
  | symm (d : Deriv)
  | trans (u : Tm) (d1 d2 : Deriv)
  | convEq (A : Srt) (d dAB : Deriv)
  | opCong (d : Deriv)
  | ax (k : Nat) (σ : List Tm) (dσ : Deriv)
  | sortRefl (d : Deriv)
  | sortSymm (d : Deriv)
  | sortTrans (B : Srt) (d1 d2 : Deriv)
  | sortCong (d : Deriv)
  | sortAx (k : Nat) (σ : List Tm) (dσ : Deriv)
  | argsNil (dΓ : Deriv)
  | argsCons (d ds : Deriv)
  | argsEqNil (dΓ : Deriv)
  | argsEqCons (d ds : Deriv)
  deriving Repr, Inhabited

/-- **The checker.** `check P J d` decides whether `d` is a derivation of `J`
in `P`, by structural recursion on `d`: each node fixes the rule, the goal
and the node determine the premises, and side conditions are syntactic
equalities and lookups in `P`. -/
def check (P : Pres) (J : Judgement) : Deriv → Bool
  | .teleNil => match J with
    | .tele _ [] => true
    | _ => false
  | .teleCons dA dΔ => match J with
    | .tele Γ (A :: Δ) => check P (.sort Γ A) dA && check P (.tele (Γ ++ [A]) Δ) dΔ
    | _ => false
  | .sortSym dσ => match J with
    | .sort Γ ⟨S, σ⟩ => match P[S]? with
      | some (.sort Δ) => check P (.args Γ σ σ Δ) dσ
      | _ => false
    | _ => false
  | .var dΓ => match J with
    | .tm Γ (.var i) A =>
      (match Γ[i]? with
        | some B => B.beq A
        | none => false) && check P (.ctx Γ) dΓ
    | _ => false
  | .op dσ => match J with
    | .tm Γ (.op f σ) A => match P[f]? with
      | some (.op Δ B) => (B.subst σ).beq A && check P (.args Γ σ σ Δ) dσ
      | _ => false
    | _ => false
  | .conv A dt dAB => match J with
    | .tm Γ t B => check P (.tm Γ t A) dt && check P (.sortEq Γ A B) dAB
    | _ => false
  | .refl dt => match J with
    | .tmEq Γ t u A => t.beq u && check P (.tm Γ t A) dt
    | _ => false
  | .symm d => match J with
    | .tmEq Γ t u A => check P (.tmEq Γ u t A) d
    | _ => false
  | .trans u d1 d2 => match J with
    | .tmEq Γ t v A => check P (.tmEq Γ t u A) d1 && check P (.tmEq Γ u v A) d2
    | _ => false
  | .convEq A d dAB => match J with
    | .tmEq Γ t u B => check P (.tmEq Γ t u A) d && check P (.sortEq Γ A B) dAB
    | _ => false
  | .opCong d => match J with
    | .tmEq Γ (.op f σ) (.op g τ) A => f == g && match P[f]? with
      | some (.op Δ B) => (B.subst σ).beq A && check P (.argsEq Γ σ σ τ Δ) d
      | _ => false
    | _ => false
  | .ax k σ dσ => match J with
    | .tmEq Γ t u A => match P[k]? with
      | some (.ax Δ l r B) => (l.subst σ).beq t && (r.subst σ).beq u && (B.subst σ).beq A &&
          check P (.args Γ σ σ Δ) dσ
      | _ => false
    | _ => false
  | .sortRefl d => match J with
    | .sortEq Γ A B => A.beq B && check P (.sort Γ A) d
    | _ => false
  | .sortSymm d => match J with
    | .sortEq Γ A B => check P (.sortEq Γ B A) d
    | _ => false
  | .sortTrans B d1 d2 => match J with
    | .sortEq Γ A C => check P (.sortEq Γ A B) d1 && check P (.sortEq Γ B C) d2
    | _ => false
  | .sortCong d => match J with
    | .sortEq Γ ⟨S, σ⟩ ⟨S', τ⟩ => S == S' && match P[S]? with
      | some (.sort Δ) => check P (.argsEq Γ σ σ τ Δ) d
      | _ => false
    | _ => false
  | .sortAx k σ dσ => match J with
    | .sortEq Γ A B => match P[k]? with
      | some (.sortAx Δ A' B') => (A'.subst σ).beq A && (B'.subst σ).beq B &&
          check P (.args Γ σ σ Δ) dσ
      | _ => false
    | _ => false
  | .argsNil dΓ => match J with
    | .args Γ _ [] [] => check P (.ctx Γ) dΓ
    | _ => false
  | .argsCons d ds => match J with
    | .args Γ σ (t :: ts) (A :: Δ) => check P (.tm Γ t (A.subst σ)) d && check P (.args Γ σ ts Δ) ds
    | _ => false
  | .argsEqNil dΓ => match J with
    | .argsEq Γ _ [] [] [] => check P (.ctx Γ) dΓ
    | _ => false
  | .argsEqCons d ds => match J with
    | .argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ) =>
      check P (.tmEq Γ s t (A.subst σ)) d && check P (.argsEq Γ σ ss ts Δ) ds
    | _ => false


/-! ## Soundness and completeness of the checker -/

/-- **Soundness of the checker**: an accepted derivation derives its goal. -/
theorem check_sound {P : Pres} : ∀ (d : Deriv) {J : Judgement}, check P J d = true → Derivable P J := by
  intro d
  induction d with
  | teleNil =>
    intro J h
    rcases J with ⟨Γ, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp [check] at h
    exact .teleNil
  | teleCons dA dΔ ihA ihΔ =>
    intro J h
    rcases J with ⟨Γ, _ | ⟨A, Δ⟩⟩ | _ | _ | _ | _ | _ | _ <;> simp [check] at h
    exact .teleCons (ihA h.1) (ihΔ h.2)
  | sortSym dσ ih =>
    intro J h
    rcases J with _ | ⟨Γ, ⟨S, σ⟩⟩ | _ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ hS => exact .sortSym hS (ih h)
    · simp at h
  | var dΓ ih =>
    intro J h
    rcases J with _ | _ | ⟨Γ, _ | _, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · next B hB => simp at h1; subst h1; exact .var (ih h2) hB
    · simp at h1
  | op dσ ih =>
    intro J h
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, σ⟩, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ B hf => simp at h; obtain ⟨rfl, h⟩ := h; exact .op hf (ih h)
    · simp at h
  | conv A dt dAB iht ihAB =>
    intro J h
    rcases J with _ | _ | ⟨Γ, t, B⟩ | _ | _ | _ | _ <;> simp [check] at h
    exact .conv (iht h.1) (ihAB h.2)
  | refl dt ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    exact .refl (ih h)
  | symm d ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    exact .symm (ih h)
  | trans u d1 d2 ih1 ih2 =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, v, A⟩ | _ | _ | _ <;> simp [check] at h
    exact .trans (ih1 h.1) (ih2 h.2)
  | convEq A d dAB ih ihAB =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, B⟩ | _ | _ | _ <;> simp [check] at h
    exact .convEq (ih h.1) (ihAB h.2)
  | opCong d ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, _ | ⟨f, σ⟩, _ | ⟨g, τ⟩, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ B hf => simp at h; obtain ⟨rfl, h⟩ := h; exact .opCong hf (ih h)
    · simp at h
  | ax k σ dσ ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ l r B hk =>
      simp at h; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h; exact .ax hk (ih h)
    · simp at h
  | sortRefl d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    exact .sortRefl (ih h)
  | sortSymm d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    exact .sortSymm (ih h)
  | sortTrans B d1 d2 ih1 ih2 =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, C⟩ | _ | _ <;> simp [check] at h
    exact .sortTrans (ih1 h.1) (ih2 h.2)
  | sortCong d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, ⟨S, σ⟩, ⟨S', τ⟩⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ hS => exact .sortCong hS (ih h)
    · simp at h
  | sortAx k σ dσ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    split at h
    · next Δ A' B' hk =>
      simp at h; obtain ⟨⟨rfl, rfl⟩, h⟩ := h; exact .sortAx hk (ih h)
    · simp at h
  | argsNil dΓ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _⟩ | _ <;> simp [check] at h
    exact .argsNil (ih h)
  | argsCons d ds ih ihs =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _ <;> simp [check] at h
    exact .argsCons (ih h.1) (ihs h.2)
  | argsEqNil dΓ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _, _ | _⟩ <;> simp [check] at h
    exact .argsEqNil (ih h)
  | argsEqCons d ds ih ihs =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      simp [check] at h
    exact .argsEqCons (ih h.1) (ihs h.2)

/-- **Completeness of the checker**: every derivable judgement has a
derivation tree that the checker accepts. -/
theorem check_complete {P : Pres} {J : Judgement} (h : Derivable P J) :
    ∃ d, check P J d = true := by
  induction h with
  | teleNil => exact ⟨.teleNil, rfl⟩
  | teleCons _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1; obtain ⟨d2, h2⟩ := ih2
    exact ⟨.teleCons d1 d2, by simp [check, h1, h2]⟩
  | sortSym hS _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.sortSym d, by simp [check, hS, hd]⟩
  | var _ hi ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.var d, by simp [check, hi, hd]⟩
  | op hf _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.op d, by simp [check, hf, hd]⟩
  | @conv Γ t A B _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1; obtain ⟨d2, h2⟩ := ih2
    exact ⟨.conv A d1 d2, by simp [check, h1, h2]⟩
  | refl _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.refl d, by simp [check, hd]⟩
  | symm _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.symm d, by simp [check, hd]⟩
  | @trans Γ t u v A _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1; obtain ⟨d2, h2⟩ := ih2
    exact ⟨.trans u d1 d2, by simp [check, h1, h2]⟩
  | @convEq Γ t u A B _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1; obtain ⟨d2, h2⟩ := ih2
    exact ⟨.convEq A d1 d2, by simp [check, h1, h2]⟩
  | opCong hf _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.opCong d, by simp [check, hf, hd]⟩
  | @ax Γ k Δ l r A σ hk _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.ax k σ d, by simp [check, hk, hd]⟩
  | sortRefl _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.sortRefl d, by simp [check, hd]⟩
  | sortSymm _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.sortSymm d, by simp [check, hd]⟩
  | @sortTrans Γ A B C _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1; obtain ⟨d2, h2⟩ := ih2
    exact ⟨.sortTrans B d1 d2, by simp [check, h1, h2]⟩
  | sortCong hS _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.sortCong d, by simp [check, hS, hd]⟩
  | @sortAx Γ k Δ A B σ hk _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.sortAx k σ d, by simp [check, hk, hd]⟩
  | argsNil _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.argsNil d, by simp [check, hd]⟩
  | argsCons _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1; obtain ⟨d2, h2⟩ := ih2
    exact ⟨.argsCons d1 d2, by simp [check, h1, h2]⟩
  | argsEqNil _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨.argsEqNil d, by simp [check, hd]⟩
  | argsEqCons _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1; obtain ⟨d2, h2⟩ := ih2
    exact ⟨.argsEqCons d1 d2, by simp [check, h1, h2]⟩

/-- **Derivability is the existence of an accepted derivation tree.** -/
theorem derivable_iff_check {P : Pres} {J : Judgement} :
    Derivable P J ↔ ∃ d, check P J d = true :=
  ⟨check_complete, fun ⟨d, h⟩ => check_sound d h⟩


/-! ## Well-formed presentations -/

/-- A declaration is well formed over the presentation `P` before it:
its context is a context, its sorts are sorts, the two sides of an axiom are
terms of its sort. -/
def Decl.WF (P : Pres) : Decl → Prop
  | .sort Δ => Derivable P (.ctx Δ)
  | .op Δ B => Derivable P (.ctx Δ) ∧ Derivable P (.sort Δ B)
  | .ax Δ l r A => Derivable P (.ctx Δ) ∧ Derivable P (.sort Δ A) ∧
      Derivable P (.tm Δ l A) ∧ Derivable P (.tm Δ r A)
  | .sortAx Δ A B => Derivable P (.ctx Δ) ∧ Derivable P (.sort Δ A) ∧ Derivable P (.sort Δ B)

/-- **A well-formed presentation** (Cartmell): every declaration is well
formed over the declarations before it. -/
def Pres.WF (P : Pres) : Prop := ∀ (k : Nat) (D : Decl), P[k]? = some D → D.WF (P.take k)

/-- Check one declaration, given derivations of its conditions in order. -/
def checkDecl (P : Pres) (D : Decl) (ds : List Deriv) : Bool :=
  match D with
  | .sort Δ => check P (.ctx Δ) (ds.getD 0 default)
  | .op Δ B => check P (.ctx Δ) (ds.getD 0 default) && check P (.sort Δ B) (ds.getD 1 default)
  | .ax Δ l r A => check P (.ctx Δ) (ds.getD 0 default) && check P (.sort Δ A) (ds.getD 1 default) &&
      check P (.tm Δ l A) (ds.getD 2 default) && check P (.tm Δ r A) (ds.getD 3 default)
  | .sortAx Δ A B => check P (.ctx Δ) (ds.getD 0 default) &&
      check P (.sort Δ A) (ds.getD 1 default) && check P (.sort Δ B) (ds.getD 2 default)

/-- **Check a presentation**: the `k`-th declaration against the first `k`,
with the `k`-th list of derivations. -/
def checkPres (P : Pres) (dss : List (List Deriv)) : Bool :=
  (List.range P.length).all fun k => match P[k]? with
    | some D => checkDecl (P.take k) D (dss.getD k [])
    | none => false

theorem checkDecl_sound {P : Pres} {D : Decl} {ds : List Deriv} (h : checkDecl P D ds = true) :
    D.WF P := by
  cases D with
  | sort Δ =>
    simp only [checkDecl] at h
    exact check_sound _ h
  | op Δ B =>
    simp only [checkDecl, Bool.and_eq_true] at h
    simp only [Decl.WF]
    exact ⟨check_sound _ h.1, check_sound _ h.2⟩
  | ax Δ l r A =>
    simp only [checkDecl, Bool.and_eq_true] at h
    simp only [Decl.WF]
    exact ⟨check_sound _ h.1.1.1, check_sound _ h.1.1.2, check_sound _ h.1.2, check_sound _ h.2⟩
  | sortAx Δ A B =>
    simp only [checkDecl, Bool.and_eq_true] at h
    simp only [Decl.WF]
    exact ⟨check_sound _ h.1.1, check_sound _ h.1.2, check_sound _ h.2⟩

theorem checkDecl_complete {P : Pres} {D : Decl} (h : D.WF P) : ∃ ds, checkDecl P D ds = true := by
  cases D with
  | sort Δ =>
    obtain ⟨d, hd⟩ := check_complete (J := .ctx Δ) h
    exact ⟨[d], by simp [checkDecl, hd]⟩
  | op Δ B =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨d1, e1⟩ := check_complete h1
    obtain ⟨d2, e2⟩ := check_complete h2
    exact ⟨[d1, d2], by simp [checkDecl, e1, e2]⟩
  | ax Δ l r A =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨d1, e1⟩ := check_complete h1
    obtain ⟨d2, e2⟩ := check_complete h2
    obtain ⟨d3, e3⟩ := check_complete h3
    obtain ⟨d4, e4⟩ := check_complete h4
    exact ⟨[d1, d2, d3, d4], by simp [checkDecl, e1, e2, e3, e4]⟩
  | sortAx Δ A B =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨d1, e1⟩ := check_complete h1
    obtain ⟨d2, e2⟩ := check_complete h2
    obtain ⟨d3, e3⟩ := check_complete h3
    exact ⟨[d1, d2, d3], by simp [checkDecl, e1, e2, e3]⟩

/-- **Soundness of the presentation checker.** -/
theorem checkPres_sound {P : Pres} {dss : List (List Deriv)} (h : checkPres P dss = true) :
    P.WF := by
  intro k D hk
  have hlt : k < P.length := by
    rcases Nat.lt_or_ge k P.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hk; cases hk
  have := List.all_eq_true.1 h k (List.mem_range.2 hlt)
  simp only [hk] at this
  exact checkDecl_sound this

/-- **Completeness of the presentation checker.** -/
theorem checkPres_complete {P : Pres} (hP : P.WF) : ∃ dss, checkPres P dss = true := by
  have hex : ∀ k, ∃ ds : List Deriv, ∀ D, P[k]? = some D → checkDecl (P.take k) D ds = true := by
    intro k
    cases hk : P[k]? with
    | none => exact ⟨[], fun D h => by cases h⟩
    | some D =>
      obtain ⟨ds, hds⟩ := checkDecl_complete (hP k D hk)
      exact ⟨ds, fun D' h => by cases h; exact hds⟩
  refine ⟨(List.range P.length).map fun k => Classical.choose (hex k), ?_⟩
  apply List.all_eq_true.2
  intro k hk
  have hlt := List.mem_range.1 hk
  have hget : ((List.range P.length).map fun k => Classical.choose (hex k)).getD k [] =
      Classical.choose (hex k) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hlt]
  cases hD : P[k]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hD
    exact absurd hlt (Nat.not_lt.2 hD)
  | some D =>
    simp only [hget]
    exact Classical.choose_spec (hex k) D hD

/-! ## Building derivations of typing judgements

An untrusted elaborator: it infers the sort of a term syntactically (without
conversion) and builds the derivation tree, which `check` then verifies.
Conversions, equalities and axiom instances are written by hand, with the
helpers below. -/

mutual
/-- Infer the sort of a term by its head symbol and build its derivation,
given a derivation `dΓ` of `ctx Γ`. -/
def synthTm (P : Pres) (Γ : Ctx) (dΓ : Deriv) : Tm → Option (Srt × Deriv)
  | .var i => match Γ[i]? with
    | some A => some (A, .var dΓ)
    | none => none
  | .op f σ => match P[f]? with
    | some (.op Δ B) => match synthArgs P Γ dΓ σ σ Δ with
      | some d => some (B.subst σ, .op d)
      | none => none
    | _ => none
/-- Derive `args Γ σ ts Δ` entry by entry. -/
def synthArgs (P : Pres) (Γ : Ctx) (dΓ : Deriv) (σ : List Tm) : List Tm → Ctx → Option Deriv
  | [], [] => some (.argsNil dΓ)
  | t :: ts, A :: Δ => match synthTm P Γ dΓ t, synthArgs P Γ dΓ σ ts Δ with
    | some (B, d), some ds => if B.beq (A.subst σ) then some (.argsCons d ds) else none
    | _, _ => none
  | _, _ => none
end

/-- Derive a sort expression. -/
def synthSort (P : Pres) (Γ : Ctx) (dΓ : Deriv) (A : Srt) : Option Deriv :=
  match P[A.sym]? with
  | some (.sort Δ) => (synthArgs P Γ dΓ A.args A.args Δ).map .sortSym
  | _ => none

/-- A telescope derivation from derivations of its sorts. -/
def teleD : List Deriv → Deriv
  | [] => .teleNil
  | d :: ds => .teleCons d (teleD ds)

/-- Derive `ctx (pre ++ rest)` given derivations `ds` of the sorts of `pre`. -/
def synthCtxAux (P : Pres) : Ctx → List Deriv → Ctx → Option Deriv
  | _, ds, [] => some (teleD ds)
  | pre, ds, A :: rest => match synthSort P pre (teleD ds) A with
    | some d => synthCtxAux P (pre ++ [A]) (ds ++ [d]) rest
    | none => none

/-- A derivation of `ctx Γ`, if every sort of `Γ` is derivable syntactically. -/
def ctxD (P : Pres) (Γ : Ctx) : Deriv := (synthCtxAux P [] [] Γ).getD default

/-- A derivation of `sort Γ A`. -/
def sortD (P : Pres) (Γ : Ctx) (A : Srt) : Deriv := (synthSort P Γ (ctxD P Γ) A).getD default

/-- A derivation of `tm Γ t A`, `A` the syntactic sort of `t`. -/
def tmD (P : Pres) (Γ : Ctx) (t : Tm) : Deriv :=
  match synthTm P Γ (ctxD P Γ) t with
  | some (_, d) => d
  | none => default

/-- A derivation of `args Γ σ σ Δ`. -/
def argsD (P : Pres) (Γ : Ctx) (σ : List Tm) (Δ : Ctx) : Deriv :=
  (synthArgs P Γ (ctxD P Γ) σ σ Δ).getD default

/-- Reflexivity at a term. -/
def reflD (P : Pres) (Γ : Ctx) (t : Tm) : Deriv := .refl (tmD P Γ t)

/-- The instance of axiom `k` at `σ`. -/
def axD (P : Pres) (Γ : Ctx) (k : Nat) (σ : List Tm) : Deriv :=
  match P[k]? with
  | some (.ax Δ _ _ _) => .ax k σ (argsD P Γ σ Δ)
  | some (.sortAx Δ _ _) => .sortAx k σ (argsD P Γ σ Δ)
  | _ => default

/-- A derivation of `argsEq` from derivations of the entries. -/
def eqsD (P : Pres) (Γ : Ctx) : List Deriv → Deriv
  | [] => .argsEqNil (ctxD P Γ)
  | d :: ds => .argsEqCons d (eqsD P Γ ds)

/-- Derivations for every declaration of a presentation whose conditions
need no conversion. -/
def autoDecl (P : Pres) : Decl → List Deriv
  | .sort Δ => [ctxD P Δ]
  | .op Δ B => [ctxD P Δ, sortD P Δ B]
  | .ax Δ l r A => [ctxD P Δ, sortD P Δ A, tmD P Δ l, tmD P Δ r]
  | .sortAx Δ A B => [ctxD P Δ, sortD P Δ A, sortD P Δ B]

/-- `autoDecl` at every position. -/
def autoPres (P : Pres) : List (List Deriv) :=
  (List.range P.length).map fun k => match P[k]? with
    | some D => autoDecl (P.take k) D
    | none => []


/-! ## Derivable judgements are scoped; well-formed presentations are scoped -/

mutual
theorem Tm.scoped_mono {n m : Nat} (hnm : n ≤ m) : ∀ t : Tm, t.scoped n = true → t.scoped m = true
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h ⊢
    omega
  | .op _ ts, h => by
    simp only [Tm.scoped] at h ⊢
    exact Tm.scopedL_mono hnm ts h
theorem Tm.scopedL_mono {n m : Nat} (hnm : n ≤ m) :
    ∀ ts : List Tm, Tm.scopedL n ts = true → Tm.scopedL m ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h ⊢
    exact ⟨Tm.scoped_mono hnm t h.1, Tm.scopedL_mono hnm ts h.2⟩
end

theorem Srt.scoped_mono {n m : Nat} (hnm : n ≤ m) (A : Srt) (h : A.scoped n = true) :
    A.scoped m = true :=
  Tm.scopedL_mono hnm A.args h

mutual
/-- Substituting terms scoped in `n` into a term scoped in `σ` gives a term
scoped in `n`. -/
theorem Tm.scoped_subst {σ : List Tm} {n : Nat} (hσ : Tm.scopedL n σ = true) :
    ∀ t : Tm, t.scoped σ.length = true → (t.subst σ).scoped n = true
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    have he : σ.getD i (.var i) = σ[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    rw [Tm.subst_var, he]
    exact (Tm.scopedL_iff n σ).1 hσ _ (List.getElem_mem h)
  | .op _ ts, h => by
    simp only [Tm.scoped] at h
    simp only [Tm.subst, Tm.scoped]
    exact Tm.scopedL_substL hσ ts h
theorem Tm.scopedL_substL {σ : List Tm} {n : Nat} (hσ : Tm.scopedL n σ = true) :
    ∀ ts : List Tm, Tm.scopedL σ.length ts = true → Tm.scopedL n (Tm.substL σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [Tm.substL, Tm.scopedL, Bool.and_eq_true]
    exact ⟨Tm.scoped_subst hσ t h.1, Tm.scopedL_substL hσ ts h.2⟩
end

theorem Srt.scoped_subst {σ : List Tm} {n : Nat} (hσ : Tm.scopedL n σ = true) (A : Srt)
    (h : A.scoped σ.length = true) : (A.subst σ).scoped n = true :=
  Tm.scopedL_substL hσ A.args h

/-- A telescope over `n` variables is scoped when its `i`-th sort mentions
only the first `n + i` variables. -/
def teleScoped : Nat → Ctx → Bool
  | _, [] => true
  | n, A :: Δ => A.scoped n && teleScoped (n + 1) Δ

theorem teleScoped_get : ∀ {n : Nat} {Δ : Ctx} {i : Nat} {A : Srt},
    teleScoped n Δ = true → Δ[i]? = some A → A.scoped (n + i) = true
  | _, [], _, _, _, hA => by simp at hA
  | _, _ :: _, 0, _, h, hA => by
    simp only [teleScoped, Bool.and_eq_true] at h
    simp at hA; subst hA
    simpa using h.1
  | n, _ :: _, i + 1, _, h, hA => by
    simp only [teleScoped, Bool.and_eq_true] at h
    simp at hA
    have := teleScoped_get h.2 hA
    rwa [show n + 1 + i = n + (i + 1) by omega] at this

theorem lt_of_getElem?_some {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    i < l.length := by
  rcases Nat.lt_or_ge i l.length with hl | hl
  · exact hl
  · rw [List.getElem?_eq_none hl] at h; cases h

theorem teleScoped_ctx {Δ : Ctx} (h : teleScoped 0 Δ = true) : Ctx.scoped Δ.length Δ = true := by
  apply List.all_eq_true.2
  intro A hA
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
  have h1 := teleScoped_get h hi
  exact Srt.scoped_mono (by have := lt_of_getElem?_some hi; omega) A h1

/-- What it means for a judgement to be scoped, which is exactly what it
guarantees and no more:
* `tele Γ Δ`: each entry of `Δ` mentions only the variables of `Γ` and of the
  entries before it;
* `sort`, `tm`, `tmEq`, `sortEq`: the sorts and terms mention only the
  variables of the context `Γ`;
* `args Γ σ ts Δ`, `argsEq Γ σ ss ts Δ`: the argument lists have the length of
  `Δ` and mention only the variables of `Γ`.
The context `Γ` itself is not asked to be scoped (`.tele Γ []` is scoped for
every `Γ`), and for `args`/`argsEq` nothing is said of the substitution `σ`
or of the telescope `Δ`: `Derivable [] (.args [] [.var 37] [] [])` holds,
with `σ` out of scope. -/
def Judgement.scoped : Judgement → Prop
  | .tele Γ Δ => teleScoped Γ.length Δ = true
  | .sort Γ A => A.scoped Γ.length = true
  | .tm Γ t A => t.scoped Γ.length = true ∧ A.scoped Γ.length = true
  | .tmEq Γ t u A => t.scoped Γ.length = true ∧ u.scoped Γ.length = true ∧ A.scoped Γ.length = true
  | .sortEq Γ A B => A.scoped Γ.length = true ∧ B.scoped Γ.length = true
  | .args Γ _ ts Δ => ts.length = Δ.length ∧ Tm.scopedL Γ.length ts = true
  | .argsEq Γ _ ss ts Δ => ss.length = Δ.length ∧ ts.length = Δ.length ∧
      Tm.scopedL Γ.length ss = true ∧ Tm.scopedL Γ.length ts = true

/-- **Derivable judgements are scoped**, in a scoped presentation. -/
theorem Derivable.scoped {P : Pres} (hP : P.scoped = true) {J : Judgement} (h : Derivable P J) :
    J.scoped := by
  induction h with
  | teleNil => simp [Judgement.scoped, teleScoped]
  | teleCons _ _ ih1 ih2 =>
    simp only [Judgement.scoped, List.length_append, List.length_singleton] at ih1 ih2 ⊢
    simp only [teleScoped, Bool.and_eq_true]
    exact ⟨ih1, ih2⟩
  | sortSym _ _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    exact ih.2
  | @var Γ i A _ hi ih =>
    simp only [Judgement.scoped, List.length_nil] at ih ⊢
    have hA := teleScoped_get ih hi
    have hlt := lt_of_getElem?_some hi
    refine ⟨by simp [Tm.scoped, hlt], Srt.scoped_mono (by omega) A hA⟩
  | @op Γ f Δ B σ hf _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    have hD := Pres.scoped_get hP hf
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    rw [← ih.1] at hD
    refine ⟨by simp only [Tm.scoped]; exact ih.2, Srt.scoped_subst ih.2 B hD.2⟩
  | conv _ _ ih1 ih2 =>
    simp only [Judgement.scoped] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2⟩
  | refl _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    exact ⟨ih.1, ih.1, ih.2⟩
  | symm _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    exact ⟨ih.2.1, ih.1, ih.2.2⟩
  | trans _ _ ih1 ih2 =>
    simp only [Judgement.scoped] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2.1, ih1.2.2⟩
  | convEq _ _ ih1 ih2 =>
    simp only [Judgement.scoped] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih1.2.1, ih2.2⟩
  | @opCong Γ f Δ B σ τ hf _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    have hD := Pres.scoped_get hP hf
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    rw [← ih.1] at hD
    refine ⟨by simp only [Tm.scoped]; exact ih.2.2.1, by simp only [Tm.scoped]; exact ih.2.2.2,
      Srt.scoped_subst ih.2.2.1 B hD.2⟩
  | @ax Γ k Δ l r A σ hk _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    have hD := Pres.scoped_get hP hk
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    rw [← ih.1] at hD
    exact ⟨Tm.scoped_subst ih.2 l hD.1.1.2, Tm.scoped_subst ih.2 r hD.1.2,
      Srt.scoped_subst ih.2 A hD.2⟩
  | sortRefl _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    exact ⟨ih, ih⟩
  | sortSymm _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    exact ⟨ih.2, ih.1⟩
  | sortTrans _ _ ih1 ih2 =>
    simp only [Judgement.scoped] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2⟩
  | sortCong _ _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    exact ⟨ih.2.2.1, ih.2.2.2⟩
  | @sortAx Γ k Δ A B σ hk _ ih =>
    simp only [Judgement.scoped] at ih ⊢
    have hD := Pres.scoped_get hP hk
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    rw [← ih.1] at hD
    exact ⟨Srt.scoped_subst ih.2 A hD.1.2, Srt.scoped_subst ih.2 B hD.2⟩
  | argsNil _ _ =>
    simp [Judgement.scoped, Tm.scopedL]
  | argsCons _ _ ih1 ih2 =>
    simp only [Judgement.scoped] at ih1 ih2 ⊢
    simp only [List.length_cons, Tm.scopedL, Bool.and_eq_true]
    exact ⟨congrArg (· + 1) ih2.1, ih1.1, ih2.2⟩
  | argsEqNil _ _ =>
    simp [Judgement.scoped, Tm.scopedL]
  | argsEqCons _ _ ih1 ih2 =>
    simp only [Judgement.scoped] at ih1 ih2 ⊢
    simp only [List.length_cons, Tm.scopedL, Bool.and_eq_true]
    exact ⟨congrArg (· + 1) ih2.1, congrArg (· + 1) ih2.2.1, ⟨ih1.1, ih2.2.2.1⟩, ih1.2.1, ih2.2.2.2⟩

/-- A declaration well formed over a scoped presentation is scoped. -/
theorem Decl.scoped_of_WF {Q : Pres} (hQ : Q.scoped = true) {D : Decl} (h : D.WF Q) :
    D.scoped = true := by
  cases D with
  | sort Δ =>
    have h1 := Derivable.scoped hQ (J := .ctx Δ) h
    simp only [Judgement.scoped, List.length_nil] at h1
    simp only [Decl.scoped]
    exact teleScoped_ctx h1
  | op Δ B =>
    obtain ⟨h1, h2⟩ := h
    have e1 := Derivable.scoped hQ h1
    have e2 := Derivable.scoped hQ h2
    simp only [Judgement.scoped, List.length_nil] at e1 e2
    simp only [Decl.scoped, Bool.and_eq_true]
    exact ⟨teleScoped_ctx e1, e2⟩
  | ax Δ l r A =>
    obtain ⟨h1, _, h3, h4⟩ := h
    have e1 := Derivable.scoped hQ h1
    have e3 := Derivable.scoped hQ h3
    have e4 := Derivable.scoped hQ h4
    simp only [Judgement.scoped, List.length_nil] at e1 e3 e4
    simp only [Decl.scoped, Bool.and_eq_true]
    exact ⟨⟨⟨teleScoped_ctx e1, e3.1⟩, e4.1⟩, e3.2⟩
  | sortAx Δ A B =>
    obtain ⟨h1, h2, h3⟩ := h
    have e1 := Derivable.scoped hQ h1
    have e2 := Derivable.scoped hQ h2
    have e3 := Derivable.scoped hQ h3
    simp only [Judgement.scoped, List.length_nil] at e1 e2 e3
    simp only [Decl.scoped, Bool.and_eq_true]
    exact ⟨⟨teleScoped_ctx e1, e2⟩, e3⟩

/-- **Well-formed presentations are scoped.** -/
theorem Pres.scoped_of_WF {P : Pres} (hP : P.WF) : P.scoped = true := by
  have key : ∀ (n k : Nat) (D : Decl), k < n → P[k]? = some D → D.scoped = true := by
    intro n
    induction n with
    | zero => intro k D hk; exact absurd hk (Nat.not_lt_zero k)
    | succ n ih =>
      intro k D hk hD
      rcases Nat.lt_or_ge k n with hkn | hkn
      · exact ih k D hkn hD
      · have hkn' : k = n := by omega
        subst hkn'
        have hQ : Pres.scoped (P.take k) = true := by
          apply List.all_eq_true.2
          intro E hE
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hE
          have hjl := lt_of_getElem?_some hj
          have hjk : j < k := by simp [List.length_take] at hjl; omega
          rw [List.getElem?_take_of_lt hjk] at hj
          exact ih j E hjk hj
        exact Decl.scoped_of_WF hQ (hP k D hD)
  apply List.all_eq_true.2
  intro D hD
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hD
  exact key (k + 1) k D (Nat.lt_succ_self k) hk

end Gat
end TreeCalculus

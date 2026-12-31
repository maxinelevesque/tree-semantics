/-
# Generalized algebraic theories: theory morphisms and transport of derivations

A morphism `F : P → Q` of GAT presentations ("an update of `P` into `Q`") is
first-order data: for each declaration of `P`, a sort expression of `Q` (the
image of a sort symbol), a term of `Q` (the image of an operation symbol), or
nothing (axioms carry no data). It acts on terms by substitution: an
application `f ts` becomes the image of `f` with its argument variables
replaced by the translated arguments (`gmTm`), and likewise on sorts,
contexts and judgements (`gmSrt`, `gmCtx`, `gmJ`). `F` is well formed
(`gmWF`) when it has the shape of `P` (`gmShape`: one image per declaration,
of the right kind) and the image of every declaration of `P` is derivable in
`Q`: the image of a sort symbol is a sort, the image of an operation has the
image of its result sort, every axiom maps to a derivable equation
(`gmObl`). This is checked by `gmCheck`, which decides the shape and checks
one derivation per declaration, mirroring `checkPres`.

**Transport of derivations.** The rules of `Q` have no substitution rule, so
using an obligation such as `Δ ⊢ F f : F B` at a call site `Γ ⊢ f τ` needs
admissibility of substitution. This module proves it, computably: `gmSubD`
substitutes into a derivation tree, given a derivation that `σ` is a
substitution, and `gmSubD_ok` says the checker accepts the result
(`gm_subst_derivable` is the derivability form). Congruence rules for symbols
of `P` become congruence of the image terms, `gmCongTm`; that is proved only
for obligation trees without conversions (`gmConvFree`), and `gmRegular`
records this. Then `gmD` translates derivation trees of `P` into derivation
trees of `Q`, plugging in instances of the obligations at symbol and axiom
nodes, and the checker accepts the translation (`gmD_ok`).

Every judgement in the statements below is in a scoped presentation. An
`args` judgement `args Γ σ ts Δ` is translated entrywise and needs `Δ` to
mention only the variables of `σ` (`gmArgsOK`), which holds for every `args`
premise of a rule. A variable outside the substitution of a symbol's image
becomes the closed term `gmJunk`; for well-formed morphisms this never
happens on derivable judgements.

* `GmImg`, `GmMorph`, `gmSortImg`, `gmOpImg`   morphisms as lists of images
* `gmInst`, `gmTm`, `gmSrt`, `gmCtx`, `gmJ`   the action on syntax
* `gm_subst_subst`, `gm_inst_subst`, **`gm_tm_subst`**, `gm_srt_subst`
                                  composition of substitutions; translation commutes with
                                  substitution on scoped syntax
* `gmImgKind`, `gmShape`, `gmShape_get`, `gmShape_sort`, `gmShape_op`
                                  one image per declaration, of the kind it asks for
* `gmObl`, **`gmWF`**, **`gmCheck`**, `gmCheck_sound`, `gmCheck_complete`
                                  **`gmWF P Q F ↔ ∃ ds, gmCheck P Q F ds = true`**
* `gmSubD`, **`gmSubD_ok`**, **`gm_subst_derivable`**
                                  admissibility of substitution, with a computable tree
* `gmConvFree`, `gmCongTm`, `gmCongSrt`, `gmCong_ok`, `gmCongSrt_ok`
                                  congruence of a conversion-free term or sort in equal
                                  substitutions
* `gmRegular`, `gmD`, **`gmD_ok`**, **`gm_derivable`**
                                  **`check P J d = true → check Q (gmJ F J) (gmD … J d) = true`**:
                                  updating a theory keeps its proofs

Not proved here. The tree translation `gmD` builds congruence of an image
term only from a conversion-free obligation tree, so `gmD_ok` assumes
`gmRegular` (the morphisms of `GatMorphExamples` all satisfy it). For
well-formed presentations the condition is removed at the level of
derivability in `GatMorphPresup` (`gm_derivable_WF`), which proves the
presupposition lemma for equations; a computable translation of trees
without it is not given. Substitution into telescope judgements (`gmSubOK`
excludes them; no rule other than `teleCons` changes the context). The
models of the image (`GatMorphModel`) need only `gmWF`.
-/
import TreeCalculus.GatCore

namespace TreeCalculus
namespace Gat

/-! ## Instantiation with a closed default -/

/-- A closed term: what a variable outside the substitution becomes in
`gmInst`. -/
def gmJunk : Tm := .op 0 []

mutual
/-- `gmInst τ u`: `var i` becomes the `i`-th entry of `τ`, or `gmJunk` if
there is none. On terms in scope it is `Tm.subst` (`gm_inst_eq_subst`);
outside scope it differs, and that makes it commute with every substitution
(`gm_inst_subst`). -/
def gmInst (τ : List Tm) : Tm → Tm
  | .var i => τ.getD i gmJunk
  | .op g us => .op g (gmInstL τ us)
/-- `gmInst` on a list. -/
def gmInstL (τ : List Tm) : List Tm → List Tm
  | [] => []
  | u :: us => gmInst τ u :: gmInstL τ us
end

theorem gmInstL_eq_map (τ : List Tm) : ∀ us, gmInstL τ us = us.map (gmInst τ)
  | [] => rfl
  | u :: us => by simp [gmInstL, gmInstL_eq_map τ us]

@[simp] theorem gmInst_var (τ : List Tm) (i : Nat) : gmInst τ (.var i) = τ.getD i gmJunk := by
  simp [gmInst]

@[simp] theorem gmInst_op (τ : List Tm) (g : Nat) (us : List Tm) :
    gmInst τ (.op g us) = .op g (us.map (gmInst τ)) := by
  simp [gmInst, gmInstL_eq_map]

/-- `gmInst` on a sort expression. -/
def gmSrtInst (τ : List Tm) (A : Srt) : Srt := ⟨A.sym, A.args.map (gmInst τ)⟩

theorem gm_getD_map {α : Type _} {β : Type _} (f : α → β) (l : List α) (i : Nat) (h : i < l.length)
    (x : α) (y : β) : (l.map f).getD i y = f (l.getD i x) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem gm_getD_out {α : Type _} (l : List α) (i : Nat) (h : l.length ≤ i) (y : α) :
    l.getD i y = y := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-! ## Composition of substitutions -/

mutual
/-- **Composition of substitutions**, for a term in scope of the first. -/
theorem gm_subst_subst {τ σ : List Tm} : ∀ t : Tm, t.scoped τ.length = true →
    (t.subst τ).subst σ = t.subst (τ.map (Tm.subst σ))
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp only [Tm.subst_var]
    rw [gm_getD_map (Tm.subst σ) τ i h (.var i) (.var i)]
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    simp only [Tm.subst_op]
    rw [gm_substL_subst ts h]
theorem gm_substL_subst {τ σ : List Tm} : ∀ ts : List Tm, Tm.scopedL τ.length ts = true →
    (ts.map (Tm.subst τ)).map (Tm.subst σ) = ts.map (Tm.subst (τ.map (Tm.subst σ)))
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [List.map_cons, gm_subst_subst t h.1, gm_substL_subst ts h.2]
end

theorem gm_srt_subst_subst {τ σ : List Tm} (A : Srt) (h : A.scoped τ.length = true) :
    (A.subst τ).subst σ = A.subst (τ.map (Tm.subst σ)) := by
  simp only [Srt.subst, Tm.substL_eq_map]
  rw [gm_substL_subst A.args h]

mutual
/-- `gmInst` followed by a substitution is one `gmInst`, with no scope
condition. -/
theorem gm_inst_subst (τ σ : List Tm) : ∀ u : Tm,
    (gmInst τ u).subst σ = gmInst (τ.map (Tm.subst σ)) u
  | .var i => by
    by_cases h : i < τ.length
    · simp only [gmInst_var]
      rw [gm_getD_map (Tm.subst σ) τ i h gmJunk gmJunk]
    · have h1 : τ.length ≤ i := Nat.le_of_not_lt h
      have h2 : (τ.map (Tm.subst σ)).length ≤ i := by simpa using h1
      simp only [gmInst_var]
      rw [gm_getD_out τ i h1, gm_getD_out _ i h2]
      simp [gmJunk]
  | .op g us => by
    simp only [gmInst_op, Tm.subst_op]
    rw [gm_instL_subst τ σ us]
theorem gm_instL_subst (τ σ : List Tm) : ∀ us : List Tm,
    (us.map (gmInst τ)).map (Tm.subst σ) = us.map (gmInst (τ.map (Tm.subst σ)))
  | [] => rfl
  | u :: us => by
    simp only [List.map_cons, gm_inst_subst τ σ u, gm_instL_subst τ σ us]
end

mutual
/-- On a term in scope, `gmInst` is substitution. -/
theorem gm_inst_eq_subst {τ : List Tm} : ∀ u : Tm, u.scoped τ.length = true →
    gmInst τ u = u.subst τ
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp only [gmInst_var, Tm.subst_var, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
      Option.getD_some]
  | .op g us, h => by
    simp only [Tm.scoped] at h
    simp only [gmInst_op, Tm.subst_op]
    rw [gm_instL_eq_subst us h]
theorem gm_instL_eq_subst {τ : List Tm} : ∀ us : List Tm, Tm.scopedL τ.length us = true →
    us.map (gmInst τ) = us.map (Tm.subst τ)
  | [], _ => rfl
  | u :: us, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [List.map_cons, gm_inst_eq_subst u h.1, gm_instL_eq_subst us h.2]
end

theorem gm_srtInst_eq_subst {τ : List Tm} (A : Srt) (h : A.scoped τ.length = true) :
    gmSrtInst τ A = A.subst τ := by
  simp only [gmSrtInst, Srt.subst, Tm.substL_eq_map]
  rw [gm_instL_eq_subst A.args h]

/-! ## Morphisms and their action on syntax -/

/-- The image of one declaration: a sort expression for a sort symbol, a term
for an operation symbol, nothing for an axiom. -/
inductive GmImg where
  | sort (A : Srt)
  | op (t : Tm)
  | none
  deriving Repr, Inhabited, DecidableEq

/-- **A morphism of presentations** `P → Q`: the `k`-th entry is the image of
the `k`-th declaration of `P`. The image of a sort symbol with argument
context `Δ` is a sort of `Q` in the translated context, the image of an
operation symbol a term there; its variables are the arguments. -/
abbrev GmMorph := List GmImg

/-- The image of the sort symbol `S`. -/
def gmSortImg (F : GmMorph) (S : Nat) : Srt :=
  match F[S]? with
  | some (.sort A) => A
  | _ => default

/-- The image of the operation symbol `f`. -/
def gmOpImg (F : GmMorph) (f : Nat) : Tm :=
  match F[f]? with
  | some (.op t) => t
  | _ => gmJunk

mutual
/-- **Translation of terms**: `f ts` becomes the image of `f` instantiated at
the translated arguments. -/
def gmTm (F : GmMorph) : Tm → Tm
  | .var i => .var i
  | .op f ts => gmInst (gmTmL F ts) (gmOpImg F f)
/-- Translation of a list of terms. -/
def gmTmL (F : GmMorph) : List Tm → List Tm
  | [] => []
  | t :: ts => gmTm F t :: gmTmL F ts
end

theorem gmTmL_eq_map (F : GmMorph) : ∀ ts, gmTmL F ts = ts.map (gmTm F)
  | [] => rfl
  | t :: ts => by simp [gmTmL, gmTmL_eq_map F ts]

@[simp] theorem gmTm_var (F : GmMorph) (i : Nat) : gmTm F (.var i) = .var i := by simp [gmTm]

@[simp] theorem gmTm_op (F : GmMorph) (f : Nat) (ts : List Tm) :
    gmTm F (.op f ts) = gmInst (ts.map (gmTm F)) (gmOpImg F f) := by
  simp [gmTm, gmTmL_eq_map]

/-- Translation of sort expressions. -/
def gmSrt (F : GmMorph) (A : Srt) : Srt := gmSrtInst (A.args.map (gmTm F)) (gmSortImg F A.sym)

/-- Translation of contexts, sort by sort. -/
def gmCtx (F : GmMorph) (Γ : Ctx) : Ctx := Γ.map (gmSrt F)

/-- **Translation of judgements**, componentwise. -/
def gmJ (F : GmMorph) : Judgement → Judgement
  | .tele Γ Δ => .tele (gmCtx F Γ) (gmCtx F Δ)
  | .sort Γ A => .sort (gmCtx F Γ) (gmSrt F A)
  | .tm Γ t A => .tm (gmCtx F Γ) (gmTm F t) (gmSrt F A)
  | .tmEq Γ t u A => .tmEq (gmCtx F Γ) (gmTm F t) (gmTm F u) (gmSrt F A)
  | .sortEq Γ A B => .sortEq (gmCtx F Γ) (gmSrt F A) (gmSrt F B)
  | .args Γ σ ts Δ => .args (gmCtx F Γ) (σ.map (gmTm F)) (ts.map (gmTm F)) (gmCtx F Δ)
  | .argsEq Γ σ ss ts Δ =>
      .argsEq (gmCtx F Γ) (σ.map (gmTm F)) (ss.map (gmTm F)) (ts.map (gmTm F)) (gmCtx F Δ)

mutual
/-- **Translation commutes with substitution**, for a term in scope. -/
theorem gm_tm_subst (F : GmMorph) {τ : List Tm} : ∀ t : Tm, t.scoped τ.length = true →
    gmTm F (t.subst τ) = (gmTm F t).subst (τ.map (gmTm F))
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp only [Tm.subst_var, gmTm_var]
    rw [gm_getD_map (gmTm F) τ i h (.var i) (.var i)]
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    simp only [Tm.subst_op, gmTm_op, gm_inst_subst]
    rw [gm_tmL_subst F ts h]
theorem gm_tmL_subst (F : GmMorph) {τ : List Tm} : ∀ ts : List Tm,
    Tm.scopedL τ.length ts = true →
    (ts.map (Tm.subst τ)).map (gmTm F) = (ts.map (gmTm F)).map (Tm.subst (τ.map (gmTm F)))
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [List.map_cons, gm_tm_subst F t h.1, gm_tmL_subst F ts h.2]
end

/-- Translation commutes with substitution on sorts in scope. -/
theorem gm_srt_subst (F : GmMorph) {τ : List Tm} (A : Srt) (h : A.scoped τ.length = true) :
    gmSrt F (A.subst τ) = (gmSrt F A).subst (τ.map (gmTm F)) := by
  simp only [gmSrt, gmSrtInst, Srt.subst, Tm.substL_eq_map, gm_instL_subst]
  rw [gm_tmL_subst F A.args h]

/-! ## Well-formed morphisms and their checker -/

/-- **The obligation of a declaration**: the judgement of `Q` that the image of
the `k`-th declaration `D` of `P` must satisfy. -/
def gmObl (F : GmMorph) (k : Nat) : Decl → Judgement
  | .sort Δ => .sort (gmCtx F Δ) (gmSortImg F k)
  | .op Δ B => .tm (gmCtx F Δ) (gmOpImg F k) (gmSrt F B)
  | .ax Δ l r A => .tmEq (gmCtx F Δ) (gmTm F l) (gmTm F r) (gmSrt F A)
  | .sortAx Δ A B => .sortEq (gmCtx F Δ) (gmSrt F A) (gmSrt F B)

/-- The image kind a declaration asks for: a sort expression for a sort
symbol, a term for an operation symbol, nothing for an axiom. -/
def gmImgKind : Decl → GmImg → Bool
  | .sort _, .sort _ => true
  | .op _ _, .op _ => true
  | .ax _ _ _ _, .none => true
  | .sortAx _ _ _, .none => true
  | _, _ => false

/-- **The shape of a morphism**: `F` has one image per declaration of `P`, of
the kind the declaration asks for (`gmImgKind`). Without it `gmSortImg` and
`gmOpImg` would silently read a missing or wrongly tagged image as a default,
and composites of well-formed morphisms need not be well formed
(`GmExamples.Unshaped`). -/
def gmShape (P : Pres) (F : GmMorph) : Bool :=
  F.length == P.length && (List.range P.length).all fun k => match P[k]?, F[k]? with
    | some D, some I => gmImgKind D I
    | _, _ => false

theorem gmShape_get {P : Pres} {F : GmMorph} (h : gmShape P F = true) {k : Nat} {D : Decl}
    (hk : P[k]? = some D) : ∃ I, F[k]? = some I ∧ gmImgKind D I = true := by
  simp only [gmShape, Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.2 k (List.mem_range.2 (lt_of_getElem?_some hk))
  cases hI : F[k]? with
  | none => simp [hk, hI] at this
  | some I =>
    simp only [hk, hI] at this
    exact ⟨I, rfl, this⟩

theorem gmShape_sort {P : Pres} {F : GmMorph} (h : gmShape P F = true) {k : Nat} {Δ : Ctx}
    (hk : P[k]? = some (.sort Δ)) : ∃ A, F[k]? = some (.sort A) := by
  obtain ⟨I, hI, hK⟩ := gmShape_get h hk
  cases I with
  | sort A => exact ⟨A, hI⟩
  | op _ => exact absurd hK (by simp [gmImgKind])
  | none => exact absurd hK (by simp [gmImgKind])

theorem gmShape_op {P : Pres} {F : GmMorph} (h : gmShape P F = true) {k : Nat} {Δ : Ctx} {B : Srt}
    (hk : P[k]? = some (.op Δ B)) : ∃ t, F[k]? = some (.op t) := by
  obtain ⟨I, hI, hK⟩ := gmShape_get h hk
  cases I with
  | op t => exact ⟨t, hI⟩
  | sort _ => exact absurd hK (by simp [gmImgKind])
  | none => exact absurd hK (by simp [gmImgKind])

/-- **A well-formed morphism** `F : P → Q`: it has the shape of `P`
(`gmShape`), and every obligation is derivable in `Q`. In particular every
axiom of `P` maps to a derivable equation of `Q`. -/
def gmWF (P Q : Pres) (F : GmMorph) : Prop :=
  gmShape P F = true ∧ ∀ (k : Nat) (D : Decl), P[k]? = some D → Derivable Q (gmObl F k D)

/-- **Check a morphism**: its shape, and a derivation in `Q` of the `k`-th
obligation at position `k` of `ds`. -/
def gmCheck (P Q : Pres) (F : GmMorph) (ds : List Deriv) : Bool :=
  gmShape P F && (List.range P.length).all fun k => match P[k]? with
    | some D => check Q (gmObl F k D) (ds.getD k default)
    | none => false

theorem gmCheck_shape {P Q : Pres} {F : GmMorph} {ds : List Deriv} (h : gmCheck P Q F ds = true) :
    gmShape P F = true := by
  simp only [gmCheck, Bool.and_eq_true] at h
  exact h.1

theorem gmCheck_get {P Q : Pres} {F : GmMorph} {ds : List Deriv} (h : gmCheck P Q F ds = true)
    {k : Nat} {D : Decl} (hk : P[k]? = some D) : check Q (gmObl F k D) (ds.getD k default) = true := by
  simp only [gmCheck, Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.2 k (List.mem_range.2 (lt_of_getElem?_some hk))
  simp only [hk] at this
  exact this

/-- **Soundness of the morphism checker.** -/
theorem gmCheck_sound {P Q : Pres} {F : GmMorph} {ds : List Deriv} (h : gmCheck P Q F ds = true) :
    gmWF P Q F :=
  ⟨gmCheck_shape h, fun _ _ hk => check_sound _ (gmCheck_get h hk)⟩

/-- **Completeness of the morphism checker.** -/
theorem gmCheck_complete {P Q : Pres} {F : GmMorph} (hF : gmWF P Q F) :
    ∃ ds, gmCheck P Q F ds = true := by
  have hex : ∀ k, ∃ d : Deriv, ∀ D, P[k]? = some D → check Q (gmObl F k D) d = true := by
    intro k
    cases hk : P[k]? with
    | none => exact ⟨default, fun D h => by cases h⟩
    | some D =>
      obtain ⟨d, hd⟩ := check_complete (hF.2 k D hk)
      exact ⟨d, fun D' h => by cases h; exact hd⟩
  refine ⟨(List.range P.length).map fun k => Classical.choose (hex k), ?_⟩
  simp only [gmCheck, Bool.and_eq_true]
  refine ⟨hF.1, ?_⟩
  apply List.all_eq_true.2
  intro k hk
  have hlt := List.mem_range.1 hk
  have hget : ((List.range P.length).map fun k => Classical.choose (hex k)).getD k default =
      Classical.choose (hex k) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_range hlt]
  cases hD : P[k]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hD
    exact absurd hlt (Nat.not_lt.2 hD)
  | some D =>
    simp only [hget]
    exact Classical.choose_spec (hex k) D hD

/-- `gmWF` is decided by `gmCheck` with some derivations. -/
theorem gmWF_iff {P Q : Pres} {F : GmMorph} : gmWF P Q F ↔ ∃ ds, gmCheck P Q F ds = true :=
  ⟨gmCheck_complete, fun ⟨_, h⟩ => gmCheck_sound h⟩

/-! ## Admissibility of substitution -/

/-- The context of a judgement. -/
def gmJCtx : Judgement → Ctx
  | .tele Γ _ => Γ
  | .sort Γ _ => Γ
  | .tm Γ _ _ => Γ
  | .tmEq Γ _ _ _ => Γ
  | .sortEq Γ _ _ => Γ
  | .args Γ _ _ _ => Γ
  | .argsEq Γ _ _ _ _ => Γ

/-- A judgement moved to the context `Γ'` along the substitution `σ`. In an
`args` judgement the substitution of the telescope is composed with `σ`. -/
def gmJSub (Γ' : Ctx) (σ : List Tm) : Judgement → Judgement
  | .tele Γ Δ => .tele Γ Δ
  | .sort _ A => .sort Γ' (A.subst σ)
  | .tm _ t A => .tm Γ' (t.subst σ) (A.subst σ)
  | .tmEq _ t u A => .tmEq Γ' (t.subst σ) (u.subst σ) (A.subst σ)
  | .sortEq _ A B => .sortEq Γ' (A.subst σ) (B.subst σ)
  | .args _ τ ts Δ => .args Γ' (τ.map (Tm.subst σ)) (ts.map (Tm.subst σ)) Δ
  | .argsEq _ τ ss ts Δ =>
      .argsEq Γ' (τ.map (Tm.subst σ)) (ss.map (Tm.subst σ)) (ts.map (Tm.subst σ)) Δ

/-- An `args` or `argsEq` judgement whose telescope mentions only the
variables of its substitution; no condition on the other forms. -/
def gmArgsOK : Judgement → Prop
  | .args _ σ _ Δ => Ctx.scoped σ.length Δ = true
  | .argsEq _ σ _ _ Δ => Ctx.scoped σ.length Δ = true
  | _ => True

/-- `gmArgsOK`, and not a telescope judgement. -/
def gmSubOK : Judgement → Prop
  | .tele _ _ => False
  | .args _ σ _ Δ => Ctx.scoped σ.length Δ = true
  | .argsEq _ σ _ _ Δ => Ctx.scoped σ.length Δ = true
  | _ => True

/-- The `i`-th entry derivation of an `args` derivation. -/
def gmArgsNth : Deriv → Nat → Deriv
  | .argsCons d _, 0 => d
  | .argsCons _ ds, i + 1 => gmArgsNth ds i
  | _, _ => default

/-- The context derivation at the end of an `args` derivation. -/
def gmArgsCtx : Deriv → Deriv
  | .argsCons _ ds => gmArgsCtx ds
  | .argsNil dΓ => dΓ
  | _ => default

/-- The `i`-th entry derivation of an `argsEq` derivation. -/
def gmArgsEqNth : Deriv → Nat → Deriv
  | .argsEqCons d _, 0 => d
  | .argsEqCons _ ds, i + 1 => gmArgsEqNth ds i
  | _, _ => default

/-- The context derivation at the end of an `argsEq` derivation. -/
def gmArgsEqCtx : Deriv → Deriv
  | .argsEqCons _ ds => gmArgsEqCtx ds
  | .argsEqNil dΓ => dΓ
  | _ => default

section
variable {Q : Pres}

theorem gmArgsNth_ok (d : Deriv) : ∀ {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx} {i : Nat} {A : Srt},
    check Q (.args Γ σ ts Δ) d = true → Δ[i]? = some A →
    ∃ t, ts[i]? = some t ∧ check Q (.tm Γ t (A.subst σ)) (gmArgsNth d i) = true := by
  induction d
  case argsCons d ds _ ihs =>
    intro Γ σ ts Δ i A h hA
    rcases ts with _ | ⟨t, ts⟩ <;> rcases Δ with _ | ⟨B, Δ⟩ <;> simp [check] at h
    rcases i with _ | i
    · simp at hA
      subst hA
      exact ⟨t, rfl, by simpa [gmArgsNth] using h.1⟩
    · simp at hA
      obtain ⟨u, hu, hc⟩ := ihs h.2 hA
      exact ⟨u, by simpa using hu, by simpa [gmArgsNth] using hc⟩
  case argsNil dΓ _ =>
    intro Γ σ ts Δ i A h hA
    rcases ts with _ | ⟨t, ts⟩ <;> rcases Δ with _ | ⟨B, Δ⟩ <;> simp [check] at h
    simp at hA
  all_goals intro Γ σ ts Δ i A h; simp [check] at h

theorem gmArgsCtx_ok (d : Deriv) : ∀ {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx},
    check Q (.args Γ σ ts Δ) d = true → check Q (.ctx Γ) (gmArgsCtx d) = true := by
  induction d
  case argsCons d ds _ ihs =>
    intro Γ σ ts Δ h
    rcases ts with _ | ⟨t, ts⟩ <;> rcases Δ with _ | ⟨B, Δ⟩ <;> simp [check] at h
    simpa [gmArgsCtx] using ihs h.2
  case argsNil dΓ _ =>
    intro Γ σ ts Δ h
    rcases ts with _ | ⟨t, ts⟩ <;> rcases Δ with _ | ⟨B, Δ⟩ <;> simp [check] at h
    simpa [gmArgsCtx] using h
  all_goals intro Γ σ ts Δ h; simp [check] at h

theorem gmArgsEqNth_ok (d : Deriv) : ∀ {Γ : Ctx} {ρ ss ts : List Tm} {Δ : Ctx} {i : Nat} {A : Srt},
    check Q (.argsEq Γ ρ ss ts Δ) d = true → Δ[i]? = some A →
    ∃ s t, ss[i]? = some s ∧ ts[i]? = some t ∧
      check Q (.tmEq Γ s t (A.subst ρ)) (gmArgsEqNth d i) = true := by
  induction d
  case argsEqCons d ds _ ihs =>
    intro Γ ρ ss ts Δ i A h hA
    rcases ss with _ | ⟨s, ss⟩ <;> rcases ts with _ | ⟨t, ts⟩ <;> rcases Δ with _ | ⟨B, Δ⟩ <;>
      simp [check] at h
    rcases i with _ | i
    · simp at hA
      subst hA
      exact ⟨s, t, rfl, rfl, by simpa [gmArgsEqNth] using h.1⟩
    · simp at hA
      obtain ⟨s', t', hs, ht, hc⟩ := ihs h.2 hA
      exact ⟨s', t', by simpa using hs, by simpa using ht, by simpa [gmArgsEqNth] using hc⟩
  case argsEqNil dΓ _ =>
    intro Γ ρ ss ts Δ i A h hA
    rcases ss with _ | ⟨s, ss⟩ <;> rcases ts with _ | ⟨t, ts⟩ <;> rcases Δ with _ | ⟨B, Δ⟩ <;>
      simp [check] at h
    simp at hA
  all_goals intro Γ ρ ss ts Δ i A h; simp [check] at h

theorem gmArgsEqCtx_ok (d : Deriv) : ∀ {Γ : Ctx} {ρ ss ts : List Tm} {Δ : Ctx},
    check Q (.argsEq Γ ρ ss ts Δ) d = true → check Q (.ctx Γ) (gmArgsEqCtx d) = true := by
  induction d
  case argsEqCons d ds _ ihs =>
    intro Γ ρ ss ts Δ h
    rcases ss with _ | ⟨s, ss⟩ <;> rcases ts with _ | ⟨t, ts⟩ <;> rcases Δ with _ | ⟨B, Δ⟩ <;>
      simp [check] at h
    simpa [gmArgsEqCtx] using ihs h.2
  case argsEqNil dΓ _ =>
    intro Γ ρ ss ts Δ h
    rcases ss with _ | ⟨s, ss⟩ <;> rcases ts with _ | ⟨t, ts⟩ <;> rcases Δ with _ | ⟨B, Δ⟩ <;>
      simp [check] at h
    simpa [gmArgsEqCtx] using h
  all_goals intro Γ ρ ss ts Δ h; simp [check] at h

/-- Length of an accepted `args` judgement, in a scoped presentation. -/
theorem gm_args_len (hQ : Q.scoped = true) {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx} {d : Deriv}
    (h : check Q (.args Γ σ ts Δ) d = true) : ts.length = Δ.length :=
  (Derivable.scoped hQ (check_sound _ h)).1

/-- Lengths of an accepted `argsEq` judgement, in a scoped presentation. -/
theorem gm_argsEq_len (hQ : Q.scoped = true) {Γ : Ctx} {σ ss ts : List Tm} {Δ : Ctx} {d : Deriv}
    (h : check Q (.argsEq Γ σ ss ts Δ) d = true) : ss.length = Δ.length ∧ ts.length = Δ.length :=
  ⟨(Derivable.scoped hQ (check_sound _ h)).1, (Derivable.scoped hQ (check_sound _ h)).2.1⟩

end

/-- **Substitution in a derivation tree.** Given a derivation `dσ` of
`args Γ' σ σ Δ` and a derivation of a judgement in context `Δ`, a derivation
of the judgement moved to `Γ'` along `σ`: variables become the entries of `dσ`,
the recorded data of a node is substituted, and the rest is copied. The goal
judgement is followed down the tree as `check` does. -/
def gmSubD (Q : Pres) (σ : List Tm) (dσ : Deriv) (J : Judgement) : Deriv → Deriv
  | .teleNil => .teleNil
  | .teleCons dA dΔ => .teleCons dA dΔ
  | .sortSym d => match J with
    | .sort Γ ⟨S, τ⟩ => match Q[S]? with
      | some (.sort Δ) => .sortSym (gmSubD Q σ dσ (.args Γ τ τ Δ) d)
      | _ => default
    | _ => default
  | .var _ => match J with
    | .tm _ (.var i) _ => gmArgsNth dσ i
    | _ => default
  | .op d => match J with
    | .tm Γ (.op f τ) _ => match Q[f]? with
      | some (.op Δ _) => .op (gmSubD Q σ dσ (.args Γ τ τ Δ) d)
      | _ => default
    | _ => default
  | .conv A dt dAB => match J with
    | .tm Γ t B => .conv (A.subst σ) (gmSubD Q σ dσ (.tm Γ t A) dt) (gmSubD Q σ dσ (.sortEq Γ A B) dAB)
    | _ => default
  | .refl dt => match J with
    | .tmEq Γ t _ A => .refl (gmSubD Q σ dσ (.tm Γ t A) dt)
    | _ => default
  | .symm d => match J with
    | .tmEq Γ t u A => .symm (gmSubD Q σ dσ (.tmEq Γ u t A) d)
    | _ => default
  | .trans u d1 d2 => match J with
    | .tmEq Γ t v A =>
      .trans (u.subst σ) (gmSubD Q σ dσ (.tmEq Γ t u A) d1) (gmSubD Q σ dσ (.tmEq Γ u v A) d2)
    | _ => default
  | .convEq A d dAB => match J with
    | .tmEq Γ t u B =>
      .convEq (A.subst σ) (gmSubD Q σ dσ (.tmEq Γ t u A) d) (gmSubD Q σ dσ (.sortEq Γ A B) dAB)
    | _ => default
  | .opCong d => match J with
    | .tmEq Γ (.op f τ) (.op _ τ') _ => match Q[f]? with
      | some (.op Δ _) => .opCong (gmSubD Q σ dσ (.argsEq Γ τ τ τ' Δ) d)
      | _ => default
    | _ => default
  | .ax k τ d => match J with
    | .tmEq Γ _ _ _ => match Q[k]? with
      | some (.ax Δ _ _ _) => .ax k (τ.map (Tm.subst σ)) (gmSubD Q σ dσ (.args Γ τ τ Δ) d)
      | _ => default
    | _ => default
  | .sortRefl d => match J with
    | .sortEq Γ A _ => .sortRefl (gmSubD Q σ dσ (.sort Γ A) d)
    | _ => default
  | .sortSymm d => match J with
    | .sortEq Γ A B => .sortSymm (gmSubD Q σ dσ (.sortEq Γ B A) d)
    | _ => default
  | .sortTrans B d1 d2 => match J with
    | .sortEq Γ A C =>
      .sortTrans (B.subst σ) (gmSubD Q σ dσ (.sortEq Γ A B) d1) (gmSubD Q σ dσ (.sortEq Γ B C) d2)
    | _ => default
  | .sortCong d => match J with
    | .sortEq Γ ⟨S, τ⟩ ⟨_, τ'⟩ => match Q[S]? with
      | some (.sort Δ) => .sortCong (gmSubD Q σ dσ (.argsEq Γ τ τ τ' Δ) d)
      | _ => default
    | _ => default
  | .sortAx k τ d => match J with
    | .sortEq Γ _ _ => match Q[k]? with
      | some (.sortAx Δ _ _) => .sortAx k (τ.map (Tm.subst σ)) (gmSubD Q σ dσ (.args Γ τ τ Δ) d)
      | _ => default
    | _ => default
  | .argsNil _ => .argsNil (gmArgsCtx dσ)
  | .argsCons d ds => match J with
    | .args Γ τ (t :: ts) (A :: Δ) =>
      .argsCons (gmSubD Q σ dσ (.tm Γ t (A.subst τ)) d) (gmSubD Q σ dσ (.args Γ τ ts Δ) ds)
    | _ => default
  | .argsEqNil _ => .argsEqNil (gmArgsCtx dσ)
  | .argsEqCons d ds => match J with
    | .argsEq Γ τ (s :: ss) (t :: ts) (A :: Δ) =>
      .argsEqCons (gmSubD Q σ dσ (.tmEq Γ s t (A.subst τ)) d) (gmSubD Q σ dσ (.argsEq Γ τ ss ts Δ) ds)
    | _ => default

/-- **Admissibility of substitution, with trees.** In a scoped presentation,
if `d` derives `J` in context `Δ` and `dσ` derives that `σ` is a substitution
`Γ' → Δ`, then `gmSubD` derives `J` moved to `Γ'` along `σ`. -/
theorem gmSubD_ok {Q : Pres} (hQ : Q.scoped = true) {Γ' : Ctx} {σ : List Tm} {dσ : Deriv} :
    ∀ (d : Deriv) {J : Judgement}, check Q J d = true → gmSubOK J →
      check Q (.args Γ' σ σ (gmJCtx J)) dσ = true →
      check Q (gmJSub Γ' σ J) (gmSubD Q σ dσ J d) = true := by
  intro d
  induction d with
  | teleNil =>
    intro J h hok _
    cases J <;> simp [check, gmSubOK] at h hok
  | teleCons dA dΔ _ _ =>
    intro J h hok _
    cases J <;> simp [check, gmSubOK] at h hok
  | sortSym d ih =>
    intro J h hok hσ
    rcases J with _ | ⟨Γ, ⟨S, τ⟩⟩ | _ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ hS =>
      have hlen := gm_args_len hQ h
      have hD := Pres.scoped_get hQ hS
      simp only [Decl.scoped] at hD
      have hok' : gmSubOK (.args Γ τ τ Δ) := by
        show Ctx.scoped τ.length Δ = true
        rw [hlen]; exact hD
      have := ih h hok' hσ
      simp only [gmJSub] at this
      simp only [gmSubD, hS, gmJSub, Srt.subst, Tm.substL_eq_map, check]
      exact this
    · simp at h
  | var dΓ _ =>
    intro J h _ hσ
    rcases J with _ | _ | ⟨Γ, i | ⟨f, τ⟩, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    obtain ⟨h1, _⟩ := h
    split at h1
    · next B hB =>
      simp at h1
      subst h1
      simp only [gmJCtx] at hσ
      obtain ⟨t, ht, hc⟩ := gmArgsNth_ok dσ hσ hB
      simpa [gmSubD, gmJSub, List.getD_eq_getElem?_getD, ht] using hc
    · simp at h1
  | op d ih =>
    intro J h _ hσ
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, τ⟩, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ B hf =>
      simp at h
      obtain ⟨rfl, h⟩ := h
      have hlen := gm_args_len hQ h
      have hD := Pres.scoped_get hQ hf
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      have hok' : gmSubOK (.args Γ τ τ Δ) := by
        show Ctx.scoped τ.length Δ = true
        rw [hlen]; exact hD.1
      have hB : B.scoped τ.length = true := by rw [hlen]; exact hD.2
      have := ih h hok' hσ
      simp only [gmJSub] at this
      simp only [gmJSub, gm_srt_subst_subst B hB]
      simp [gmSubD, hf, check]
      exact this
    · simp at h
  | conv A dt dAB iht ihAB =>
    intro J h _ hσ
    rcases J with _ | _ | ⟨Γ, t, B⟩ | _ | _ | _ | _ <;> simp [check] at h
    have h1 := iht h.1 True.intro hσ
    have h2 := ihAB h.2 True.intro hσ
    simp only [gmJSub] at h1 h2 ⊢
    simp only [gmSubD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | refl dt ih =>
    intro J h _ hσ
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    have h1 := ih h True.intro hσ
    simp only [gmJSub] at h1 ⊢
    simp only [gmSubD, check, Bool.and_eq_true, Tm.beq_self, true_and]
    exact h1
  | symm d ih =>
    intro J h _ hσ
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    have h1 := ih h True.intro hσ
    simp only [gmJSub] at h1 ⊢
    simp only [gmSubD, check]
    exact h1
  | trans u d1 d2 ih1 ih2 =>
    intro J h _ hσ
    rcases J with _ | _ | _ | ⟨Γ, t, v, A⟩ | _ | _ | _ <;> simp [check] at h
    have h1 := ih1 h.1 True.intro hσ
    have h2 := ih2 h.2 True.intro hσ
    simp only [gmJSub] at h1 h2 ⊢
    simp only [gmSubD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | convEq A d dAB ih ihAB =>
    intro J h _ hσ
    rcases J with _ | _ | _ | ⟨Γ, t, u, B⟩ | _ | _ | _ <;> simp [check] at h
    have h1 := ih h.1 True.intro hσ
    have h2 := ihAB h.2 True.intro hσ
    simp only [gmJSub] at h1 h2 ⊢
    simp only [gmSubD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | opCong d ih =>
    intro J h _ hσ
    rcases J with _ | _ | _ | ⟨Γ, _ | ⟨f, τ⟩, _ | ⟨g, τ'⟩, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ B hf =>
      simp at h
      obtain ⟨rfl, h⟩ := h
      have hlen := (gm_argsEq_len hQ h).1
      have hD := Pres.scoped_get hQ hf
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      have hok' : gmSubOK (.argsEq Γ τ τ τ' Δ) := by
        show Ctx.scoped τ.length Δ = true
        rw [hlen]; exact hD.1
      have hB : B.scoped τ.length = true := by rw [hlen]; exact hD.2
      have := ih h hok' hσ
      simp only [gmJSub] at this
      simp only [gmJSub, gm_srt_subst_subst B hB]
      simp [gmSubD, hf, check]
      exact this
    · simp at h
  | ax k τ d ih =>
    intro J h _ hσ
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ l r B hk =>
      simp at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      have hlen := gm_args_len hQ h
      have hD := Pres.scoped_get hQ hk
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      have hok' : gmSubOK (.args Γ τ τ Δ) := by
        show Ctx.scoped τ.length Δ = true
        rw [hlen]; exact hD.1.1.1
      have hl : l.scoped τ.length = true := by rw [hlen]; exact hD.1.1.2
      have hr : r.scoped τ.length = true := by rw [hlen]; exact hD.1.2
      have hB : B.scoped τ.length = true := by rw [hlen]; exact hD.2
      have := ih h hok' hσ
      simp only [gmJSub] at this
      simp only [gmJSub, gm_subst_subst l hl, gm_subst_subst r hr, gm_srt_subst_subst B hB]
      simp [gmSubD, hk, check]
      exact this
    · simp at h
  | sortRefl d ih =>
    intro J h _ hσ
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    have h1 := ih h True.intro hσ
    simp only [gmJSub] at h1 ⊢
    simp only [gmSubD, check, Bool.and_eq_true, Srt.beq_self, true_and]
    exact h1
  | sortSymm d ih =>
    intro J h _ hσ
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    have h1 := ih h True.intro hσ
    simp only [gmJSub] at h1 ⊢
    simp only [gmSubD, check]
    exact h1
  | sortTrans B d1 d2 ih1 ih2 =>
    intro J h _ hσ
    rcases J with _ | _ | _ | _ | ⟨Γ, A, C⟩ | _ | _ <;> simp [check] at h
    have h1 := ih1 h.1 True.intro hσ
    have h2 := ih2 h.2 True.intro hσ
    simp only [gmJSub] at h1 h2 ⊢
    simp only [gmSubD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | sortCong d ih =>
    intro J h _ hσ
    rcases J with _ | _ | _ | _ | ⟨Γ, ⟨S, τ⟩, ⟨S', τ'⟩⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ hS =>
      have hlen := (gm_argsEq_len hQ h).1
      have hD := Pres.scoped_get hQ hS
      simp only [Decl.scoped] at hD
      have hok' : gmSubOK (.argsEq Γ τ τ τ' Δ) := by
        show Ctx.scoped τ.length Δ = true
        rw [hlen]; exact hD
      have := ih h hok' hσ
      simp only [gmJSub] at this
      simp [gmSubD, hS, gmJSub, Srt.subst, Tm.substL_eq_map, check]
      exact this
    · simp at h
  | sortAx k τ d ih =>
    intro J h _ hσ
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    split at h
    · next Δ A' B' hk =>
      simp at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      have hlen := gm_args_len hQ h
      have hD := Pres.scoped_get hQ hk
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      have hok' : gmSubOK (.args Γ τ τ Δ) := by
        show Ctx.scoped τ.length Δ = true
        rw [hlen]; exact hD.1.1
      have hA : A'.scoped τ.length = true := by rw [hlen]; exact hD.1.2
      have hB : B'.scoped τ.length = true := by rw [hlen]; exact hD.2
      have := ih h hok' hσ
      simp only [gmJSub] at this
      simp only [gmJSub, gm_srt_subst_subst A' hA, gm_srt_subst_subst B' hB]
      simp [gmSubD, hk, check]
      exact this
    · simp at h
  | argsNil dΓ _ =>
    intro J h _ hσ
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, τ, _ | _, _ | _⟩ | _ <;> simp [check] at h
    simp only [gmJCtx] at hσ
    simp only [gmJSub, gmSubD, List.map_nil, check]
    exact gmArgsCtx_ok dσ hσ
  | argsCons d ds ih ihs =>
    intro J h hok hσ
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, τ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _ <;> simp [check] at h
    simp only [gmSubOK, Ctx.scoped, List.all_cons, Bool.and_eq_true] at hok
    have h1 := ih h.1 True.intro hσ
    have h2 := ihs h.2 hok.2 hσ
    simp only [gmJSub, gm_srt_subst_subst A hok.1] at h1 h2
    simp only [gmJSub, gmSubD, List.map_cons, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | argsEqNil dΓ _ =>
    intro J h _ hσ
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, τ, _ | _, _ | _, _ | _⟩ <;> simp [check] at h
    simp only [gmJCtx] at hσ
    simp only [gmJSub, gmSubD, List.map_nil, check]
    exact gmArgsCtx_ok dσ hσ
  | argsEqCons d ds ih ihs =>
    intro J h hok hσ
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, τ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      simp [check] at h
    simp only [gmSubOK, Ctx.scoped, List.all_cons, Bool.and_eq_true] at hok
    have h1 := ih h.1 True.intro hσ
    have h2 := ihs h.2 hok.2 hσ
    simp only [gmJSub, gm_srt_subst_subst A hok.1] at h1 h2
    simp only [gmJSub, gmSubD, List.map_cons, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩

/-- **Substitution is admissible** (for every judgement form but telescopes),
in a scoped presentation. -/
theorem gm_subst_derivable {Q : Pres} (hQ : Q.scoped = true) {J : Judgement} {Γ' : Ctx}
    {σ : List Tm} (hJ : gmSubOK J) (h : Derivable Q J) (hσ : Derivable Q (.args Γ' σ σ (gmJCtx J))) :
    Derivable Q (gmJSub Γ' σ J) := by
  obtain ⟨d, hd⟩ := check_complete h
  obtain ⟨dσ, hdσ⟩ := check_complete hσ
  exact check_sound _ (gmSubD_ok hQ d hd hJ hdσ)

/-! ## Congruence of conversion-free terms -/

/-- A derivation of a term or sort judgement built from variables, operation
and sort symbols and argument lists only (its context derivations are not
inspected): no conversion. The elaborator of `GatCore` (`tmD`, `sortD`)
produces such trees. -/
def gmConvFree : Deriv → Bool
  | .var _ => true
  | .op d => gmConvFree d
  | .sortSym d => gmConvFree d
  | .argsNil _ => true
  | .argsCons d ds => gmConvFree d && gmConvFree ds
  | _ => false

mutual
/-- **Congruence of a term**: from a conversion-free derivation of `Δ ⊢ u : A`
and a derivation `e` of `argsEq Γ σ σ τ Δ`, a derivation of
`Γ ⊢ u[σ] = u[τ] : A[σ]`. -/
def gmCongTm (e : Deriv) : Tm → Deriv → Deriv
  | .var i, .var _ => gmArgsEqNth e i
  | .op _ ρ, .op d => .opCong (gmCongArgs e ρ d)
  | _, _ => default
/-- Congruence of an argument list. -/
def gmCongArgs (e : Deriv) : List Tm → Deriv → Deriv
  | t :: ts, .argsCons d ds => .argsEqCons (gmCongTm e t d) (gmCongArgs e ts ds)
  | [], .argsNil _ => .argsEqNil (gmArgsEqCtx e)
  | _, _ => default
end

/-- Congruence of a sort expression. -/
def gmCongSrt (e : Deriv) (A : Srt) : Deriv → Deriv
  | .sortSym d => .sortCong (gmCongArgs e A.args d)
  | _ => default

theorem gmCong_ok {Q : Pres} (hQ : Q.scoped = true) {Γ' Δ' : Ctx} {σ τ : List Tm} {e : Deriv}
    (he : check Q (.argsEq Γ' σ σ τ Δ') e = true) (d : Deriv) :
    (∀ u A, check Q (.tm Δ' u A) d = true → gmConvFree d = true →
      check Q (.tmEq Γ' (u.subst σ) (u.subst τ) (A.subst σ)) (gmCongTm e u d) = true) ∧
    (∀ ρ ts Θ, check Q (.args Δ' ρ ts Θ) d = true → gmConvFree d = true →
      Ctx.scoped ρ.length Θ = true →
      check Q (.argsEq Γ' (ρ.map (Tm.subst σ)) (ts.map (Tm.subst σ)) (ts.map (Tm.subst τ)) Θ)
        (gmCongArgs e ts d) = true) := by
  induction d
  case var dΓ _ =>
    refine ⟨?_, fun ρ ts Θ h _ _ => by simp [check] at h⟩
    intro u A h _
    rcases u with i | ⟨g, ρ⟩
    · simp [check] at h
      obtain ⟨h1, _⟩ := h
      split at h1
      · next B hB =>
        simp at h1
        subst h1
        obtain ⟨s, t, hs, ht, hc⟩ := gmArgsEqNth_ok e he hB
        simpa [gmCongTm, List.getD_eq_getElem?_getD, hs, ht] using hc
      · simp at h1
    · simp [check] at h
  case op dρ ih =>
    refine ⟨?_, fun ρ ts Θ h _ _ => by simp [check] at h⟩
    intro u A h hcf
    rcases u with i | ⟨g, ρ⟩
    · simp [check] at h
    · simp [check] at h
      split at h
      · next Θ B hg =>
        simp at h
        obtain ⟨rfl, h⟩ := h
        have hlen := gm_args_len hQ h
        have hD := Pres.scoped_get hQ hg
        simp only [Decl.scoped, Bool.and_eq_true] at hD
        have hΘ : Ctx.scoped ρ.length Θ = true := by rw [hlen]; exact hD.1
        have hB : B.scoped ρ.length = true := by rw [hlen]; exact hD.2
        have := ih.2 ρ ρ Θ h (by simpa [gmConvFree] using hcf) hΘ
        rw [gm_srt_subst_subst B hB]
        simp [gmCongTm, check, hg]
        exact this
      · simp at h
  case argsCons d ds ih ihs =>
    refine ⟨fun u A h _ => by simp [check] at h, ?_⟩
    intro ρ ts Θ h hcf hΘ
    rcases ts with _ | ⟨t, ts⟩ <;> rcases Θ with _ | ⟨A, Θ⟩ <;> simp [check] at h
    simp only [gmConvFree, Bool.and_eq_true] at hcf
    simp only [Ctx.scoped, List.all_cons, Bool.and_eq_true] at hΘ
    have h1 := ih.1 t (A.subst ρ) h.1 hcf.1
    have h2 := ihs.2 ρ ts Θ h.2 hcf.2 hΘ.2
    rw [gm_srt_subst_subst A hΘ.1] at h1
    simp only [gmCongArgs, List.map_cons, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  case argsNil dΓ _ =>
    refine ⟨fun u A h _ => by simp [check] at h, ?_⟩
    intro ρ ts Θ h _ _
    rcases ts with _ | ⟨t, ts⟩ <;> rcases Θ with _ | ⟨A, Θ⟩ <;> simp [check] at h
    simp only [gmCongArgs, List.map_nil, check]
    exact gmArgsEqCtx_ok e he
  case sortSym d _ =>
    exact ⟨fun u A h _ => by simp [check] at h, fun ρ ts Θ h _ _ => by simp [check] at h⟩
  all_goals exact ⟨fun u A h hcf => by simp [gmConvFree] at hcf,
    fun ρ ts Θ h hcf _ => by simp [gmConvFree] at hcf⟩

/-- Congruence of a sort expression with a conversion-free derivation. -/
theorem gmCongSrt_ok {Q : Pres} (hQ : Q.scoped = true) {Γ' Δ' : Ctx} {σ τ : List Tm} {e : Deriv}
    (he : check Q (.argsEq Γ' σ σ τ Δ') e = true) {A : Srt} {d : Deriv}
    (h : check Q (.sort Δ' A) d = true) (hcf : gmConvFree d = true) :
    check Q (.sortEq Γ' (A.subst σ) (A.subst τ)) (gmCongSrt e A d) = true := by
  obtain ⟨S, ρ⟩ := A
  cases d <;> simp [check] at h
  rename_i dρ
  split at h
  · next Θ hS =>
    have hlen := gm_args_len hQ h
    have hD := Pres.scoped_get hQ hS
    simp only [Decl.scoped] at hD
    have := (gmCong_ok hQ he dρ).2 ρ ρ Θ h (by simpa [gmConvFree] using hcf) (by rw [hlen]; exact hD)
    simp [gmCongSrt, Srt.subst, Tm.substL_eq_map, check, hS]
    exact this
  · simp at h

/-! ## Translation of derivations -/

/-- The obligation derivations of sort and operation symbols are
conversion-free. -/
def gmRegular (P : Pres) (ds : List Deriv) : Bool :=
  (List.range P.length).all fun k => match P[k]? with
    | some (.sort _) => gmConvFree (ds.getD k default)
    | some (.op _ _) => gmConvFree (ds.getD k default)
    | _ => true

theorem gmRegular_sort {P : Pres} {ds : List Deriv} (h : gmRegular P ds = true) {k : Nat} {Δ : Ctx}
    (hk : P[k]? = some (.sort Δ)) : gmConvFree (ds.getD k default) = true := by
  have := List.all_eq_true.1 h k (List.mem_range.2 (lt_of_getElem?_some hk))
  simp only [hk] at this
  exact this

theorem gmRegular_op {P : Pres} {ds : List Deriv} (h : gmRegular P ds = true) {k : Nat} {Δ : Ctx}
    {B : Srt} (hk : P[k]? = some (.op Δ B)) : gmConvFree (ds.getD k default) = true := by
  have := List.all_eq_true.1 h k (List.mem_range.2 (lt_of_getElem?_some hk))
  simp only [hk] at this
  exact this

/-- **Translation of derivation trees** along `F : P → Q`, with `ds` the
derivations of the obligations. Symbol and axiom nodes become instances of
the obligations (`gmSubD`), congruence nodes become congruence of the image
terms (`gmCongTm`, `gmCongSrt`), and the other nodes are copied with their
data translated. -/
def gmD (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) : Deriv → Deriv
  | .teleNil => .teleNil
  | .teleCons dA dΔ => match J with
    | .tele Γ (A :: Δ) => .teleCons (gmD P Q F ds (.sort Γ A) dA) (gmD P Q F ds (.tele (Γ ++ [A]) Δ) dΔ)
    | _ => default
  | .sortSym d => match J with
    | .sort Γ ⟨S, τ⟩ => match P[S]? with
      | some (.sort Δ) => gmSubD Q (τ.map (gmTm F)) (gmD P Q F ds (.args Γ τ τ Δ) d)
          (gmObl F S (.sort Δ)) (ds.getD S default)
      | _ => default
    | _ => default
  | .var d => match J with
    | .tm Γ _ _ => .var (gmD P Q F ds (.ctx Γ) d)
    | _ => default
  | .op d => match J with
    | .tm Γ (.op f τ) _ => match P[f]? with
      | some (.op Δ B) => gmSubD Q (τ.map (gmTm F)) (gmD P Q F ds (.args Γ τ τ Δ) d)
          (gmObl F f (.op Δ B)) (ds.getD f default)
      | _ => default
    | _ => default
  | .conv A dt dAB => match J with
    | .tm Γ t B => .conv (gmSrt F A) (gmD P Q F ds (.tm Γ t A) dt) (gmD P Q F ds (.sortEq Γ A B) dAB)
    | _ => default
  | .refl dt => match J with
    | .tmEq Γ t _ A => .refl (gmD P Q F ds (.tm Γ t A) dt)
    | _ => default
  | .symm d => match J with
    | .tmEq Γ t u A => .symm (gmD P Q F ds (.tmEq Γ u t A) d)
    | _ => default
  | .trans u d1 d2 => match J with
    | .tmEq Γ t v A =>
      .trans (gmTm F u) (gmD P Q F ds (.tmEq Γ t u A) d1) (gmD P Q F ds (.tmEq Γ u v A) d2)
    | _ => default
  | .convEq A d dAB => match J with
    | .tmEq Γ t u B =>
      .convEq (gmSrt F A) (gmD P Q F ds (.tmEq Γ t u A) d) (gmD P Q F ds (.sortEq Γ A B) dAB)
    | _ => default
  | .opCong d => match J with
    | .tmEq Γ (.op f σ) (.op _ τ) _ => match P[f]? with
      | some (.op Δ _) =>
        gmCongTm (gmD P Q F ds (.argsEq Γ σ σ τ Δ) d) (gmOpImg F f) (ds.getD f default)
      | _ => default
    | _ => default
  | .ax k τ d => match J with
    | .tmEq Γ _ _ _ => match P[k]? with
      | some (.ax Δ l r A) => gmSubD Q (τ.map (gmTm F)) (gmD P Q F ds (.args Γ τ τ Δ) d)
          (gmObl F k (.ax Δ l r A)) (ds.getD k default)
      | _ => default
    | _ => default
  | .sortRefl d => match J with
    | .sortEq Γ A _ => .sortRefl (gmD P Q F ds (.sort Γ A) d)
    | _ => default
  | .sortSymm d => match J with
    | .sortEq Γ A B => .sortSymm (gmD P Q F ds (.sortEq Γ B A) d)
    | _ => default
  | .sortTrans B d1 d2 => match J with
    | .sortEq Γ A C =>
      .sortTrans (gmSrt F B) (gmD P Q F ds (.sortEq Γ A B) d1) (gmD P Q F ds (.sortEq Γ B C) d2)
    | _ => default
  | .sortCong d => match J with
    | .sortEq Γ ⟨S, σ⟩ ⟨_, τ⟩ => match P[S]? with
      | some (.sort Δ) =>
        gmCongSrt (gmD P Q F ds (.argsEq Γ σ σ τ Δ) d) (gmSortImg F S) (ds.getD S default)
      | _ => default
    | _ => default
  | .sortAx k τ d => match J with
    | .sortEq Γ _ _ => match P[k]? with
      | some (.sortAx Δ A B) => gmSubD Q (τ.map (gmTm F)) (gmD P Q F ds (.args Γ τ τ Δ) d)
          (gmObl F k (.sortAx Δ A B)) (ds.getD k default)
      | _ => default
    | _ => default
  | .argsNil d => match J with
    | .args Γ _ _ _ => .argsNil (gmD P Q F ds (.ctx Γ) d)
    | _ => default
  | .argsCons d ds' => match J with
    | .args Γ σ (t :: ts) (A :: Δ) =>
      .argsCons (gmD P Q F ds (.tm Γ t (A.subst σ)) d) (gmD P Q F ds (.args Γ σ ts Δ) ds')
    | _ => default
  | .argsEqNil d => match J with
    | .argsEq Γ _ _ _ _ => .argsEqNil (gmD P Q F ds (.ctx Γ) d)
    | _ => default
  | .argsEqCons d ds' => match J with
    | .argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ) =>
      .argsEqCons (gmD P Q F ds (.tmEq Γ s t (A.subst σ)) d) (gmD P Q F ds (.argsEq Γ σ ss ts Δ) ds')
    | _ => default

theorem gm_ctx_length (F : GmMorph) (Γ : Ctx) : (gmCtx F Γ).length = Γ.length := by
  simp [gmCtx]

/-- **Translation of derivations is correct** ("updating a theory keeps your
proofs"): along a checked, regular morphism between scoped presentations,
every accepted derivation tree of `P` translates to an accepted derivation
tree of the translated judgement in `Q`. -/
theorem gmD_ok {P Q : Pres} {F : GmMorph} {ds : List Deriv} (hP : P.scoped = true)
    (hQ : Q.scoped = true) (hc : gmCheck P Q F ds = true) (hr : gmRegular P ds = true) :
    ∀ (d : Deriv) {J : Judgement}, check P J d = true → gmArgsOK J →
      check Q (gmJ F J) (gmD P Q F ds J d) = true := by
  intro d
  induction d with
  | teleNil =>
    intro J h _
    rcases J with ⟨Γ, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp [check] at h
    simp [gmJ, gmCtx, gmD, check]
  | teleCons dA dΔ ihA ihΔ =>
    intro J h _
    rcases J with ⟨Γ, _ | ⟨A, Δ⟩⟩ | _ | _ | _ | _ | _ | _ <;> simp [check] at h
    have h1 := ihA h.1 True.intro
    have h2 := ihΔ h.2 True.intro
    simp only [gmJ, gmCtx, List.map_append, List.map_cons, List.map_nil] at h1 h2 ⊢
    simp only [gmD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | sortSym d ih =>
    intro J h _
    rcases J with _ | ⟨Γ, ⟨S, τ⟩⟩ | _ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ hS =>
      have hlen := gm_args_len hP h
      have hD := Pres.scoped_get hP hS
      simp only [Decl.scoped] at hD
      have ih' := ih h (show Ctx.scoped τ.length Δ = true by rw [hlen]; exact hD)
      have ob := gmCheck_get hc hS
      have hob := Derivable.scoped hQ (check_sound _ ob)
      simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
      have sub := gmSubD_ok hQ (ds.getD S default) ob True.intro ih'
      have hsc : (gmSortImg F S).scoped (τ.map (gmTm F)).length = true := by
        rw [List.length_map, hlen]; exact hob
      simp only [gmJSub, gmObl] at sub
      rw [← gm_srtInst_eq_subst _ hsc] at sub
      simp only [gmD, hS, gmJ, gmSrt]
      exact sub
    · simp at h
  | var d ih =>
    intro J h _
    rcases J with _ | _ | ⟨Γ, i | ⟨f, τ⟩, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · next B hB =>
      simp at h1
      subst h1
      have h3 := ih h2 True.intro
      simp only [gmJ, gmCtx, List.map_nil] at h3
      simp [gmD, gmJ, gmCtx, check, List.getElem?_map, hB, h3]
    · simp at h1
  | op d ih =>
    intro J h _
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, τ⟩, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ B hf =>
      simp at h
      obtain ⟨rfl, h⟩ := h
      have hlen := gm_args_len hP h
      have hD := Pres.scoped_get hP hf
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      have ih' := ih h (show Ctx.scoped τ.length Δ = true by rw [hlen]; exact hD.1)
      have hB : B.scoped τ.length = true := by rw [hlen]; exact hD.2
      have ob := gmCheck_get hc hf
      have hob := Derivable.scoped hQ (check_sound _ ob)
      simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
      have sub := gmSubD_ok hQ (ds.getD f default) ob True.intro ih'
      have hsc : (gmOpImg F f).scoped (τ.map (gmTm F)).length = true := by
        rw [List.length_map, hlen]; exact hob.1
      simp only [gmJSub, gmObl] at sub
      rw [← gm_inst_eq_subst _ hsc, ← gm_srt_subst F B hB] at sub
      simp only [gmD, hf, gmJ, gmTm_op]
      exact sub
    · simp at h
  | conv A dt dAB iht ihAB =>
    intro J h _
    rcases J with _ | _ | ⟨Γ, t, B⟩ | _ | _ | _ | _ <;> simp [check] at h
    have h1 := iht h.1 True.intro
    have h2 := ihAB h.2 True.intro
    simp only [gmJ] at h1 h2 ⊢
    simp only [gmD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | refl dt ih =>
    intro J h _
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    have h1 := ih h True.intro
    simp only [gmJ] at h1 ⊢
    simp only [gmD, check, Bool.and_eq_true, Tm.beq_self, true_and]
    exact h1
  | symm d ih =>
    intro J h _
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    have h1 := ih h True.intro
    simp only [gmJ] at h1 ⊢
    simp only [gmD, check]
    exact h1
  | trans u d1 d2 ih1 ih2 =>
    intro J h _
    rcases J with _ | _ | _ | ⟨Γ, t, v, A⟩ | _ | _ | _ <;> simp [check] at h
    have h1 := ih1 h.1 True.intro
    have h2 := ih2 h.2 True.intro
    simp only [gmJ] at h1 h2 ⊢
    simp only [gmD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | convEq A d dAB ih ihAB =>
    intro J h _
    rcases J with _ | _ | _ | ⟨Γ, t, u, B⟩ | _ | _ | _ <;> simp [check] at h
    have h1 := ih h.1 True.intro
    have h2 := ihAB h.2 True.intro
    simp only [gmJ] at h1 h2 ⊢
    simp only [gmD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | opCong d ih =>
    intro J h _
    rcases J with _ | _ | _ | ⟨Γ, _ | ⟨f, σ⟩, _ | ⟨g, τ⟩, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ B hf =>
      simp at h
      obtain ⟨rfl, h⟩ := h
      have hlen := gm_argsEq_len hP h
      have hD := Pres.scoped_get hP hf
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      have ih' := ih h (show Ctx.scoped σ.length Δ = true by rw [hlen.1]; exact hD.1)
      have hB : B.scoped σ.length = true := by rw [hlen.1]; exact hD.2
      have ob := gmCheck_get hc hf
      have hob := Derivable.scoped hQ (check_sound _ ob)
      simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
      simp only [gmJ] at ih'
      have cg := (gmCong_ok hQ ih' (ds.getD f default)).1 _ _ ob (gmRegular_op hr hf)
      have hs1 : (gmOpImg F f).scoped (σ.map (gmTm F)).length = true := by
        rw [List.length_map, hlen.1]; exact hob.1
      have hs2 : (gmOpImg F f).scoped (τ.map (gmTm F)).length = true := by
        rw [List.length_map, hlen.2]; exact hob.1
      rw [← gm_inst_eq_subst _ hs1, ← gm_inst_eq_subst _ hs2, ← gm_srt_subst F B hB] at cg
      simp only [gmD, hf, gmJ, gmTm_op]
      exact cg
    · simp at h
  | ax k τ d ih =>
    intro J h _
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ l r B hk =>
      simp at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      have hlen := gm_args_len hP h
      have hD := Pres.scoped_get hP hk
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      have ih' := ih h (show Ctx.scoped τ.length Δ = true by rw [hlen]; exact hD.1.1.1)
      have hl : l.scoped τ.length = true := by rw [hlen]; exact hD.1.1.2
      have hr' : r.scoped τ.length = true := by rw [hlen]; exact hD.1.2
      have hB : B.scoped τ.length = true := by rw [hlen]; exact hD.2
      have ob := gmCheck_get hc hk
      have sub := gmSubD_ok hQ (ds.getD k default) ob True.intro ih'
      simp only [gmJSub, gmObl] at sub
      rw [← gm_tm_subst F l hl, ← gm_tm_subst F r hr', ← gm_srt_subst F B hB] at sub
      simp only [gmD, hk, gmJ]
      exact sub
    · simp at h
  | sortRefl d ih =>
    intro J h _
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    have h1 := ih h True.intro
    simp only [gmJ] at h1 ⊢
    simp only [gmD, check, Bool.and_eq_true, Srt.beq_self, true_and]
    exact h1
  | sortSymm d ih =>
    intro J h _
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    have h1 := ih h True.intro
    simp only [gmJ] at h1 ⊢
    simp only [gmD, check]
    exact h1
  | sortTrans B d1 d2 ih1 ih2 =>
    intro J h _
    rcases J with _ | _ | _ | _ | ⟨Γ, A, C⟩ | _ | _ <;> simp [check] at h
    have h1 := ih1 h.1 True.intro
    have h2 := ih2 h.2 True.intro
    simp only [gmJ] at h1 h2 ⊢
    simp only [gmD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | sortCong d ih =>
    intro J h _
    rcases J with _ | _ | _ | _ | ⟨Γ, ⟨S, σ⟩, ⟨S', τ⟩⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ hS =>
      have hlen := gm_argsEq_len hP h
      have hD := Pres.scoped_get hP hS
      simp only [Decl.scoped] at hD
      have ih' := ih h (show Ctx.scoped σ.length Δ = true by rw [hlen.1]; exact hD)
      have ob := gmCheck_get hc hS
      have hob := Derivable.scoped hQ (check_sound _ ob)
      simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
      simp only [gmJ] at ih'
      have cg := gmCongSrt_ok hQ ih' ob (gmRegular_sort hr hS)
      have hs1 : (gmSortImg F S).scoped (σ.map (gmTm F)).length = true := by
        rw [List.length_map, hlen.1]; exact hob
      have hs2 : (gmSortImg F S).scoped (τ.map (gmTm F)).length = true := by
        rw [List.length_map, hlen.2]; exact hob
      rw [← gm_srtInst_eq_subst _ hs1, ← gm_srtInst_eq_subst _ hs2] at cg
      simp only [gmD, hS, gmJ, gmSrt]
      exact cg
    · simp at h
  | sortAx k τ d ih =>
    intro J h _
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    split at h
    · next Δ A' B' hk =>
      simp at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      have hlen := gm_args_len hP h
      have hD := Pres.scoped_get hP hk
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      have ih' := ih h (show Ctx.scoped τ.length Δ = true by rw [hlen]; exact hD.1.1)
      have hA : A'.scoped τ.length = true := by rw [hlen]; exact hD.1.2
      have hB : B'.scoped τ.length = true := by rw [hlen]; exact hD.2
      have ob := gmCheck_get hc hk
      have sub := gmSubD_ok hQ (ds.getD k default) ob True.intro ih'
      simp only [gmJSub, gmObl] at sub
      rw [← gm_srt_subst F A' hA, ← gm_srt_subst F B' hB] at sub
      simp only [gmD, hk, gmJ]
      exact sub
    · simp at h
  | argsNil d ih =>
    intro J h _
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _⟩ | _ <;> simp [check] at h
    have h1 := ih h True.intro
    simp only [gmJ, gmCtx, List.map_nil] at h1 ⊢
    simp only [gmD, check]
    exact h1
  | argsCons d ds' ih ihs =>
    intro J h hok
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _ <;> simp [check] at h
    simp only [gmArgsOK, Ctx.scoped, List.all_cons, Bool.and_eq_true] at hok
    have h1 := ih h.1 True.intro
    have h2 := ihs h.2 hok.2
    simp only [gmJ, gm_srt_subst F A hok.1] at h1 h2
    simp only [gmJ, gmCtx, List.map_cons, gmD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩
  | argsEqNil d ih =>
    intro J h _
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _, _ | _⟩ <;> simp [check] at h
    have h1 := ih h True.intro
    simp only [gmJ, gmCtx, List.map_nil] at h1 ⊢
    simp only [gmD, check]
    exact h1
  | argsEqCons d ds' ih ihs =>
    intro J h hok
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      simp [check] at h
    simp only [gmArgsOK, Ctx.scoped, List.all_cons, Bool.and_eq_true] at hok
    have h1 := ih h.1 True.intro
    have h2 := ihs h.2 hok.2
    simp only [gmJ, gm_srt_subst F A hok.1] at h1 h2
    simp only [gmJ, gmCtx, List.map_cons, gmD, check, Bool.and_eq_true]
    exact ⟨h1, h2⟩

/-- **Derivability transports along a checked, regular morphism**:
`Derivable P J → Derivable Q (gmJ F J)`. -/
theorem gm_derivable {P Q : Pres} {F : GmMorph} {ds : List Deriv} (hP : P.scoped = true)
    (hQ : Q.scoped = true) (hc : gmCheck P Q F ds = true) (hr : gmRegular P ds = true)
    {J : Judgement} (hJ : gmArgsOK J) (h : Derivable P J) : Derivable Q (gmJ F J) := by
  obtain ⟨d, hd⟩ := check_complete h
  exact check_sound _ (gmD_ok hP hQ hc hr d hd hJ)

/-- `gm_derivable` for well-formed presentations. -/
theorem gm_derivable_of_WF {P Q : Pres} {F : GmMorph} {ds : List Deriv} (hP : P.WF) (hQ : Q.WF)
    (hc : gmCheck P Q F ds = true) (hr : gmRegular P ds = true)
    {J : Judgement} (hJ : gmArgsOK J) (h : Derivable P J) : Derivable Q (gmJ F J) :=
  gm_derivable (Pres.scoped_of_WF hP) (Pres.scoped_of_WF hQ) hc hr hJ h

end Gat
end TreeCalculus

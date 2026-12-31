/-
# Generalized algebraic theories: identity and composition of morphisms

Presentations and their morphisms (`GatMorph`) form a category, up to the
side conditions of first-order syntax. The identity `gmIdM P` sends each
symbol to itself applied to its argument variables; the composite
`gmComp G F` translates the images of `F` along `G`. On terms the laws hold
for terms that *fit* the morphisms: every operation symbol is applied to as
many arguments as its image expects (`gmFits`), and for the identity, as many
as its declaration has (`gmArity`). The laws are stated with these
conditions, which are decidable; derivable judgements of well-formed
presentations have the arities of the presentation (`gm_derivable_arity`, in
`GatMorphExt`).

The composite of well-formed morphisms is well formed when `G` is checked and
regular and the declarations of `P` fit `F` (`gmComp_WF`): it has the shape of
`F` (`gmShape_comp`), and its obligations are the translations along `G` of
the obligations of `F`, so they follow from `gm_derivable`. (For well-formed
`P`, `Q` and `R` neither regularity nor fitting is assumed: `gmComp_WF_of_WF`
in `GatMorphPresup`, with fitting derived by `gmFitsPres_of_WF` in
`GatMorphExt`.) Migration of models is functorial on
fitting terms (`gm_comp_ev`). The canonical morphism into an extension
`P ++ E` is the identity of `P` (`gmIdM P`), well formed by `gmIncl_WF` in
`GatMorphExt`; `gmInclD` builds derivations of its obligations, to be checked
by `gmCheck`.

* `gmIds`, `gmIdM`, `gmCompImg`, `gmComp`, `gmComp_sortImg`, `gmComp_opImg`, `gmShape_comp`
* `gm_inst_inst`, `gm_tm_scoped`, `gm_tm_inst`   instantiation commutes with translation
* `gmFits`, **`gm_comp_tm`**, `gmFitsSrt`, **`gm_comp_srt`**, `gm_comp_ctx`
                                  **`gmTm (gmComp G F) t = gmTm G (gmTm F t)`** on fitting terms
* `gmOpArity`, `gmArity`, **`gm_id_tm`**, `gm_id_srt`, `gm_fits_id`
                                  the identity acts as the identity on terms of the right arities
* `gm_comp_id_left`, `gm_comp_id_right`, `gm_comp_assoc`   the category laws on terms
* `gmFitsPres`, `gm_comp_obl`, **`gmComp_WF`**   composites of well-formed morphisms
* **`gm_comp_ev`**                migration along a composite is migration twice, on fitting terms
* `gmInclD`                       obligation derivations for the identity or an inclusion

That the declarations of a well-formed `P` fit a well-formed morphism out of
`P` is `gmFitsPres_of_WF` in `GatMorphExt` (from the shape, the scope of the
obligations, and `gm_derivable_arity`).

Not proved here. The category laws hold on terms; as lists of images, `gmComp` is associative and
unital only up to translating the images, which is checked on examples
(`CatOp.op_op`). Pushouts of presentations.
-/
import TreeCalculus.GatMorphModel

namespace TreeCalculus
namespace Gat

/-! ## Identity and composite -/

/-- The variables `[var 0, …, var (n-1)]`. -/
def gmIds (n : Nat) : List Tm := (List.range n).map Tm.var

/-- The identity image of the `k`-th declaration: the symbol applied to its
argument variables. -/
def gmIdImg (k : Nat) : Decl → GmImg
  | .sort Δ => .sort ⟨k, gmIds Δ.length⟩
  | .op Δ _ => .op (.op k (gmIds Δ.length))
  | _ => .none

/-- **The identity morphism** of `P`; also the inclusion of `P` into any
extension `P ++ E`. -/
def gmIdM (P : Pres) : GmMorph :=
  (List.range P.length).map fun k => match P[k]? with
    | some D => gmIdImg k D
    | none => .none

/-- One image translated along `G`. -/
def gmCompImg (G : GmMorph) : GmImg → GmImg
  | .sort A => .sort (gmSrt G A)
  | .op t => .op (gmTm G t)
  | .none => .none

/-- **The composite** `G ∘ F`: the images of `F` translated along `G`. -/
def gmComp (G F : GmMorph) : GmMorph :=
  F.map (gmCompImg G)

theorem gmComp_sortImg {G F : GmMorph} {S : Nat} {A : Srt} (h : F[S]? = some (.sort A)) :
    gmSortImg (gmComp G F) S = gmSrt G A := by
  simp [gmSortImg, gmComp, gmCompImg, h]

theorem gmComp_opImg {G F : GmMorph} {f : Nat} {t : Tm} (h : F[f]? = some (.op t)) :
    gmOpImg (gmComp G F) f = gmTm G t := by
  simp [gmOpImg, gmComp, gmCompImg, h]

theorem gmImgKind_comp (G : GmMorph) (D : Decl) (I : GmImg) :
    gmImgKind D (gmCompImg G I) = gmImgKind D I := by
  cases D <;> cases I <;> rfl

/-- **A composite has the shape of its first morphism.** -/
theorem gmShape_comp (P : Pres) (G F : GmMorph) : gmShape P (gmComp G F) = gmShape P F := by
  unfold gmShape gmComp
  rw [List.length_map]
  congr 1
  congr 1
  funext k
  rw [List.getElem?_map]
  cases P[k]? <;> cases F[k]? <;> simp [gmImgKind_comp]

theorem gmIdM_get {P : Pres} {k : Nat} {D : Decl} (h : P[k]? = some D) :
    (gmIdM P)[k]? = some (gmIdImg k D) := by
  simp [gmIdM, List.getElem?_range (lt_of_getElem?_some h), h]

/-! ## Instantiation and translation -/

mutual
theorem gm_inst_inst (τ σ : List Tm) : ∀ v : Tm,
    gmInst τ (gmInst σ v) = gmInst (σ.map (gmInst τ)) v
  | .var i => by
    by_cases h : i < σ.length
    · simp only [gmInst_var]
      rw [gm_getD_map (gmInst τ) σ i h gmJunk gmJunk]
    · have h1 : σ.length ≤ i := Nat.le_of_not_lt h
      have h2 : (σ.map (gmInst τ)).length ≤ i := by simpa using h1
      simp only [gmInst_var]
      rw [gm_getD_out σ i h1, gm_getD_out _ i h2]
      simp [gmJunk]
  | .op g us => by
    simp only [gmInst_op]
    rw [gm_instL_inst τ σ us]
theorem gm_instL_inst (τ σ : List Tm) : ∀ us : List Tm,
    (us.map (gmInst σ)).map (gmInst τ) = us.map (gmInst (σ.map (gmInst τ)))
  | [] => rfl
  | u :: us => by
    simp only [List.map_cons, gm_inst_inst τ σ u, gm_instL_inst τ σ us]
end

mutual
theorem gm_inst_scoped {n : Nat} {τ : List Tm} (hτ : Tm.scopedL n τ = true) : ∀ v : Tm,
    (gmInst τ v).scoped n = true
  | .var i => by
    simp only [gmInst_var]
    by_cases h : i < τ.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact (Tm.scopedL_iff n τ).1 hτ _ (List.getElem_mem h)
    · rw [gm_getD_out τ i (Nat.le_of_not_lt h)]
      rfl
  | .op g us => by
    simp only [gmInst_op, Tm.scoped]
    exact gm_instL_scoped hτ us
theorem gm_instL_scoped {n : Nat} {τ : List Tm} (hτ : Tm.scopedL n τ = true) : ∀ us : List Tm,
    Tm.scopedL n (us.map (gmInst τ)) = true
  | [] => rfl
  | u :: us => by
    simp only [List.map_cons, Tm.scopedL, Bool.and_eq_true]
    exact ⟨gm_inst_scoped hτ u, gm_instL_scoped hτ us⟩
end

mutual
/-- Translation adds no variables. -/
theorem gm_tm_scoped (G : GmMorph) {n : Nat} : ∀ t : Tm, t.scoped n = true → (gmTm G t).scoped n = true
  | .var i, h => by simpa using h
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    simp only [gmTm_op]
    exact gm_inst_scoped (gm_tmL_scoped G ts h) _
theorem gm_tmL_scoped (G : GmMorph) {n : Nat} : ∀ ts : List Tm, Tm.scopedL n ts = true →
    Tm.scopedL n (ts.map (gmTm G)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [List.map_cons, Tm.scopedL, Bool.and_eq_true]
    exact ⟨gm_tm_scoped G t h.1, gm_tmL_scoped G ts h.2⟩
end

/-- Translation commutes with instantiation, for a term in scope. -/
theorem gm_tm_inst (G : GmMorph) {τ : List Tm} (u : Tm) (h : u.scoped τ.length = true) :
    gmTm G (gmInst τ u) = gmInst (τ.map (gmTm G)) (gmTm G u) := by
  have h' : (gmTm G u).scoped (τ.map (gmTm G)).length = true := by
    rw [List.length_map]; exact gm_tm_scoped G u h
  rw [gm_inst_eq_subst u h, gm_tm_subst G u h, gm_inst_eq_subst _ h']

/-! ## Composition on terms and sorts -/

mutual
/-- `t` fits `F`: every operation symbol of `t` has an operation image in `F`
whose variables are among its arguments. -/
def gmFits (F : GmMorph) : Tm → Bool
  | .var _ => true
  | .op f ts => (match F[f]? with
      | some (.op u) => u.scoped ts.length
      | _ => false) && gmFitsL F ts
/-- `gmFits` on a list. -/
def gmFitsL (F : GmMorph) : List Tm → Bool
  | [] => true
  | t :: ts => gmFits F t && gmFitsL F ts
end

mutual
/-- **Composition acts as the composite of the translations**, on fitting
terms. -/
theorem gm_comp_tm (G F : GmMorph) : ∀ t : Tm, gmFits F t = true →
    gmTm (gmComp G F) t = gmTm G (gmTm F t)
  | .var _, _ => rfl
  | .op f ts, h => by
    simp only [gmFits, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · next u hu =>
      have hsc : u.scoped (ts.map (gmTm F)).length = true := by rw [List.length_map]; exact h1
      have e1 : gmOpImg F f = u := by simp [gmOpImg, hu]
      simp only [gmTm_op, gmComp_opImg hu, e1]
      rw [gm_tm_inst G u hsc, gm_compL_tm G F ts h2, List.map_map]
      rfl
    · simp at h1
theorem gm_compL_tm (G F : GmMorph) : ∀ ts : List Tm, gmFitsL F ts = true →
    ts.map (gmTm (gmComp G F)) = ts.map (fun t => gmTm G (gmTm F t))
  | [], _ => rfl
  | t :: ts, h => by
    simp only [gmFitsL, Bool.and_eq_true] at h
    simp only [List.map_cons, gm_comp_tm G F t h.1, gm_compL_tm G F ts h.2]
end

/-- `A` fits `F`: its symbol has a sort image whose variables are among its
arguments, and its arguments fit. -/
def gmFitsSrt (F : GmMorph) (A : Srt) : Bool :=
  (match F[A.sym]? with
    | some (.sort B) => B.scoped A.args.length
    | _ => false) && gmFitsL F A.args

/-- Composition on fitting sorts. -/
theorem gm_comp_srt (G F : GmMorph) (A : Srt) (h : gmFitsSrt F A = true) :
    gmSrt (gmComp G F) A = gmSrt G (gmSrt F A) := by
  obtain ⟨S, as⟩ := A
  simp only [gmFitsSrt, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h1
  · next B hB =>
    have eF : gmSortImg F S = B := by simp [gmSortImg, hB]
    have hsc : ∀ b ∈ B.args, b.scoped (as.map (gmTm F)).length = true := by
      intro b hb
      rw [List.length_map]
      exact (Tm.scopedL_iff _ _).1 h1 b hb
    simp only [gmSrt, gmSrtInst, gmComp_sortImg hB, eF, gm_compL_tm G F as h2]
    rw [gm_instL_inst, List.map_map, List.map_map]
    congr 2
    apply congrArg
    apply List.map_congr_left
    intro b hb
    simp only [Function.comp]
    rw [gm_tm_inst G b (hsc b hb), List.map_map]
    rfl
  · simp at h1

/-- Composition on contexts whose sorts fit. -/
theorem gm_comp_ctx (G F : GmMorph) (Δ : Ctx) (h : Δ.all (gmFitsSrt F) = true) :
    gmCtx (gmComp G F) Δ = gmCtx G (gmCtx F Δ) := by
  simp only [gmCtx, List.map_map]
  apply List.map_congr_left
  intro A hA
  exact gm_comp_srt G F A (List.all_eq_true.1 h A hA)

/-! ## The identity -/

/-- The number of arguments of the operation symbol `f` of `P`. -/
def gmOpArity (P : Pres) (f : Nat) : Option Nat :=
  match P[f]? with
  | some (.op Δ _) => some Δ.length
  | _ => none

/-- The number of arguments of the sort symbol `S` of `P`. -/
def gmSortArity (P : Pres) (S : Nat) : Option Nat :=
  match P[S]? with
  | some (.sort Δ) => some Δ.length
  | _ => none

theorem gmOpArity_some {P : Pres} {f n : Nat} (h : gmOpArity P f = some n) :
    ∃ Δ B, P[f]? = some (.op Δ B) ∧ Δ.length = n := by
  unfold gmOpArity at h
  split at h
  · next Δ B hf => exact ⟨Δ, B, hf, Option.some.inj h⟩
  · cases h

theorem gmSortArity_some {P : Pres} {S n : Nat} (h : gmSortArity P S = some n) :
    ∃ Δ, P[S]? = some (.sort Δ) ∧ Δ.length = n := by
  unfold gmSortArity at h
  split at h
  · next Δ hS => exact ⟨Δ, hS, Option.some.inj h⟩
  · cases h

mutual
/-- `t` has the arities of `P`: every operation symbol is applied to as many
arguments as its declaration has. -/
def gmArity (P : Pres) : Tm → Bool
  | .var _ => true
  | .op f ts => (gmOpArity P f == some ts.length) && gmArityL P ts
/-- `gmArity` on a list. -/
def gmArityL (P : Pres) : List Tm → Bool
  | [] => true
  | t :: ts => gmArity P t && gmArityL P ts
end

theorem gm_ids_length (n : Nat) : (gmIds n).length = n := by simp [gmIds]

theorem gm_ids_inst (τ : List Tm) : (gmIds τ.length).map (gmInst τ) = τ := by
  apply List.ext_getElem
  · simp [gmIds]
  · intro j h1 h2
    simp [gmIds, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem gm_id_opImg {P : Pres} {f : Nat} {Δ : Ctx} {B : Srt} (h : P[f]? = some (.op Δ B)) :
    gmOpImg (gmIdM P) f = .op f (gmIds Δ.length) := by
  simp [gmOpImg, gmIdM_get h, gmIdImg]

theorem gm_id_sortImg {P : Pres} {S : Nat} {Δ : Ctx} (h : P[S]? = some (.sort Δ)) :
    gmSortImg (gmIdM P) S = ⟨S, gmIds Δ.length⟩ := by
  simp [gmSortImg, gmIdM_get h, gmIdImg]

mutual
/-- **The identity morphism acts as the identity** on terms with the arities
of `P`. -/
theorem gm_id_tm (P : Pres) : ∀ t : Tm, gmArity P t = true → gmTm (gmIdM P) t = t
  | .var _, _ => rfl
  | .op f ts, h => by
    simp only [gmArity, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨Δ, B, hf, hl0⟩ := gmOpArity_some h1
    have hl : Δ.length = (ts.map (gmTm (gmIdM P))).length := by rw [List.length_map, hl0]
    rw [gmTm_op, gm_id_opImg hf, gmInst_op, hl, gm_ids_inst, gm_idL_tm P ts h2]
theorem gm_idL_tm (P : Pres) : ∀ ts : List Tm, gmArityL P ts = true → ts.map (gmTm (gmIdM P)) = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [gmArityL, Bool.and_eq_true] at h
    simp only [List.map_cons, gm_id_tm P t h.1, gm_idL_tm P ts h.2]
end

/-- `A` has the arities of `P`. -/
def gmAritySrt (P : Pres) (A : Srt) : Bool :=
  (gmSortArity P A.sym == some A.args.length) && gmArityL P A.args

/-- The identity on sorts with the arities of `P`. -/
theorem gm_id_srt (P : Pres) (A : Srt) (h : gmAritySrt P A = true) : gmSrt (gmIdM P) A = A := by
  obtain ⟨S, as⟩ := A
  simp only [gmAritySrt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨Δ, hS, hl0⟩ := gmSortArity_some h1
  have hl : Δ.length = (as.map (gmTm (gmIdM P))).length := by rw [List.length_map, hl0]
  simp only [gmSrt, gmSrtInst, gm_id_sortImg hS]
  rw [hl, gm_ids_inst, gm_idL_tm P as h2]

mutual
/-- Terms with the arities of `P` fit the identity. -/
theorem gm_fits_id (P : Pres) : ∀ t : Tm, gmArity P t = true → gmFits (gmIdM P) t = true
  | .var _, _ => rfl
  | .op f ts, h => by
    simp only [gmArity, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨Δ, B, hf, hl⟩ := gmOpArity_some h1
    simp only [gmFits, gmIdM_get hf, gmIdImg, Bool.and_eq_true]
    refine ⟨?_, gm_fitsL_id P ts h2⟩
    simp only [Tm.scoped]
    apply (Tm.scopedL_iff _ _).2
    intro u hu
    simp only [gmIds, List.mem_map, List.mem_range] at hu
    obtain ⟨j, hj, rfl⟩ := hu
    simp only [Tm.scoped, decide_eq_true_eq]
    omega
theorem gm_fitsL_id (P : Pres) : ∀ ts : List Tm, gmArityL P ts = true → gmFitsL (gmIdM P) ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [gmArityL, Bool.and_eq_true] at h
    simp only [gmFitsL, gm_fits_id P t h.1, gm_fitsL_id P ts h.2, Bool.and_self]
end

/-! ## The category laws on terms -/

/-- Left identity: `id_Q ∘ F` acts as `F`. -/
theorem gm_comp_id_left (Q : Pres) (F : GmMorph) (t : Tm) (h1 : gmFits F t = true)
    (h2 : gmArity Q (gmTm F t) = true) : gmTm (gmComp (gmIdM Q) F) t = gmTm F t := by
  rw [gm_comp_tm _ _ t h1, gm_id_tm Q _ h2]

/-- Right identity: `G ∘ id_P` acts as `G`. -/
theorem gm_comp_id_right (P : Pres) (G : GmMorph) (t : Tm) (h : gmArity P t = true) :
    gmTm (gmComp G (gmIdM P)) t = gmTm G t := by
  rw [gm_comp_tm _ _ t (gm_fits_id P t h), gm_id_tm P t h]

/-- Associativity: both bracketings act as `H ∘ G ∘ F`. -/
theorem gm_comp_assoc (H G F : GmMorph) (t : Tm) (h1 : gmFits F t = true)
    (h2 : gmFits (gmComp G F) t = true) (h3 : gmFits G (gmTm F t) = true) :
    gmTm (gmComp H (gmComp G F)) t = gmTm (gmComp (gmComp H G) F) t := by
  rw [gm_comp_tm _ _ t h2, gm_comp_tm _ _ t h1, gm_comp_tm _ _ t h1, gm_comp_tm _ _ _ h3]

/-! ## Composites of well-formed morphisms -/

/-- The declarations of `P` fit `F`: symbols have images of the right kind
whose variables are among their arguments, and every term and sort of every
declaration fits. -/
def gmFitsPres (F : GmMorph) (P : Pres) : Bool :=
  (List.range P.length).all fun k => match P[k]? with
    | some (.sort Δ) => (match F[k]? with | some (.sort _) => true | _ => false) &&
        Δ.all (gmFitsSrt F)
    | some (.op Δ B) => (match F[k]? with | some (.op _) => true | _ => false) &&
        Δ.all (gmFitsSrt F) && gmFitsSrt F B
    | some (.ax Δ l r A) => Δ.all (gmFitsSrt F) && gmFits F l && gmFits F r && gmFitsSrt F A
    | some (.sortAx Δ A B) => Δ.all (gmFitsSrt F) && gmFitsSrt F A && gmFitsSrt F B
    | none => false

theorem gmObl_argsOK (F : GmMorph) (k : Nat) (D : Decl) : gmArgsOK (gmObl F k D) := by
  cases D <;> trivial

/-- The obligations of a composite are the translations of the obligations. -/
theorem gm_comp_obl {G F : GmMorph} {P : Pres} (h : gmFitsPres F P = true) {k : Nat} {D : Decl}
    (hk : P[k]? = some D) : gmObl (gmComp G F) k D = gmJ G (gmObl F k D) := by
  have hh := List.all_eq_true.1 h k (List.mem_range.2 (lt_of_getElem?_some hk))
  simp only [hk] at hh
  cases D with
  | sort Δ =>
    simp only [Bool.and_eq_true] at hh
    obtain ⟨h1, h2⟩ := hh
    split at h1
    · next A hA =>
      have eF : gmSortImg F k = A := by simp [gmSortImg, hA]
      simp only [gmObl, gmJ, gm_comp_ctx G F Δ h2, gmComp_sortImg hA, eF]
    · simp at h1
  | op Δ B =>
    simp only [Bool.and_eq_true] at hh
    obtain ⟨⟨h1, h2⟩, h3⟩ := hh
    split at h1
    · next t ht =>
      have eF : gmOpImg F k = t := by simp [gmOpImg, ht]
      simp only [gmObl, gmJ, gm_comp_ctx G F Δ h2, gmComp_opImg ht, eF, gm_comp_srt G F B h3]
    · simp at h1
  | ax Δ l r A =>
    simp only [Bool.and_eq_true] at hh
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
    simp only [gmObl, gmJ, gm_comp_ctx G F Δ h1, gm_comp_tm G F l h2, gm_comp_tm G F r h3,
      gm_comp_srt G F A h4]
  | sortAx Δ A B =>
    simp only [Bool.and_eq_true] at hh
    obtain ⟨⟨h1, h2⟩, h3⟩ := hh
    simp only [gmObl, gmJ, gm_comp_ctx G F Δ h1, gm_comp_srt G F A h2, gm_comp_srt G F B h3]

/-- **Composites of well-formed morphisms are well formed**, when the second is
checked and regular and the declarations of `P` fit the first. -/
theorem gmComp_WF {P Q R : Pres} {F G : GmMorph} {dsG : List Deriv} (hF : gmWF P Q F)
    (hc : gmCheck Q R G dsG = true) (hr : gmRegular Q dsG = true) (hQ : Q.scoped = true)
    (hR : R.scoped = true) (hfit : gmFitsPres F P = true) : gmWF P R (gmComp G F) := by
  refine ⟨(gmShape_comp P G F).trans hF.1, ?_⟩
  intro k D hk
  rw [gm_comp_obl hfit hk]
  exact gm_derivable hQ hR hc hr (gmObl_argsOK F k D) (hF.2 k D hk)

/-- **Migration is functorial** on fitting terms: the value of a term in the
migration along `G ∘ F` is its value in the migration along `F` of the
migration along `G`. -/
theorem gm_comp_ev {V : Type _} [Inhabited V] (G F : GmMorph) (M : Model V) (ρ : List V) (t : Tm)
    (h : gmFits F t = true) :
    (gmModel (gmComp G F) M).ev ρ t = (gmModel F (gmModel G M)).ev ρ t := by
  rw [gm_ev, gm_ev, gm_ev, gm_comp_tm G F t h]

/-! ## Obligation derivations for the identity and inclusions -/

/-- Derivations, built by the elaborator of `GatCore`, of the obligations of
`gmIdM P` as a morphism into `Q` (`Q = P`, or an extension `P ++ E`). -/
def gmInclD (Q P : Pres) : List Deriv :=
  (List.range P.length).map fun (k : Nat) => match P[k]? with
    | some (.sort Δ) => sortD Q Δ ⟨k, gmIds Δ.length⟩
    | some (.op Δ _) => tmD Q Δ (.op k (gmIds Δ.length))
    | some (.ax Δ _ _ _) => axD Q Δ k (gmIds Δ.length)
    | some (.sortAx Δ _ _) => axD Q Δ k (gmIds Δ.length)
    | none => default

end Gat
end TreeCalculus

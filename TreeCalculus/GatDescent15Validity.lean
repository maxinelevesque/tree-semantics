/-
Validity continuation for the frozen unary GAT descent fragment.

Word typing is proved from the actual `Derivable` rules. Each declaration
is checked against its strict prefix; no presentation validity is assumed.
Explicit recursive `Deriv` witnesses are also provided for word typing.

UNCOMPILED pending the parent's separately granted remote slot.
Not proved here: arbitrary dependent GAT validity or a classifying topos.
-/
import TreeCalculus.GatDescent15Gat

namespace TreeCalculus.Gat

theorem r15DescPres_sort (E : List (List (Fin 3) × List (Fin 3))) :
    (r15DescPres E)[0]? = some (.sort []) := rfl

theorem r15DescPres_op (E : List (List (Fin 3) × List (Fin 3))) (o : Fin 3) :
    (r15DescPres E)[o.val + 1]? = some (.op [r15DescSort] r15DescSort) := by
  obtain ⟨o, ho⟩ := o
  match o with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => omega

theorem r15DescSort_derivable {P : Pres} (hs : P[0]? = some (.sort []))
    {Γ : Ctx} (hΓ : Derivable P (.ctx Γ)) : Derivable P (.sort Γ r15DescSort) :=
  .sortSym hs (.argsNil hΓ)

theorem r15DescCtx_derivable {P : Pres} (hs : P[0]? = some (.sort [])) :
    Derivable P (.ctx [r15DescSort]) :=
  .teleCons (r15DescSort_derivable hs .teleNil) .teleNil

/-- Induction on the actual unary word, using operation/argument typing. -/
theorem r15DescWord_derivable {P : Pres} (hs : P[0]? = some (.sort []))
    (hop : ∀ o : Fin 3, P[o.val + 1]? = some (.op [r15DescSort] r15DescSort))
    (os : List (Fin 3)) : Derivable P (.tm [r15DescSort] (r15DescWordTm os) r15DescSort) := by
  have hΓ := r15DescCtx_derivable hs
  induction os with
  | nil => exact .var hΓ rfl
  | cons o os ih => exact .op (hop o) (.argsCons ih (.argsNil hΓ))

theorem r15DescWord_pres (E : List (List (Fin 3) × List (Fin 3))) (os : List (Fin 3)) :
    Derivable (r15DescPres E) (.tm [r15DescSort] (r15DescWordTm os) r15DescSort) :=
  r15DescWord_derivable (r15DescPres_sort E) (r15DescPres_op E) os

theorem r15DescPres_prefix_sort (E : List (List (Fin 3) × List (Fin 3)))
    {k : Nat} (hk : 0 < k) : ((r15DescPres E).take k)[0]? = some (.sort []) := by
  rw [List.getElem?_take_of_lt hk]
  rfl

theorem r15DescPres_prefix_op (E : List (List (Fin 3) × List (Fin 3)))
    {k : Nat} (hk : 4 ≤ k) (o : Fin 3) :
    ((r15DescPres E).take k)[o.val + 1]? = some (.op [r15DescSort] r15DescSort) := by
  rw [List.getElem?_take_of_lt (by have := o.isLt; omega)]
  exact r15DescPres_op E o

theorem r15DescOp_valid {P : Pres} (hs : P[0]? = some (.sort [])) :
    (Decl.op [r15DescSort] r15DescSort).WF P :=
  ⟨r15DescCtx_derivable hs, r15DescSort_derivable hs (r15DescCtx_derivable hs)⟩

theorem r15DescAx_valid {P : Pres} (hs : P[0]? = some (.sort []))
    (hop : ∀ o : Fin 3, P[o.val + 1]? = some (.op [r15DescSort] r15DescSort))
    (q : List (Fin 3) × List (Fin 3)) : (r15DescAx q).WF P :=
  ⟨r15DescCtx_derivable hs, r15DescSort_derivable hs (r15DescCtx_derivable hs),
    r15DescWord_derivable hs hop q.1, r15DescWord_derivable hs hop q.2⟩

/-- Every finite word-equational presentation is well formed over strict
prefixes. This closes the first literal residual from the frozen checkpoint. -/
theorem r15DescPres_WF (E : List (List (Fin 3) × List (Fin 3))) : (r15DescPres E).WF := by
  intro k D hk
  rcases k with _ | _ | _ | _ | k
  · simp only [r15DescPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    exact .teleNil
  · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    subst D
    exact r15DescOp_valid (r15DescPres_prefix_sort E (by omega))
  · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    subst D
    exact r15DescOp_valid (r15DescPres_prefix_sort E (by omega))
  · simp only [r15DescPres, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    subst D
    exact r15DescOp_valid (r15DescPres_prefix_sort E (by omega))
  · simp only [r15DescPres, List.getElem?_cons_succ] at hk
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk)
    exact r15DescAx_valid (r15DescPres_prefix_sort E (by omega))
      (r15DescPres_prefix_op E (by omega)) q

def r15DescCtxD : Deriv := .teleCons (.sortSym (.argsNil .teleNil)) .teleNil

def r15DescWordD : List (Fin 3) → Deriv
  | [] => .var r15DescCtxD
  | _ :: os => .op (.argsCons (r15DescWordD os) (.argsNil r15DescCtxD))

theorem r15DescCtxD_check {P : Pres} (hs : P[0]? = some (.sort [])) :
    check P (.ctx [r15DescSort]) r15DescCtxD = true := by
  simp [r15DescCtxD, r15DescSort, Judgement.ctx, check, hs]

theorem r15DescWordD_check {P : Pres} (hs : P[0]? = some (.sort []))
    (hop : ∀ o : Fin 3, P[o.val + 1]? = some (.op [r15DescSort] r15DescSort))
    (os : List (Fin 3)) :
    check P (.tm [r15DescSort] (r15DescWordTm os) r15DescSort) (r15DescWordD os) = true := by
  induction os with
  | nil => simp [r15DescWordD, r15DescWordTm, check, r15DescCtxD_check hs]
  | cons o os ih =>
    simpa [r15DescWordD, r15DescWordTm, check, hop o, Srt.subst,
      r15DescSort, Tm.substL] using And.intro ih (r15DescCtxD_check hs)

theorem r15DescWord_subst_id (os : List (Fin 3)) :
    (r15DescWordTm os).subst [.var 0] = r15DescWordTm os := by
  have h := gm_subst_ids (r15DescWordTm os) (r15DescWordTm_scoped os)
  simpa [gmIds] using h

/-- An equation declaration gives its own equation at the identity
substitution; this is the actual axiom rule, not a model-law assumption. -/
theorem r15DescAx_derivable {P : Pres} (hs : P[0]? = some (.sort []))
    {k : Nat} {q : List (Fin 3) × List (Fin 3)} (hq : P[k]? = some (r15DescAx q)) :
    Derivable P (.tmEq [r15DescSort] (r15DescWordTm q.1) (r15DescWordTm q.2) r15DescSort) := by
  have hΓ := r15DescCtx_derivable hs
  have hσ : Derivable P (.args [r15DescSort] [.var 0] [.var 0] [r15DescSort]) :=
    .argsCons (.var hΓ rfl) (.argsNil hΓ)
  have h := Derivable.ax hq hσ
  simpa only [r15DescAx, r15DescWord_subst_id, Srt.subst, r15DescSort, Tm.substL] using h

theorem r15DescAx_pres (E : List (List (Fin 3) × List (Fin 3)))
    {q : List (Fin 3) × List (Fin 3)} (hq : q ∈ E) :
    Derivable (r15DescPres E)
      (.tmEq [r15DescSort] (r15DescWordTm q.1) (r15DescWordTm q.2) r15DescSort) := by
  have hm : r15DescAx q ∈ r15DescPres E := by
    simp only [r15DescPres, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.2 ⟨q, hq, rfl⟩))))
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
  exact r15DescAx_derivable (r15DescPres_sort E) hk

def r15DescAxD (k : Nat) : Deriv :=
  .ax k [.var 0] (.argsCons (.var r15DescCtxD) (.argsNil r15DescCtxD))

theorem r15DescAxD_check {P : Pres} (hs : P[0]? = some (.sort []))
    {k : Nat} {q : List (Fin 3) × List (Fin 3)} (hq : P[k]? = some (r15DescAx q)) :
    check P (.tmEq [r15DescSort] (r15DescWordTm q.1) (r15DescWordTm q.2) r15DescSort)
      (r15DescAxD k) = true := by
  simp [r15DescAxD, check, hq, r15DescAx, r15DescWord_subst_id,
    Srt.subst, r15DescSort, Tm.substL]
  exact r15DescCtxD_check hs

end TreeCalculus.Gat

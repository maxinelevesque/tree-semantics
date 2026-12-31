/-
# Finite schema predicate degrees with the actual normal-case multipliers

**rpu14DegreePred_an** bounds the actual compiled predicate analysis using
the fixed equality and decoder signatures. **rpu14DegreePred_all_size**
and **rpu14DegreePred_any_size** derive size degree zero for the generated
finite conjunction/disjunction lists from their literal terminal predicates.
This is a syntactic analysis fact, not an inference from Boolean semantics.

Not proved here. The complete checker and assembled interpreter exponent
still require their actual table signatures and clock recurrence.
-/
import TreeCalculus.ReflPolyUniformDegreeTerm
import TreeCalculus.ReflPolyUniformCertSchema

namespace TreeCalculus
namespace Tree

def rpu14DegreePred (E D : RptSig) : Rpu14CertPred → Nat × Nat
  | .equal a b =>
      (max (max (rpu14DegreeTerm D a).1 (rpu14DegreeTerm D b).1)
        (E.st.deg * max (rpu14DegreeTerm D a).2 (rpu14DegreeTerm D b).2),
       E.sz.deg * max (rpu14DegreeTerm D a).2 (rpu14DegreeTerm D b).2)
  | .conj p q =>
      (max (rpu14DegreePred E D p).1 ((rpu14DegreePred E D q).1 * max 1 (rpu14DegreePred E D p).2),
       (rpu14DegreePred E D q).2 * max 1 (rpu14DegreePred E D p).2)
  | .disj p q => (max (rpu14DegreePred E D p).1 (rpu14DegreePred E D q).1,
      (rpu14DegreePred E D q).2)
  | .neg p => ((rpu14DegreePred E D p).1, 0)

theorem rpu14DegreePred_an {sigs : List RptSig} {eqIndex decodeIndex : Nat} {E D : RptSig}
    (he : sigs[eqIndex]? = some E) (hd : sigs[decodeIndex]? = some D) (p : Rpu14CertPred) :
    ∀ {Γ i}, Γ[i]? = some .nrm →
      rpu14DegreeNormal sigs Γ (p.code eqIndex decodeIndex i)
        (rpu14DegreePred E D p).1 (rpu14DegreePred E D p).2 := by
  induction p with
  | equal a b =>
    intro Γ i hi
    simpa [Rpu14CertPred.code, rpu14DegreePred] using
      rpu14DegreeNormal_call he
        (rpu14DegreeNormal_fork (rpu14DegreeTerm_an hd a hi) (rpu14DegreeTerm_an hd b hi))
        (rpu14DegreeNormal_leaf sigs Γ)
  | conj p q ihp ihq =>
    intro Γ i hi
    have hq := ihq (Γ := .nrm :: Γ) (i := i + 1) (by simpa using hi)
    simpa [Rpu14CertPred.code, rpu14DegreePred] using
      rpu14DegreeNormal_case (ihp hi) (rpu14DegreeNormal_leaf sigs Γ) hq
        (rpu14DegreeNormal_leaf sigs (.nrm :: .nrm :: Γ))
  | disj p q ihp ihq =>
    intro Γ i hi
    simpa [Rpu14CertPred.code, rpu14DegreePred] using
      rpu14DegreeNormal_case (ihp hi) (ihq hi)
        (rpu14DegreeNormal_stem (rpu14DegreeNormal_leaf sigs (.nrm :: Γ)))
        (rpu14DegreeNormal_leaf sigs (.nrm :: .nrm :: Γ))
  | neg p ih =>
    intro Γ i hi
    simpa [Rpu14CertPred.code, rpu14DegreePred] using
      rpu14DegreeNormal_case (ih hi)
        (rpu14DegreeNormal_stem (rpu14DegreeNormal_leaf sigs Γ))
        (rpu14DegreeNormal_leaf sigs (.nrm :: Γ))
        (rpu14DegreeNormal_leaf sigs (.nrm :: .nrm :: Γ))

theorem rpu14DegreePred_all_size (E D : RptSig) (ps : List Rpu14CertPred) :
    (rpu14DegreePred E D (rpu14PredAll ps)).2 = 0 := by
  induction ps with
  | nil => simp [rpu14PredAll, rpu14DegreePred, rpu14DegreeTerm]
  | cons p ps ih => simp [rpu14PredAll, rpu14DegreePred, ih]

theorem rpu14DegreePred_any_size (E D : RptSig) (ps : List Rpu14CertPred) :
    (rpu14DegreePred E D (rpu14PredAny ps)).2 = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact ih

theorem rpu14DegreePred_schemas_size (E D : RptSig) (rules : List Rpu14Schema) :
    (rpu14DegreePred E D (rpu14Schemas_pred rules)).2 = 0 := by
  exact rpu14DegreePred_any_size E D _

end Tree
end TreeCalculus

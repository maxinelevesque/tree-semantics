/-
# Literal degree bounds for certificate field expressions

**rpu14DegreeTerm** computes finite step/size degree bounds from the fixed
decoder signature. **rpu14DegreeTerm_an** proves these bounds for actual
compiled field expressions in every normal environment. Literal tree size
affects constants but never these degrees; projections retain the normal
case size multiplier `max 1 Z`.

Not proved here. Predicate degrees, fixed-schema checker assembly and the
complete interpreter exponent are separate. No semantic Boolean-size
shortcut or resource-admission premise is used here.
-/
import TreeCalculus.ReflPolyUniformDegreeBase

namespace TreeCalculus
namespace Tree

theorem rpu14DegreeNormal_proj {sigs Γ e T Z} (h : rpu14DegreeNormal sigs Γ e T Z) (m : RptMode) :
    rpu14DegreeNormal sigs Γ (rptDesc m e) T (max 1 Z) := by
  cases m with
  | keep => exact rpu14DegreeNormal_weaken h (Nat.le_refl _) (by omega)
  | fst =>
    have hp := rpu14DegreeNormal_case h (rpu14DegreeNormal_leaf sigs Γ)
      (rpu14DegreeNormal_var (i := 0) rfl) (rpu14DegreeNormal_var (i := 1) rfl)
    simpa [rptDesc] using hp
  | snd =>
    have hp := rpu14DegreeNormal_case h (rpu14DegreeNormal_leaf sigs Γ)
      (rpu14DegreeNormal_var (i := 0) rfl) (rpu14DegreeNormal_var (i := 0) rfl)
    simpa [rptDesc] using hp

def rpu14DegreeTerm (D : RptSig) : Rpu14CertTerm → Nat × Nat
  | .input => (0, 1)
  | .literal _ => (0, 0)
  | .stem e => rpu14DegreeTerm D e
  | .fork a b => (max (rpu14DegreeTerm D a).1 (rpu14DegreeTerm D b).1,
      max (rpu14DegreeTerm D a).2 (rpu14DegreeTerm D b).2)
  | .proj _ e => ((rpu14DegreeTerm D e).1, max 1 (rpu14DegreeTerm D e).2)
  | .decode e => (max (rpu14DegreeTerm D e).1 (D.st.deg * (rpu14DegreeTerm D e).2),
      D.sz.deg * (rpu14DegreeTerm D e).2)

theorem rpu14DegreeTerm_an {sigs : List RptSig} {decodeIndex : Nat} {D : RptSig}
    (hd : sigs[decodeIndex]? = some D) (e : Rpu14CertTerm) :
    ∀ {Γ i}, Γ[i]? = some .nrm →
      rpu14DegreeNormal sigs Γ (e.code decodeIndex i)
        (rpu14DegreeTerm D e).1 (rpu14DegreeTerm D e).2 := by
  induction e with
  | input => intro Γ i hi; exact rpu14DegreeNormal_var hi
  | literal t => intro Γ i _; exact rpu14DegreeNormal_literal sigs Γ t
  | stem e ih => intro Γ i hi; exact rpu14DegreeNormal_stem (ih hi)
  | fork a b iha ihb =>
    intro Γ i hi
    exact rpu14DegreeNormal_fork (iha hi) (ihb hi)
  | proj m e ih => intro Γ i hi; exact rpu14DegreeNormal_proj (ih hi) m
  | decode e ih =>
    intro Γ i hi
    simpa [Rpu14CertTerm.code, rpu14DegreeTerm] using
      rpu14DegreeNormal_call hd (ih hi) (rpu14DegreeNormal_leaf sigs Γ)

end Tree
end TreeCalculus

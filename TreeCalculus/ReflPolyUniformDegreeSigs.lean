/-
# Actual fixed component signatures survive interpreter assembly

**rpu14DegreeLookup_append** preserves every earlier actual signature,
without assuming a safe coefficient one. **rpu14DegreeCert_analysis**
extracts the actual finite-schema checker signature from its accepted
literal table; **rpu14DegreeCert_fixed** retains its equality/decoder entries.

Not proved here. These lookup facts do not yet derive the final interpreter
degree bound. Its conservative normal-case size multipliers must still be
composed with the actual variable-coefficient clock degrees.
-/
import TreeCalculus.ReflPolyUniformDegreePred
import TreeCalculus.ReflPolyUniformDegreeClockSeed
import TreeCalculus.ReflPolyUniformCertUComponents

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def rpu14DegreeZeroSig : RptSig := ⟨.c 0, .c 0, 0⟩
def rpu14DegreeEqSig : RptSig := (rpu14CertBaseSigs[7]?).getD rpu14DegreeZeroSig
def rpu14DegreeDecodeSig : RptSig := (rpu14CertBaseSigs[15]?).getD rpu14DegreeZeroSig
def rpu14DegreeBackendSig : RptSig := (rpu14FullSigs[9]?).getD rpu14DegreeZeroSig

theorem rpu14DegreeFixed_indices :
    rpu14CertBaseSigs[7]? = some rpu14DegreeEqSig ∧
      rpu14CertBaseSigs[15]? = some rpu14DegreeDecodeSig ∧
        rpu14FullSigs[9]? = some rpu14DegreeBackendSig := by
  decide +kernel

theorem rpu14DegreeLookup_lt {α : Type} {sigs : List α} {f : Nat} {σ : α}
    (hf : sigs[f]? = some σ) : f < sigs.length := by
  apply Nat.lt_of_not_le
  intro hle
  rw [List.getElem?_eq_none hle] at hf
  cases hf

theorem rpu14DegreeLookup_append {defs more : List RptDef} {sigs out : List RptSig} {f : Nat} {σ : RptSig}
    (hc : rptCheck defs = some sigs) (hf : sigs[f]? = some σ)
    (hfull : rptCheck (defs ++ more) = some out) : out[f]? = some σ := by
  have he := rpc14MachineCheck_append_eq defs more []
  change rptCheck (defs ++ more) = (rptCheck defs).bind (fun s => rptCheckAux s more) at he
  rw [hc, hfull] at he
  have ha : rptCheckAux sigs more = some out := by simpa using he.symm
  obtain ⟨rest, hout, _⟩ := rptCheckAux_spec more sigs out ha
  rw [hout, List.getElem?_append_left (rpu14DegreeLookup_lt hf)]
  exact hf

theorem rpu14DegreeLookup_extends {base full : List RptDef} {sigs out : List RptSig} {f : Nat} {σ : RptSig}
    (he : rpc14MachineExtends base full) (hb : rptCheck base = some sigs)
    (hf : sigs[f]? = some σ) (hc : rptCheck full = some out) : out[f]? = some σ := by
  obtain ⟨more, rfl⟩ := he
  exact rpu14DegreeLookup_append hb hf hc

def rpu14DegreeCertSigs (rules : List Rpu14Schema) : List RptSig :=
  (rptCheck (rpu14CertDefs (rpu14Schemas_pred rules))).getD []

def rpu14DegreeCheckerSig (rules : List Rpu14Schema) : RptSig :=
  ((rpu14DegreeCertSigs rules)[18]?).getD rpu14DegreeZeroSig

theorem rpu14DegreeCert_analysis (rules : List Rpu14Schema) :
    rptCheck (rpu14CertDefs (rpu14Schemas_pred rules)) = some (rpu14DegreeCertSigs rules) ∧
      (rpu14DegreeCertSigs rules)[18]? = some (rpu14DegreeCheckerSig rules) := by
  obtain ⟨sigs, σ, hc, hf, _⟩ := rpu14CertAll_checked (rpu14Schemas_pred rules)
  have hs : rpu14DegreeCertSigs rules = sigs := by
    simp only [rpu14DegreeCertSigs, hc, Option.getD_some]
  rw [hs]
  constructor
  · exact hc
  · simp only [rpu14DegreeCheckerSig, hs, hf, Option.getD_some]

theorem rpu14DegreeCert_fixed (rules : List Rpu14Schema) :
    (rpu14DegreeCertSigs rules)[7]? = some rpu14DegreeEqSig ∧
      (rpu14DegreeCertSigs rules)[15]? = some rpu14DegreeDecodeSig := by
  have hc := (rpu14DegreeCert_analysis rules).1
  constructor
  · exact rpu14DegreeLookup_append rpu14CertBase_checked rpu14DegreeFixed_indices.1 hc
  · exact rpu14DegreeLookup_append rpu14CertBase_checked rpu14DegreeFixed_indices.2.1 hc

end Tree
end TreeCalculus

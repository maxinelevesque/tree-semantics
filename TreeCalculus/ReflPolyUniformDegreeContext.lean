/-
# The actual assembled core supplies every degree-analysis interface

**rpu14DegreeUContext** records actual table lookups for the clock, fixed
backend, equality, decoder and finite-schema checker. **rpu14DegreeUCore**
constructs this interface from the literal accepted assembled core, with
clock degrees `d+1`; no component signature or uniform bound is assumed.

Not proved here. The final frontend analysis and the closed linear bound
on the actual interpreter exponent are composed separately.
-/
import TreeCalculus.ReflPolyUniformDegreeSigs

namespace TreeCalculus
namespace Tree

def rpu14DegreeUContext (sigs : List RptSig) (rules : List Rpu14Schema) (d : Nat) : Prop :=
  ∃ σc, sigs[rpu14ClockEntry d]? = some σc ∧ σc.st.deg = d + 1 ∧ σc.sz.deg = d + 1 ∧
    sigs[rpu14UBase d + 7]? = some rpu14DegreeEqSig ∧
    sigs[rpu14UBase d + 15]? = some rpu14DegreeDecodeSig ∧
    sigs[rpu14UBase d + 18]? = some (rpu14DegreeCheckerSig rules) ∧
    sigs[9]? = some rpu14DegreeBackendSig

theorem rpu14DegreeUCore (rules : List Rpu14Schema) (d : Nat) :
    ∃ sigs, rptCheck (rpu14UCore rules d) = some sigs ∧ rpu14DegreeUContext sigs rules d := by
  obtain ⟨cs, σc, hc, hf, _hσc, hct, hcz⟩ := rpu14DegreeClock_exact d
  have hlen : cs.length = (rpu14ClockDefs d).length := (rptCheck_spec hc).1
  have hcert := (rpu14DegreeCert_analysis rules).1
  have heq := (rpu14DegreeCert_fixed rules).1
  have hdec := (rpu14DegreeCert_fixed rules).2
  have hver := (rpu14DegreeCert_analysis rules).2
  have hb := rpu14DegreeLookup_extends (rpu14UClock_extend d) rpu14Full_checked
    rpu14DegreeFixed_indices.2.2 hc
  refine ⟨cs ++ rpu14DegreeCertSigs rules, rpu14Reloc_checked hc hcert, σc, ?_, hct, hcz, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (rpu14DegreeLookup_lt hf)]
    exact hf
  · change (cs ++ rpu14DegreeCertSigs rules)[(rpu14ClockDefs d).length + 7]? = _
    rw [← hlen]
    exact (rpu14Reloc_get cs (rpu14DegreeCertSigs rules) 7).trans heq
  · change (cs ++ rpu14DegreeCertSigs rules)[(rpu14ClockDefs d).length + 15]? = _
    rw [← hlen]
    exact (rpu14Reloc_get cs (rpu14DegreeCertSigs rules) 15).trans hdec
  · change (cs ++ rpu14DegreeCertSigs rules)[(rpu14ClockDefs d).length + 18]? = _
    rw [← hlen]
    exact (rpu14Reloc_get cs (rpu14DegreeCertSigs rules) 18).trans hver
  · rw [List.getElem?_append_left (rpu14DegreeLookup_lt hb)]
    exact hb

end Tree
end TreeCalculus

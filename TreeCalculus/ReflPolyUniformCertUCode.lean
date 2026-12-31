/-
# The actual fixed certificate-checking, clocked all-rule U_d program

**`rpu14U_checked`** accepts one literal original program containing the
complete finite schema checker, exact root binding, variable unary clock
constructor and all-rule interpreter. **`rpu14U_runtime`** derives its actual
compiled rule bound on every input from that assembled program's signature.
The whole normal input includes the source, compiled entry, certificate and
unary allowance; invalid branches return leaf inside this same program.

Not proved here. Exact valid-input output and invalid-root default behavior
must be proved operationally next. The current concrete resource theory
admits two source tables; all-source canonical admission and the full fresh
hierarchy remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertNormal
import TreeCalculus.ReflPolyUniformCertVerticalCertificates

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14UBase (d : Nat) : Nat := (rpu14ClockDefs d).length

def rpu14UCore (rules : List Rpu14Schema) (d : Nat) : List RptDef :=
  rpu14ClockDefs d++rpu14RelocDefs (rpu14UBase d) (rpu14CertDefs (rpu14Schemas_pred rules))

def rpu14UField (j : Nat) : Rpu14CertTerm := rpu14FrameTermAt j .input

def rpu14UClaimTerm (d : Nat) : Rpu14CertTerm :=
  .fork (.literal (num 35)) (.fork (rpu14FrameTerm [rpu14UField 1,rpu14UField 2,
    .literal (num d),rpu14UField 3,rpu14UField 4]) (.literal (stem leaf)))

def rpu14URootPred (d : Nat) : Rpu14CertPred :=
  rpu14PredAll [
    .equal .input (rpu14FrameTerm ((List.range 6).map rpu14UField)),
    rpu14CertIsNode (rpu14UField 0),
    .equal (rpu14CertConclusionTerm (rpu14UField 0)) (rpu14UClaimTerm d)]

def rpu14UCheckFO (d i : Nat) : FO :=
  .call (rpu14UBase d+18) (.fork ((rpu14UField 0).code (rpu14UBase d+15) i) .leaf)

def rpu14UClockFO (d i : Nat) : FO :=
  .call (rpu14ClockEntry d) (.fork
    (.fork (.var i) ((rpu14UField 3).code (rpu14UBase d+15) i)) .leaf)

def rpu14UBackendFO (d i : Nat) : FO :=
  .call 9 (.fork (.fork (rpu14UClockFO d i) (.fork (rpu14UClockFO d i)
    (.fork ((rpu14UField 4).code (rpu14UBase d+15) i)
      (.fork ((rpu14UField 5).code (rpu14UBase d+15) i) .leaf)))) .leaf)

def rpu14UBodyAt (d i : Nat) : FO :=
  .case (rpu14UCheckFO d i) .leaf
    (.case ((rpu14URootPred d).code (rpu14UBase d+7) (rpu14UBase d+15) (i+1)) .leaf
      (rpu14UBackendFO d (i+2)) .leaf) .leaf

def rpu14UDefs (rules : List Rpu14Schema) (d : Nat) : List RptDef :=
  rpu14UCore rules d++[.plain (rpu14UBodyAt d 1)]

def rpu14UEntry (rules : List Rpu14Schema) (d : Nat) : Nat := (rpu14UCore rules d).length

def rpu14UTree (rules : List Rpu14Schema) (d : Nat) : Tree :=
  fxEntry (rptProg (rpu14UDefs rules d)) (rpu14UEntry rules d)

theorem rpu14UCore_checked (rules : List Rpu14Schema) (d : Nat) : ∃ sigs,
    rptCheck (rpu14UCore rules d)=some sigs := by
  obtain ⟨csigs,σ,hc,hσ,hzero⟩ := rpu14CertAll_checked (rpu14Schemas_pred rules)
  exact ⟨_,rpu14Reloc_checked (rpu14Clock_checked d).1 hc⟩

theorem rpu14UBase_lower (d : Nat) : 14≤rpu14UBase d := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    simp only [rpu14UBase,rpu14ClockDefs,rpc14MachineClockMore,List.length_append,List.length_cons,List.length_nil] at *
    omega

theorem rpu14UCore_length (rules : List Rpu14Schema) (d : Nat) :
    (rpu14UCore rules d).length=rpu14UBase d+19 := by
  simp only [rpu14UCore,List.length_append,rpu14RelocDefs,List.length_map]
  rfl

theorem rpu14UClock_normal {sigs : List RptSig} {Γ : List RptK} {d i : Nat} {σc σd : RptSig}
    (hclock : sigs[rpu14ClockEntry d]?=some σc) (hdecode : sigs[rpu14UBase d+15]?=some σd)
    (hi : Γ[i]?=some .nrm) : rpu14Normal sigs Γ (rpu14UClockFO d i) :=
  rpu14Normal_call hclock (rpu14Normal_fork (rpu14Normal_var hi)
    (rpu14CertTerm_an hdecode (rpu14UField 3) hi)) (rpu14Normal_leaf _ _)

theorem rpu14UBackend_normal {sigs : List RptSig} {Γ : List RptK} {d i : Nat} {σb σc σd : RptSig}
    (hbackend : sigs[9]?=some σb) (hclock : sigs[rpu14ClockEntry d]?=some σc)
    (hdecode : sigs[rpu14UBase d+15]?=some σd) (hi : Γ[i]?=some .nrm) :
    rpu14Normal sigs Γ (rpu14UBackendFO d i) := by
  have hc := rpu14UClock_normal hclock hdecode hi
  have hf := rpu14CertTerm_an hdecode (rpu14UField 4) hi
  have hx := rpu14CertTerm_an hdecode (rpu14UField 5) hi
  exact rpu14Normal_call hbackend
    (rpu14Normal_fork hc (rpu14Normal_fork hc
      (rpu14Normal_fork hf (rpu14Normal_fork hx (rpu14Normal_leaf _ _))))) (rpu14Normal_leaf _ _)

theorem rpu14UBody_normal {sigs : List RptSig} {Γ : List RptK} {d i : Nat}
    {σb σc σe σd σv : RptSig} (hbackend : sigs[9]?=some σb)
    (hclock : sigs[rpu14ClockEntry d]?=some σc) (heq : sigs[rpu14UBase d+7]?=some σe)
    (hdecode : sigs[rpu14UBase d+15]?=some σd) (hcheck : sigs[rpu14UBase d+18]?=some σv)
    (hi : Γ[i]?=some .nrm) : rpu14Normal sigs Γ (rpu14UBodyAt d i) := by
  have hi1 : (.nrm::Γ)[i+1]?=some .nrm := by simpa using hi
  have hi2 : (.nrm::.nrm::Γ)[i+2]?=some .nrm := by simpa using hi
  have hv := rpu14Normal_call hcheck (rpu14CertTerm_an hdecode (rpu14UField 0) hi) (rpu14Normal_leaf _ _)
  have hp := rpu14CertPred_an heq hdecode (rpu14URootPred d) hi1
  have hb := rpu14UBackend_normal hbackend hclock hdecode hi2
  exact rpu14Normal_case hv (rpu14Normal_leaf _ _)
    (rpu14Normal_case hp (rpu14Normal_leaf _ _) hb (rpu14Normal_leaf _ _)) (rpu14Normal_leaf _ _)

theorem rpu14U_checked (rules : List Rpu14Schema) (d : Nat) : ∃ sigs σ,
    rptCheck (rpu14UDefs rules d)=some sigs ∧ sigs[rpu14UEntry rules d]?=some σ ∧ σ.c=0 := by
  obtain ⟨sigs,hcore⟩ := rpu14UCore_checked rules d
  have hlen := (rptCheck_spec hcore).1
  rw [rpu14UCore_length] at hlen
  have hbase := rpu14UBase_lower d
  have known : ∀ i, i<rpu14UBase d+19 → ∃ σ, sigs[i]?=some σ := by
    intro i hi
    have hh : i<sigs.length := by omega
    exact ⟨sigs[i],List.getElem?_eq_getElem hh⟩
  obtain ⟨σb,hb⟩ := known 9 (by omega)
  obtain ⟨σc,hc⟩ := known (rpu14ClockEntry d) (by unfold rpu14ClockEntry;change (rpu14UBase d)-1<_ ;omega)
  obtain ⟨σe,he⟩ := known (rpu14UBase d+7) (by omega)
  obtain ⟨σd,hd⟩ := known (rpu14UBase d+15) (by omega)
  obtain ⟨σv,hv⟩ := known (rpu14UBase d+18) (by omega)
  have hbody := rpu14UBody_normal hb hc he hd hv (Γ:=[.sf,.nrm,.no]) (i:=1) rfl
  obtain ⟨σ,hσ,hzero⟩ := rpu14Normal_sig hbody
  have hwhole := rptCheckAux_append (rpu14UCore rules d) (.plain (rpu14UBodyAt d 1)) [] sigs σ hcore hσ
  refine ⟨sigs++[σ],σ,hwhole,?_,hzero⟩
  change (sigs++[σ])[(rpu14UCore rules d).length]?=some σ
  have hlen' := (rptCheck_spec hcore).1
  rw [←hlen']
  simpa only [Nat.add_zero,List.getElem?_cons_zero] using rpu14Reloc_get sigs [σ] 0

def rpu14USigs (rules : List Rpu14Schema) (d : Nat) : List RptSig :=
  (rptCheck (rpu14UDefs rules d)).getD []
def rpu14USig (rules : List Rpu14Schema) (d : Nat) : RptSig :=
  ((rpu14USigs rules d)[rpu14UEntry rules d]?).getD ⟨.c 0,.c 0,0⟩
def rpu14Uq (rules : List Rpu14Schema) (d : Nat) : Nat := (rpu14USig rules d).st.deg
def rpu14UC (rules : List Rpu14Schema) (d : Nat) : Nat :=
  rptW (rptProg (rpu14UDefs rules d))*(rpu14USig rules d).st.coef

theorem rpu14U_analysis (rules : List Rpu14Schema) (d : Nat) :
    rptCheck (rpu14UDefs rules d)=some (rpu14USigs rules d) ∧
      (rpu14USigs rules d)[rpu14UEntry rules d]?=some (rpu14USig rules d) := by
  obtain ⟨sigs,σ,hc,hσ,hzero⟩ := rpu14U_checked rules d
  have hs : rpu14USigs rules d=sigs := by simp only [rpu14USigs,hc,Option.getD_some]
  rw [hs]
  simp only [rpu14USig,hs,hσ,Option.getD_some]
  exact ⟨hc,True.intro⟩

theorem rpu14U_runtime (rules : List Rpu14Schema) (d : Nat) (n s : Tree) : ∃ r m,
    EvalC (rpu14UTree rules d) (fork n s) r m ∧ m≤rpu14UC rules d*(n.size+1)^(rpu14Uq rules d)+18 :=
  rpt_poly_deg (rpu14U_analysis rules d).1 (rpu14U_analysis rules d).2 n s

end Tree
end TreeCalculus

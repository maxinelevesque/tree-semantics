/-
# Accepted fixed traversal for every finite certificate grammar

**`rpu14CertAll_checked`** proves that the complete equality/decoder/local
constraint/traversal program is accepted by the original source checker.
**`rpu14CertAll_eval`** and **`rpu14CertAll_cost`** give its exact actual
compiled output and a charged polynomial rule bound on every tree, using
its literal table and compiled-code constant.

Not proved here. The concrete resource grammar still must prove that its
accepted roots are precisely the valid source-only descriptors.
-/
import TreeCalculus.ReflPolyUniformCertAll

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14CertBase_indices : ∃ σe σd,
    rpu14CertBaseSigs[7]?=some σe ∧ rpu14CertBaseSigs[15]?=some σd := by
  refine ⟨(rpu14CertBaseSigs[7]?).getD ⟨.c 0,.c 0,0⟩,
    (rpu14CertBaseSigs[15]?).getD ⟨.c 0,.c 0,0⟩,?_,?_⟩ <;> decide +kernel

theorem rpu14CertBase_length : rpu14CertBaseSigs.length=16 := by decide +kernel

theorem rpu14CertHandler_sig (pred : Rpu14CertPred) : ∃ σ,
    rptDefSig rpu14CertBaseSigs (.plain (rpu14CertHandler pred))=some σ ∧ σ.c=0 := by
  obtain ⟨σe,σd,he,hd⟩ := rpu14CertBase_indices
  obtain ⟨st,sz,hp⟩ := rpu14CertPred_an he hd pred
    (Γ:=[.sf,.sf,.nrm,.no]) (i:=2) rfl
  let sb : RptPoly := .add (.add (.add (.add (.c 1) (.c 1)) (.c 1)) st) (.c 1)
  let zb : RptPoly := .add (.add (.add (.c 1) sz) (.c 1)) (rptMulC 0 (.c 0))
  refine ⟨⟨.add sb (.c 2),.add zb (rptMulC 0 (.add .x (.c 1))),0⟩,?_,rfl⟩
  simp [rptDefSig,rpu14CertHandler,rptAn,hp,rptM,rptSplit,rptVMax,rptVAdd,rptVSmul,
    rptUnit,rptZero,sb,zb]

theorem rpu14CertAll_checked (pred : Rpu14CertPred) : ∃ sigs σ,
    rptCheck (rpu14CertDefs pred)=some sigs ∧ sigs[18]?=some σ ∧ σ.c=0 := by
  obtain ⟨σh,hh,hc⟩ := rpu14CertHandler_sig pred
  let htab := rpu14CertBaseSigs++[σh]
  have hlookup : htab[16]?=some σh := by
    change (rpu14CertBaseSigs++[σh])[16]?=some σh
    rw [←rpu14CertBase_length]
    simpa only [Nat.add_zero,List.getElem?_cons_zero] using rpu14Reloc_get rpu14CertBaseSigs [σh] 0
  let σf : RptSig := ⟨.mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldT σh σh σh),
    .mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldZ σh σh σh),1⟩
  have hf : rptDefSig htab (.fold 16 16 16 .keep .keep .keep)=some σf := by
    simp only [rptDefSig,hlookup,hc,show (0:Nat)≤1 from Nat.zero_le _,and_self,ite_true]
    rfl
  let ftab := htab++[σf]
  have hfl : ftab[17]?=some σf := by
    have hl : htab.length=17 := by
      simp only [htab,List.length_append,List.length_singleton,rpu14CertBase_length]
    change (htab++[σf])[17]?=some σf
    rw [←hl]
    simpa only [Nat.add_zero,List.getElem?_cons_zero] using rpu14Reloc_get htab [σf] 0
  have he : ∃ st sz, rptAn ftab [.sf,.nrm,.no] rpu14CertEntryFO=some (st,sz,[]) := by
    let sn : RptPoly := .add (.add (.c 1) (.c 1)) (.c 1)
    let zn : RptPoly := .add (.add .x .x) (.c 1)
    let ss : RptPoly := .add (.c 1) (.c 1)
    refine ⟨.add (.add (.add sn ss) (.c 2)) (.comp σf.st zn),
      .add (.comp σf.sz zn) (rptMulC σf.c ss),?_⟩
    simp [rpu14CertEntryFO,rptAn,hfl,rptVAdd,rptZero,rptVSmul,sn,zn,ss]
  obtain ⟨st,sz,he⟩ := he
  let σ : RptSig := ⟨.add st (.c 2),.add sz (rptMulC 0 (.add .x (.c 1))),0⟩
  have hentry : rptDefSig ftab (.plain rpu14CertEntryFO)=some σ := by
    simp only [rptDefSig,he,rptSplit,Nat.zero_add]
    rfl
  refine ⟨ftab++[σ],σ,?_,?_,rfl⟩
  · change rptCheckAux [] (rpu14CertBaseDefs++rpu14CertMore pred)=_
    rw [rpc14MachineCheck_append_eq,show rptCheckAux [] rpu14CertBaseDefs=some rpu14CertBaseSigs from rpu14CertBase_checked]
    change rptCheckAux rpu14CertBaseSigs (rpu14CertMore pred)=_
    simp only [rpu14CertMore,rptCheckAux,hh]
    change rptCheckAux htab [.fold 16 16 16 .keep .keep .keep,.plain rpu14CertEntryFO]=_
    rw [rptCheckAux,hf]
    change rptCheckAux ftab [.plain rpu14CertEntryFO]=_
    rw [rptCheckAux,hentry]
    rfl
  · have hl : ftab.length=18 := by
      change ((rpu14CertBaseSigs++[σh])++[σf]).length=18
      simp only [List.length_append,List.length_singleton,rpu14CertBase_length]
    rw [←hl]
    simpa only [Nat.add_zero,List.getElem?_cons_zero] using rpu14Reloc_get ftab [σ] 0

def rpu14CertTree (pred : Rpu14CertPred) : Tree := fxEntry (rpu14CertProg pred) 18

theorem rpu14CertAll_eval (pred : Rpu14CertPred) (tree s : Tree) :
    Eval (rpu14CertTree pred) (fork tree s) (rptB (rpu14CertAllValue pred tree tree)) := by
  obtain ⟨sigs,σ,hc,hs,_⟩ := rpu14CertAll_checked pred
  exact (rpt_eval_iff hc
    (show (rpu14CertDefs pred)[18]?=some (.plain rpu14CertEntryFO) from rfl) _ _).1
    (rpu14CertAll_entry pred tree s)

theorem rpu14CertAll_cost (pred : Rpu14CertPred) : ∃ C q, ∀ tree s, ∃ m,
    EvalC (rpu14CertTree pred) (fork tree s) (rptB (rpu14CertAllValue pred tree tree)) m ∧
      m≤C*(tree.size+1)^q+18 := by
  obtain ⟨sigs,σ,hc,hs,_⟩ := rpu14CertAll_checked pred
  refine ⟨rptW (rpu14CertProg pred)*σ.st.coef,σ.st.deg,?_⟩
  intro tree s
  obtain ⟨r,m,he,hm⟩ := rpt_poly_deg hc hs tree s
  have hr := Eval.det he.eval (rpu14CertAll_eval pred tree s)
  subst r
  exact ⟨m,he,hm⟩

end Tree
end TreeCalculus

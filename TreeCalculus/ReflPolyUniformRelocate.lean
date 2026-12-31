/-
# Checked composition of fixed interpreter components

**`rpu14Reloc_an`** preserves the exact original analysis while shifting
function indices past a fixed pre. **`rpu14Reloc_checked`** appends any
accepted component to any accepted pre. **`rpu14Reloc_run`** preserves
its actual source execution, including calls; no host evaluator or foreign
compiled-tree oracle is inserted into the combined program.

Not proved here. This assembly theorem alone does not implement the local
resource-certificate checker or the final own-tier interpreter.
-/
import TreeCalculus.ReflPolyUniformCertDecodeProg
import TreeCalculus.ReflPolyUniformClock

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14RelocFO (base : Nat) : FO → FO
  | .var i => .var i
  | .leaf => .leaf
  | .stem e => .stem (rpu14RelocFO base e)
  | .fork a b => .fork (rpu14RelocFO base a) (rpu14RelocFO base b)
  | .case e a b c => .case (rpu14RelocFO base e) (rpu14RelocFO base a)
      (rpu14RelocFO base b) (rpu14RelocFO base c)
  | .call f e => .call (base+f) (rpu14RelocFO base e)

def rpu14RelocDef (base : Nat) : RptDef → RptDef
  | .plain e => .plain (rpu14RelocFO base e)
  | .fold a b c ms ml mr => .fold (base+a) (base+b) (base+c) ms ml mr

def rpu14RelocDefs (base : Nat) (defs : List RptDef) : List RptDef := defs.map (rpu14RelocDef base)

theorem rpu14Reloc_get {α : Type} (pre tail : List α) (i : Nat) :
    (pre++tail)[pre.length+i]?=tail[i]? := by
  rw [List.getElem?_append_right (by omega)]
  simp

theorem rpu14Reloc_an (pre sigs : List RptSig) : ∀ (e : FO) (Γ : List RptK),
    rptAn (pre++sigs) Γ (rpu14RelocFO pre.length e)=rptAn sigs Γ e
  | .var i,Γ => rfl
  | .leaf,Γ => rfl
  | .stem e,Γ => by simp only [rpu14RelocFO,rptAn,rpu14Reloc_an pre sigs e Γ]
  | .fork a b,Γ => by simp only [rpu14RelocFO,rptAn,rpu14Reloc_an pre sigs a Γ,rpu14Reloc_an pre sigs b Γ]
  | .case e a b c,Γ => by
    simp only [rpu14RelocFO,rptAn,rpu14Reloc_an pre sigs e Γ,rpu14Reloc_an pre sigs a Γ,
      rpu14Reloc_an pre sigs b (.nrm::Γ),rpu14Reloc_an pre sigs c (.nrm::.nrm::Γ),
      rpu14Reloc_an pre sigs b (.sf::Γ),rpu14Reloc_an pre sigs c (.sf::.sf::Γ)]
  | .call f (.fork en es),Γ => by
    simp only [rpu14RelocFO,rptAn,rpu14Reloc_get,rpu14Reloc_an pre sigs en Γ,rpu14Reloc_an pre sigs es Γ]
  | .call _ (.var _),Γ => rfl
  | .call _ .leaf,Γ => rfl
  | .call _ (.stem _),Γ => rfl
  | .call _ (.case _ _ _ _),Γ => rfl
  | .call _ (.call _ _),Γ => rfl

theorem rpu14Reloc_defSig (pre sigs : List RptSig) (d : RptDef) :
    rptDefSig (pre++sigs) (rpu14RelocDef pre.length d)=rptDefSig sigs d := by
  cases d with
  | plain e => simp only [rpu14RelocDef,rptDefSig,rpu14Reloc_an]
  | fold a b c ms ml mr => simp only [rpu14RelocDef,rptDefSig,rpu14Reloc_get]

theorem rpu14Reloc_aux (pre : List RptSig) : ∀ (defs : List RptDef) (acc out : List RptSig),
    rptCheckAux acc defs=some out →
    rptCheckAux (pre++acc) (rpu14RelocDefs pre.length defs)=some (pre++out)
  | [],acc,out,h => by
    simp only [rptCheckAux,Option.some.injEq] at h
    subst out
    rfl
  | d::ds,acc,out,h => by
    cases hd : rptDefSig acc d with
    | none => simp [rptCheckAux,hd] at h
    | some σ =>
      simp only [rptCheckAux,hd] at h
      have ih := rpu14Reloc_aux pre ds (acc++[σ]) out h
      simpa only [rpu14RelocDefs,List.map_cons,rptCheckAux,rpu14Reloc_defSig,hd,List.append_assoc] using ih

theorem rpu14Reloc_checked {base defs : List RptDef} {bs ds : List RptSig}
    (hb : rptCheck base=some bs) (hd : rptCheck defs=some ds) :
    rptCheck (base++rpu14RelocDefs base.length defs)=some (bs++ds) := by
  have hlen := (rptCheck_spec hb).1
  have haux := rpu14Reloc_aux bs defs [] ds hd
  rw [List.append_nil,hlen] at haux
  unfold rptCheck
  rw [rpc14MachineCheck_append_eq,show rptCheckAux [] base=some bs from hb]
  exact haux

theorem rpu14Reloc_desc (base : Nat) (m : RptMode) (e : FO) :
    rpu14RelocFO base (rptDesc m e)=rptDesc m (rpu14RelocFO base e) := by
  cases m <;> rfl

theorem rpu14Reloc_body (base f : Nat) (d : RptDef) :
    rpu14RelocFO base (d.body f)=(rpu14RelocDef base d).body (base+f) := by
  cases d with
  | plain e => rfl
  | fold a b c ms ml mr => simp only [RptDef.body,rpu14RelocDef,rptFoldBody,rpu14RelocFO,rpu14Reloc_desc]

theorem rpu14Reloc_progAux (base : Nat) : ∀ (defs : List RptDef) (i : Nat),
    (rptProgAux i defs).map (rpu14RelocFO base)=rptProgAux (base+i) (rpu14RelocDefs base defs)
  | [],i => rfl
  | d::ds,i => by
    simp only [rptProgAux,List.map_cons,rpu14RelocDefs,rpu14Reloc_body,rpu14Reloc_progAux]
    rw [show base+(i+1)=base+i+1 by omega]

theorem rpu14Reloc_prog (base defs : List RptDef) :
    rptProg (base++rpu14RelocDefs base.length defs)=
      rptProg base++(rptProg defs).map (rpu14RelocFO base.length) := by
  rw [rptProg,rpc14MachineProg_append]
  change rptProg base++rptProgAux (0+base.length) (rpu14RelocDefs base.length defs)=_
  have hh := rpu14Reloc_progAux base.length defs 0
  simp only [Nat.add_zero] at hh
  rw [Nat.zero_add,←hh]
  rfl

theorem rpu14Reloc_run {P : List FO} {env : List Tree} {e : FO} {r : Tree}
    (h : Run P env e r) (pre : List FO) :
    Run (pre++P.map (rpu14RelocFO pre.length)) env (rpu14RelocFO pre.length e) r := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih1 ih2 => exact .caseLeaf ih1 ih2
  | caseStem _ _ ih1 ih2 => exact .caseStem ih1 ih2
  | caseFork _ _ ih1 ih2 => exact .caseFork ih1 ih2
  | call _ hf _ ih1 ih2 =>
    exact .call ih1 (by rw [rpu14Reloc_get,List.getElem?_map,hf];rfl) ih2

theorem rpu14RelocProgram_run {defs : List RptDef} {env : List Tree} {e : FO} {r : Tree}
    (h : Run (rptProg defs) env e r) (base : List RptDef) :
    Run (rptProg (base++rpu14RelocDefs base.length defs)) env (rpu14RelocFO base.length e) r := by
  have hh := rpu14Reloc_run h (rptProg base)
  have hlen : (rptProg base).length=base.length := rptProgAux_length base 0
  rw [hlen,← rpu14Reloc_prog base defs] at hh
  exact hh

end Tree
end TreeCalculus

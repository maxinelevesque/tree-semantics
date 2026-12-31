/-
# Funded production from the original safety witness, with paid hypothesis setup

A two-body front end constructs the family hypothesis
from raw budgets, psi, and the actual old psi witness. The complete pipeline
then prepares all diagonal data, calls the unchanged assembler, and validates
the SAME final certificate. No prepared reflection certificate is an input.

Not proved here: original-S1 near-budget refusal, physical byte/heap costs,
equal budgets, arbitrary payload polynomiality, or runtime <= storage grade.
-/
import TreeCalculus.GatRefusalPushPreparedPipeline
import TreeCalculus.GatRefusalPushFamily

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Raw counterpart of the frozen family's shared hypothesis code. All K/MP
syntax and repeated endpoint fields are actually constructed by the front end. -/
def grpFamilyHypothesisCode (mN kN psi p : Tree) : Tree :=
  let H := gpwImp (gpwQ kN psi) psi
  let ph := gpwPMP (gpwPK psi (gpwQ kN psi)) p
  let qt := gpwPK H (gpwQ mN H)
  .stem (.fork (Tree.num 2) (.fork mN (.fork ph qt)))

def grpFamilySeedCanon (mN kN psi p : Tree) : Tree :=
  grpPreparationSeed mN kN psi (grpFamilyHypothesisCode mN kN psi p)

def grpMakeFamilySeed : Tree → Tree
  | .fork mN (.fork kN (.fork psi p)) =>
      grpFamilySeedCanon (r15RefCanon mN) (r15RefCanon kN) psi p
  | _ => .leaf

theorem grpFamilyHypothesisCode_eq (m k : Nat) (psi p : Tree) :
    grpFamilyHypothesisCode (gpwN m) (gpwN k) psi p = grpFamilyH m k psi p := rfl

theorem grpMakeFamilySeed_eq (mN kN psi p : Tree) :
    grpMakeFamilySeed (grpPreparationSeed mN kN psi p) =
      grpPreparationSeed (gpwN (gpwVal mN)) (gpwN (gpwVal kN)) psi
        (grpFamilyH (gpwVal mN) (gpwVal kN) psi p) := by
  simp only [grpMakeFamilySeed, grpPreparationSeed, r15RefCanon_eq, grpFamilySeedCanon,
    grpFamilyHypothesisCode_eq]

def grpMakeFamilySeedF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 39 (.fork (.call 21 (.var 5)) (.fork (.call 21 (.var 3)) (.fork (.var 1) (.var 0))))))))

def grpFamilySeedCanonF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.fork (.var 5) (.fork (.var 3) (.fork (.var 1) (.stem (.fork (.stem (.stem .leaf)) (.fork (.var 5) (.fork (.fork (.stem (.stem .leaf)) (.fork (.fork .leaf (.fork (.var 1) (.fork (.stem (.stem .leaf)) (.fork (.var 3) (.fork (.fork .leaf (.var 1)) .leaf))))) (.var 0))) (.fork .leaf (.fork (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 3) (.fork (.fork .leaf (.var 1)) .leaf))) (.var 1))) (.fork (.stem (.stem .leaf)) (.fork (.var 5) (.fork (.fork .leaf (.fork .leaf (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 3) (.fork (.fork .leaf (.var 1)) .leaf))) (.var 1)))) .leaf)))))))))))))))

def grpFamilyPreparationProgram : List Tree.FO := grpPreparationProgram ++
  [grpMakeFamilySeedF, grpFamilySeedCanonF]

def grpFamilySeedMaker : Tree := Tree.fxEntry grpFamilyPreparationProgram 38

theorem grpFamilyPreparation_agree {f : Nat} {b : Tree.FO}
    (h : grpPreparationProgram[f]? = some b) : grpFamilyPreparationProgram[f]? = some b := by
  have hf := (List.getElem?_eq_some_iff.mp h).1
  unfold grpFamilyPreparationProgram
  rw [List.getElem?_append_left hf]
  exact h

theorem grpFamilyPreparation_lift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe grpPreparationProgram env e r k) :
    Tree.gcRunLe grpFamilyPreparationProgram env e r k := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (grpFamilyPreparation_agree hf) ib
  | weaken _ hk ih => exact .weaken ih hk

theorem grpFamilySeedCanon_cost (mN kN psi p : Tree) :
    Tree.gcRunLe grpFamilyPreparationProgram [grpPreparationSeed mN kN psi p]
      grpFamilySeedCanonF (grpFamilySeedCanon mN kN psi p) 10000 := by
  unfold grpFamilySeedCanonF grpFamilySeedCanon grpPreparationSeed grpFamilyHypothesisCode
    gpwPMP gpwPK gpwQ gpwBox gpwImp Tree.num
  r15Ref_run

def grpFamilySeedCost : Tree → Nat
  | .fork mN (.fork kN (.fork _ _)) => r15RefCanonCost mN+r15RefCanonCost kN+20000
  | _ => 1000

theorem grpMakeFamilySeed_cost (seed : Tree) :
    Tree.gcRunLe grpFamilyPreparationProgram [seed] grpMakeFamilySeedF
      (grpMakeFamilySeed seed) (grpFamilySeedCost seed) := by
  rcases seed with _ | _ | ⟨mN, _ | _ | ⟨kN, _ | _ | ⟨psi, p⟩⟩⟩
  all_goals first
    | (dsimp only [grpMakeFamilySeed, grpFamilySeedCost]; unfold grpMakeFamilySeedF; r15Ref_run)
    | skip
  have im := grpFamilyPreparation_lift (grpPreparationCanon_cost mN)
  have ik := grpFamilyPreparation_lift (grpPreparationCanon_cost kN)
  have ih := grpFamilySeedCanon_cost (r15RefCanon mN) (r15RefCanon kN) psi p
  dsimp only [grpMakeFamilySeed, grpFamilySeedCost]; unfold grpMakeFamilySeedF
  r15Ref_run

theorem grpFamilyPreparation_vars : ∀ (f : Nat) (body : Tree.FO),
    grpFamilyPreparationProgram[f]? = some body → Tree.gcVarsLe 50 body = true := by
  intro f body h
  have hall : grpFamilyPreparationProgram.all (Tree.gcVarsLe 50) = true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def grpFamilySeedRuntime (seed : Tree) : Nat := 717*grpFamilySeedCost seed+18

theorem grpMakeFamilySeed_eval (seed : Tree) : ∃ n,
    Tree.EvalC grpFamilySeedMaker seed (grpMakeFamilySeed seed) n ∧ n ≤ grpFamilySeedRuntime seed := by
  obtain ⟨j, w, hc, hj⟩ := (grpMakeFamilySeed_cost seed).toRunC
  have hw := (Tree.gcRunC_le (P := grpFamilyPreparationProgram) (V := 50) (W := 717)
    (by omega) (by omega) (by decide +kernel) grpFamilyPreparation_vars hc
      (by decide +kernel)).2
  have he := gcEntry_sim (P := grpFamilyPreparationProgram) (f := 38)
    (body := grpMakeFamilySeedF) rfl hc
  refine ⟨_, he, ?_⟩
  have hm := Nat.mul_le_mul_left 717 hj
  unfold grpFamilySeedRuntime
  omega

def grpFamilyFullProducer : Tree := gfbComp grpCompleteProducer grpFamilySeedMaker

def grpFamilyFullPipeline (Ax : Tree) : Tree := gfbComp (grpPreparedPipeline Ax) grpFamilySeedMaker

/-- All-large-k family from only the OLD psi witness. Every construction step
is an actual run. The exact +4/+9 overheads pay composition; full packet and
prepared-input storage funding remain distinct from these runtime allowances. -/
theorem grpFamily_prepared {Ax psi p : Tree} {c : Nat}
    (hp : GpwChkR Ax .leaf p psi c) (q k : Nat) (hq : 2 ≤ q)
    (hk : grpFamilyThreshold q psi p ≤ k) :
    let m := k-k/q
    let base := grpPreparationSeed (gpwN m) (gpwN k) psi p
    let h := grpFamilyH m k psi p
    let seed := grpPreparationSeed (gpwN m) (gpwN k) psi h
    let input := grpLobInput m k psi h
    let t := grpLobOutput m k psi h
    0 < k ∧ m < k ∧ (grpFamilyPacket m k psi p).size ≤ m ∧ input.size ≤ m ∧
    grc14DagTreeCheck Ax t = some psi ∧ t.size ≤ grpLobGrade m k psi ∧
    ∃ ns np na nv,
      Tree.EvalC grpFamilySeedMaker base seed ns ∧ ns ≤ grpFamilySeedRuntime base ∧
      Tree.EvalC grpPreparer seed input np ∧ np ≤ grpPreparationRuntime seed ∧
      Tree.EvalC grpProducer input t na ∧ na ≤ grpProducerRuntime ∧
      Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (.stem psi) nv ∧ nv ≤ grpRecursiveRuntime Ax t ∧
      Tree.EvalC grpFamilyFullProducer base t (ns+np+na+4) ∧
      ns+np+na+4 ≤ grpFamilySeedRuntime base+grpPreparationRuntime seed+grpProducerRuntime+4 ∧
      Tree.EvalC (grpFamilyFullPipeline Ax) base (.stem psi) (ns+np+na+nv+9) ∧
      ns+np+na+nv+9 ≤ grpFamilySeedRuntime base+grpPreparationRuntime seed+
        grpProducerRuntime+grpRecursiveRuntime Ax t+9 := by
  let m := k-k/q
  let h := grpFamilyH m k psi p
  let base := grpPreparationSeed (gpwN m) (gpwN k) psi p
  let seed := grpPreparationSeed (gpwN m) (gpwN k) psi h
  obtain ⟨hkpos, hstrict, hw, hhyp, hpkt, hin⟩ := grpFamily_funded hq hk
  have hacc := grpFamilyPacket_accept m k hp hhyp
  have hh : grc14DagTreeCheck Ax h = some (gpwImp (gpwBx k psi) psi) :=
    grc14DagTreeCheck_complete (r15RefPacket_sound hacc)
  have hs : h.size ≤ m := by
    have hsH := grpFamilyH_size m k psi p
    have hsP := grpFamilyPacket_size m k psi p
    change (grpFamilyPacket m k psi p).size ≤ m at hpkt
    dsimp [h]
    omega
  have hc := grpPrepared_sameCertificate (Ax := Ax) (psi := psi) (h := h) (mN := gpwN m) (kN := gpwN k)
    (by simpa only [gpwVal_N] using hh) (by simpa only [gpwVal_N] using hs)
    (by simpa only [gpwVal_N] using hw)
  simp only [gpwVal_N] at hc
  obtain ⟨ht, hsize, np, na, nv, hpRun, hbp, haRun, hba, hvRun, hbv, hoRun, hpipe, _⟩ := hc
  obtain ⟨ns, hsRun, hbs⟩ := grpMakeFamilySeed_eval base
  have hsRun' : Tree.EvalC grpFamilySeedMaker base seed ns := by
    simpa only [base, seed, grpMakeFamilySeed_eq, gpwVal_N] using hsRun
  have ho : Tree.EvalC grpFamilyFullProducer base (grpLobOutput m k psi h) (ns+np+na+4) :=
    Tree.EvalC.cast (grpCompose_runs hsRun' hoRun) (by omega)
  have hv : Tree.EvalC (grpFamilyFullPipeline Ax) base (.stem psi) (ns+np+na+nv+9) :=
    Tree.EvalC.cast (grpCompose_runs hsRun' hpipe) (by omega)
  have hprod := Nat.add_le_add (Nat.add_le_add hbs hbp) hba
  exact ⟨hkpos, hstrict, hpkt, hin, ht, hsize, ns, np, na, nv,
    hsRun', hbs, hpRun, hbp, haRun, hba, hvRun, hbv, ho, Nat.add_le_add_right hprod 4,
    hv, Nat.add_le_add_right (Nat.add_le_add hprod hbv) 9⟩

/-- The concrete non-identity safety family now includes paid construction
from its fixed ten-step OLD run witness, not a host-prepared reflection proof. -/
theorem grpSafe_prepared_all_large (q k : Nat) (hq : 2 ≤ q)
    (hk : grpFamilyThreshold q grpSafeSentence grpSafeProof ≤ k) :
    let m := k-k/q
    let base := grpPreparationSeed (gpwN m) (gpwN k) grpSafeSentence grpSafeProof
    let h := grpFamilyH m k grpSafeSentence grpSafeProof
    let seed := grpPreparationSeed (gpwN m) (gpwN k) grpSafeSentence h
    let t := grpLobOutput m k grpSafeSentence h
    grc14DagTreeCheck gpwAx0 t = some grpSafeSentence ∧ t.size ≤ grpLobGrade m k grpSafeSentence ∧
    (grpFamilyPacket m k grpSafeSentence grpSafeProof).size ≤ m ∧
    (grpLobInput m k grpSafeSentence h).size ≤ m ∧
    ∃ nProducer nPipeline,
      Tree.EvalC grpFamilyFullProducer base t nProducer ∧
      nProducer ≤ grpFamilySeedRuntime base+grpPreparationRuntime seed+grpProducerRuntime+4 ∧
      Tree.EvalC (grpFamilyFullPipeline gpwAx0) base (.stem grpSafeSentence) nPipeline ∧
      nPipeline ≤ grpFamilySeedRuntime base+grpPreparationRuntime seed+
        grpProducerRuntime+grpRecursiveRuntime gpwAx0 t+9 := by
  obtain ⟨_, _, hp, hi, ht, hs, ns, np, na, nv, _, _, _, _, _, _, _, _, ho, hbo, hv, hbv⟩ :=
    grpFamily_prepared (grpSafe_checked gpwAx0) q k hq hk
  exact ⟨ht, hs, hp, hi, ns+np+na+4, ns+np+na+nv+9, ho, hbo, hv, hbv⟩

end Gat
end TreeCalculus

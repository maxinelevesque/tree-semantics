/-
# Compiled production of the SAME full final certificate

This is an actual two-function first-order producer: it builds
the complete seal/monotonicity/syllogism/tail certificate from supplied raw
hypothesis and diagonal witnesses. The input carries and charges every field.
Its result is exactly the explicit grpLobDag output, also used for acceptance,
storage and subsequent execution by the unchanged 29-function checker.

Not proved here: counted compilation of native input preparation (gpwDiagA,
binary budgets and the two explicit diagonal proofs), host serialization,
allocation/output bytes, proof search, or original-S1 near-budget refusal.
The constant EvalC bound concerns assembling already stored input trees.
-/
import TreeCalculus.GatRefusalPushProducer

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def grpMPCode (p q : Tree) : Tree :=
  .stem (.fork (Tree.num 1) (.fork p q))

def grpSylCode (A B C p q : Tree) : Tree :=
  grpMPCode (grpMPCode (gpwPS A B C) (grpMPCode (gpwPK (gpwImp B C) A) q)) p

def grpSealCode (aN f : Tree) : Tree := .stem (.fork (Tree.num 4) (.fork aN f))
def grpTailCode (aN p b : Tree) : Tree := .stem (.fork (Tree.num 5) (.fork aN (.fork p b)))

/-- Fully serialized producer input; these are trees, not erased witnesses. -/
def grpProduceInput (aN kN jN lam psi h f b : Tree) : Tree :=
  .fork aN (.fork kN (.fork jN (.fork lam (.fork psi (.fork h (.fork f b))))))

theorem grpProduceInput_size (aN kN jN lam psi h f b : Tree) :
    (grpProduceInput aN kN jN lam psi h f b).size =
      aN.size+kN.size+jN.size+lam.size+psi.size+h.size+f.size+b.size+7 := by
  simp only [grpProduceInput, Tree.size]
  omega

def grpAssemble (aN kN jN lam psi h f b : Tree) : Tree :=
  let A := gpwQ aN lam
  let B := gpwQ jN psi
  let C := gpwQ kN psi
  let p1 := grpSylCode A B C (grpSealCode aN f) (grpMonoTree jN kN psi)
  grpTailCode aN (grpSylCode A C psi p1 h) b

def grpProduce : Tree → Tree
  | .fork aN (.fork kN (.fork jN (.fork lam (.fork psi (.fork h (.fork f b)))))) =>
      grpAssemble aN kN jN lam psi h f b
  | _ => .leaf

def grpLobInput (m k : Nat) (psi h : Tree) : Tree :=
  let a := grpLobGrade m k psi
  grpProduceInput (gpwN a) (gpwN k) (gpwN (grpLobJ m k psi)) (gpwFix a psi) psi h
    (grpDiagForward a psi) (grpDiagBackward a psi)

def grpLobOutput (m k : Nat) (psi h : Tree) : Tree :=
  grpProduce (grpLobInput m k psi h)

/-- This definitional identity fixes the actual final output independently
of how acceptedness is later proved. -/
theorem grpLobOutput_code (m k : Nat) (psi : Tree) (p : grc14Dag) :
    grpLobOutput m k psi (grc14DagCode p) = grc14DagCode (grpLobDag m k psi p) := rfl

def grpSylF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.stem (.fork (.stem .leaf) (.fork (.stem (.fork (.stem .leaf) (.fork (.fork (.stem .leaf) (.fork (.var 7) (.fork (.var 5) (.var 3)))) (.stem (.fork (.stem .leaf) (.fork (.fork .leaf (.fork (.fork .leaf (.fork (.var 5) (.var 3))) (.var 7))) (.var 0))))))) (.var 1))))))))

def grpAssembleF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.stem (.fork (.stem (.stem (.stem (.stem (.stem .leaf))))) (.fork (.var 13) (.fork (.call 0 (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 13) (.fork (.fork .leaf (.var 7)) .leaf))) (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 11) (.fork (.fork .leaf (.var 5)) .leaf))) (.fork (.var 5) (.fork (.call 0 (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 13) (.fork (.fork .leaf (.var 7)) .leaf))) (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 9) (.fork (.fork .leaf (.var 5)) .leaf))) (.fork (.fork (.stem (.stem .leaf)) (.fork (.var 11) (.fork (.fork .leaf (.var 5)) .leaf))) (.fork (.stem (.fork (.stem (.stem (.stem (.stem .leaf)))) (.fork (.var 13) (.var 1)))) (.fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork (.fork (.fork (.var 9) (.var 5)) .leaf) (.fork (.var 11) (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) .leaf))))))))) (.var 3)))))) (.var 0))))))))))))

def grpProducerProgram : List Tree.FO := [grpSylF, grpAssembleF]
def grpProducer : Tree := Tree.fxEntry grpProducerProgram 1

/-- Pure serialization work, including all duplicated formula constructors. -/
theorem grpSyl_cost (A B C p q : Tree) :
    Tree.gcRunLe grpProducerProgram [.fork A (.fork B (.fork C (.fork p q)))] grpSylF
      (grpSylCode A B C p q) 1000 := by
  unfold grpSylF grpSylCode grpMPCode gpwPK gpwPS gpwImp Tree.num
  r15Ref_run

theorem grpAssemble_cost (aN kN jN lam psi h f b : Tree) :
    Tree.gcRunLe grpProducerProgram [grpProduceInput aN kN jN lam psi h f b]
      grpAssembleF (grpAssemble aN kN jN lam psi h f b) 10000 := by
  have i1 := grpSyl_cost (gpwQ aN lam) (gpwQ jN psi) (gpwQ kN psi)
    (grpSealCode aN f) (grpMonoTree jN kN psi)
  have i2 := grpSyl_cost (gpwQ aN lam) (gpwQ kN psi) psi
    (grpSylCode (gpwQ aN lam) (gpwQ jN psi) (gpwQ kN psi)
      (grpSealCode aN f) (grpMonoTree jN kN psi)) h
  unfold grpProduceInput grpAssembleF grpAssemble grpTailCode grpSealCode
    grpMonoTree gpwPSeal gpwPHyp gpwQ gpwBox Tree.num at *
  r15Ref_run

/-- The producer rejects malformed input frames with an actual bounded run. -/
theorem grpProduce_cost (t : Tree) :
    Tree.gcRunLe grpProducerProgram [t] grpAssembleF (grpProduce t) 10000 := by
  rcases t with _ | _ | ⟨aN, _ | _ | ⟨kN, _ | _ | ⟨jN,
    _ | _ | ⟨lam, _ | _ | ⟨psi, _ | _ | ⟨h, _ | _ | ⟨f, b⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact grpAssemble_cost aN kN jN lam psi h f b
    | (unfold grpAssembleF grpProduce; r15Ref_run)

theorem grpProducerProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    grpProducerProgram[f]? = some body → Tree.gcVarsLe 50 body = true := by
  intro f body h
  have hall : grpProducerProgram.all (Tree.gcVarsLe 50) = true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

/-- A separate construction allowance; it is not the certificate grade. -/
def grpProducerRuntime : Nat := 717*10000+18

theorem grpProduce_eval (t : Tree) : ∃ n,
    Tree.EvalC grpProducer t (grpProduce t) n ∧ n ≤ grpProducerRuntime := by
  obtain ⟨j, w, hc, hj⟩ := (grpProduce_cost t).toRunC
  have hw := (Tree.gcRunC_le (P := grpProducerProgram) (V := 50) (W := 717)
    (by omega) (by omega) (by decide +kernel) grpProducerProgram_vars hc
      (by decide +kernel)).2
  have he := gcEntry_sim (P := grpProducerProgram) (f := 1)
    (body := grpAssembleF) rfl hc
  refine ⟨_, he, ?_⟩
  have hm := Nat.mul_le_mul_left 717 hj
  unfold grpProducerRuntime
  omega

/-- Acceptance, grade, PRODUCER execution and CHECKER execution concern one
explicit t. Neither execution witness selects or changes that output. -/
theorem grpLob_sameOutput {Ax psi h : Tree} {m k : Nat}
    (hh : grc14DagTreeCheck Ax h = some (gpwImp (gpwBx k psi) psi))
    (hs : h.size ≤ m)
    (hw : m+1400*psi.size+1600*gpwB k+40000 ≤ k) :
    let t := grpLobOutput m k psi h
    grc14DagTreeCheck Ax t = some psi ∧ t.size ≤ grpLobGrade m k psi ∧
    ∃ np nv,
      Tree.EvalC grpProducer (grpLobInput m k psi h) t np ∧ np ≤ grpProducerRuntime ∧
      Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (.stem psi) nv ∧
      nv ≤ grpRecursiveRuntime Ax t := by
  obtain ⟨p, ep, hp⟩ := grc14DagTreeCheck_sound hh
  have hsp : grc14DagSize p ≤ m := by simpa only [grc14DagSize, ep] using hs
  obtain ⟨hout, hsize⟩ := grpLobDag_checked hp hsp hw
  have ht : grc14DagTreeCheck Ax (grpLobOutput m k psi h) = some psi := by
    rw [← ep, grpLobOutput_code]
    exact grc14DagTreeCheck_complete hout
  have hsz : (grpLobOutput m k psi h).size ≤ grpLobGrade m k psi := by
    rw [← ep, grpLobOutput_code]
    exact hsize
  obtain ⟨np, hnp, hbp⟩ := grpProduce_eval (grpLobInput m k psi h)
  obtain ⟨nv, hnv, hbv⟩ := grpRecursive_eval Ax (grpLobOutput m k psi h)
  rw [(grpNative_iff _ _ _).2 ht] at hnv
  exact ⟨ht, hsz, np, nv, hnp, hbp, hnv, hbv⟩

end Gat
end TreeCalculus

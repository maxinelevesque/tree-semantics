/-
# Choice-free certificate construction for coefficient-one own-box Lob

Every old diagonal and monotonicity witness below is a literal
computable tree, rather than a witness extracted from an existence theorem.
The final constructor takes the actual supplied hypothesis certificate.

Not proved here: original-S1 reflection, physical output allocation, or the
cost of preparing the quoted input to the compiled assembler. The companion
program produces the full final certificate from that explicitly priced input.
-/
import TreeCalculus.GatRefusalPushTotal

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- The literal old propositional construction used by gpwSyl. -/
def grpOldSyl (A B C p q : Tree) : Tree :=
  gpwPMP (gpwPMP (gpwPS A B C) (gpwPMP (gpwPK (gpwImp B C) A) q)) p

theorem grpOldSyl_checked {Ax A B C p q : Tree} {cp cq : Nat}
    (hp : GpwChkR Ax .leaf p (gpwImp A B) cp)
    (hq : GpwChkR Ax .leaf q (gpwImp B C) cq) :
    ∃ c, GpwChkR Ax .leaf (grpOldSyl A B C p q) (gpwImp A C) c := by
  exact ⟨_, .mp (.mp (.s .leaf A B C) (.mp (.k .leaf (gpwImp B C) A) hq)) hp⟩

theorem grpOldSyl_size (A B C p q : Tree) :
    (grpOldSyl A B C p q).size = p.size+q.size+2*A.size+2*B.size+2*C.size+26 := by
  simp only [grpOldSyl, gpwPMP, gpwPK, gpwPS, gpwImp, Tree.size]
  omega

/-- The literal suffixing proof, with all repeated formula fields present. -/
def grpOldSuffix (X Y Z p : Tree) : Tree :=
  let W := gpwImp Y Z
  let V := gpwImp X W
  let U := gpwImp (gpwImp X Y) (gpwImp X Z)
  let c := grpOldSyl W V U (gpwPK W X) (gpwPS X Y Z)
  let d := gpwPMP (gpwPK (gpwImp X Y) W) p
  gpwPMP (gpwPMP (gpwPS W (gpwImp X Y) (gpwImp X Z)) c) d

theorem grpOldSuffix_checked {Ax X Y Z p : Tree} {cp : Nat}
    (hp : GpwChkR Ax .leaf p (gpwImp X Y) cp) :
    ∃ c, GpwChkR Ax .leaf (grpOldSuffix X Y Z p)
      (gpwImp (gpwImp Y Z) (gpwImp X Z)) c := by
  obtain ⟨c, hc⟩ := grpOldSyl_checked
    (GpwChkR.k (Ax := Ax) .leaf (gpwImp Y Z) X) (GpwChkR.s .leaf X Y Z)
  exact ⟨_, .mp (.mp (.s .leaf (gpwImp Y Z) (gpwImp X Y) (gpwImp X Z)) hc)
    (.mp (.k .leaf (gpwImp X Y) (gpwImp Y Z)) hp)⟩

theorem grpOldSuffix_size (X Y Z p : Tree) :
    (grpOldSuffix X Y Z p).size = p.size+11*X.size+12*Y.size+11*Z.size+111 := by
  simp only [grpOldSuffix, grpOldSyl_size, gpwPMP, gpwPK, gpwPS, gpwImp, Tree.size]
  omega

/-- No choice: fixed run numerals 1 and 37 and explicit box congruence. -/
def grpDiagForward (a : Nat) (psi : Tree) : Tree :=
  let D := gpwDiagA a psi
  let lam := gpwFix a psi
  grpOldSuffix (gpwBx a lam) (gpwBox (gpwN a) D D) psi
    (gpwPBc (gpwN a) (Tree.num 1) (.fork .leaf lam) .leaf (Tree.num 37) D D)

def grpDiagBackward (a : Nat) (psi : Tree) : Tree :=
  let D := gpwDiagA a psi
  let lam := gpwFix a psi
  grpOldSuffix (gpwBox (gpwN a) D D) (gpwBx a lam) psi
    (gpwPBc (gpwN a) (Tree.num 37) D D (Tree.num 1) (.fork .leaf lam) .leaf)

theorem grpDiagForward_checked (Ax : Tree) (a : Nat) (psi : Tree) :
    ∃ c, GpwChkR Ax .leaf (grpDiagForward a psi)
      (gpwImp (gpwFix a psi) (gpwImp (gpwBx a (gpwFix a psi)) psi)) c := by
  have h1 : Tree.ap (gpwFuel (Tree.num 1)) (.fork .leaf (gpwFix a psi)) .leaf =
      some (gpwFix a psi) := by rw [gpwFuel_num]; exact gpvAp_K1 _ _
  have h37 : Tree.ap (gpwFuel (Tree.num 37)) (gpwDiagA a psi) (gpwDiagA a psi) =
      some (gpwFix a psi) := by rw [gpwFuel_num]; exact (gpwDiag_run a psi).ap
  exact grpOldSuffix_checked (GpwChkR.bc (Ax := Ax) (ctx := .leaf) (kN := gpwN a) h1 h37)

theorem grpDiagBackward_checked (Ax : Tree) (a : Nat) (psi : Tree) :
    ∃ c, GpwChkR Ax .leaf (grpDiagBackward a psi)
      (gpwImp (gpwImp (gpwBx a (gpwFix a psi)) psi) (gpwFix a psi)) c := by
  have h1 : Tree.ap (gpwFuel (Tree.num 1)) (.fork .leaf (gpwFix a psi)) .leaf =
      some (gpwFix a psi) := by rw [gpwFuel_num]; exact gpvAp_K1 _ _
  have h37 : Tree.ap (gpwFuel (Tree.num 37)) (gpwDiagA a psi) (gpwDiagA a psi) =
      some (gpwFix a psi) := by rw [gpwFuel_num]; exact (gpwDiag_run a psi).ap
  exact grpOldSuffix_checked (GpwChkR.bc (Ax := Ax) (ctx := .leaf) (kN := gpwN a) h37 h1)

/-- These are bounds on these explicitly returned trees, not chosen witnesses. -/
theorem grpDiagForward_size (a : Nat) (psi : Tree) :
    (grpDiagForward a psi).size ≤ 300*psi.size+300*gpwB a+6000 := by
  have hd := gpwDiagA_size a psi
  have hn := gpwN_size a
  simp only [grpDiagForward, grpOldSuffix_size, gpwPBc, gpwBx, gpwQ, gpwBox,
    gpwFix, gpwImp, Tree.size, gpwNum_size]
  omega

theorem grpDiagBackward_size (a : Nat) (psi : Tree) :
    (grpDiagBackward a psi).size ≤ 300*psi.size+300*gpwB a+6000 := by
  have hd := gpwDiagA_size a psi
  have hn := gpwN_size a
  simp only [grpDiagBackward, grpOldSuffix_size, gpwPBc, gpwBx, gpwQ, gpwBox,
    gpwFix, gpwImp, Tree.size, gpwNum_size]
  omega

/-- Literal old monotonicity proof; jN and kN are stored in full. -/
def grpMonoTree (jN kN psi : Tree) : Tree :=
  gpwPSeal (.fork (.fork jN psi) .leaf) kN (gpwPHyp (Tree.num 0))

theorem grpMonoTree_checked (Ax jN kN psi : Tree) (hj : gpwVal jN ≤ gpwVal kN) :
    ∃ c, GpwChkR Ax .leaf (grpMonoTree jN kN psi)
      (gpwImp (gpwQ jN psi) (gpwQ kN psi)) c := by
  have h0 : GpwChkR Ax (.fork (.fork jN psi) .leaf) (gpwPHyp (Tree.num 0)) psi
      (gpwVal jN) := GpwChkR.hyp (e := .fork jN psi) rfl
  exact ⟨_, .tmpl h0 hj⟩

theorem grpMonoTree_size (jN kN psi : Tree) :
    (grpMonoTree jN kN psi).size = psi.size+jN.size+kN.size+23 := by
  simp only [grpMonoTree, gpwPSeal, gpwPHyp, Tree.num, Tree.size]
  omega

/-- Literal shared syllogism construction; unrelated premises remain additive. -/
def grpSylDag (A B C : Tree) (p q : grc14Dag) : grc14Dag :=
  .mp (.mp (.old (gpwPS A B C)) (.mp (.old (gpwPK (gpwImp B C) A)) q)) p

theorem grpSylDag_checked {Ax A B C : Tree} {p q : grc14Dag}
    (hp : grc14DagR Ax p (gpwImp A B)) (hq : grc14DagR Ax q (gpwImp B C)) :
    grc14DagR Ax (grpSylDag A B C p q) (gpwImp A C) :=
  .mp (.mp (.old (.s .leaf A B C)) (.mp (.old (.k .leaf (gpwImp B C) A)) hq)) hp

theorem grpSylDag_size (A B C : Tree) (p q : grc14Dag) :
    grc14DagSize (grpSylDag A B C p q) =
      grc14DagSize p+grc14DagSize q+2*A.size+2*B.size+2*C.size+26 := by
  simp only [grpSylDag, grc14DagSize_mp, grc14DagSize_old, gpwPS, gpwPK, gpwImp, Tree.size]
  omega

def grpLobGrade (m k : Nat) (psi : Tree) : Nat :=
  m+700*psi.size+800*gpwB k+20000

def grpLobJ (m k : Nat) (psi : Tree) : Nat :=
  let a := grpLobGrade m k psi
  a+(grpDiagForward a psi).size+(gpwN a).size+7

/-- A computable transformer of the ACTUAL supplied hypothesis certificate.
No existence theorem, Classical.choose or erased proof selects its output. -/
def grpLobDag (m k : Nat) (psi : Tree) (h : grc14Dag) : grc14Dag :=
  let a := grpLobGrade m k psi
  let j := grpLobJ m k psi
  let A := gpwBx a (gpwFix a psi)
  let B := gpwBx j psi
  let C := gpwBx k psi
  let s := grc14Dag.seal (gpwN a) (.old (grpDiagForward a psi))
  let p1 := grpSylDag A B C s (.old (grpMonoTree (gpwN j) (gpwN k) psi))
  let p12 := grpSylDag A C psi p1 h
  .tail (gpwN a) p12 (.old (grpDiagBackward a psi))

/-- The coefficient-one storage ceiling holds for this explicit transformer. -/
theorem grpLobDag_checked {Ax psi : Tree} {p : grc14Dag} {k m : Nat}
    (hp : grc14DagR Ax p (gpwImp (gpwBx k psi) psi))
    (hs : grc14DagSize p ≤ m)
    (hw : m+1400*psi.size+1600*gpwB k+40000 ≤ k) :
    grc14DagR Ax (grpLobDag m k psi p) psi ∧
      grc14DagSize (grpLobDag m k psi p) ≤ grpLobGrade m k psi := by
  let s := psi.size
  let b := gpwB k
  let a := grpLobGrade m k psi
  let q := grc14Dag.old (grpDiagForward a psi)
  let j := grpLobJ m k psi
  let A := gpwBx a (gpwFix a psi)
  let B := gpwBx j psi
  let C := gpwBx k psi
  let sealed := grc14Dag.seal (gpwN a) q
  let mono := grc14Dag.old (grpMonoTree (gpwN j) (gpwN k) psi)
  let p1 := grpSylDag A B C sealed mono
  let p12 := grpSylDag A C psi p1 p
  have hak : a ≤ k := by dsimp [a, grpLobGrade]; omega
  have hBa : gpwB a ≤ b := gpwB_mono hak
  have hna := gpwN_size a
  have hnk := gpwN_size k
  have sl : (gpwFix a psi).size ≤ 4*s+4*b+200 := by
    have hd := (gpwSys Ax).szDiag a psi
    change (gpwFix a psi).size ≤ 4*psi.size+4*gpwB a+200 at hd
    dsimp [s, b] at *
    omega
  have hA : A.size ≤ 4*s+5*b+209 := by
    simp only [A, gpwBx, gpwQ, gpwBox, Tree.size]
    omega
  obtain ⟨cf, hf⟩ := grpDiagForward_checked Ax a psi
  have hq : grc14DagR Ax q
      (gpwImp (gpwFix a psi) (gpwImp A psi)) := .old hf
  have hqs : grc14DagSize q ≤ 300*s+300*b+6000 := by
    have hfsize := grpDiagForward_size a psi
    dsimp [q, s, b, grc14DagSize, grc14DagCode] at *
    omega
  have hjk : j ≤ k := by
    change a+grc14DagSize q+(gpwN a).size+7 ≤ k
    dsimp [a, grpLobGrade, s, b] at *
    omega
  have hnj : (gpwN j).size ≤ b := Nat.le_trans (gpwN_size j) (gpwB_mono hjk)
  have hseal : grc14DagR Ax sealed (gpwImp A B) := by
    simpa only [sealed, A, B, gpwBx, gpwVal_N, j, grpLobJ, a, grc14DagDelta,
      q, grc14DagSize_old, Nat.add_assoc] using (grc14DagR.seal hq)
  obtain ⟨cm, hm⟩ := grpMonoTree_checked Ax (gpwN j) (gpwN k) psi
    (by simpa only [gpwVal_N] using hjk)
  have hmono : grc14DagR Ax mono (gpwImp B C) := .old hm
  have hsseal : grc14DagSize sealed ≤ 300*s+301*b+6008 := by
    simp only [sealed, grc14DagSize_seal]
    omega
  have hsmono : grc14DagSize mono ≤ s+2*b+23 := by
    simp only [mono, grc14DagSize_old, grpMonoTree_size]
    dsimp [s] at *
    omega
  have hB : B.size ≤ s+b+9 := by
    simp only [B, gpwBx, gpwQ, gpwBox, Tree.size]
    dsimp [s] at *
    omega
  have hC : C.size ≤ s+b+9 := by
    simp only [C, gpwBx, gpwQ, gpwBox, Tree.size]
    dsimp [s] at *
    omega
  have hp12 : grc14DagR Ax p12 (gpwImp A psi) :=
    grpSylDag_checked (grpSylDag_checked hseal hmono) hp
  have hs12 : grc14DagSize p12 ≤ m+325*s+329*b+7073 := by
    simp only [p12, p1, grpSylDag_size]
    dsimp [s] at *
    omega
  obtain ⟨cb, hb⟩ := grpDiagBackward_checked Ax a psi
  have hsb : (grpDiagBackward a psi).size ≤ 300*s+300*b+6000 := by
    have hd := grpDiagBackward_size a psi
    dsimp [s, b] at *
    omega
  change grc14DagR Ax (.tail (gpwN a) p12 (.old (grpDiagBackward a psi))) psi ∧
    grc14DagSize (.tail (gpwN a) p12 (.old (grpDiagBackward a psi))) ≤ a
  constructor
  · exact .tail hp12 (.old hb) (by
      rw [gpwVal_N, grc14DagSize_old]
      dsimp [a, grpLobGrade, s, b] at *
      omega)
  · rw [grc14DagSize_tail, grc14DagSize_old]
    dsimp [a, grpLobGrade, s, b] at *
    omega

end Gat
end TreeCalculus

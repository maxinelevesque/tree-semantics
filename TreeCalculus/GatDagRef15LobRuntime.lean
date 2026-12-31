/-
UNCOMPILED continuation: actual counted validation of the SAME recursive
certificate returned by the reviewed coefficient-one Lob theorem.
All six accepted constructors are covered, not merely input packets.
Not proved here: total equivalence on all malformed raw trees, polynomial
runtime, original-S1 near-equal agents, or allocation/peak-storage bounds.
-/
import TreeCalculus.GatDagRef15RecursiveProgram
import TreeCalculus.GatDagRef15Examples

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def r15RefMPWork : Tree → Nat
  | .stem A => 40*Tree.gcSz A+10000
  | _ => 10000

def r15RefReuseFrom (kN p : Tree) : Tree → Nat
  | .stem lam => r15RefReuseWork kN p lam
  | _ => 10000

def r15RefSealFrom (kN q : Tree) : Tree → Nat
  | .stem (.fork .leaf (.fork lam _)) => r15RefSealWork kN q lam
  | _ => 10000

def r15RefTailFrom (kN p q : Tree) : Tree → Tree → Nat
  | .stem (.fork .leaf (.fork box psi)), .stem (.fork .leaf (.fork _ lam)) =>
      r15RefTailWork kN p q box psi lam
  | _, _ => 10000

/-- Structural cost on the actual certificate. Formula construction,+comparisons, size conversion, lookup and numeric normalization are charged.
The theorem below bounds this recurrence on accepted baseline certificates.
-/
def r15RefRecursiveCost (Ax : Tree) : Tree → Nat
  | .fork a b => gsuChkCost Ax .leaf (.fork a b)+3000
  | .stem (.fork (.stem .leaf) (.fork p q)) =>
      r15RefRecursiveCost Ax p+r15RefRecursiveCost Ax q+
        r15RefMPWork (r15RefRecursive Ax q)+1000
  | .stem (.fork (.stem (.stem (.stem .leaf))) (.fork kN p)) =>
      r15RefRecursiveCost Ax p+r15RefNecWork kN p+1000
  | .stem (.fork (.stem (.stem .leaf)) (.fork kN (.fork p q))) =>
      r15RefRecursiveCost Ax p+r15RefRecursiveCost Ax q+
        r15RefReuseFrom kN p (r15RefRecursive Ax p)+1000
  | .stem (.fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN q)) =>
      r15RefRecursiveCost Ax q+r15RefSealFrom kN q (r15RefRecursive Ax q)+1000
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem .leaf))))) (.fork kN (.fork p q))) =>
      r15RefRecursiveCost Ax p+r15RefRecursiveCost Ax q+
        r15RefTailFrom kN p q (r15RefRecursive Ax p) (r15RefRecursive Ax q)+1000
  | _ => 1000

/-- Compiler adequacy and a real cost recurrence for EVERY accepted constructor. -/
theorem r15RefRecursive_cost {Ax s : Tree} {p : grc14Dag}
    (h : grc14DagR Ax p s) :
    Tree.gcRunLe r15RefRecursiveProgram [.fork Ax (grc14DagCode p)] r15RefRecursiveF
      (.stem s) (r15RefRecursiveCost Ax (grc14DagCode p)) := by
  induction h with
  | @old t s c hp =>
    have hc := gpwChk_of_R hp
    cases t with
    | leaf => simp [gpwChk] at hc
    | stem t => simp [gpwChk] at hc
    | fork a b =>
      have hr := gpwChkT_rel Ax .leaf (.fork a b)
      rw [hc] at hr
      obtain ⟨cT, he, hv⟩ := hr
      have io := r15RefRecursiveOld_cost (gsuChk_cost Ax .leaf (.fork a b))
      rw [he] at io
      have iu := r15RefUnwrap_cost s cT
      simp only [grc14DagCode, r15RefRecursiveCost]
      unfold r15RefRecursiveF
      r15Ref_run
  | @mp p q A B hp hq ip iq =>
    have im := r15RefMP_cost A B
    simp only [grc14DagCode, Tree.num, r15RefRecursiveCost,
      r15RefRecursive_complete hq, r15RefMPWork]
    unfold r15RefRecursiveF
    r15Ref_run
  | @nec p kN s hp hk ip =>
    have ih := r15RefNec_cost kN (grc14DagCode p) s hk
    simp only [grc14DagCode, Tree.num, r15RefRecursiveCost]
    unfold r15RefRecursiveF
    r15Ref_run
  | @reuse p q kN lam psi hp hq hk ip iq =>
    have ir := r15RefReuse_cost kN (grc14DagCode p) lam psi hk
    simp only [grc14DagCode, Tree.num, r15RefRecursiveCost,
      r15RefRecursive_complete hp, r15RefReuseFrom]
    unfold r15RefRecursiveF
    r15Ref_run
  | @«seal» q kN lam psi hq iq =>
    have iseal := r15RefSeal_cost kN (grc14DagCode q) lam psi
    have he : gpwVal kN+(grc14DagCode q).size+kN.size+7 =
        gpwVal kN+grc14DagDelta kN q := by
      unfold grc14DagDelta grc14DagSize
      omega
    rw [he] at iseal
    simp only [grc14DagCode, Tree.num, r15RefRecursiveCost,
      r15RefRecursive_complete hq, r15RefSealFrom, gpwImp]
    unfold r15RefRecursiveF
    r15Ref_run
  | @tail p q kN lam psi hp hq hk ip iq =>
    have it := r15RefTail_cost kN (grc14DagCode p) (grc14DagCode q) lam psi hk
    simp only [grc14DagCode, Tree.num, r15RefRecursiveCost,
      r15RefRecursive_complete hp, r15RefRecursive_complete hq, r15RefTailFrom, gpwImp]
    unfold r15RefRecursiveF
    r15Ref_run

theorem r15RefRecursiveProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    r15RefRecursiveProgram[f]? = some body → Tree.gcVarsLe 50 body = true := by
  intro f body h
  have hall : r15RefRecursiveProgram.all (Tree.gcVarsLe 50) = true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def r15RefRecursiveRuntime (Ax t : Tree) : Nat := 717*r15RefRecursiveCost Ax t+18

/-- Actual counted execution on the SAME baseline serialized certificate. -/
theorem r15RefRecursive_eval {Ax s : Tree} {p : grc14Dag}
    (h : grc14DagR Ax p s) : ∃ n,
    Tree.EvalC r15RefRecursiveChecker (.fork Ax (grc14DagCode p)) (.stem s) n ∧
      n ≤ r15RefRecursiveRuntime Ax (grc14DagCode p) := by
  obtain ⟨j,w,hc,hj⟩ := (r15RefRecursive_cost h).toRunC
  have hw := (Tree.gcRunC_le (P := r15RefRecursiveProgram) (V := 50) (W := 717)
    (by omega) (by omega) (by decide +kernel) r15RefRecursiveProgram_vars hc
      (by decide +kernel)).2
  have he := gcEntry_sim (P := r15RefRecursiveProgram) (f := 28) (body := r15RefRecursiveF) rfl hc
  refine ⟨_,he,?_⟩
  have hm := Nat.mul_le_mul_left 717 hj
  unfold r15RefRecursiveRuntime
  omega

/-- The existential tree is exactly the one accepted by the baseline checker. -/
theorem r15RefSerialized_eval {Ax t s : Tree}
    (h : grc14DagTreeCheck Ax t = some s) : ∃ n,
    Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (.stem s) n ∧
      n ≤ r15RefRecursiveRuntime Ax t := by
  obtain ⟨p, he, hp⟩ := grc14DagTreeCheck_sound h
  simpa only [he] using r15RefRecursive_eval hp

/-- Any actual run on an accepted serialized certificate has this same output
and bound. Endpoint substitution cannot change an accepted execution. -/
theorem r15RefSerialized_runtime {Ax t s r : Tree} {n : Nat}
    (ha : grc14DagTreeCheck Ax t = some s)
    (hr : Tree.EvalC r15RefRecursiveChecker (.fork Ax t) r n) :
    r = .stem s ∧ n ≤ r15RefRecursiveRuntime Ax t := by
  obtain ⟨j, hj, hb⟩ := r15RefSerialized_eval ha
  obtain ⟨he, hn⟩ := Tree.EvalC.det hr hj
  exact ⟨he, by omega⟩

/-- Full Lob certificate size and runtime are separate bounds on the SAME t. -/
theorem r15RefLob_sameCertificate {Ax psi : Tree} {k m : Nat}
    (hH : grc14DagPrv Ax m (gpwImp (gpwBx k psi) psi))
    (hk : m+1400*psi.size+1600*gpwB k+40000 ≤ k) :
    ∃ t n, grc14DagTreeCheck Ax t = some psi ∧
      t.size ≤ m+700*psi.size+800*gpwB k+20000 ∧
      Tree.EvalC r15RefRecursiveChecker (.fork Ax t) (.stem psi) n ∧
      n ≤ r15RefRecursiveRuntime Ax t := by
  obtain ⟨t,ht,hs⟩ := grc14DagLob_serialized hH hk
  obtain ⟨n,hn,hb⟩ := r15RefSerialized_eval ht
  exact ⟨t,n,ht,hs,hn,hb⟩

/-- Inhabited reciprocal-slack family through FINAL certificate validation. -/
theorem r15RefNearEqual_finalRuntime (q : Nat) (hq : 2 ≤ q) :
    ∃ k m t n, 0 < k ∧ m = k-k/q ∧ m < k ∧
      (r15RefExamplePacket m k).size ≤ m ∧
      grc14DagTreeCheck gpwAx0 t = some grc14DagIdentity ∧
      t.size ≤ m+700*grc14DagIdentity.size+800*gpwB k+20000 ∧
      Tree.EvalC r15RefRecursiveChecker (.fork gpwAx0 t) (.stem grc14DagIdentity) n ∧
      n ≤ r15RefRecursiveRuntime gpwAx0 t := by
  obtain ⟨k,m,t,j,hk,hm,hmk,hs,hj,hcost,ht,hsize⟩ := r15RefNearEqual q hq
  obtain ⟨n,hn,hb⟩ := r15RefSerialized_eval ht
  exact ⟨k,m,t,n,hk,hm,hmk,hs,ht,hsize,hn,hb⟩

end Gat
end TreeCalculus

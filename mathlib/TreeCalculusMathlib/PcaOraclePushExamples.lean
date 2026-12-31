/-
# Inhabited multi-stage benchmarks and negative controls

The true-to-false implementation makes two genuine queries and returns one;
the false-to-C implementation makes two genuine queries and returns zero.
Compiling a two-query source through both has exactly eight C queries and
25 ordinary operations on every input, for ANY C. Both direct and staged
code are the very same pco15Subst result. Recursion has a separate unbounded
family of terminating ledgers; minimization/divergence controls are explicit.

Not proved here. The eight queries are abstract oracle interactions, not eight
physical steps for an arbitrary C. The finite family does not bound divergent
programs and does not establish a general polynomial compiler guarantee.
-/
import TreeCalculusMathlib.PcaOraclePushSubstitution

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popConst : Nat → popCode
  | 0 => .zero
  | k + 1 => .comp .succ (popConst k)

@[simp] theorem popConst_encode (k : Nat) : popEncode (popConst k) = pco14Const k := by
  induction k <;> simp [popConst, popEncode, pco14Const, *]

theorem popConst_run (A : Nat → Bool) (k n : Nat) :
    popExec A (popConst k) n k (1 + 2 * k) [] := by
  induction k with
  | zero => exact .zero n
  | succ k ih =>
    have ht := popExec.comp ih (popExec.succ (A := A) k)
    have hc : 1 + (1 + 2 * k) + 1 = 1 + 2 * (k + 1) := by omega
    rw [hc] at ht
    exact ht

def popProbeThen (k : Nat) : popCode := .comp (popConst k) popDouble

theorem popProbeThen_run (A : Nat → Bool) (k n : Nat) :
    popExec A (popProbeThen k) n k (3 + 2 * k) [n, n] := by
  have ht : popExec A (popProbeThen k) n k (2 + (1 + 2 * k)) [n, n] :=
    popExec.comp
      (popExec.pair (popExec.oracle (A := A) n) (popExec.oracle (A := A) n))
      (popConst_run A k _)
  have hc : 2 + (1 + 2 * k) = 3 + 2 * k := by omega
  rw [hc] at ht
  exact ht

def popBenchSource : popCode := .pair .oracle (.comp .oracle .succ)

theorem popBench_source (A : Nat → Bool) (n : Nat) :
    popExec A popBenchSource n (Nat.pair (popBit A n) (popBit A (n + 1)))
      3 [n, n + 1] := by
  simpa [popBenchSource] using popExec.pair (popExec.oracle (A := A) n)
    (popExec.comp (popExec.succ (A := A) n) (popExec.oracle (A := A) (n + 1)))

theorem popBench_AB : popRealizes (fun _ => true) (fun _ => false)
    (popEncode (popProbeThen 1)) := by
  intro n
  exact Part.eq_some_iff.mpr (popExec_sound (popProbeThen_run (fun _ => false) 1 n))

theorem popBench_BC (C : Nat → Bool) : popRealizes (fun _ => false) C
    (popEncode (popProbeThen 0)) := by
  intro n
  exact Part.eq_some_iff.mpr (popExec_sound (popProbeThen_run C 0 n))

theorem popBench_stage1 (n : Nat) :
    popExec (fun _ => false) (popSubst (popProbeThen 1) popBenchSource)
      n (Nat.pair 1 1) 13 [n, n, n + 1, n + 1] := by
  simpa [popBit] using popExec_subst_exact (A := fun _ => true)
    (popProbeThen 1) (fun _ => 5) (fun a => [a, a])
    (fun a => by simpa [popBit] using popProbeThen_run (fun _ => false) 1 a)
    (popBench_source (fun _ => true) n)

theorem popBench_stage2 (C : Nat → Bool) (n : Nat) :
    popExec C (popSubst (popProbeThen 0) (popSubst (popProbeThen 1) popBenchSource))
      n (Nat.pair 1 1) 25 [n, n, n, n, n + 1, n + 1, n + 1, n + 1] := by
  simpa [popBit] using popExec_subst_exact (A := fun _ => false)
    (popProbeThen 0) (fun _ => 3) (fun a => [a, a])
    (fun a => by simpa [popBit] using popProbeThen_run C 0 a) (popBench_stage1 n)

/-- Exact ledger of a composed implementation, before using it in the source. -/
theorem popBench_composed_implementation (C : Nat → Bool) (n : Nat) :
    popExec C (popSubst (popProbeThen 0) (popProbeThen 1)) n 1 11 [n, n, n, n] := by
  simpa [popBit] using popExec_subst_exact (A := fun _ => false)
    (popProbeThen 0) (fun _ => 3) (fun a => [a, a])
    (fun a => by simpa [popBit] using popProbeThen_run C 0 a)
    (popProbeThen_run (fun _ => false) 1 n)

/-- Original raw compiler, same code and input; both ledgers are inhabited. -/
theorem popBench_raw (C : Nat → Bool) (n : Nat) :
    popRun C (pco15Subst (pco15Subst (popEncode (popProbeThen 0))
      (popEncode (popProbeThen 1))) (popEncode popBenchSource))
      n (Nat.pair 1 1) 25 [n, n, n, n, n + 1, n + 1, n + 1, n + 1] := by
  rw [← popSubst_encode, ← popSubst_encode, popRun_encode, ← popSubst_composition]
  exact popBench_stage2 C n

theorem popBench_bill (n : Nat) :
    popBill (fun _ => 1) 25 [n, n, n, n, n + 1, n + 1, n + 1, n + 1] = 33 := rfl

/-- The duplication recurrence is inhabited by CORRECT false-to-false
reductions. It is not merely growth of invalid oracle implementations. -/
theorem popTower_run (k n : Nat) :
    popExec (fun _ => false) (popTower k) n 0 (2 ^ k - 1)
      (List.replicate (2 ^ k) n) := by
  induction k with
  | zero => simpa [popTower, popBit] using popExec.oracle (A := fun _ => false) n
  | succ k ih =>
    have hp : 0 < (2 : Nat) ^ k := pow_pos (by decide) _
    have hc : 1 + (2 ^ k - 1) + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
      rw [pow_succ]
      omega
    have ht : List.replicate (2 ^ k) n ++ List.replicate (2 ^ k) n =
        List.replicate (2 ^ (k + 1)) n := by
      rw [← List.replicate_add, pow_succ]
      congr 1
      omega
    have he := popExec.pair ih ih
    rw [show Nat.pair 0 0 = 0 from rfl, hc, ht] at he
    simpa only [popTower_pair] using he

theorem popTower_realizes (k : Nat) :
    popRealizes (fun _ => false) (fun _ => false) (popEncode (popTower k)) := by
  intro n
  exact Part.eq_some_iff.mpr (popExec_sound (popTower_run k n))

/-- The wrong implementation fails on this same multiple-query source. -/
theorem popBench_wrong (n : Nat) :
    ¬ pco14App (fun _ => false)
      (pco15Subst pco14Oracle (popEncode popBenchSource)) n (Nat.pair 1 1) := by
  intro h
  rw [pco15Subst_identity] at h
  have h0 := popExec_sound (popBench_source (fun _ => false) n)
  have he := pco14Eval_det (fun _ => false) h h0
  have hp := congrArg (fun z : Nat => z.unpair.1) he
  simp [Nat.unpair_pair, popBit] at hp

/-- A recursion family makes m+1 actual queries, all at the unchanged parameter.
The step inspects the actual encoded recursive-call input to recover it. -/
def popRepeat : popCode := .prec .oracle (.comp .oracle .left)

theorem popReplicate_snoc (m a : Nat) :
    List.replicate m a ++ [a] = List.replicate (m + 1) a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simpa only [List.replicate_succ, List.cons_append] using congrArg (List.cons a) ih

theorem popRepeat_run (A : Nat → Bool) (a m : Nat) :
    popExec A popRepeat (Nat.pair a m) (popBit A a) (1 + 3 * m)
      (List.replicate (m + 1) a) := by
  induction m with
  | zero =>
    simpa [popRepeat] using
      (popExec.precZero (g := .comp .oracle .left) (popExec.oracle (A := A) a))
  | succ m ih =>
    have hl : popExec A .left (Nat.pair a (Nat.pair m (popBit A a))) a 1 [] := by
      simpa only [Nat.unpair_pair] using
        popExec.left (A := A) (Nat.pair a (Nat.pair m (popBit A a)))
    have hg : popExec A (.comp .oracle .left)
        (Nat.pair a (Nat.pair m (popBit A a))) (popBit A a) 2 [a] := by
      simpa only [List.nil_append] using popExec.comp hl (popExec.oracle (A := A) a)
    have ht := popExec.precSucc ih hg
    have hc : 1 + (1 + 3 * m) + 2 = 1 + 3 * (m + 1) := by omega
    rw [hc, popReplicate_snoc] at ht
    exact ht

/-- Zero-query search is inhabited; search itself is charged. -/
theorem popSearch_zero (A : Nat → Bool) (a m : Nat) :
    popExec A (.rfind .zero) (Nat.pair a m) m 2 [] :=
  popExec.rfindZero (popExec.zero (Nat.pair a m))

/-- A genuinely divergent search has no finite cost witness. -/
theorem popSearch_diverges (a m r : Nat) :
    ¬ pco14App (fun _ => true) (pco14Rfind pco14Oracle) (Nat.pair a m) r := by
  simp [pco14App, pco14Eval_rfind, Nat.unpair_pair, Part.mem_map_iff, Nat.mem_rfind]

theorem popSearch_no_count (a m r w : Nat) (qs : List Nat) :
    ¬ popRun (fun _ => true) (pco14Rfind pco14Oracle) (Nat.pair a m) r w qs :=
  fun h => popSearch_diverges a m r (popRun_sound h)

end TreeCalculus.Bridge

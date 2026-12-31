/-
UNCOMPILED N2 push-wave draft (network S6 / SolveCheckBound review C1). No
local Lean/lake was run; no remote check. Imports ONLY the reviewed,
targeted-compiled `GatAffinePushRecordSolveCheckBound` (and through it
RecordSolveExact, SolverSize and their reviewed closures); changes no prior
byte. One new layer.

# A closed pipeline bound and a bound in the actual pipeline input's size

For the SAME `G b v`, the SAME canonical host-supplied input
`I := r15APRPipeInput G b v` and the SAME programs, runs and witness as
RecordSolveExact:

1. `r15APPC_pipeB`: the recursive pipeline bound `r15APRPipeB G b v` (network
   S6) is at most the closed polynomial `r15APPCPipeC n m`. Derived from the
   actual definitions, not assumed: `r15APRSchedB`/`r15APRAllB` unfolded as sums
   over the `n − 1` rounds and the `n` peers; each peer's actual inbox
   `r15APRSchedIns G v` has length `≤ 2m` (`r15APRInbox_length`) and carries
   senders `< n` (`r15APRSchedIns_lt`); each delivered message and peer state is
   bounded through the actual held lists (`r15APRHeld_size_le`,
   `r15APRHeld_full_size`, `r15APRInstRec_size`); the selection's `r15APRHistB`
   over the `n − 1` actual status logs through the inbox lengths. No size, fuel
   or endpoint hypothesis is added; the uniform per-message allowance
   `r15APRSchedX n m` is the network's own (closed) constant.
2. `r15APPC_input_lower`: `n + m + 7 ≤ sI := r15APSize I` (from the numerals
   `⌜n⌝ ⌜m⌝ ⌜v⌝` in `I`), hence `n + 1 ≤ sI` and `m + 1 ≤ sI`;
   `r15APPC_inst_upper`: the extracted instance has
   `r15APSize (r15APInstance G b) ≤ n + 3 + m(2n + 5)`.
3. `r15APPC_verC`: Exact's TIGHTER verifier bound `r15APRawBound inst raw n`
   (the one SolveCheckBound's `_full` dropped, review C2) is at most the closed
   `r15APPCVerC n m`, using the actual witness size (`r15APSZ_witness`) and the
   actual edge-list size.
4. Composition (`r15APPCSolveCheckPipe_exact`/`_full`, `_refuse_exact`/`_full`,
   `r15APPCSolvePipe_exact`/`_full`): the counts stay EXACTLY
   `N1 + Ns + Nv + 65` / `N1 + 21` / `N1 + Ns + 39` for the actual component runs
   (Exact's conjuncts), with `N1 ≤ r15APRPipeB ≤ r15APPCPipeC n m`,
   `Ns ≤ r15APSTSolveB n m` (SolverTail's all-run lemma, in dimensions, no
   squaring), `Nv ≤ r15APRawBound inst raw n ≤ r15APPCVerC n m`; the totals are
   `≤ r15APPCTotC n m` and, by monotonicity, `≤ r15APPCTotC sI sI`, a closed
   polynomial in the actual input's node count `sI`.

Scope. `r15APSize` is the serialized node count (unary numerals), not bits or
bytes; `sI` counts the canonical host-supplied input including its round-0
snapshot and inbox table. All bounds are loose closed polynomials (no
tightness, no Lean big-O). Counts are EvalC compiler-rule counts, not FO node
counts, copying, space or physical cost. Unchanged: acceptance hypothesis
`hconn` (single component carrying every edge) and refusal witness `he`;
canonical host-supplied input only (no raw decoding, inbox truncation,
malformed-input, authentication, funding or axiom claim).
-/
import TreeCalculus.GatAffinePushRecordSolveCheckBound

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Generic bounds on the network's recursive sums and lists -/

theorem r15APPC_schedB (A : Nat → Nat) (T : Nat) (hA : ∀ k, A k ≤ T) :
    ∀ K k0, r15APRSchedB A k0 K ≤ K * (T + 4000) + 2000
  | 0, k0 => by
    have e : r15APRSchedB A k0 0 = 2000 := rfl
    omega
  | K + 1, k0 => by
    have ih := r15APPC_schedB A T hA K (k0 + 1)
    have h := hA k0
    have e : r15APRSchedB A k0 (K + 1) = A k0 + r15APRSchedB A (k0 + 1) K + 4000 := rfl
    have hm : (K + 1) * (T + 4000) = K * (T + 4000) + (T + 4000) := Nat.succ_mul _ _
    omega

theorem r15APPC_allB (B : Nat → Nat) (R N : Nat) (hB : ∀ v, v < N → B v ≤ R) :
    ∀ cnt lo, lo + cnt ≤ N → r15APRAllB B lo cnt ≤ cnt * (R + 4000) + 1000
  | 0, lo, _ => by
    have e : r15APRAllB B lo 0 = 1000 := rfl
    omega
  | cnt + 1, lo, hc => by
    have ih := r15APPC_allB B R N hB cnt (lo + 1) (by omega)
    have h := hB lo (by omega)
    have e : r15APRAllB B lo (cnt + 1) = B lo + r15APRAllB B (lo + 1) cnt + 4000 := rfl
    have hm : (cnt + 1) * (R + 4000) = cnt * (R + 4000) + (R + 4000) := Nat.succ_mul _ _
    omega

theorem r15APPC_tlist_map {α : Type} (g : α → Tree) (W : Nat) :
    ∀ L : List α, (∀ a, a ∈ L → Tree.size (g a) + 1 ≤ W) →
      Tree.size (r15APRTList (L.map g)) ≤ L.length * W + 1
  | [], _ => Nat.le_add_left 1 _
  | a :: L, h => by
    have ih := r15APPC_tlist_map g W L (fun x hx => h x (List.Mem.tail _ hx))
    have ha := h a (List.Mem.head _)
    have hm : (L.length + 1) * W = L.length * W + W := Nat.succ_mul _ _
    have e : Tree.size (r15APRTList ((a :: L).map g)) =
        Tree.size (g a) + Tree.size (r15APRTList (L.map g)) + 1 := rfl
    rw [e, List.length_cons]
    omega

theorem r15APPC_states (S : Nat → Tree) (W N : Nat)
    (hS : ∀ w, w < N → Tree.size (S w) + 1 ≤ W) :
    ∀ cnt lo, lo + cnt ≤ N → Tree.size (r15APRTList (r15APRStates S lo cnt)) ≤ cnt * W + 1
  | 0, lo, _ => by
    have e : Tree.size (r15APRTList (r15APRStates S lo 0)) = 1 := rfl
    omega
  | cnt + 1, lo, hc => by
    have ih := r15APPC_states S W N hS cnt (lo + 1) (by omega)
    have h := hS lo (by omega)
    have hm : (cnt + 1) * W = cnt * W + W := Nat.succ_mul _ _
    have e : Tree.size (r15APRTList (r15APRStates S lo (cnt + 1))) =
        Tree.size (S lo) + Tree.size (r15APRTList (r15APRStates S (lo + 1) cnt)) + 1 := rfl
    omega

theorem r15APPC_hist (nT x : Tree) :
    ∀ K, r15APRHistB nT (r15APRTList (List.replicate K x)) ≤
      K * (3000 * Tree.size nT + 3000 * Tree.size x + 2000) + 2000
  | 0 => by
    have e : r15APRHistB nT (r15APRTList (List.replicate 0 x)) = 2000 := rfl
    omega
  | K + 1 => by
    have ih := r15APPC_hist nT x K
    have e : r15APRHistB nT (r15APRTList (List.replicate (K + 1) x)) =
        3000 * Tree.size nT + 3000 * Tree.size x + 2000 +
          r15APRHistB nT (r15APRTList (List.replicate K x)) := rfl
    have hm : (K + 1) * (3000 * Tree.size nT + 3000 * Tree.size x + 2000) =
        K * (3000 * Tree.size nT + 3000 * Tree.size x + 2000) +
          (3000 * Tree.size nT + 3000 * Tree.size x + 2000) := Nat.succ_mul _ _
    omega

/-! ## Closed constants -/

def r15APPCMsgW (n m : Nat) : Nat := 2 * n + 4 + m * (m + 2 * n + 8)

def r15APPCRoundC (n m : Nat) : Nat :=
  2000 * n + 2 * m * (2000 * n + 8000) + (2 * m + 1) * r15APRSchedX n m +
    17000 * (2 * m * r15APPCMsgW n m + 1) + 3000

def r15APPCAllC (n m : Nat) : Nat := n * (r15APPCRoundC n m + 4000) + 1000

def r15APPCSchedC (n m : Nat) : Nat := n * (r15APPCAllC n m + 4000) + 2000

def r15APPCLogC (n m : Nat) : Nat := n * (6 * m + 2) + 1

def r15APPCHistC (n m : Nat) : Nat :=
  n * (3000 * (n + 1) + 3000 * r15APPCLogC n m + 2000) + 2000

def r15APPCStW (n m : Nat) : Nat := n + 3 + m * (m + 2 * n + 8)

def r15APPCSelC (n m : Nat) : Nat :=
  r15APPCHistC n m + 5000 * n + 9000 * (n * r15APPCStW n m + 1) + 2000 * (m + 1) + 6000

/-- The closed pipeline bound. -/
def r15APPCPipeC (n m : Nat) : Nat := r15APPCSchedC n m + r15APPCSelC n m + 1000

def r15APPCEC (n m : Nat) : Nat := m * (2 * n + 5) + 1

/-- The closed bound on Exact's verifier bound `r15APRawBound inst raw n`. -/
def r15APPCVerC (n m : Nat) : Nat :=
  1000 * (n + 1) + 10000 * r15APPCEC n m + r15APPCEC n m * (4000 * (n + 1)) + 3000 +
    6000 * r15APSZWitB n m + r15APPCEC n m * 6000 + r15APSZWitB n m * (3000 * n + 30000) +
    20000

/-- The closed bound on the whole solve-and-check composite. -/
def r15APPCTotC (n m : Nat) : Nat :=
  r15APPCPipeC n m + r15APSTSolveB n m + r15APPCVerC n m + 65

/-! ## Actual sizes on this instance -/

theorem r15APPC_ins_len {n m : Nat} (G : r15AffineGraph n m) (v : Nat) :
    (r15APRSchedIns G v).length ≤ 2 * m := by
  unfold r15APRSchedIns
  split
  · rw [List.length_map]
    exact r15APRInbox_length G _
  · exact Nat.zero_le _

theorem r15APPC_held {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (p : Nat → Bool) :
    Tree.size (r15APRList (r15APRHeld (r15APRInstRec G b) p 0 m)) ≤ 1 + m * (m + 2 * n + 8) :=
  Nat.le_trans (r15APRHeld_size_le (r15APRInstRec G b) p m 0)
    (r15APRHeld_full_size (r15APRInstRec G b) m (m + 2 * n + 8)
      (fun k hk => r15APRInstRec_size G b k hk) m 0 (by omega))

theorem r15APPC_msg {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (p : Nat → Bool) (w v : Nat) (hw : w < n) (hv : v < n) :
    Tree.size (r15APRMsg w v (r15APRHeld (r15APRInstRec G b) p 0 m)) + 1 ≤ r15APPCMsgW n m := by
  have hH := r15APPC_held G b p
  have e : Tree.size (r15APRMsg w v (r15APRHeld (r15APRInstRec G b) p 0 m)) =
      Tree.size (Tree.num w) + Tree.size (Tree.num v) + 1 +
        Tree.size (r15APRList (r15APRHeld (r15APRInstRec G b) p 0 m)) + 1 := rfl
  have e1 := r15APRSize_num w
  have e2 := r15APRSize_num v
  have eW : r15APPCMsgW n m = 2 * n + 4 + m * (m + 2 * n + 8) := rfl
  omega

theorem r15APPC_state {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (p : Nat → Bool) (w : Nat) (hw : w < n) :
    Tree.size (r15APRState w (r15APRHeld (r15APRInstRec G b) p 0 m)) + 1 ≤ r15APPCStW n m := by
  have hH := r15APPC_held G b p
  have e : Tree.size (r15APRState w (r15APRHeld (r15APRInstRec G b) p 0 m)) =
      Tree.size (Tree.num w) + Tree.size (r15APRList (r15APRHeld (r15APRInstRec G b) p 0 m)) + 1 :=
    rfl
  have e1 := r15APRSize_num w
  have eW : r15APPCStW n m = n + 3 + m * (m + 2 * n + 8) := rfl
  omega

theorem r15APPC_num1 : Tree.size (Tree.num 1) + 1 ≤ 3 := by decide

theorem r15APPC_logrow {n m : Nat} (G : r15AffineGraph n m) (w : Nat) :
    Tree.size (r15APRTList ((r15APRSchedIns G w).map (fun _ => Tree.num 1))) + 1 ≤ 6 * m + 2 := by
  have h := r15APPC_tlist_map (fun _ : Nat => Tree.num 1) 3 (r15APRSchedIns G w)
    (fun _ _ => r15APPC_num1)
  have hl := r15APPC_ins_len G w
  have hm : (r15APRSchedIns G w).length * 3 ≤ 2 * m * 3 := Nat.mul_le_mul_right 3 hl
  omega

theorem r15APPC_logs {n m : Nat} (G : r15AffineGraph n m) :
    Tree.size (r15APRLogs (r15APRSchedIns G) 0 n) ≤ r15APPCLogC n m := by
  have h := r15APPC_states (fun v => r15APRTList ((r15APRSchedIns G v).map (fun _ => Tree.num 1)))
    (6 * m + 2) n (fun w _ => r15APPC_logrow G w) n 0 (by omega)
  have e : r15APPCLogC n m = n * (6 * m + 2) + 1 := rfl
  have e2 : Tree.size (r15APRLogs (r15APRSchedIns G) 0 n) =
      Tree.size (r15APRTList (r15APRStates
        (fun v => r15APRTList ((r15APRSchedIns G v).map (fun _ => Tree.num 1))) 0 n)) := rfl
  omega

/-! ## The pipeline bound, closed -/

theorem r15APPC_round {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (P : Nat → Nat → Bool) (v : Nat) (hv : v < n) :
    r15APRRoundB (r15APRInstRec G b) m n (r15APRSchedX n m) P (r15APRSchedIns G) v ≤
      r15APPCRoundC n m := by
  have hl := r15APPC_ins_len G v
  have hT := r15APPC_tlist_map
    (fun w => r15APRMsg w v (r15APRHeld (r15APRInstRec G b) (P w) 0 m)) (r15APPCMsgW n m)
    (r15APRSchedIns G v) (fun w hw => r15APPC_msg G b (P w) w v (r15APRSchedIns_lt G v w hw) hv)
  have eR : r15APRRoundB (r15APRInstRec G b) m n (r15APRSchedX n m) P (r15APRSchedIns G) v =
      2000 * (v + 1) + ((r15APRSchedIns G v).length * (2000 * n + 8000) + 1000) +
        ((r15APRSchedIns G v).length + 1) * r15APRSchedX n m +
        17000 * Tree.size (r15APRTList ((r15APRSchedIns G v).map
          (fun w => r15APRMsg w v (r15APRHeld (r15APRInstRec G b) (P w) 0 m)))) + 2000 := rfl
  have h1 : (r15APRSchedIns G v).length * (2000 * n + 8000) ≤ 2 * m * (2000 * n + 8000) :=
    Nat.mul_le_mul_right _ hl
  have h2 : ((r15APRSchedIns G v).length + 1) * r15APRSchedX n m ≤
      (2 * m + 1) * r15APRSchedX n m := Nat.mul_le_mul_right _ (by omega)
  have h3 : (r15APRSchedIns G v).length * r15APPCMsgW n m ≤ 2 * m * r15APPCMsgW n m :=
    Nat.mul_le_mul_right _ hl
  have eC : r15APPCRoundC n m =
      2000 * n + 2 * m * (2000 * n + 8000) + (2 * m + 1) * r15APRSchedX n m +
        17000 * (2 * m * r15APPCMsgW n m + 1) + 3000 := rfl
  omega

theorem r15APPC_all {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (k : Nat) :
    r15APRAllB (r15APRRoundB (r15APRInstRec G b) m n (r15APRSchedX n m) (r15APRSenderPred G k)
      (r15APRSchedIns G)) 0 n ≤ r15APPCAllC n m := by
  have h := r15APPC_allB (r15APRRoundB (r15APRInstRec G b) m n (r15APRSchedX n m)
      (r15APRSenderPred G k) (r15APRSchedIns G)) (r15APPCRoundC n m) n
    (fun v hv => r15APPC_round G b (r15APRSenderPred G k) v hv) n 0 (by omega)
  have e : r15APPCAllC n m = n * (r15APPCRoundC n m + 4000) + 1000 := rfl
  omega

/-- **The recursive pipeline bound is below a closed polynomial in `n, m`.** -/
theorem r15APPC_pipeB {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (v : Fin n) :
    r15APRPipeB G b v ≤ r15APPCPipeC n m := by
  have hv := v.isLt
  have eP : r15APRPipeB G b v =
      r15APRSchedB (fun k => r15APRAllB (r15APRRoundB (r15APRInstRec G b) m n
          (r15APRSchedX n m) (r15APRSenderPred G k) (r15APRSchedIns G)) 0 n) 0 (n - 1) +
        r15APRSelB n m v.val
          (r15APRStates (fun w => r15APRState w
            (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)
          (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n))) + 1000 :=
    rfl
  have hS := r15APPC_schedB (fun k => r15APRAllB (r15APRRoundB (r15APRInstRec G b) m n
      (r15APRSchedX n m) (r15APRSenderPred G k) (r15APRSchedIns G)) 0 n) (r15APPCAllC n m)
    (fun k => r15APPC_all G b k) (n - 1) 0
  have hK : (n - 1) * (r15APPCAllC n m + 4000) ≤ n * (r15APPCAllC n m + 4000) :=
    Nat.mul_le_mul_right _ (by omega)
  have eSc : r15APPCSchedC n m = n * (r15APPCAllC n m + 4000) + 2000 := rfl
  have eSel : r15APRSelB n m v.val
        (r15APRStates (fun w => r15APRState w
          (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)
        (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n))) =
      r15APRHistB (Tree.num n)
          (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n))) +
        5000 * (v.val + 1) +
        9000 * Tree.size (r15APRTList (r15APRStates (fun w => r15APRState w
          (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)) +
        2000 * (m + 1) + 6000 := rfl
  have hSt : Tree.size (r15APRTList (r15APRStates (fun w => r15APRState w
      (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)) ≤
      n * r15APPCStW n m + 1 :=
    r15APPC_states (fun w => r15APRState w
        (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m))
      (r15APPCStW n m) n
      (fun w hw => r15APPC_state G b (r15APRSenderPred G (0 + (n - 1)) w) w hw) n 0 (by omega)
  have hH := r15APPC_hist (Tree.num n) (r15APRLogs (r15APRSchedIns G) 0 n) (n - 1)
  have hLg := r15APPC_logs G
  have hnum := r15APRSize_num n
  have hHm : (n - 1) * (3000 * Tree.size (Tree.num n) +
        3000 * Tree.size (r15APRLogs (r15APRSchedIns G) 0 n) + 2000) ≤
      n * (3000 * (n + 1) + 3000 * r15APPCLogC n m + 2000) :=
    Nat.mul_le_mul (by omega) (by omega)
  have eH : r15APPCHistC n m =
      n * (3000 * (n + 1) + 3000 * r15APPCLogC n m + 2000) + 2000 := rfl
  have eSl : r15APPCSelC n m =
      r15APPCHistC n m + 5000 * n + 9000 * (n * r15APPCStW n m + 1) + 2000 * (m + 1) + 6000 :=
    rfl
  have ePC : r15APPCPipeC n m = r15APPCSchedC n m + r15APPCSelC n m + 1000 := rfl
  omega

/-! ## Input size, instance size and the verifier bound -/

theorem r15APPC_hdr_size (n m v : Nat) (R : Tree) :
    n + m + 7 ≤ r15APSize (.fork (.fork (Tree.num n) (.fork (Tree.num m) (Tree.num v))) R) := by
  have e : r15APSize (.fork (.fork (Tree.num n) (.fork (Tree.num m) (Tree.num v))) R) =
      (r15APSize (Tree.num n) + (r15APSize (Tree.num m) + r15APSize (Tree.num v) + 1) + 1) +
        r15APSize R + 1 := rfl
  have e1 := r15APSize_num n
  have e2 := r15APSize_num m
  have e3 := r15APSize_num v
  have hR := r15APSize_pos R
  omega

/-- **The actual pipeline input contains `⌜n⌝` and `⌜m⌝`.** -/
theorem r15APPC_input_lower {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) : n + m + 7 ≤ r15APSize (r15APRPipeInput G b v) :=
  r15APPC_hdr_size n m v.val _

theorem r15APPC_edge {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (e : Fin m) :
    r15APSize (r15APEdgeCodeOf G b e) + 1 ≤ 2 * n + 5 := by
  have e0 : r15APSize (r15APEdgeCodeOf G b e) =
      r15APSize (Tree.num (G.src e).val) +
        (r15APSize (Tree.num (G.dst e).val) + r15APSize (gtBool (b e)) + 1) + 1 := rfl
  have e1 := r15APSize_num (G.src e).val
  have e2 := r15APSize_num (G.dst e).val
  have hb := r15APSZ_gtBool (b e)
  have hs := (G.src e).isLt
  have hd := (G.dst e).isLt
  omega

theorem r15APPC_edges_size {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APSize (r15APList (r15APEdgeList G b)) ≤ r15APPCEC n m := by
  have h := r15APSZList_upper (r15APEdgeCodeOf G b) (2 * n + 5) (fun e => r15APPC_edge G b e)
    (List.finRange m)
  rw [r15APEdgeList_finRange, List.length_finRange] at h
  have e : r15APPCEC n m = m * (2 * n + 5) + 1 := rfl
  omega

/-- **The extracted instance is at most `n + 3 + m(2n+5)` nodes.** -/
theorem r15APPC_inst_upper {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APSize (r15APInstance G b) ≤ n + 3 + m * (2 * n + 5) := by
  have hs := r15APSZ_instance_size G b
  have hn := r15APSize_num n
  have hE := r15APPC_edges_size G b
  have e : r15APPCEC n m = m * (2 * n + 5) + 1 := rfl
  omega

/-- **Exact's verifier bound for the solver's own witness, closed in `n, m`.** -/
theorem r15APPC_verC {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n ≤
      r15APPCVerC n m := by
  have hE := r15APPC_edges_size G b
  have hR := r15APSZ_witness G b
  have hnum := r15APSize_num n
  have hI : r15APInstBound (r15APInstance G b) =
      1000 * r15APSize (Tree.num n) + 5000 * r15APSize (r15APList (r15APEdgeList G b)) +
        r15APSize (r15APList (r15APEdgeList G b)) * (4000 * r15APSize (Tree.num n)) + 3000 := rfl
  have hRB : r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n =
      r15APInstBound (r15APInstance G b) +
        6000 * r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)) +
        5000 * r15APSize (r15APList (r15APEdgeList G b)) +
        r15APSize (r15APList (r15APEdgeList G b)) * 6000 +
        r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)) * (3000 * n + 30000) + 20000 := rfl
  have hEA : r15APSize (r15APList (r15APEdgeList G b)) * (4000 * r15APSize (Tree.num n)) ≤
      r15APPCEC n m * (4000 * (n + 1)) := Nat.mul_le_mul hE (by omega)
  have hRm : r15APSize (r15APRawCode (r15AffinePushSolveRaw G b)) * (3000 * n + 30000) ≤
      r15APSZWitB n m * (3000 * n + 30000) := Nat.mul_le_mul_right _ hR
  have eV : r15APPCVerC n m =
      1000 * (n + 1) + 10000 * r15APPCEC n m + r15APPCEC n m * (4000 * (n + 1)) + 3000 +
        6000 * r15APSZWitB n m + r15APPCEC n m * 6000 + r15APSZWitB n m * (3000 * n + 30000) +
        20000 := rfl
  omega

/-! ## Monotonicity of the closed bounds -/

theorem r15APPC_pipeC_mono {n m n' m' : Nat} (hn : n ≤ n') (hm : m ≤ m') :
    r15APPCPipeC n m ≤ r15APPCPipeC n' m' := by
  have hQ : m * (m + 2 * n + 8) ≤ m' * (m' + 2 * n' + 8) := Nat.mul_le_mul hm (by omega)
  have eX : r15APRSchedX n m = 3000 * n + 10000 * (1 + m * (m + 2 * n + 8)) + 8000 := rfl
  have eX' : r15APRSchedX n' m' = 3000 * n' + 10000 * (1 + m' * (m' + 2 * n' + 8)) + 8000 := rfl
  have hX : r15APRSchedX n m ≤ r15APRSchedX n' m' := by omega
  have eW : r15APPCMsgW n m = 2 * n + 4 + m * (m + 2 * n + 8) := rfl
  have eW' : r15APPCMsgW n' m' = 2 * n' + 4 + m' * (m' + 2 * n' + 8) := rfl
  have hW : r15APPCMsgW n m ≤ r15APPCMsgW n' m' := by omega
  have h1 : 2 * m * (2000 * n + 8000) ≤ 2 * m' * (2000 * n' + 8000) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (2 * m + 1) * r15APRSchedX n m ≤ (2 * m' + 1) * r15APRSchedX n' m' :=
    Nat.mul_le_mul (by omega) hX
  have h3 : 2 * m * r15APPCMsgW n m ≤ 2 * m' * r15APPCMsgW n' m' :=
    Nat.mul_le_mul (by omega) hW
  have eR : r15APPCRoundC n m =
      2000 * n + 2 * m * (2000 * n + 8000) + (2 * m + 1) * r15APRSchedX n m +
        17000 * (2 * m * r15APPCMsgW n m + 1) + 3000 := rfl
  have eR' : r15APPCRoundC n' m' =
      2000 * n' + 2 * m' * (2000 * n' + 8000) + (2 * m' + 1) * r15APRSchedX n' m' +
        17000 * (2 * m' * r15APPCMsgW n' m' + 1) + 3000 := rfl
  have hR : r15APPCRoundC n m ≤ r15APPCRoundC n' m' := by omega
  have h4 : n * (r15APPCRoundC n m + 4000) ≤ n' * (r15APPCRoundC n' m' + 4000) :=
    Nat.mul_le_mul hn (by omega)
  have eA : r15APPCAllC n m = n * (r15APPCRoundC n m + 4000) + 1000 := rfl
  have eA' : r15APPCAllC n' m' = n' * (r15APPCRoundC n' m' + 4000) + 1000 := rfl
  have hA : r15APPCAllC n m ≤ r15APPCAllC n' m' := by omega
  have h5 : n * (r15APPCAllC n m + 4000) ≤ n' * (r15APPCAllC n' m' + 4000) :=
    Nat.mul_le_mul hn (by omega)
  have eS : r15APPCSchedC n m = n * (r15APPCAllC n m + 4000) + 2000 := rfl
  have eS' : r15APPCSchedC n' m' = n' * (r15APPCAllC n' m' + 4000) + 2000 := rfl
  have h6 : n * (6 * m + 2) ≤ n' * (6 * m' + 2) := Nat.mul_le_mul hn (by omega)
  have eL : r15APPCLogC n m = n * (6 * m + 2) + 1 := rfl
  have eL' : r15APPCLogC n' m' = n' * (6 * m' + 2) + 1 := rfl
  have hL : r15APPCLogC n m ≤ r15APPCLogC n' m' := by omega
  have h7 : n * (3000 * (n + 1) + 3000 * r15APPCLogC n m + 2000) ≤
      n' * (3000 * (n' + 1) + 3000 * r15APPCLogC n' m' + 2000) :=
    Nat.mul_le_mul hn (by omega)
  have eH : r15APPCHistC n m =
      n * (3000 * (n + 1) + 3000 * r15APPCLogC n m + 2000) + 2000 := rfl
  have eH' : r15APPCHistC n' m' =
      n' * (3000 * (n' + 1) + 3000 * r15APPCLogC n' m' + 2000) + 2000 := rfl
  have eT : r15APPCStW n m = n + 3 + m * (m + 2 * n + 8) := rfl
  have eT' : r15APPCStW n' m' = n' + 3 + m' * (m' + 2 * n' + 8) := rfl
  have hT : r15APPCStW n m ≤ r15APPCStW n' m' := by omega
  have h8 : n * r15APPCStW n m ≤ n' * r15APPCStW n' m' := Nat.mul_le_mul hn hT
  have eSl : r15APPCSelC n m =
      r15APPCHistC n m + 5000 * n + 9000 * (n * r15APPCStW n m + 1) + 2000 * (m + 1) + 6000 :=
    rfl
  have eSl' : r15APPCSelC n' m' =
      r15APPCHistC n' m' + 5000 * n' + 9000 * (n' * r15APPCStW n' m' + 1) + 2000 * (m' + 1) +
        6000 := rfl
  have eP : r15APPCPipeC n m = r15APPCSchedC n m + r15APPCSelC n m + 1000 := rfl
  have eP' : r15APPCPipeC n' m' = r15APPCSchedC n' m' + r15APPCSelC n' m' + 1000 := rfl
  omega

theorem r15APPC_verC_mono {n m n' m' : Nat} (hn : n ≤ n') (hm : m ≤ m') :
    r15APPCVerC n m ≤ r15APPCVerC n' m' := by
  have hQ : m * (2 * n + 5) ≤ m' * (2 * n' + 5) := Nat.mul_le_mul hm (by omega)
  have eE : r15APPCEC n m = m * (2 * n + 5) + 1 := rfl
  have eE' : r15APPCEC n' m' = m' * (2 * n' + 5) + 1 := rfl
  have hE : r15APPCEC n m ≤ r15APPCEC n' m' := by omega
  have h1 : r15APPCEC n m * (4000 * (n + 1)) ≤ r15APPCEC n' m' * (4000 * (n' + 1)) :=
    Nat.mul_le_mul hE (by omega)
  have hW := r15APSZ_witB_mono hn hm
  have h2 : r15APSZWitB n m * (3000 * n + 30000) ≤ r15APSZWitB n' m' * (3000 * n' + 30000) :=
    Nat.mul_le_mul hW (by omega)
  have eV : r15APPCVerC n m =
      1000 * (n + 1) + 10000 * r15APPCEC n m + r15APPCEC n m * (4000 * (n + 1)) + 3000 +
        6000 * r15APSZWitB n m + r15APPCEC n m * 6000 + r15APSZWitB n m * (3000 * n + 30000) +
        20000 := rfl
  have eV' : r15APPCVerC n' m' =
      1000 * (n' + 1) + 10000 * r15APPCEC n' m' + r15APPCEC n' m' * (4000 * (n' + 1)) + 3000 +
        6000 * r15APSZWitB n' m' + r15APPCEC n' m' * 6000 +
        r15APSZWitB n' m' * (3000 * n' + 30000) + 20000 := rfl
  omega

theorem r15APPC_totC_mono {n m n' m' : Nat} (hn : n ≤ n') (hm : m ≤ m') :
    r15APPCTotC n m ≤ r15APPCTotC n' m' := by
  have h1 := r15APPC_pipeC_mono hn hm
  have h2 := r15APSZ_solveB_mono hn hm
  have h3 := r15APPC_verC_mono hn hm
  have e : r15APPCTotC n m = r15APPCPipeC n m + r15APSTSolveB n m + r15APPCVerC n m + 65 := rfl
  have e' : r15APPCTotC n' m' =
      r15APPCPipeC n' m' + r15APSTSolveB n' m' + r15APPCVerC n' m' + 65 := rfl
  omega

/-! ## The communicated pipes with every term closed -/

/-- **Solve and check: existence of the actual composed run, all terms closed.** -/
theorem r15APPCSolveCheckPipe_exact {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n)
    (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1 Ns Nv,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧ N1 ≤ r15APPCPipeC n m ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (Ns + 18) ∧
      Ns ≤ r15APSTSolveB n m ∧
      Tree.EvalC r15APVerifier
        (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt (Nv + 18) ∧
      Nv ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n ∧
      Nv ≤ r15APPCVerC n m ∧
      Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v)
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        (N1 + Ns + Nv + 65) ∧
      N1 + Ns + Nv + 65 ≤ r15APPCTotC n m ∧
      N1 + Ns + Nv + 65 ≤
        r15APPCTotC (r15APSize (r15APRPipeInput G b v)) (r15APSize (r15APRPipeInput G b v)) := by
  obtain ⟨N1, Ns, Nv, h1, hN1, hs, hv, hNv, hcomp⟩ := r15APRSolveCheckPipe_exact G b v hconn
  have hP := r15APPC_pipeB G b v
  have hNs := (r15APSTSolver_unique G b hs).2
  have hV := r15APPC_verC G b
  have eT : r15APPCTotC n m = r15APPCPipeC n m + r15APSTSolveB n m + r15APPCVerC n m + 65 := rfl
  have hI := r15APPC_input_lower G b v
  have hM := r15APPC_totC_mono (n := n) (m := m) (n' := r15APSize (r15APRPipeInput G b v))
    (m' := r15APSize (r15APRPipeInput G b v)) (by omega) (by omega)
  have he : (N1 + 18) + ((((Ns + 18) + 3) + ((Nv + 18) + 3) + 2) + 1) + 2 =
      N1 + Ns + Nv + 65 := by omega
  rw [he] at hcomp
  exact ⟨N1, Ns, Nv, h1, hN1, by omega, hs, by omega, hv, hNv, by omega, hcomp, by omega,
    by omega⟩

/-- **Solve and check: every run of the composed tree on the actual input.** -/
theorem r15APPCSolveCheckPipe_full {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n)
    (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) r c) :
    ∃ N1 Ns Nv,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧ N1 ≤ r15APPCPipeC n m ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (Ns + 18) ∧
      Ns ≤ r15APSTSolveB n m ∧
      Tree.EvalC r15APVerifier
        (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt (Nv + 18) ∧
      Nv ≤ r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n ∧
      Nv ≤ r15APPCVerC n m ∧
      r = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt ∧
      c = N1 + Ns + Nv + 65 ∧
      c ≤ r15APPCTotC n m ∧
      c ≤ r15APPCTotC (r15APSize (r15APRPipeInput G b v)) (r15APSize (r15APRPipeInput G b v)) := by
  obtain ⟨N1, Ns, Nv, h1, hN1, hs, hv, hNv, hr, hc⟩ := r15APRSolveCheckPipe_full G b v hconn h
  have hP := r15APPC_pipeB G b v
  have hNs := (r15APSTSolver_unique G b hs).2
  have hV := r15APPC_verC G b
  have eT : r15APPCTotC n m = r15APPCPipeC n m + r15APSTSolveB n m + r15APPCVerC n m + 65 := rfl
  have hI := r15APPC_input_lower G b v
  have hM := r15APPC_totC_mono (n := n) (m := m) (n' := r15APSize (r15APRPipeInput G b v))
    (m' := r15APSize (r15APRPipeInput G b v)) (by omega) (by omega)
  exact ⟨N1, Ns, Nv, h1, hN1, by omega, hs, by omega, hv, hNv, by omega, hr, by omega, by omega,
    by omega⟩

/-- Refusal: existence, with the closed pipeline bound. -/
theorem r15APPCSolveCheckPipe_refuse_exact {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧ N1 ≤ r15APPCPipeC n m ∧
      Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) .leaf (N1 + 21) := by
  obtain ⟨N1, h1, hN1, hcomp⟩ := r15APRSolveCheckPipe_refuse_exact G b v e he
  have hP := r15APPC_pipeB G b v
  have hq : (N1 + 18) + 1 + 2 = N1 + 21 := by omega
  rw [hq] at hcomp
  exact ⟨N1, h1, hN1, by omega, hcomp⟩

/-- Refusal: every run, with the closed bound in the input size. -/
theorem r15APPCSolveCheckPipe_refuse_full {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) {r : Tree} {c : Nat}
    (h : Tree.EvalC r15APRSolveCheckPipe (r15APRPipeInput G b v) r c) :
    ∃ N1,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) .leaf (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧ N1 ≤ r15APPCPipeC n m ∧ r = .leaf ∧ c = N1 + 21 ∧
      c ≤ r15APPCPipeC n m + 21 ∧
      c ≤ r15APPCPipeC (r15APSize (r15APRPipeInput G b v)) (r15APSize (r15APRPipeInput G b v)) +
        21 := by
  obtain ⟨N1, h1, hN1, hr, hc⟩ := r15APRSolveCheckPipe_refuse_full G b v e he h
  have hP := r15APPC_pipeB G b v
  have hI := r15APPC_input_lower G b v
  have hM := r15APPC_pipeC_mono (n := n) (m := m) (n' := r15APSize (r15APRPipeInput G b v))
    (m' := r15APSize (r15APRPipeInput G b v)) (by omega) (by omega)
  exact ⟨N1, h1, hN1, by omega, hr, by omega, by omega, by omega⟩

/-- Solve only: existence, all terms closed. -/
theorem r15APPCSolvePipe_exact {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n)
    (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N1 Ns,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧ N1 ≤ r15APPCPipeC n m ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (Ns + 18) ∧
      Ns ≤ r15APSTSolveB n m ∧
      Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v)
        (r15APRawCode (r15AffinePushSolveRaw G b)) (N1 + Ns + 39) := by
  obtain ⟨N1, Ns, h1, hN1, hs, hcomp⟩ := r15APRSolvePipe_exact G b v hconn
  have hP := r15APPC_pipeB G b v
  have hNs := (r15APSTSolver_unique G b hs).2
  have hq : (N1 + 18) + (Ns + 18 + 1) + 2 = N1 + Ns + 39 := by omega
  rw [hq] at hcomp
  exact ⟨N1, Ns, h1, hN1, by omega, hs, by omega, hcomp⟩

/-- Solve only: every run, with the closed bounds in `n, m` and in the input size. -/
theorem r15APPCSolvePipe_full {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n)
    (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e)))
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APRSolvePipe (r15APRPipeInput G b v) r c) :
    ∃ N1 Ns,
      Tree.EvalC r15APRPipeline (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (N1 + 18) ∧
      N1 ≤ r15APRPipeB G b v ∧ N1 ≤ r15APPCPipeC n m ∧
      Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
        (Ns + 18) ∧
      Ns ≤ r15APSTSolveB n m ∧
      r = r15APRawCode (r15AffinePushSolveRaw G b) ∧ c = N1 + Ns + 39 ∧
      c ≤ r15APPCPipeC n m + r15APSTSolveB n m + 39 ∧
      c ≤ r15APPCPipeC (r15APSize (r15APRPipeInput G b v)) (r15APSize (r15APRPipeInput G b v)) +
        r15APSTSolveB (r15APSize (r15APRPipeInput G b v)) (r15APSize (r15APRPipeInput G b v)) +
        39 := by
  obtain ⟨N1, Ns, h1, hN1, hs, hr, hc⟩ := r15APRSolvePipe_full G b v hconn h
  have hP := r15APPC_pipeB G b v
  have hNs := (r15APSTSolver_unique G b hs).2
  have hI := r15APPC_input_lower G b v
  have hM1 := r15APPC_pipeC_mono (n := n) (m := m) (n' := r15APSize (r15APRPipeInput G b v))
    (m' := r15APSize (r15APRPipeInput G b v)) (by omega) (by omega)
  have hM2 := r15APSZ_solveB_mono (n := n) (m := m) (n' := r15APSize (r15APRPipeInput G b v))
    (m' := r15APSize (r15APRPipeInput G b v)) (by omega) (by omega)
  exact ⟨N1, Ns, h1, hN1, by omega, hs, by omega, hr, by omega, by omega, by omega⟩

/-! ## Closed-arithmetic controls (kernel `rfl`) -/

theorem r15APPC_control_values :
    r15APRSchedX 1 0 = 21000 ∧ r15APPCMsgW 1 0 = 6 := ⟨rfl, rfl⟩

end Gat
end TreeCalculus

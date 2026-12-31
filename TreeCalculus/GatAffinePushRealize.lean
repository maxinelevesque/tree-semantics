/-
UNCOMPILED N2 push-wave draft (roadmap D, sequential realization). No local
Lean/lake was run; remote elaboration awaits a parent-coordinated grant.

# One compiled run executes every actual edge test with one fuel account

For each serialized edge `fork ⌜s⌝ (fork ⌜d⌝ bit)` the driver selects, from the
bit, the accepted extraction program `r15NetTest bit` (equality or inequality
table), reads the returned table's values `a = x s`, `c = x d`, builds the
extraction's canonical input `r15NetTestInput a c (gtBool a)` and runs that
actual tree through the arena's budgeted interpreter `garSimF`. The
interpreter debits exactly the test's EvalC cost from the single fuel numeral
and passes the remainder to the next edge. A rejected test or insufficient
fuel stops the run with `leaf`; success returns `stem ⌜remaining fuel⌝`.

Everything is one `Tree.EvalC` execution of `r15APRealizer`: the instance
bytes, the generated test code, the returned table, the per-edge certificates
and the common allowance are the same data throughout. `r15APDebit` states the
sequential semantics; its lemmas give exact debit on success, rejection of
every incompatible table at every allowance, and failure below the total cost.
Here "paid" means a bounded EvalC execution debited from this numeral; it is
not token authentication, installation authority or physical payment.

Not proved here. The table is supplied as input; composing an encoded solver in
the same run is the next obligation. Private/distributed realization (roadmap
E) is not claimed: the driver reads the whole public table.
-/
import TreeCalculus.GatAffinePushVerifyCode
import TreeCalculus.GatNetwork15Extraction

namespace TreeCalculus
namespace Gat

/-! ## Data and sequential semantics -/

/-- One edge as endpoints and offset. -/
def r15APTriple {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (e : Fin m) :
    Fin n × Fin n × Bool := (G.src e, G.dst e, b e)

def r15APTripleCode {n : Nat} (t : Fin n × Fin n × Bool) : Tree :=
  r15APEdgeCode t.1.val t.2.1.val t.2.2

/-- Acceptance of the generated test and its exact EvalC charge. -/
def r15APTripleOutcome {n : Nat} (x : r15AffineAssignment n) (t : Fin n × Fin n × Bool) :
    Bool × Nat :=
  (decide (r15AffineXor (x t.1) (x t.2.1) = t.2.2),
    r15NetTestCost t.2.2 (x t.1) (x t.2.1) (gtBool (x t.1)))

/-- Sequential debit of one allowance; stops at the first failure. -/
def r15APDebit : List (Bool × Nat) → Nat → Option Nat
  | [], F => some F
  | (ok, c) :: rest, F => if c ≤ F then (if ok then r15APDebit rest (F - c) else none) else none

def r15APOptNum : Option Nat → Tree
  | none => .leaf
  | some k => .stem (Tree.num k)

theorem r15APDebit_success : ∀ (l : List (Bool × Nat)) (F : Nat), (∀ p ∈ l, p.1 = true) →
    (l.map Prod.snd).sum ≤ F → r15APDebit l F = some (F - (l.map Prod.snd).sum)
  | [], F, _, _ => by simp [r15APDebit]
  | (ok, c) :: l, F, hok, hsum => by
    have h1 : ok = true := hok (ok, c) List.mem_cons_self
    have hl : ∀ p ∈ l, p.1 = true := fun p hp => hok p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons] at hsum
    have hc : c ≤ F := by omega
    have ih := r15APDebit_success l (F - c) hl (by omega)
    have hstep : r15APDebit ((ok, c) :: l) F = r15APDebit l (F - c) := by
      simp [r15APDebit, hc, h1]
    rw [hstep, ih]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    omega

theorem r15APDebit_ok : ∀ (l : List (Bool × Nat)) (F F' : Nat),
    r15APDebit l F = some F' → ∀ p ∈ l, p.1 = true
  | [], _, _, _ => by simp
  | (ok, c) :: l, F, F', h => by
    by_cases hc : c ≤ F
    · cases ok with
      | false => simp [r15APDebit, hc] at h
      | true =>
        have hrest : r15APDebit l (F - c) = some F' := by simpa [r15APDebit, hc] using h
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact r15APDebit_ok l (F - c) F' hrest p hp
    · simp [r15APDebit, hc] at h

theorem r15APDebit_under : ∀ (l : List (Bool × Nat)) (F : Nat),
    F < (l.map Prod.snd).sum → r15APDebit l F = none
  | [], F, h => by simp at h
  | (ok, c) :: l, F, h => by
    simp only [List.map_cons, List.sum_cons] at h
    by_cases hc : c ≤ F
    · cases ok with
      | false => simp [r15APDebit, hc]
      | true =>
        have ih := r15APDebit_under l (F - c) (by omega)
        simp [r15APDebit, hc, ih]
    · simp [r15APDebit, hc]

/-! ## The driver functions (indices 18 and 19 after the verifier) -/

/-- F18: on `fork (fork table edges) ⌜F⌝`, run each edge's actual test through
`garSimF` with the threaded fuel. -/
def r15APTestsF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0)
        (.stem (.var 2))
        .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.var 0) .leaf .leaf
            (.case (.call 4 (.fork (.var 7) (.var 3))) .leaf
              (.case (.call 4 (.fork (.var 8) (.var 2))) .leaf
                (.case (.call 1 (.fork (.var 10)
                    (.fork (.case (.var 2) (Tree.quoteFO (r15NetTest false))
                        (.case (.var 0) (Tree.quoteFO (r15NetTest true)) .leaf .leaf) .leaf)
                      (.fork (.fork (.var 1) (.var 0)) (.var 1)))))
                  .leaf .leaf
                  (.case (.var 1) .leaf
                    (.case (.var 0) (.call 18 (.fork (.fork (.var 12) (.var 9)) (.var 1))) .leaf .leaf)
                    .leaf))
                .leaf)
              .leaf)))))

/-- F19: on `fork ⌜F⌝ (fork inst table)`, check exact length and canonical
entries, then run all tests. -/
def r15APRealizeF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.call 5 (.fork (.var 2) (.var 1))) .leaf
          (.call 18 (.fork (.fork (.var 3) (.var 1)) (.var 6)))
          .leaf)))

def r15APRealizeQ : List Tree.FO := r15APVProg ++ [r15APTestsF, r15APRealizeF]

def r15APRealizeProg : List Tree.FO := garProg ++ r15APRealizeQ

/-- The actual realization tree. -/
def r15APRealizer : Tree := Tree.fxEntry r15APRealizeProg 19

/-- Per-edge charge: interpreter, two lookups, the quoted test and dispatch. -/
def r15APTestStep (n : Nat) : Nat :=
  400000000 + 4000 * n + r15NetQuoteW (r15NetTest false) + r15NetQuoteW (r15NetTest true) + 10000

def r15APQuoteK : Tree → Nat
  | .leaf => 1
  | .stem t => r15APQuoteK t + 1
  | .fork a c => r15APQuoteK a + r15APQuoteK c + 1

/-- A quoted literal has an explicit node count and the codec's literal weight. -/
theorem r15APQuote (P : List Tree.FO) (env : List Tree) : ∀ t : Tree,
    Tree.gcRunC P env (Tree.quoteFO t) t (r15APQuoteK t) (r15NetQuoteW t)
  | .leaf => .leaf
  | .stem t => .stem (r15APQuote P env t)
  | .fork a c => .fork (r15APQuote P env a) (r15APQuote P env c)

theorem r15APTestLookup (flip a c : Bool) :
    r15NetLookup (r15NetTestRows flip) (r15NetTestInput a c (gtBool a)) =
      if r15AffineXor a c = flip then Tree.tt else Tree.leaf := by
  cases flip <;> cases a <;> cases c <;> first | rfl | decide

theorem r15APNthT_tableFn {n : Nat} (x : r15AffineAssignment n) (v : Fin n) :
    r15APNthT (r15APTableCode (Array.ofFn x)) (Tree.num v.val) = .stem (gtBool (x v)) := by
  rw [r15APNthT_table (Array.ofFn x) v.val (by simp)]
  simp

/-! ## The run of the test loop -/

theorem r15APTests_run (Q : List Tree.FO) (h4 : (garProg ++ Q)[4]? = some r15APNthF)
    (h18 : (garProg ++ Q)[18]? = some r15APTestsF) {n : Nat} (x : r15AffineAssignment n)
    (ts : List (Fin n × Fin n × Bool)) : ∀ F, ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APTableCode (Array.ofFn x)) (r15APList (ts.map r15APTripleCode)))
        (Tree.num F)]
      r15APTestsF (r15APOptNum (r15APDebit (ts.map (r15APTripleOutcome x)) F)) k N ∧
      N ≤ (ts.length + 1) * r15APTestStep n := by
  induction ts with
  | nil =>
    intro F
    exact r15APLe (garCVF rfl (garCVF rfl (garCVL rfl (.stem (.var rfl)))))
      (by simp only [r15APTestStep, List.length_nil] <;> omega)
  | cons t rest ih =>
    intro F
    obtain ⟨s, d, bit⟩ := t
    have hs := r15APNthT_tableFn x s
    have hd := r15APNthT_tableFn x d
    obtain ⟨k1, N1, h1, hN1⟩ :=
      r15APNth_run Q h4 (Tree.num s.val) (r15APTableCode (Array.ofFn x))
    obtain ⟨k2, N2, h2, hN2⟩ :=
      r15APNth_run Q h4 (Tree.num d.val) (r15APTableCode (Array.ofFn x))
    rw [hs] at h1
    rw [hd] at h2
    have hsz1 := r15APSize_num s.val
    have hsz2 := r15APSize_num d.val
    have hsl := s.isLt
    have hdl := d.isLt
    have hev : Tree.EvalC (r15NetTest bit) (r15NetTestInput (x s) (x d) (gtBool (x s)))
        (r15NetLookup (r15NetTestRows bit) (r15NetTestInput (x s) (x d) (gtBool (x s))))
        (r15NetTestCost bit (x s) (x d) (gtBool (x s))) := r15NetTable_evalC _ _
    have hj := r15NetTest_cost_bound bit (x s) (x d)
    unfold r15NetTestBudget at hj
    by_cases hF : r15NetTestCost bit (x s) (x d) (gtBool (x s)) ≤ F
    · obtain ⟨k3, N3, h3, _, hN3⟩ :=
        garSim_ok hev (F - r15NetTestCost bit (x s) (x d) (gtBool (x s)))
      have hFe : F - r15NetTestCost bit (x s) (x d) (gtBool (x s)) +
          r15NetTestCost bit (x s) (x d) (gtBool (x s)) = F := by omega
      rw [hFe, r15APTestLookup] at h3
      have h3' := r15APRun_append h3 Q
      obtain ⟨k4, N4, h5, hN4⟩ := ih (F - r15NetTestCost bit (x s) (x d) (gtBool (x s)))
      by_cases hacc : r15AffineXor (x s) (x d) = bit
      · rw [ite_eq_left hacc] at h3'
        have hv : r15APDebit (((s, d, bit) :: rest).map (r15APTripleOutcome x)) F =
            r15APDebit (rest.map (r15APTripleOutcome x))
              (F - r15NetTestCost bit (x s) (x d) (gtBool (x s))) := by
          simp [r15APDebit, r15APTripleOutcome, hF, hacc]
        rw [hv]
        cases bit with
        | false =>
          exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
              (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
                (garCCF h3' rfl (.fork (.var rfl) (.fork (garCVL rfl (r15APQuote _ _ _))
                    (.fork (.fork (.var rfl) (.var rfl)) (.var rfl))))
                  (garCVS rfl (garCVL rfl
                    (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) h18 h5)))))))))))
            (by simp only [r15APTestStep, List.length_cons, Nat.add_mul, Nat.one_mul] at * <;> omega)
        | true =>
          exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
              (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
                (garCCF h3' rfl (.fork (.var rfl) (.fork (garCVS rfl (garCVL rfl
                    (r15APQuote _ _ _))) (.fork (.fork (.var rfl) (.var rfl)) (.var rfl))))
                  (garCVS rfl (garCVL rfl
                    (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) h18 h5)))))))))))
            (by simp only [r15APTestStep, List.length_cons, Nat.add_mul, Nat.one_mul] at * <;> omega)
      · rw [ite_eq_right hacc] at h3'
        have hv : r15APDebit (((s, d, bit) :: rest).map (r15APTripleOutcome x)) F = none := by
          simp [r15APDebit, r15APTripleOutcome, hF, hacc]
        rw [hv]
        cases bit with
        | false =>
          exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
              (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
                (garCCF h3' rfl (.fork (.var rfl) (.fork (garCVL rfl (r15APQuote _ _ _))
                    (.fork (.fork (.var rfl) (.var rfl)) (.var rfl))))
                  (garCVL rfl .leaf)))))))))
            (by simp only [r15APTestStep, List.length_cons, Nat.add_mul, Nat.one_mul] at * <;> omega)
        | true =>
          exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
              (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
                (garCCF h3' rfl (.fork (.var rfl) (.fork (garCVS rfl (garCVL rfl
                    (r15APQuote _ _ _))) (.fork (.fork (.var rfl) (.var rfl)) (.var rfl))))
                  (garCVL rfl .leaf)))))))))
            (by simp only [r15APTestStep, List.length_cons, Nat.add_mul, Nat.one_mul] at * <;> omega)
    · obtain ⟨k3, N3, h3, _, hN3⟩ := garSim_fail F (r15NetTest bit)
        (r15NetTestInput (x s) (x d) (gtBool (x s)))
        (fun r j' hr => by
          have he := (Tree.EvalC.det hr hev).2
          omega)
      have h3' := r15APRun_append h3 Q
      have hv : r15APDebit (((s, d, bit) :: rest).map (r15APTripleOutcome x)) F = none := by
        simp [r15APDebit, r15APTripleOutcome, hF]
      rw [hv]
      cases bit with
      | false =>
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
            (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
              (garCCL h3' rfl (.fork (.var rfl) (.fork (garCVL rfl (r15APQuote _ _ _))
                  (.fork (.fork (.var rfl) (.var rfl)) (.var rfl))))
                .leaf))))))))
          (by simp only [r15APTestStep, List.length_cons, Nat.add_mul, Nat.one_mul] at * <;> omega)
      | true =>
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 h4 (.fork (.var rfl) (.var rfl))
            (garCCS h2 h4 (.fork (.var rfl) (.var rfl))
              (garCCL h3' rfl (.fork (.var rfl) (.fork (garCVS rfl (garCVL rfl
                  (r15APQuote _ _ _))) (.fork (.fork (.var rfl) (.var rfl)) (.var rfl))))
                .leaf))))))))
          (by simp only [r15APTestStep, List.length_cons, Nat.add_mul, Nat.one_mul] at * <;> omega)

/-! ## The whole realization run -/

theorem r15APRealizeQ_hyp : r15APVHyp r15APRealizeQ := r15APVProg_hyp _

theorem r15APEdgeList_triples {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    (List.ofFn (r15APTriple G b)).map r15APTripleCode = r15APEdgeList G b :=
  List.map_ofFn.trans rfl

theorem r15APLenOkT_tableFn {n : Nat} (x : r15AffineAssignment n) :
    r15APLenOkT (r15APTableCode (Array.ofFn x)) (Tree.num n) = true := by
  unfold r15APTableCode
  rw [r15APLenOkT_list]
  simp

/-- The realization of an arbitrary instance and table `Array.ofFn x` is one
EvalC run whose output is the sequential debit of the actual tests. -/
theorem r15APRealize_run {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) (F : Nat) :
    ∃ N, Tree.EvalC r15APRealizer
        (.fork (Tree.num F) (.fork (r15APInstance G b) (r15APTableCode (Array.ofFn x))))
        (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F))
        (N + 18) ∧
      N ≤ (m + 1) * r15APTestStep n + 3000 * r15APSize (r15APTableCode (Array.ofFn x)) + 3000 := by
  have H := r15APRealizeQ_hyp
  obtain ⟨k1, N1, h1, hN1⟩ := r15APLenOk_run r15APRealizeQ H.lenOk
    (r15APTableCode (Array.ofFn x)) (Tree.num n)
  rw [r15APLenOkT_tableFn] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APTests_run r15APRealizeQ H.nth rfl x
    (List.ofFn (r15APTriple G b)) F
  rw [r15APEdgeList_triples] at h2
  rw [List.length_ofFn] at hN2
  have hrun : Tree.gcRunC r15APRealizeProg
      [.fork (Tree.num F) (.fork (r15APInstance G b) (r15APTableCode (Array.ofFn x)))]
      r15APRealizeF
      (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F))
      _ _ :=
    garCVF rfl (garCVF rfl (garCVF rfl (garCCS h1 H.lenOk (.fork (.var rfl) (.var rfl))
      (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) rfl h2))))
  exact ⟨_, gcEntry_sim (show r15APRealizeProg[19]? = some r15APRealizeF from rfl) hrun,
    by omega⟩

/-- A table that is not exactly `n` canonical Booleans is refused before any
test is run, whatever the allowance. -/
theorem r15APRealize_malformed {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (table : Tree) (F : Nat) (hbad : r15APLenOkT table (Tree.num n) = false) :
    ∃ N, Tree.EvalC r15APRealizer (.fork (Tree.num F) (.fork (r15APInstance G b) table))
      .leaf (N + 18) ∧ N ≤ 3000 * r15APSize table + 3000 := by
  have H := r15APRealizeQ_hyp
  obtain ⟨k1, N1, h1, hN1⟩ := r15APLenOk_run r15APRealizeQ H.lenOk table (Tree.num n)
  rw [hbad] at h1
  have hrun : Tree.gcRunC r15APRealizeProg
      [.fork (Tree.num F) (.fork (r15APInstance G b) table)] r15APRealizeF .leaf _ _ :=
    garCVF rfl (garCVF rfl (garCVF rfl (garCCL h1 H.lenOk (.fork (.var rfl) (.var rfl)) .leaf)))
  exact ⟨_, gcEntry_sim (show r15APRealizeProg[19]? = some r15APRealizeF from rfl) hrun,
    by omega⟩

/-! ## Semantics of the outcome list -/

def r15APTotalCost {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) : Nat :=
  (((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)).map Prod.snd).sum

theorem r15APOutcomes_ok_iff {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) :
    (∀ p ∈ (List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x), p.1 = true) ↔
      r15AffineCompatible G b x := by
  constructor
  · intro h e
    have he : decide (r15AffineXor (x (G.src e)) (x (G.dst e)) = b e) = true :=
      h _ (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨e, rfl⟩, rfl⟩)
    exact of_decide_eq_true he
  · intro hx p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e, rfl⟩ := List.mem_ofFn.1 ht
    show decide (r15AffineXor (x (G.src e)) (x (G.dst e)) = b e) = true
    exact decide_eq_true (hx e)

/-- A compatible table succeeds exactly when funded, with exact debit. -/
theorem r15APRealize_success {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) (hx : r15AffineCompatible G b x) (F : Nat)
    (hF : r15APTotalCost G b x ≤ F) :
    ∃ N, Tree.EvalC r15APRealizer
        (.fork (Tree.num F) (.fork (r15APInstance G b) (r15APTableCode (Array.ofFn x))))
        (.stem (Tree.num (F - r15APTotalCost G b x))) (N + 18) ∧
      N ≤ (m + 1) * r15APTestStep n + 3000 * r15APSize (r15APTableCode (Array.ofFn x)) + 3000 := by
  obtain ⟨N, h, hN⟩ := r15APRealize_run G b x F
  rw [r15APDebit_success _ F ((r15APOutcomes_ok_iff G b x).2 hx) hF] at h
  exact ⟨N, h, hN⟩

/-- Every incompatible table is refused at every allowance. -/
theorem r15APRealize_incompatible {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) (hx : ¬ r15AffineCompatible G b x) (F : Nat) :
    ∃ N, Tree.EvalC r15APRealizer
        (.fork (Tree.num F) (.fork (r15APInstance G b) (r15APTableCode (Array.ofFn x))))
        .leaf (N + 18) := by
  obtain ⟨N, h, _⟩ := r15APRealize_run G b x F
  cases hd : r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F with
  | none =>
    rw [hd] at h
    exact ⟨N, h⟩
  | some F' =>
    exact False.elim (hx ((r15APOutcomes_ok_iff G b x).1 (r15APDebit_ok _ F F' hd)))

/-- Below the total cost the same compatible table is refused. -/
theorem r15APRealize_underfunded {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) (F : Nat) (hF : F < r15APTotalCost G b x) :
    ∃ N, Tree.EvalC r15APRealizer
        (.fork (Tree.num F) (.fork (r15APInstance G b) (r15APTableCode (Array.ofFn x))))
        .leaf (N + 18) := by
  obtain ⟨N, h, _⟩ := r15APRealize_run G b x F
  rw [r15APDebit_under _ F hF] at h
  exact ⟨N, h⟩

/-- Each generated test is funded by the extraction's canonical allowance, so
`m * 100000` always suffices for a compatible table. -/
theorem r15APTotalCost_le {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) : r15APTotalCost G b x ≤ m * r15NetTestBudget := by
  unfold r15APTotalCost
  have hbound : ∀ l : List (Fin n × Fin n × Bool),
      ((l.map (r15APTripleOutcome x)).map Prod.snd).sum ≤ l.length * r15NetTestBudget := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      have ht : (r15APTripleOutcome x t).2 ≤ r15NetTestBudget :=
        r15NetTest_cost_bound t.2.2 (x t.1) (x t.2.1)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  simpa [List.length_ofFn] using hbound (List.ofFn (r15APTriple G b))

theorem r15APTotalCost_ge {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) : 18 * m ≤ r15APTotalCost G b x := by
  unfold r15APTotalCost
  have hbound : ∀ l : List (Fin n × Fin n × Bool),
      18 * l.length ≤ ((l.map (r15APTripleOutcome x)).map Prod.snd).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      have ht : 18 ≤ (r15APTripleOutcome x t).2 := by
        show 18 ≤ r15NetTableW (r15NetTestRows t.2.2)
          (r15NetTestInput (x t.1) (x t.2.1) (gtBool (x t.1))) + 18
        omega
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  simpa [List.length_ofFn] using hbound (List.ofFn (r15APTriple G b))

/-! ## The solver's table answer, realized in the same run format -/

theorem r15APSolveRaw_table {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) (hd : r15AffinePushDecide G b = .assignment x) :
    r15APRawCode (r15AffinePushSolveRaw G b) = .fork .leaf (r15APTableCode (Array.ofFn x)) := by
  simp only [r15AffinePushSolveRaw, hd, r15APRawCode]

/-- When the all-component solver returns an assignment, the payload of its
serialized answer — the same bytes the verifier accepts — is realized by one
funded run of every actual edge test, with exact remaining allowance. -/
theorem r15APRealize_solver {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (x : r15AffineAssignment n) (hd : r15AffinePushDecide G b = .assignment x) (F : Nat)
    (hF : r15APTotalCost G b x ≤ F) :
    r15APRawCode (r15AffinePushSolveRaw G b) = .fork .leaf (r15APTableCode (Array.ofFn x)) ∧
      ∃ N, Tree.EvalC r15APRealizer
        (.fork (Tree.num F) (.fork (r15APInstance G b) (r15APTableCode (Array.ofFn x))))
        (.stem (Tree.num (F - r15APTotalCost G b x))) (N + 18) := by
  have hc := r15AffinePushDecide_correct G b
  rw [hd] at hc
  obtain ⟨N, h, _⟩ := r15APRealize_success G b x hc F hF
  exact ⟨r15APSolveRaw_table G b x hd, N, h⟩

end Gat
end TreeCalculus

/-
# A compiled permitted update, then realization of the returned instance

Four first-order functions (indices 34–37, after the composed driver):
* F34 `sub`: unary subtraction with refusal (`leaf`) when the debit exceeds the allowance;
* F35 `toggle`: flip the offset bit of the `i`-th serialized edge, leaving endpoints, order
  and every other record unchanged;
* F36 `update`: on `fork (fork ⌜F⌝ inst) ⌜i⌝`, ADMIT only if `i` indexes an existing edge,
  DEBIT the stipulated policy amount `r15APPolicy` from `F` (refuse if underfunded), and
  RETURN `fork ⌜F - policy⌝ inst'` with the same `⌜n⌝` and toggled edge list;
* F37 `compose`: run `update`, then the existing realization driver (F19) on the returned
  instance, the returned remainder and the supplied table, in one execution.

Cost notions kept apart. `r15APPolicy = 1000` is a stipulated allowance debit (a policy
charge on the numeral), NOT the EvalC cost of executing the update; the update's own
rule count is the existential weight of its run (no bound is claimed here).

Protected observations: the vertex numeral, edge count/order and all endpoints are
returned unchanged; only the selected edge's bit changes (`r15APFlipAt`).
-/
import TreeCalculus.GatAffinePushDrive
import TreeCalculus.GatAffine15Network

namespace TreeCalculus
namespace Gat

def r15APPolicy : Nat := 1000

def r15APSubF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.stem (.var 1))
      (.case (.var 2) .leaf (.call 34 (.fork (.var 0) (.var 1))) .leaf)
      .leaf)

def r15APToggleF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0)
      (.case (.var 1) .leaf .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.var 0) .leaf .leaf
            (.fork (.fork (.var 3) (.fork (.var 1) (.case (.var 0) (.stem .leaf) .leaf .leaf)))
              (.var 4)))))
      (.case (.var 2) .leaf .leaf
        (.fork (.var 1) (.call 35 (.fork (.var 0) (.var 2)))))
      .leaf)

/-- env: `[i, FI, arg]`, then `[inst, ⌜F⌝, …]`, then `[E, ⌜n⌝, …]`; edge lookup admits. -/
def r15APUpdateF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 4 (.fork (.var 0) (.var 4))) .leaf
          (.case (.call 34 (.fork (.var 4) (Tree.quoteFO (Tree.num r15APPolicy)))) .leaf
            (.fork (.var 0) (.fork (.var 3) (.call 35 (.fork (.var 2) (.var 6)))))
            .leaf)
          .leaf)))

def r15APComposeF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 36 (.var 1)) .leaf .leaf
      (.call 19 (.fork (.var 1) (.fork (.var 0) (.var 2)))))

def r15APUpdQ : List Tree.FO :=
  r15APFullQ ++ [r15APSubF, r15APToggleF, r15APUpdateF, r15APComposeF]

def r15APUpdProg : List Tree.FO := garProg ++ r15APUpdQ

/-- The actual composed update-then-realize tree. -/
def r15APUpdater : Tree := Tree.fxEntry r15APUpdProg 37

theorem r15APUpdQ_V : r15APVHyp r15APUpdQ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Native descriptions -/

def r15APFlipT {n : Nat} (t : Fin n × Fin n × Bool) : Fin n × Fin n × Bool := (t.1, t.2.1, !t.2.2)

def r15APFlipAt {n : Nat} : List (Fin n × Fin n × Bool) → Nat → List (Fin n × Fin n × Bool)
  | [], _ => []
  | t :: l, 0 => r15APFlipT t :: l
  | t :: l, k + 1 => t :: r15APFlipAt l k

theorem r15APFlipAt_getElem? {n : Nat} : ∀ (l : List (Fin n × Fin n × Bool)) (k i : Nat),
    (r15APFlipAt l k)[i]? = if i = k then l[i]?.map r15APFlipT else l[i]?
  | [], _, _ => by simp [r15APFlipAt]
  | t :: l, 0, 0 => by simp [r15APFlipAt]
  | t :: l, 0, i + 1 => by simp [r15APFlipAt]
  | t :: l, k + 1, 0 => by simp [r15APFlipAt]
  | t :: l, k + 1, i + 1 => by
    simp only [r15APFlipAt, List.getElem?_cons_succ, r15APFlipAt_getElem? l k i]
    simp

theorem r15APFlipAt_toggle {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (e : Fin m) : List.ofFn (r15APTriple G (r15AffineToggleEdge b e)) =
      r15APFlipAt (List.ofFn (r15APTriple G b)) e.val := by
  apply List.ext_getElem?
  intro i
  rw [r15APFlipAt_getElem?]
  by_cases hi : i = e.val
  · subst hi
    simp [r15APTriple, r15AffineToggleEdge, r15APFlipT]
  · by_cases him : i < m
    · have hne : (⟨i, him⟩ : Fin m) ≠ e := fun h => hi (by rw [← h])
      simp [r15APTriple, r15AffineToggleEdge, hi, him, hne]
    · simp [hi, him]

theorem r15APInstance_toggle {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (e : Fin m) : r15APInstance G (r15AffineToggleEdge b e) =
      .fork (Tree.num n) (r15APList ((r15APFlipAt (List.ofFn (r15APTriple G b)) e.val).map
        r15APTripleCode)) := by
  unfold r15APInstance
  rw [← r15APEdgeList_triples, r15APFlipAt_toggle]

/-! ## Runs -/

theorem r15APSub_run (Q : List Tree.FO) (h34 : (garProg ++ Q)[34]? = some r15APSubF) :
    ∀ b a : Nat, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (Tree.num a) (Tree.num b)] r15APSubF
      (if b ≤ a then .stem (Tree.num (a - b)) else .leaf) k N
  | 0, a => by
    have hv : (if 0 ≤ a then Tree.stem (Tree.num (a - 0)) else Tree.leaf) = .stem (Tree.num a) := by
      simp
    rw [hv]
    exact r15APEx (garCVF rfl (garCVL rfl (.stem (.var rfl))))
  | b + 1, 0 => by
    have hv : (if b + 1 ≤ 0 then Tree.stem (Tree.num (0 - (b + 1))) else Tree.leaf) = .leaf := by
      simp
    rw [hv]
    exact r15APEx (garCVF rfl (garCVS rfl (garCVL rfl .leaf)))
  | b + 1, a + 1 => by
    obtain ⟨k, N, hr⟩ := r15APSub_run Q h34 b a
    have hv : (if b + 1 ≤ a + 1 then Tree.stem (Tree.num (a + 1 - (b + 1))) else Tree.leaf) =
        (if b ≤ a then Tree.stem (Tree.num (a - b)) else Tree.leaf) := by
      simp [Nat.add_sub_add_right]
    rw [hv]
    exact r15APEx (garCVF rfl (garCVS rfl (garCVS rfl (.call (.fork (.var rfl) (.var rfl)) h34 hr))))

theorem r15APToggle_run (Q : List Tree.FO) (h35 : (garProg ++ Q)[35]? = some r15APToggleF)
    {n : Nat} : ∀ (l : List (Fin n × Fin n × Bool)) (k : Nat), k < l.length →
    ∃ kk N, Tree.gcRunC (garProg ++ Q) [.fork (r15APList (l.map r15APTripleCode)) (Tree.num k)]
      r15APToggleF (r15APList ((r15APFlipAt l k).map r15APTripleCode)) kk N
  | [], k, h => absurd h (by simp)
  | (s, d, bit) :: l, 0, _ => by
    cases bit with
    | false =>
      exact r15APEx (garCVF rfl (garCVL rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (.fork (.var rfl) (garCVL rfl (.stem .leaf)))) (.var rfl)))))))
    | true =>
      exact r15APEx (garCVF rfl (garCVL rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (.fork (.var rfl) (garCVS rfl .leaf))) (.var rfl)))))))
  | t :: l, k + 1, h => by
    obtain ⟨kk, N, hr⟩ := r15APToggle_run Q h35 l k (by simp at h; omega)
    exact r15APEx (garCVF rfl (garCVS rfl (garCVF rfl
      (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) h35 hr)))))

/-- Admitted, funded update: the returned instance is the SAME graph with edge
`e` toggled, and the remainder is the allowance minus the policy debit. -/
theorem r15APUpdate_run (Q : List Tree.FO) (H : r15APVHyp Q)
    (h34 : (garProg ++ Q)[34]? = some r15APSubF) (h35 : (garProg ++ Q)[35]? = some r15APToggleF)
    {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (e : Fin m) (F : Nat)
    (hF : r15APPolicy ≤ F) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val)]
      r15APUpdateF (.fork (Tree.num (F - r15APPolicy)) (r15APInstance G (r15AffineToggleEdge b e)))
      k N := by
  obtain ⟨k1, N1, h1, _⟩ := r15APNth_run Q H.nth (Tree.num e.val) (r15APList (r15APEdgeList G b))
  rw [r15APNthT_edges] at h1
  obtain ⟨k2, N2, h2⟩ := r15APSub_run Q h34 r15APPolicy F
  rw [ite_eq_left hF] at h2
  obtain ⟨k3, N3, h3⟩ := r15APToggle_run Q h35 (List.ofFn (r15APTriple G b)) e.val (by simp)
  rw [r15APEdgeList_triples] at h3
  rw [r15APInstance_toggle]
  exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
      (garCCS h2 h34 (.fork (.var rfl) (r15APQuote _ _ _))
        (.fork (.var rfl) (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) h35 h3))))))))

/-- Underfunded: the update is refused and nothing is returned. -/
theorem r15APUpdate_refused (Q : List Tree.FO) (H : r15APVHyp Q)
    (h34 : (garProg ++ Q)[34]? = some r15APSubF)
    {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (e : Fin m) (F : Nat)
    (hF : F < r15APPolicy) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val)]
      r15APUpdateF .leaf k N := by
  obtain ⟨k1, N1, h1, _⟩ := r15APNth_run Q H.nth (Tree.num e.val) (r15APList (r15APEdgeList G b))
  rw [r15APNthT_edges] at h1
  obtain ⟨k2, N2, h2⟩ := r15APSub_run Q h34 r15APPolicy F
  rw [ite_eq_right (by omega)] at h2
  exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
      (garCCL h2 h34 (.fork (.var rfl) (r15APQuote _ _ _)) .leaf)))))

/-- One compiled execution: update, then realize the returned instance with the
returned remainder and the supplied table. -/
theorem r15APUpdater_code {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (e : Fin m)
    (F : Nat) (hF : r15APPolicy ≤ F) (x : r15AffineAssignment n) :
    ∃ N, Tree.EvalC r15APUpdater
      (.fork (.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val))
        (r15APTableCode (Array.ofFn x)))
      (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G (r15AffineToggleEdge b e))).map
        (r15APTripleOutcome x)) (F - r15APPolicy))) (N + 18) := by
  obtain ⟨k1, N1, h1⟩ := r15APUpdate_run r15APUpdQ r15APUpdQ_V rfl rfl G b e F hF
  obtain ⟨k2, N2, h2⟩ := r15APRealize_gc r15APUpdQ r15APUpdQ_V rfl G (r15AffineToggleEdge b e) x
    (F - r15APPolicy)
  have hrun : Tree.gcRunC r15APUpdProg
      [.fork (.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val))
        (r15APTableCode (Array.ofFn x))] r15APComposeF
      (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G (r15AffineToggleEdge b e))).map
        (r15APTripleOutcome x)) (F - r15APPolicy))) _ _ :=
    garCVF rfl (garCCF h1 rfl (.var rfl)
      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl h2))
  exact ⟨_, gcEntry_sim (show r15APUpdProg[37]? = some r15APComposeF from rfl) hrun⟩

/-! ## Benchmark: repairing the accepted network's changed closing test -/

theorem r15APNetwork_toggle :
    r15AffineToggleEdge (r15AffineNetworkOffset true) 2 = r15AffineNetworkOffset false := by
  funext i
  rcases r15AffineFin3Cases i with rfl | rfl | rfl <;> rfl

/-- Funded nontrivial repair of the actual inconsistent network, followed in the
same run by realization of an extracted profile, ends with the exact remainder. -/
theorem r15APUpdater_network (F : Nat) (seed : Bool)
    (hF : r15APPolicy + r15APTotalCost r15AffineTriangle (r15AffineNetworkOffset false)
      (r15AffineNetworkAssignment (seed, seed, seed)) ≤ F) :
    ∃ N, Tree.EvalC r15APUpdater
      (.fork (.fork (.fork (Tree.num F) (r15APInstance r15AffineTriangle (r15AffineNetworkOffset true)))
        (Tree.num (2 : Fin 3).val))
        (r15APTableCode (Array.ofFn (r15AffineNetworkAssignment (seed, seed, seed)))))
      (.stem (Tree.num (F - r15APPolicy - r15APTotalCost r15AffineTriangle
        (r15AffineNetworkOffset false) (r15AffineNetworkAssignment (seed, seed, seed))))) (N + 18) := by
  obtain ⟨N, h⟩ := r15APUpdater_code r15AffineTriangle (r15AffineNetworkOffset true) 2 F
    (by omega) (r15AffineNetworkAssignment (seed, seed, seed))
  rw [r15APNetwork_toggle] at h
  have hx := (r15AffineNetworkExtract_iff false (seed, seed, seed)).1
    (r15AffineNetwork_positive seed).1
  rw [r15APDebit_success _ _ ((r15APOutcomes_ok_iff _ _ _).2 hx) (by
    simp only [r15APTotalCost] at hF ⊢; omega)] at h
  exact ⟨N, h⟩

end Gat
end TreeCalculus

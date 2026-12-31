/-
The EvalC rule count of the admitted, funded update, re-derived from the same
first-order derivations as `GatAffinePushUpdate` with weights carried. The
stipulated policy debit `r15APPolicy` is a separate allowance charge; it enters
the rule count only through the unary subtraction's length and the literal
quoting of `⌜r15APPolicy⌝`, which are actual executed work.
-/
import TreeCalculus.GatAffinePushUpdate
import TreeCalculus.GatAffinePushCost

namespace TreeCalculus
namespace Gat

theorem r15APUCSub_run (Q : List Tree.FO) (h34 : (garProg ++ Q)[34]? = some r15APSubF) :
    ∀ b a : Nat, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (Tree.num a) (Tree.num b)] r15APSubF
      (if b ≤ a then .stem (Tree.num (a - b)) else .leaf) k N ∧ N ≤ 2000 * (b + 1)
  | 0, a => by
    have hv : (if 0 ≤ a then Tree.stem (Tree.num (a - 0)) else Tree.leaf) = .stem (Tree.num a) := by
      simp
    rw [hv]
    exact r15APLe (garCVF rfl (garCVL rfl (.stem (.var rfl)))) (by omega)
  | b + 1, 0 => by
    have hv : (if b + 1 ≤ 0 then Tree.stem (Tree.num (0 - (b + 1))) else Tree.leaf) = .leaf := by
      simp
    rw [hv]
    exact r15APLe (garCVF rfl (garCVS rfl (garCVL rfl .leaf))) (by omega)
  | b + 1, a + 1 => by
    obtain ⟨k, N, hr, hN⟩ := r15APUCSub_run Q h34 b a
    have hv : (if b + 1 ≤ a + 1 then Tree.stem (Tree.num (a + 1 - (b + 1))) else Tree.leaf) =
        (if b ≤ a then Tree.stem (Tree.num (a - b)) else Tree.leaf) := by
      simp [Nat.add_sub_add_right]
    rw [hv]
    exact r15APLe (garCVF rfl (garCVS rfl (garCVS rfl (.call (.fork (.var rfl) (.var rfl)) h34 hr))))
      (by omega)

theorem r15APUCToggle_run (Q : List Tree.FO) (h35 : (garProg ++ Q)[35]? = some r15APToggleF)
    {n : Nat} : ∀ (l : List (Fin n × Fin n × Bool)) (k : Nat), k < l.length →
    ∃ kk N, Tree.gcRunC (garProg ++ Q) [.fork (r15APList (l.map r15APTripleCode)) (Tree.num k)]
      r15APToggleF (r15APList ((r15APFlipAt l k).map r15APTripleCode)) kk N ∧ N ≤ 4000 * (k + 1)
  | [], k, h => absurd h (by simp)
  | (s, d, bit) :: l, 0, _ => by
    cases bit with
    | false =>
      exact r15APLe (garCVF rfl (garCVL rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (.fork (.var rfl) (garCVL rfl (.stem .leaf)))) (.var rfl)))))))
        (by omega)
    | true =>
      exact r15APLe (garCVF rfl (garCVL rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (.fork (.var rfl) (garCVS rfl .leaf))) (.var rfl)))))))
        (by omega)
  | t :: l, k + 1, h => by
    obtain ⟨kk, N, hr, hN⟩ := r15APUCToggle_run Q h35 l k (by simp at h; omega)
    exact r15APLe (garCVF rfl (garCVS rfl (garCVF rfl
      (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) h35 hr))))) (by omega)

def r15APUpdateB (k : Nat) : Nat :=
  6000 * (k + 1) + 2000 * (r15APPolicy + 1) + r15NetQuoteW (Tree.num r15APPolicy) + 10000

/-- The admitted, funded update's rule count is linear in the edge index. -/
theorem r15APUCUpdate_run (Q : List Tree.FO) (H : r15APVHyp Q)
    (h34 : (garProg ++ Q)[34]? = some r15APSubF) (h35 : (garProg ++ Q)[35]? = some r15APToggleF)
    {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (e : Fin m) (F : Nat)
    (hF : r15APPolicy ≤ F) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val)]
      r15APUpdateF (.fork (Tree.num (F - r15APPolicy)) (r15APInstance G (r15AffineToggleEdge b e)))
      k N ∧ N ≤ r15APUpdateB e.val := by
  obtain ⟨k1, N1, h1, hN1⟩ :=
    r15APNth_run Q H.nth (Tree.num e.val) (r15APList (r15APEdgeList G b))
  rw [r15APNthT_edges] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APUCSub_run Q h34 r15APPolicy F
  rw [ite_eq_left hF] at h2
  obtain ⟨k3, N3, h3, hN3⟩ :=
    r15APUCToggle_run Q h35 (List.ofFn (r15APTriple G b)) e.val (by simp)
  rw [r15APEdgeList_triples] at h3
  rw [r15APInstance_toggle]
  have hs := r15APSize_num e.val
  have hB : r15APUpdateB e.val = 6000 * (e.val + 1) + 2000 * (r15APPolicy + 1) +
      r15NetQuoteW (Tree.num r15APPolicy) + 10000 := rfl
  exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
      (garCCS h2 h34 (.fork (.var rfl) (r15APQuote _ _ _))
        (.fork (.var rfl) (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) h35 h3))))))))
    (by omega)

end Gat
end TreeCalculus

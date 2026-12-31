/-
Admission boundary, stated honestly: `r15APUpdateF` checks only (i) that the
supplied index finds an edge record by lookup and (ii) that the allowance
covers the stipulated policy debit. It is NOT a full instance validator: on
non-canonical instance trees its behaviour is whatever the mirror computes,
and no theorem here covers them. Results below are for serialized instances.
-/
import TreeCalculus.GatAffinePushUpdate

namespace TreeCalculus
namespace Gat

/-- An index with no edge is rejected, whatever the allowance. -/
theorem r15APUpdate_out_of_range (Q : List Tree.FO) (H : r15APVHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) (k F : Nat) (hk : m ≤ k) :
    ∃ kk N, Tree.gcRunC (garProg ++ Q) [.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num k)]
      r15APUpdateF .leaf kk N := by
  obtain ⟨k1, N1, h1, _⟩ := r15APNth_run Q H.nth (Tree.num k) (r15APList (r15APEdgeList G b))
  have hn : r15APNthT (r15APList (r15APEdgeList G b)) (Tree.num k) = .leaf := by
    rw [r15APNthT_list]
    have : (r15APEdgeList G b)[k]? = none := by
      simp [r15APEdgeList, Nat.not_lt.2 hk]
    simp [this, r15APOpt]
  rw [hn] at h1
  exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCL h1 H.nth (.fork (.var rfl) (.var rfl)) .leaf))))

/-- Composition: a refused update yields `leaf` and runs no test. -/
theorem r15APCompose_refused (Q : List Tree.FO) (h36 : (garProg ++ Q)[36]? = some r15APUpdateF)
    (FIi table : Tree) {k N : Nat} (h : Tree.gcRunC (garProg ++ Q) [FIi] r15APUpdateF .leaf k N) :
    ∃ kk NN, Tree.gcRunC (garProg ++ Q) [.fork FIi table] r15APComposeF .leaf kk NN :=
  r15APEx (garCVF rfl (garCCL h h36 (.var rfl) .leaf))

theorem r15APUpdater_underfunded {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (e : Fin m) (F : Nat) (hF : F < r15APPolicy) (table : Tree) :
    ∃ N, Tree.EvalC r15APUpdater
      (.fork (.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num e.val)) table) .leaf (N + 18) := by
  obtain ⟨k, N, h⟩ := r15APUpdate_refused r15APUpdQ r15APUpdQ_V rfl G b e F hF
  obtain ⟨kk, NN, h'⟩ := r15APCompose_refused r15APUpdQ rfl _ table h
  exact ⟨NN, gcEntry_sim (show r15APUpdProg[37]? = some r15APComposeF from rfl) h'⟩

theorem r15APUpdater_denied {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k F : Nat) (hk : m ≤ k) (table : Tree) :
    ∃ N, Tree.EvalC r15APUpdater
      (.fork (.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num k)) table) .leaf (N + 18) := by
  obtain ⟨kk, N, h⟩ := r15APUpdate_out_of_range r15APUpdQ r15APUpdQ_V G b k F hk
  obtain ⟨k2, NN, h'⟩ := r15APCompose_refused r15APUpdQ rfl _ table h
  exact ⟨NN, gcEntry_sim (show r15APUpdProg[37]? = some r15APComposeF from rfl) h'⟩

/-- Accepted native gauge non-repair, on the exact encodings: every vertex
gauge of the inconsistent network offset still refuses every table at every
allowance in the realizer. -/
theorem r15APGauge_no_repair_encoded (a : r15AffineAssignment 3) (x : r15AffineAssignment 3)
    (F : Nat) : ∃ N, Tree.EvalC r15APRealizer
      (.fork (Tree.num F) (.fork (r15APInstance r15AffineTriangle
        (r15AffineGauge r15AffineTriangle a (r15AffineNetworkOffset true)))
        (r15APTableCode (Array.ofFn x)))) .leaf (N + 18) :=
  r15APRealize_incompatible _ _ x (fun hx => r15AffineOdd_gauge_no_repair a ⟨x, hx⟩) F

end Gat
end TreeCalculus

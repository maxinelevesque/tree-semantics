/-
# One network execution with a caller-supplied update instruction

The input supplies a raw network, allowance, edge number and table. It does
not supply the selected graph, the updated graph or either certificate.
The front end pairs the instruction with the actual guarded result. Entry
38 builds the F36 request and routes its answer. On admission one copy of
the changed instance goes to solve-and-check and the other to realization
with the returned allowance and caller's table. The table result can be
leaf even when the changed network has a compatible assignment.
-/
import TreeCalculus.GatAffinePushRecordUpdate
import TreeCalculus.GatAffinePushDecode

namespace TreeCalculus
namespace Gat

def r15APCTZip (a b : Tree) : Tree := .fork (.stem (gfbComp .leaf a)) b
def r15APCTLeft : Tree := .fork (.fork .leaf .leaf) (.stem .leaf)
def r15APCTRight : Tree :=
  .fork (.fork .leaf .leaf) (.fork .leaf (.fork (.stem (.stem .leaf)) .leaf))

theorem r15APCTZip_run {a b z u v : Tree} {c d : Nat}
    (ha : Tree.EvalC a z u c) (hb : Tree.EvalC b z v d) :
    Tree.EvalC (r15APCTZip a b) z (.fork u v) (c + d + 5) :=
  (Tree.EvalC.s (r15NetCompose_cost ha (Tree.EvalC.leaf u)) hb
    (Tree.EvalC.stem u v)).cast (by omega)

theorem r15APCTLeft_run (u v : Tree) : Tree.EvalC r15APCTLeft (.fork u v) u 3 :=
  Tree.EvalC.tfork (Tree.EvalC.stem .leaf u) (Tree.EvalC.k u v)

theorem r15APCTRight_run (u v : Tree) : Tree.EvalC r15APCTRight (.fork u v) v 6 :=
  Tree.EvalC.tfork (Tree.EvalC.k _ u)
    (Tree.EvalC.s (Tree.EvalC.stem .leaf v) (Tree.EvalC.leaf v) (Tree.EvalC.k v _))

def r15APCTCmd (F k : Nat) (t : Tree) : Tree := .fork (.fork (Tree.num F) (Tree.num k)) t
def r15APCTFront : Tree :=
  r15APCTZip r15APCTLeft (gfbComp r15APIVGuardSolveCheck r15APCTRight)

/-- At the call to F36 the environment starts with index, allowance, table,
their original pair of numerals, old witness and selected instance. After
the call the changed instance and remainder occupy slots zero and one. -/
def r15APCTRouteF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.var 5) .leaf .leaf
          (.case (.var 1) .leaf .leaf
            (.case (.call 36 (.fork (.fork (.var 1) (.var 5)) (.var 0))) .leaf .leaf
              (.stem (.fork (.var 0) (.fork (.var 1) (.fork (.var 0) (.var 4))))))))))

def r15APCTQ : List Tree.FO := r15APUpdQ ++ [r15APCTRouteF]
def r15APCTProg : List Tree.FO := garProg ++ r15APCTQ
def r15APCTRoute : Tree := Tree.fxEntry r15APCTProg 38

def r15APCTBack : Tree :=
  .fork (.fork .leaf (r15APCTZip (gfbComp r15APRSolveCheck r15APCTLeft)
    (gfbComp r15APRealizer r15APCTRight))) .leaf

def r15APController : Tree := gfbComp r15APCTBack (gfbComp r15APCTRoute r15APCTFront)

theorem r15APCTFront_run (cmd : Tree) {I r : Tree} {c : Nat}
    (h : Tree.EvalC r15APIVGuardSolveCheck I r c) :
    Tree.EvalC r15APCTFront (.fork cmd I) (.fork cmd r) (c + 16) :=
  (r15APCTZip_run (r15APCTLeft_run cmd I)
    (r15NetCompose_cost (r15APCTRight_run cmd I) h)).cast (by omega)

theorem r15APCT_join {cmd I r y z : Tree} {c d f : Nat}
    (h : Tree.EvalC r15APIVGuardSolveCheck I r c)
    (hu : Tree.EvalC r15APCTRoute (.fork cmd r) y d)
    (hv : Tree.EvalC r15APCTBack y z f) :
    Tree.EvalC r15APController (.fork cmd I) z (c + d + f + 20) :=
  (r15NetCompose_cost (r15NetCompose_cost (r15APCTFront_run cmd h) hu) hv).cast (by omega)

theorem r15APCT_initial_refusal (cmd : Tree) {I : Tree} {c : Nat}
    (h : Tree.EvalC r15APIVGuardSolveCheck I .leaf c) :
    ∃ j, Tree.EvalC r15APController (.fork cmd I) .leaf j ∧ j ≤ c + 1000 := by
  have hr : Tree.gcRunC r15APCTProg [.fork cmd .leaf] r15APCTRouteF .leaf _ _ :=
    garCVF rfl (garCVL rfl .leaf)
  have hu := gcEntry_sim (show r15APCTProg[38]? = some r15APCTRouteF from rfl) hr
  exact ⟨_, r15APCT_join h hu (show Tree.EvalC r15APCTBack .leaf .leaf 1 from
    Tree.EvalC.tleaf _ _ _), by omega⟩

theorem r15APCT_V : r15APVHyp r15APCTQ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Bound the actual failed lookup or failed policy subtraction. -/
theorem r15APCT_denied {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (F k : Nat) (h : m ≤ k ∨ F < r15APPolicy) :
    ∃ i N, Tree.gcRunC r15APCTProg [.fork (.fork (Tree.num F) (r15APInstance G b)) (Tree.num k)]
      r15APUpdateF .leaf i N ∧ N ≤ r15APUpdateB k := by
  have H := r15APCT_V
  obtain ⟨_, _, h1, hN1⟩ := r15APNth_run r15APCTQ H.nth (Tree.num k) (r15APList (r15APEdgeList G b))
  have hs := r15APSize_num k
  unfold r15APUpdateB
  by_cases hk : k < m
  · have hF : F < r15APPolicy := h.resolve_left (Nat.not_le.mpr hk)
    have hn := r15APNthT_edges G b ⟨k, hk⟩
    dsimp only at hn
    rw [hn] at h1
    obtain ⟨_, _, h2, hN2⟩ := r15APUCSub_run r15APCTQ rfl r15APPolicy F
    rw [ite_eq_right (Nat.not_le.mpr hF)] at h2
    exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
        (garCCL h2 rfl (.fork (.var rfl) (r15APQuote _ _ _)) .leaf))))) (by omega)
  · have hn : r15APNthT (r15APList (r15APEdgeList G b)) (Tree.num k) = .leaf := by
      rw [r15APNthT_list]
      have : (r15APEdgeList G b)[k]? = none := by simp [r15APEdgeList, hk]
      simp [this, r15APOpt]
    rw [hn] at h1
    exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCL h1 H.nth (.fork (.var rfl) (.var rfl)) .leaf)))) (by omega)

def r15APCTChecked (inst raw : Tree) : Tree := .fork (.fork inst raw) Tree.tt

theorem r15APCT_refused {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    {I raw : Tree} {c : Nat}
    (h : Tree.EvalC r15APIVGuardSolveCheck I (r15APCTChecked (r15APInstance G b) raw) c)
    (F k : Nat) (t : Tree) (hd : m ≤ k ∨ F < r15APPolicy) :
    ∃ j, Tree.EvalC r15APController (.fork (r15APCTCmd F k t) I) .leaf j ∧
      j ≤ c + r15APUpdateB k + 5000 := by
  obtain ⟨_, _, hu, hb⟩ := r15APCT_denied G b F k hd
  have hr : Tree.gcRunC r15APCTProg
      [.fork (r15APCTCmd F k t) (r15APCTChecked (r15APInstance G b) raw)] r15APCTRouteF .leaf _ _ :=
    garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCL hu rfl (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) .leaf)))))
  have ha := gcEntry_sim (show r15APCTProg[38]? = some r15APCTRouteF from rfl) hr
  exact ⟨_, r15APCT_join h ha (show Tree.EvalC r15APCTBack .leaf .leaf 1 from
    Tree.EvalC.tleaf _ _ _), by omega⟩

def r15APCTReady (inst : Tree) (F : Nat) (t : Tree) : Tree :=
  .stem (.fork inst (.fork (Tree.num F) (.fork inst t)))

theorem r15APCT_admit {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (raw : Tree) (F : Nat) (e : Fin m) (t : Tree) (hf : r15APPolicy ≤ F) :
    ∃ d, Tree.EvalC r15APCTRoute
      (.fork (r15APCTCmd F e.val t) (r15APCTChecked (r15APInstance G b) raw))
      (r15APCTReady (r15APInstance G (r15AffineToggleEdge b e)) (F - r15APPolicy) t) d ∧
      d ≤ r15APUpdateB e.val + 5000 := by
  obtain ⟨_, _, hu, hb⟩ := r15APUCUpdate_run r15APCTQ r15APCT_V rfl rfl G b e F hf
  have hr : Tree.gcRunC r15APCTProg
      [.fork (r15APCTCmd F e.val t) (r15APCTChecked (r15APInstance G b) raw)]
      r15APCTRouteF (r15APCTReady (r15APInstance G (r15AffineToggleEdge b e)) (F - r15APPolicy) t)
      _ _ :=
    garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCF hu rfl (.fork (.fork (.var rfl) (.var rfl)) (.var rfl))
        (.stem (.fork (.var rfl) (.fork (.var rfl) (.fork (.var rfl) (.var rfl))))))))))
  exact ⟨_, gcEntry_sim (show r15APCTProg[38]? = some r15APCTRouteF from rfl) hr, by omega⟩

end Gat
end TreeCalculus

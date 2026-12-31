/-
UNCOMPILED N2 source layer (WeightedHistory review WH3; QC4 bullet 2/3, GC4
bullet 2). No local Lean/lake was run; no remote check. Imports ONLY the
reviewed, targeted-compiled `GatAffinePushRecordWeightedHistory` (and its
reviewed closure); no diagnostic/probe/audit module is imported. Changes no prior
byte, no program and no output format. One new layer.

# The same executed pipeline and guard, with any valid row-length bound `D`

`r15APWHPipe`/`r15APWHGuard_run` fix the inbox row-length bound to
`D = Tree.size x.encode` and drop the final held-list invariant and the history
bound that `r15APWHSched_run` proves. This layer re-runs the SAME proof route
with an arbitrary `D` and exports them.

* `r15APWDPipe x hx D hD`: for `x.WF` and any `D` with `∀ row ∈ x.ins,
  row.length ≤ D` (every listed row; indices `v ≥ x.ins.length` read the default
  `[]`, length `0`, handled by `r15APCG_getD_or`), the actual F26 run on
  `x.encode` returns exactly `r15APWHOut x` with weight
  `≤ r15APCGPipeC x.n x.m x.K D`; the final held lists `r15APPVFinal x w`
  (`w < x.n`) are `r15APCGOk`; and the returned history `r15APHSHistX x`
  satisfies `r15APRHistB ⌜x.n⌝ (r15APHSHistX x) ≤ r15APCGHistC x.n x.K D`.
* `r15APWD_recognizer_run`: a corollary of the already accepted
  `r15APQCRecognizer`/`r15APQC_N32` and `gcEntry_sim`: any actual F32 run of
  weight `N32` on `I` gives the recognizer tree's EvalC at `N32 + 18`, unique, and
  `N32 ≤ r15APQCRecB (size I)`. It repackages; it does not close a new gap.
* `r15APWDGuard_run x hx D hD`: the guard's actual run on `x.encode` returns
  `r15APWHOut x` at the unique count `M + 18` with `M ≤ N32 + r15APCGPipeC x.n x.m
  x.K D + 1000`, where `N32` is the weight of the SAME actual F32 run that the
  guard composes (exported, with its recognizer EvalC corollary and `N32 ≤
  r15APQCRecB`), plus the final invariant, the history bound and
  StatusHistory's classification.
* Witness `r15APWD_ctl_learning`: the learning input of WeightedHistory has
  `D = 1 < Tree.size x.encode`, the actual guard run satisfies the `D = 1` bound,
  and `r15APCGPipeC … 1 < r15APCGPipeC … (size)` (closed arithmetic).

Scope. Loose EvalC upper bounds in unary node count; `D` bounds every listed
inbox row; `K` charged, not checked. Axioms: the proofs reuse `r15APWHSched_run`,
`r15APQCInput_run`, `r15APQCRecognizer` and `r15APQC_N32`, which carry
`Classical.choice` per the recorded audits; propagated choice is expected and is
not a defect; no axiom-free claim. No wrapper redesign, choice removal, new
solver, authentication, trace, integration or root change.
-/
import TreeCalculus.GatAffinePushRecordWeightedHistory

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-- **D-parametric weighted exact pipeline F26** with the final held-list
invariant and the history bound of the same run. -/
theorem r15APWDPipe (x : r15APIVRaw) (hx : x.WF) (D : Nat) (hD : ∀ row ∈ x.ins, row.length ≤ D) :
    ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APRPipeF (r15APWHOut x) k N ∧
      N ≤ r15APCGPipeC x.n x.m x.K D ∧
      (∀ w, w < x.n → r15APCGOk x.n x.m (r15APPVFinal x w)) ∧
      r15APRHistB (Tree.num x.n) (r15APHSHistX x) ≤ r15APCGHistC x.n x.K D := by
  have hL0 := r15APPV_initOk x hx
  have hins' := r15APPV_insOk x hx
  have hOk := (r15APPVFinal_inv x hx).1
  obtain ⟨hv, hR, hI, _, _⟩ := hx
  have V := r15APIVQ_hyp'.base
  have hD' : ∀ v, (x.ins.getD v []).length ≤ D := by
    intro v
    rcases r15APCG_getD_or x.ins v [] with h | h
    · exact hD _ h
    · rw [h]
      exact Nat.zero_le _
  have eS : r15APRTList (r15APIVStatesL 0 x.Rs) =
      r15APRTList (r15APRStates (fun u => r15APRState u (x.Rs.getD u [])) 0 x.n) := by
    have h0 := r15APBR_statesL x.Rs 0
    simp only [Nat.sub_zero] at h0
    rw [h0, hR]
  have eI : r15APIVInsTree x.ins =
      r15APRTList (r15APRStates (fun u => r15APRTList ((x.ins.getD u []).map Tree.num)) 0 x.n) := by
    have h0 := r15APBR_mapStates (fun row : List Nat => r15APRTList (row.map Tree.num)) [] x.ins 0
    simp only [Nat.sub_zero] at h0
    show r15APRTList (x.ins.map (fun row => r15APRTList (row.map Tree.num))) = _
    rw [h0, hI]
  obtain ⟨k1, N1, h1, hN1, hH⟩ := r15APWHSched_run r15APIVQ V.base x.n x.m D
    (fun i => x.ins.getD i []) hins' hD' x.K (fun u => x.Rs.getD u []) hL0
  obtain ⟨k2, N2, h2, hN2⟩ := r15APRSelect_run r15APIVQ V x.n x.m x.v
    (r15APRStates (fun u => r15APRState u
      (r15APPVIter (fun i => x.ins.getD i []) x.K (fun u => x.Rs.getD u []) u)) 0 x.n)
    (r15APHSHist (fun i => x.ins.getD i []) x.n x.K (fun u => x.Rs.getD u []))
  obtain ⟨k, N, h, hN⟩ := r15APRPipe_comp r15APIVQ V h1 h2
  have hst := r15APCG_stateSize (n := x.n) (m := x.m)
    (r15APPVIter (fun i => x.ins.getD i []) x.K (fun u => x.Rs.getD u [])) hOk
  have eSel : r15APRSelB x.n x.m x.v
      (r15APRStates (fun u => r15APRState u
        (r15APPVIter (fun i => x.ins.getD i []) x.K (fun u => x.Rs.getD u []) u)) 0 x.n)
      (r15APHSHist (fun i => x.ins.getD i []) x.n x.K (fun u => x.Rs.getD u [])) =
      r15APRHistB (Tree.num x.n)
          (r15APHSHist (fun i => x.ins.getD i []) x.n x.K (fun u => x.Rs.getD u [])) +
        5000 * (x.v + 1) +
        9000 * Tree.size (r15APRTList (r15APRStates (fun u => r15APRState u
          (r15APPVIter (fun i => x.ins.getD i []) x.K (fun u => x.Rs.getD u []) u)) 0 x.n)) +
        2000 * (x.m + 1) + 6000 := rfl
  have eP : r15APCGPipeC x.n x.m x.K D =
      r15APCGSchedC x.n x.m x.K D +
        r15APCGSelC x.n x.m x.K D + 1000 := rfl
  have eSC : r15APCGSelC x.n x.m x.K D =
      r15APCGHistC x.n x.K D + 5000 * x.n +
        9000 * (x.n * (x.n + r15APCGH x.n x.m + 2) + 1) + 2000 * (x.m + 1) + 6000 := rfl
  refine ⟨k, N, ?_, by omega, hOk, hH⟩
  show Tree.gcRunC (garProg ++ r15APIVQ)
    [.fork (.fork (Tree.num x.n) (.fork (Tree.num x.m) (Tree.num x.v)))
      (.fork (Tree.num x.K) (.fork (r15APRTList (r15APIVStatesL 0 x.Rs)) (r15APIVInsTree x.ins)))]
    r15APRPipeF _ k N
  rw [eS, eI]
  exact h

/-- Corollary of the accepted `r15APQCRecognizer`/`r15APQC_N32`/`gcEntry_sim`:
an actual F32 run of weight `N32` is the recognizer tree's unique EvalC at
`N32 + 18`, and `N32 ≤ r15APQCRecB (size I)`. -/
theorem r15APWD_recognizer_run (I : Tree) {b : Bool} {k N32 : Nat}
    (h : Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVInputF (gtBool b) k N32) :
    Tree.EvalC r15APIVRecognizer I (gtBool b) (N32 + 18) ∧
      (∀ {r : Tree} {c : Nat}, Tree.EvalC r15APIVRecognizer I r c → r = gtBool b ∧ c = N32 + 18) ∧
      N32 ≤ r15APQCRecB (Tree.size I) := by
  have hR : Tree.EvalC r15APIVRecognizer I (gtBool b) (N32 + 18) :=
    gcEntry_sim r15APIVQ_hyp'.input h
  exact ⟨hR, fun h' => h'.det hR, r15APQC_N32 I h⟩

/-- **The guard on `x.encode` with any valid row bound `D`**: the same run's
recognizer weight `N32` (with its recognizer EvalC), the unique count `M + 18`,
`M ≤ N32 + r15APCGPipeC x.n x.m x.K D + 1000`, the final invariant, the history
bound and the classification. -/
theorem r15APWDGuard_run (x : r15APIVRaw) (hx : x.WF) (D : Nat)
    (hD : ∀ row ∈ x.ins, row.length ≤ D) :
    ∃ (N32 M : Nat),
      (∃ k, Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APIVInputF (gtBool true) k N32) ∧
      Tree.EvalC r15APIVRecognizer x.encode (gtBool true) (N32 + 18) ∧
      N32 ≤ r15APQCRecB (Tree.size x.encode) ∧
      Tree.EvalC r15APIVGuardPipe x.encode (r15APWHOut x) (M + 18) ∧
      M ≤ N32 + r15APCGPipeC x.n x.m x.K D + 1000 ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe x.encode r' c' →
        r' = r15APWHOut x ∧ c' = M + 18) ∧
      (∀ w, w < x.n → r15APCGOk x.n x.m (r15APPVFinal x w)) ∧
      r15APRHistB (Tree.num x.n) (r15APHSHistX x) ≤ r15APCGHistC x.n x.K D ∧
      r15APHSClass x (r15APWHOut x) := by
  have V := r15APIVQ_hyp'
  obtain ⟨k1, N32, h1, _⟩ := r15APQCInput_run r15APIVQ V x.encode
  rw [r15APIVInputT_complete x hx] at h1
  obtain ⟨hR, _, hN32⟩ := r15APWD_recognizer_run x.encode h1
  obtain ⟨k2, N26, hp, hN26, hOk, hH⟩ := r15APWDPipe x hx D hD
  obtain ⟨k3, M, hg, hM⟩ : ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APIVGuardF
      (r15APWHOut x) k N ∧ N ≤ N32 + N26 + 1000 :=
    r15APRLe (garCCS h1 V.input (.var rfl) (.call (.var rfl) V.base.pipe hp)) (by omega)
  have hG : Tree.EvalC r15APIVGuardPipe x.encode (r15APWHOut x) (M + 18) := gcEntry_sim V.guard hg
  obtain ⟨_, _, _, hcls⟩ := r15APWHGuard_run x hx
  exact ⟨N32, M, ⟨k1, h1⟩, hR, hN32, hG, by omega, fun h' => h'.det hG, hOk, hH, hcls⟩

/-- **Witness, `D` strictly below the serialized size**: on WeightedHistory's
learning input (`ins = [[1], []]`), `D = 1` is a valid row bound, `1 < size`, the
actual guard run satisfies the `D = 1` bound, and that bound is strictly smaller
than the `D = size` one (closed arithmetic). -/
theorem r15APWD_ctl_learning :
    (∀ row ∈ r15APWHLearnRaw.ins, row.length ≤ 1) ∧ 1 < Tree.size r15APWHLearnRaw.encode ∧
    r15APCGPipeC r15APWHLearnRaw.n r15APWHLearnRaw.m r15APWHLearnRaw.K 1 <
      r15APCGPipeC r15APWHLearnRaw.n r15APWHLearnRaw.m r15APWHLearnRaw.K
        (Tree.size r15APWHLearnRaw.encode) ∧
    ∃ M, Tree.EvalC r15APIVGuardPipe r15APWHLearnRaw.encode (r15APWHOut r15APWHLearnRaw) (M + 18) ∧
      M ≤ r15APQCRecB (Tree.size r15APWHLearnRaw.encode) +
        r15APCGPipeC r15APWHLearnRaw.n r15APWHLearnRaw.m r15APWHLearnRaw.K 1 + 1000 := by
  have hD : ∀ row ∈ r15APWHLearnRaw.ins, row.length ≤ 1 := by decide
  obtain ⟨N32, M, _, _, hN32, hG, hM, _⟩ := r15APWDGuard_run r15APWHLearnRaw r15APWH_learnWF 1 hD
  exact ⟨hD, by decide, by decide, M, hG, by omega⟩

end Gat
end TreeCalculus

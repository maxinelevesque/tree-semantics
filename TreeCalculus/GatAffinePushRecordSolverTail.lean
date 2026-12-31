/-
UNCOMPILED N2 push-wave draft (core F2, part 2). No local Lean/lake was run;
no remote check. Imports ONLY the targeted-compiled, reviewed
`GatAffinePushRecordSolverSat` (and through it the frozen reviewed
`GatAffinePushSolver`, original version); changes no prior byte.

# Post-saturation bounds, the F31 composition, and the solver tree's count

Same original program `garProg ++ Q` (any `Q` with `r15APSHyp Q`, in particular
`r15APSolverQ`), same fuel and same data as `GatAffinePushSolver`. Each
canonical run of F25 par, F27 flip, F28 revApp, F26 table, F29 defect, F32
solve2 and F31 solve is re-derived with the SAME first-order derivation as the
frozen solver, now paired with a bound on its `gcRunC` WEIGHT (not the FO node
count `k`):
* par over a step list of length `ℓ`: `≤ ℓ·(2000·m + 7000) + 1000`
  (one unary `nth` into the edge list, index `< m`, and one xor per step);
* flip / revApp: `≤ 2000·(ℓ + 1)`;
* the stored forest walks: every serialized stored step list has length
  `≤ n` (from Forest's `r15AffinePushPath_length` `≤ n − 1` and
  `r15AffinePushErase_length`), so par on a stored walk is `≤ n·(2000m+7000)+1000`;
* table over `vs`: `≤ len(vs)·r15APSTTabK n m + 1000`;
* defect over `es`: `≤ len(es)·r15APSTDefK n m + r15APSTDefEnd n` (two lookups
  `< n`, two par walks, two xors per edge; flip + revApp once on the first odd edge);
* solve2 (F32) on the actual computed forest: `≤ r15APSTSolve2B n m`;
* solve (F31) on `r15APInstance G b`, ONE composed run of init, saturation
  (reusing the compiled SolverSat bounds on the same witnesses) and solve2:
  `≤ r15APSTSolveB n m`.
Entry bridge: `r15APSTSolver_bound` instantiates `gcEntry_sim` at index 31 of
`r15APSolverProg`, so the actual compiled tree `r15APSolver` runs on
`r15APInstance G b` to `r15APRawCode (r15AffinePushSolveRaw G b)` with EvalC count
`N + 18`, `N ≤ r15APSTSolveB n m`; `r15APSTSolver_unique` bounds EVERY EvalC run
of `r15APSolver` on that input (EvalC determinism). The "+ 18" holds only for
this closed entry tree, not for sub-runs inside it; the FO node count `k` of the
internal runs stays unbounded.

Scope. Bounds are in the instance DIMENSIONS `n, m` (a closed polynomial,
`O(n²·(m+1) + n·m² + m + 1)`, including `m`-free `n²` terms), not in one
serialized-size parameter (`r15APSize` of the input is not used); the produced witness size is NOT bounded here, so
the verifier's `r15APRawBound inst raw n` stays output-dependent. EvalC counts
compiler rules; a variable read costs a fixed rule weight whatever tree it
names; nothing here is a copy, allocation, space or physical cost. Canonical
typed inputs only (the serialization of `(G, b)` and of native states).
-/
import TreeCalculus.GatAffinePushRecordSolverSat

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Bound constants and pure arithmetic helpers (products kept as atoms) -/

def r15APSTParK (m : Nat) : Nat := 2000 * m + 7000
def r15APSTTabK (n m : Nat) : Nat := n * r15APSTParK m + 5000
def r15APSTDefK (n m : Nat) : Nat := 2 * (n * r15APSTParK m) + 4000 * n + 16000
def r15APSTDefEnd (n : Nat) : Nat := 4000 * n + 5000
def r15APSTSolve2B (n m : Nat) : Nat :=
  m * r15APSTDefK n m + r15APSTDefEnd n + n * r15APSTTabK n m + 4000
def r15APSTSolveB (n m : Nat) : Nat :=
  1000 * (n + 1) + (n + 1) * r15APSBSatStep n m + r15APSTSolve2B n m + 2000

theorem r15APST_arith_par {N N1 N2 N3 L e m : Nat} (hN : N ≤ N1 + N2 + N3 + 4000)
    (h1 : N1 ≤ 2000 * (e + 1)) (he : e < m) (h2 : N2 ≤ L * r15APSTParK m + 1000)
    (h3 : N3 ≤ 2000) : N ≤ (L + 1) * r15APSTParK m + 1000 := by
  have hm : (L + 1) * r15APSTParK m = L * r15APSTParK m + r15APSTParK m := Nat.succ_mul _ _
  have hK : r15APSTParK m = 2000 * m + 7000 := rfl
  omega

theorem r15APST_parpath {N L n K : Nat} (h : N ≤ L * K + 1000) (hL : L ≤ n) :
    N ≤ n * K + 1000 :=
  Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right K hL) 1000)

theorem r15APST_arith_table {N N1 N2 L n m : Nat} (hN : N ≤ N1 + N2 + 3000)
    (h1 : N1 ≤ n * r15APSTParK m + 1000) (h2 : N2 ≤ L * r15APSTTabK n m + 1000) :
    N ≤ (L + 1) * r15APSTTabK n m + 1000 := by
  have hm : (L + 1) * r15APSTTabK n m = L * r15APSTTabK n m + r15APSTTabK n m :=
    Nat.succ_mul _ _
  have hT : r15APSTTabK n m = n * r15APSTParK m + 5000 := rfl
  omega

theorem r15APST_arith_defect {N N1 N2 N3 N4 N5 N6 N7 L s d n m : Nat}
    (hN : N ≤ N1 + N2 + N3 + N4 + N5 + N6 + N7 + 9000)
    (h1 : N1 ≤ 2000 * (s + 1)) (hs : s < n) (h2 : N2 ≤ 2000 * (d + 1)) (hd : d < n)
    (h3 : N3 ≤ n * r15APSTParK m + 1000) (h4 : N4 ≤ n * r15APSTParK m + 1000)
    (h5 : N5 ≤ 2000) (h6 : N6 ≤ 2000)
    (h7 : N7 ≤ L * r15APSTDefK n m + r15APSTDefEnd n) :
    N ≤ (L + 1) * r15APSTDefK n m + r15APSTDefEnd n := by
  have hm : (L + 1) * r15APSTDefK n m = L * r15APSTDefK n m + r15APSTDefK n m :=
    Nat.succ_mul _ _
  have hD : r15APSTDefK n m = 2 * (n * r15APSTParK m) + 4000 * n + 16000 := rfl
  have hE : r15APSTDefEnd n = 4000 * n + 5000 := rfl
  omega

theorem r15APST_arith_defect_end {N N1 N2 N3 N4 N5 N6 N7 N8 L s d lf lr n m : Nat}
    (hN : N ≤ N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + 9000)
    (h1 : N1 ≤ 2000 * (s + 1)) (hs : s < n) (h2 : N2 ≤ 2000 * (d + 1)) (hd : d < n)
    (h3 : N3 ≤ n * r15APSTParK m + 1000) (h4 : N4 ≤ n * r15APSTParK m + 1000)
    (h5 : N5 ≤ 2000) (h6 : N6 ≤ 2000)
    (h7 : N7 ≤ 2000 * (lf + 1)) (hlf : lf ≤ n) (h8 : N8 ≤ 2000 * (lr + 1)) (hlr : lr ≤ n) :
    N ≤ (L + 1) * r15APSTDefK n m + r15APSTDefEnd n := by
  have hm : (L + 1) * r15APSTDefK n m = L * r15APSTDefK n m + r15APSTDefK n m :=
    Nat.succ_mul _ _
  have hD : r15APSTDefK n m = 2 * (n * r15APSTParK m) + 4000 * n + 16000 := rfl
  have hE : r15APSTDefEnd n = 4000 * n + 5000 := rfl
  omega

/-! ## The stored-walk length invariant on serialized step lists -/

/-- Every stored forest walk, as the solver serializes it, has at most `n` steps
(at most `n − 1` by the original Forest theorem). -/
theorem r15APSTPath_steps_len {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    (r15AffinePushErase (r15AffinePushPath G v)).reverse.length ≤ n := by
  rw [List.length_reverse, r15AffinePushErase_length]
  have h := r15AffinePushPath_length G v
  omega

/-! ## Paired runs and weight bounds (same derivations as the frozen solver) -/

theorem r15APSTPar_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ l : List (r15AffineForestStep m), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b)) (r15APStepsCode l)] r15APParF
      (gtBool (r15APStepsParity b l)) k N ∧ N ≤ l.length * r15APSTParK m + 1000
  | [] => r15APLe (garCVF rfl (garCVL rfl .leaf))
      (by simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]; omega)
  | (e, dir) :: l => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q H.nth (Tree.num e.val)
      (r15APList (r15APEdgeList G b))
    rw [r15APNthT_edges] at h1
    rw [r15APSize_num] at hN1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APSTPar_run Q H G b l
    obtain ⟨k3, N3, h3, hN3⟩ := r15APXor_run Q (gtBool (b e)) (gtBool (r15APStepsParity b l))
    rw [r15APXorT_gtBool] at h3
    have he := e.isLt
    rw [List.length_cons]
    refine ⟨_, _,
      (garCVF rfl (garCVF rfl (garCVF rfl
        (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
          (garCVF rfl (garCVF rfl
            (.call (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) H.par h2)) H.xor h3))))))),
      ?_⟩
    exact r15APST_arith_par (by omega) hN1 he hN2 hN3

theorem r15APSTFlip_run (Q : List Tree.FO) (H : r15APSHyp Q) {m : Nat} :
    ∀ l : List (r15AffineForestStep m), ∃ k N,
    Tree.gcRunC (garProg ++ Q) [r15APStepsCode l] r15APFlipF
      (r15APStepsCode (l.map r15APFlipStep)) k N ∧ N ≤ 2000 * (l.length + 1)
  | [] => r15APLe (garCVL rfl .leaf) (by simp only [List.length_nil]; omega)
  | (e, dir) :: l => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APSTFlip_run Q H l
    rw [List.length_cons]
    cases dir with
    | false =>
      exact r15APLe (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (garCVL rfl (.stem .leaf))) (.call (.var rfl) H.flip h1))))
        (by omega)
    | true =>
      exact r15APLe (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (garCVS rfl .leaf)) (.call (.var rfl) H.flip h1))))
        (by omega)

theorem r15APSTRevApp_run (Q : List Tree.FO) (H : r15APSHyp Q) :
    ∀ (xs : List Tree) (acc : Tree), ∃ k N,
    Tree.gcRunC (garProg ++ Q) [.fork (r15APList xs) acc] r15APRevAppF (r15APRevAppL xs acc) k N ∧
      N ≤ 2000 * (xs.length + 1)
  | [], acc => r15APLe (garCVF rfl (garCVL rfl (.var rfl)))
      (by simp only [List.length_nil]; omega)
  | x :: xs, acc => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APSTRevApp_run Q H xs (.fork x acc)
    rw [List.length_cons]
    exact r15APLe (garCVF rfl (garCVF rfl
      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) H.revApp h1))) (by omega)

/-- Par over a stored forest walk. -/
theorem r15APSTParPath_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) (v : Fin n) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b))
        (r15APStepsCode (r15AffinePushErase (r15AffinePushPath G v)).reverse)] r15APParF
      (gtBool (r15APStepsParity b (r15AffinePushErase (r15AffinePushPath G v)).reverse)) k N ∧
      N ≤ n * r15APSTParK m + 1000 := by
  obtain ⟨k, N, h, hN⟩ := r15APSTPar_run Q H G b (r15AffinePushErase (r15AffinePushPath G v)).reverse
  exact ⟨k, N, h, r15APST_parpath hN (r15APSTPath_steps_len G v)⟩

theorem r15APSTTable_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ vs : List (Fin n), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b))
        (r15APList (vs.map (fun v => r15APEntryCode (some (r15AffinePushEntryOf G v)))))]
      r15APTableF (r15APList (vs.map (fun v => gtBool (r15AffinePushAssignment G b v)))) k N ∧
      N ≤ vs.length * r15APSTTabK n m + 1000
  | [] => r15APLe (garCVF rfl (garCVL rfl .leaf))
      (by simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]; omega)
  | v :: vs => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APSTParPath_run Q H G b v
    rw [r15APParity_path] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APSTTable_run Q H G b vs
    rw [List.length_cons]
    refine ⟨_, _,
      (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
        (.fork (.call (.fork (.var rfl) (.var rfl)) H.par h1)
          (.call (.fork (.var rfl) (.var rfl)) H.table h2)))))),
      ?_⟩
    exact r15APST_arith_table (by omega) hN1 hN2

theorem r15APSTDefect_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ (es : List (Fin m)) (k : Nat), r15APConsec k es →
    ∃ k' N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APForestCode G) (r15APList (es.map (r15APEdgeCodeOf G b))))
        (.fork (r15APList (r15APEdgeList G b)) (Tree.num k))]
      r15APDefectF
      (r15APOpt ((es.find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e))).map
        (r15APWalkOut G))) k' N ∧
      N ≤ es.length * r15APSTDefK n m + r15APSTDefEnd n
  | [], k, _ => by
    have hE : r15APSTDefEnd n = 4000 * n + 5000 := rfl
    exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl .leaf))))
      (by simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]; omega)
  | e :: es, k, ⟨hk, hc⟩ => by
    subst hk
    obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q H.nth (Tree.num (G.src e).val) (r15APForestCode G)
    obtain ⟨k2, N2, h2, hN2⟩ := r15APNth_run Q H.nth (Tree.num (G.dst e).val) (r15APForestCode G)
    rw [r15APNthT_forest] at h1
    rw [r15APNthT_forest] at h2
    rw [r15APSize_num] at hN1 hN2
    obtain ⟨k3, N3, h3, hN3⟩ := r15APSTParPath_run Q H G b (G.src e)
    obtain ⟨k4, N4, h4, hN4⟩ := r15APSTParPath_run Q H G b (G.dst e)
    rw [r15APStepsParity_reverse, r15APStepsParity_erase] at h3
    rw [r15APStepsParity_reverse, r15APStepsParity_erase] at h4
    obtain ⟨k5, N5, h5, hN5⟩ := r15APXor_run Q (gtBool (b e))
      (gtBool (r15AffineWalkParity b (r15AffinePushPath G (G.dst e))))
    rw [r15APXorT_gtBool] at h5
    obtain ⟨k6, N6, h6, hN6⟩ := r15APXor_run Q
      (gtBool (r15AffineWalkParity b (r15AffinePushPath G (G.src e))))
      (gtBool (r15AffineXor (b e) (r15AffineWalkParity b (r15AffinePushPath G (G.dst e)))))
    rw [r15APXorT_gtBool, ← r15AffinePushCycle_parity] at h6
    have hs := (G.src e).isLt
    have hd := (G.dst e).isLt
    rw [List.length_cons]
    cases hp : r15AffineWalkParity b (r15AffinePushCycle G e) with
    | false =>
      rw [hp] at h6
      obtain ⟨k7, N7, h7, hN7⟩ := r15APSTDefect_run Q H G b es (e.val + 1) hc
      have hv : (e :: es).find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) =
          es.find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) := by
        simp [hp]
      rw [hv]
      refine ⟨_, _,
        (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCVS rfl (garCVF rfl
              (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
                (garCVS rfl (garCVF rfl
                  (garCCL h6 H.xor
                    (.fork (.call (.fork (.var rfl) (.var rfl)) H.par h3)
                      (.call (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) H.par h4))
                        H.xor h5))
                    (.call (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) (.stem (.var rfl))))
                      H.defect h7)))))))))))))),
        ?_⟩
      exact r15APST_arith_defect (by omega) hN1 hs hN2 hd hN3 hN4 hN5 hN6 hN7
    | true =>
      rw [hp] at h6
      obtain ⟨k7, N7, h7, hN7⟩ := r15APSTFlip_run Q H
        (r15AffinePushErase (r15AffinePushPath G (G.dst e))).reverse
      obtain ⟨k8, N8, h8, hN8⟩ := r15APSTRevApp_run Q H
        ((r15AffinePushErase (r15AffinePushPath G (G.src e))).reverse.map r15APStepCode)
        (.fork (r15APStepCode (e, true))
          (r15APStepsCode ((r15AffinePushErase (r15AffinePushPath G (G.dst e))).reverse.map
            r15APFlipStep)))
      rw [r15APWalk_revApp] at h8
      have hlf := r15APSTPath_steps_len G (G.dst e)
      have hlr : ((r15AffinePushErase (r15AffinePushPath G (G.src e))).reverse.map
          r15APStepCode).length ≤ n := by
        rw [List.length_map]
        exact r15APSTPath_steps_len G (G.src e)
      have hv : (e :: es).find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) =
          some e := by
        simp [hp]
      rw [hv]
      refine ⟨_, _,
        (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCVS rfl (garCVF rfl
              (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
                (garCVS rfl (garCVF rfl
                  (garCCS h6 H.xor
                    (.fork (.call (.fork (.var rfl) (.var rfl)) H.par h3)
                      (.call (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) H.par h4))
                        H.xor h5))
                    (.stem (.fork (.var rfl)
                      (.call (.fork (.var rfl) (.fork (.fork (.var rfl) (.stem .leaf))
                        (.call (.var rfl) H.flip h7))) H.revApp h8)))))))))))))))),
        ?_⟩
      exact r15APST_arith_defect_end (L := es.length) (by omega) hN1 hs hN2 hd hN3 hN4 hN5 hN6
        hN7 hlf hN8 hlr

/-! ## F32 solve2 and the F31 composition on the same data -/

theorem r15APSTSolve2_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b)) (r15APStateCode (r15AffinePushForest G).1)]
      r15APSolve2F (r15APRawCode (r15AffinePushSolveRaw G b)) k N ∧
      N ≤ r15APSTSolve2B n m := by
  rw [r15APStateCode_forest]
  obtain ⟨k1, N1, h1, hN1⟩ :=
    r15APSTDefect_run Q H G b (List.finRange m) 0 (r15APConsec_finRange m)
  rw [r15APEdgeList_finRange] at h1
  rw [List.length_finRange] at hN1
  have hfd : (List.finRange m).find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) =
      r15AffinePushDefect G b := rfl
  rw [hfd] at h1
  have hS : r15APSTSolve2B n m =
      m * r15APSTDefK n m + r15APSTDefEnd n + n * r15APSTTabK n m + 4000 := rfl
  cases hd : r15AffinePushDefect G b with
  | none =>
    rw [hd] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APSTTable_run Q H G b (List.finRange n)
    rw [r15APTable_code] at h2
    rw [List.length_finRange] at hN2
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork .leaf (r15APTableCode (Array.ofFn (r15AffinePushAssignment G b))) := by
      simp only [r15AffinePushSolveRaw, r15AffinePushDecide, hd, r15APRawCode]
    rw [hraw]
    refine ⟨_, _,
      (garCVF rfl
        (garCCL h1 H.defect (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) .leaf))
          (.fork .leaf (.call (.fork (.var rfl) (.var rfl)) H.table h2)))),
      ?_⟩
    omega
  | some e =>
    rw [hd] at h1
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork (.stem .leaf) (r15APWalkOut G e) := by
      simp only [r15AffinePushSolveRaw, r15AffinePushDecide, hd, r15APRawCode, r15APWalkOut,
        r15APStepsCode]
    rw [hraw]
    refine ⟨_, _,
      (garCVF rfl
        (garCCS h1 H.defect (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) .leaf))
          (.fork (.stem .leaf) (.var rfl)))),
      ?_⟩
    omega

/-- **One composed F31 run** on the instance: init, saturation with fuel ⌜n⌝
(the compiled SolverSat bounds, on the same witnesses) and solve2. -/
theorem r15APSTSolve_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [r15APInstance G b] r15APSolveF
      (r15APRawCode (r15AffinePushSolveRaw G b)) k N ∧ N ≤ r15APSTSolveB n m := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APSBInit_run Q H n
  rw [← r15APStateCode_empty G] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APSBSat_run Q H G b n (r15AffinePushEmpty G)
  obtain ⟨k3, N3, h3, hN3⟩ := r15APSTSolve2_run Q H G b
  have hS : r15APSTSolveB n m =
      1000 * (n + 1) + (n + 1) * r15APSBSatStep n m + r15APSTSolve2B n m + 2000 := rfl
  refine ⟨_, _,
    (garCVF rfl
      (.call (.fork (.var rfl) (.call (.fork (.fork (.var rfl) (.var rfl))
        (.call (.var rfl) H.init h1)) H.sat h2)) H.solve2 h3)),
    ?_⟩
  omega

/-! ## The actual compiled solver tree -/

/-- **Bounded count of the actual solver tree.** -/
theorem r15APSTSolver_bound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ N, Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
      (N + 18) ∧ N ≤ r15APSTSolveB n m := by
  obtain ⟨k, N, h, hN⟩ := r15APSTSolve_run r15APSolverQ r15APSolverQ_hyp' G b
  exact ⟨N, gcEntry_sim (show r15APSolverProg[31]? = some r15APSolveF from rfl) h, hN⟩

/-- **Every EvalC run of the actual solver tree on this instance** returns the
witness and has count at most `r15APSTSolveB n m + 18`. -/
theorem r15APSTSolver_unique {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    {r : Tree} {c : Nat} (h : Tree.EvalC r15APSolver (r15APInstance G b) r c) :
    r = r15APRawCode (r15AffinePushSolveRaw G b) ∧ c ≤ r15APSTSolveB n m + 18 := by
  obtain ⟨N, h', hN⟩ := r15APSTSolver_bound G b
  obtain ⟨hr, hc⟩ := h.det h'
  exact ⟨hr, by omega⟩

end Gat
end TreeCalculus

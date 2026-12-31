/-
UNCOMPILED N2 push-wave draft (core F2 / solve-exact review E1, first part).
No local Lean/lake was run; no remote check. Imports ONLY the frozen reviewed
`GatAffinePushSolver` (original version); changes none of its bytes.

# Input-size bound for the saturation phase of the actual compiled solver

The actual solver `r15APSolver` (entry F31) runs, on `fork ⌜n⌝ E`:
F30 `init` (n absent entries), then F24 `sat` with fuel ⌜n⌝ (each step one F21
`next` edge scan, then either F22 `ext2` or F23 `missing` + F20 `set`), then
F32 `solve2` (defect scan and table). This module re-derives the canonical runs
of F20/F21/F22/F23/F24/F30 with the SAME first-order derivations as
`GatAffinePushSolver`, now carrying their `gcRunC` weights (EvalC − 18), and
proves:
* `set`  ≤ 3000·(i+1)                       (index walk to `i`);
* `next` ≤ len(es)·(4000·n + 6000) + 2000   (two unary lookups below `n` per edge);
* `ext2` ≤ 5000·n + 6000;   `missing` ≤ 2000·(len + 1);   `init` ≤ 1000·(k+1);
* `sat` with fuel `f` ≤ (f+1)·`r15APSBSatStep n m`, where
  `r15APSBSatStep n m = m·(4000·n + 6000) + 5000·n + 13000`;
* hence the whole saturation phase from the empty state with fuel `n` (exactly
  as the solver runs it) costs at most `(n+1)·r15APSBSatStep n m`, and `init`
  at most `1000·(n+1)` — a polynomial of degree 2 in `n` times `m`.

The bounds use only the instance dimensions: every lookup/update walks a unary
index below `n` (vertices) or the edge list of length `m`; the loop count is the
solver's own structural fuel recursion (fuel ⌜n⌝ read from the instance), not an
assumed iteration count. Constructed nodes are charged; a variable read has a
fixed rule weight regardless of the size of the tree it names (EvalC counts
compiler rules, not copying, allocation, space or physical cost).

NOT proved here (the precise missing composition for a whole-solver bound):
the bounds of F32 `solve2` = F29 `defect` (per edge two F25 `par` walks over
stored walks, F13 xor, and on the first odd edge F27 `flip` + F28 `revApp`) and
F26 `table` (one `par` per vertex). These need the stored-walk length bound
(`r15AffinePushPath_length`, ≤ n−1, in Forest) carried into the serialized step
lists, and a per-step `par` cost bound from `nth` into the edge list (index
`< m`). With those and F31's constant wrapper, `r15APSolver_code`'s count
would be bounded by a closed polynomial in `n, m`. The produced witness size
(for an input-controlled `r15APRawBound`) is also not bounded here.
-/
import TreeCalculus.GatAffinePushSolver

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Pure arithmetic helpers (products kept as atoms) -/

def r15APSBNextK (n : Nat) : Nat := 4000 * n + 6000

def r15APSBSatStep (n m : Nat) : Nat := m * r15APSBNextK n + 5000 * n + 13000

theorem r15APSB_arith_next {N N1 N2 N3 L a d n : Nat} (hN : N ≤ N1 + N2 + N3 + 5000)
    (h1 : N1 ≤ 2000 * (a + 1)) (h2 : N2 ≤ 2000 * (d + 1)) (ha : a < n) (hd : d < n)
    (h3 : N3 ≤ L * r15APSBNextK n + 2000) :
    N ≤ (L + 1) * r15APSBNextK n + 2000 := by
  have hm : (L + 1) * r15APSBNextK n = L * r15APSBNextK n + r15APSBNextK n := Nat.succ_mul _ _
  have hK : r15APSBNextK n = 4000 * n + 6000 := rfl
  omega

theorem r15APSB_arith_sat {N N1 X R f n m : Nat} (hN : N ≤ N1 + X + R + 4000)
    (h1 : N1 ≤ m * r15APSBNextK n + 2000) (hX : X ≤ 5000 * n + 6000)
    (hR : R ≤ (f + 1) * r15APSBSatStep n m) :
    N ≤ (f + 1 + 1) * r15APSBSatStep n m := by
  have hm : (f + 1 + 1) * r15APSBSatStep n m =
      (f + 1) * r15APSBSatStep n m + r15APSBSatStep n m := Nat.succ_mul _ _
  have hS : r15APSBSatStep n m = m * r15APSBNextK n + 5000 * n + 13000 := rfl
  omega

/-! ## Bounded canonical runs (same derivations as `GatAffinePushSolver`) -/

theorem r15APSBSet_run (Q : List Tree.FO) (H : r15APSHyp Q) :
    ∀ (xs : List Tree) (i : Nat) (y : Tree), i < xs.length →
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork (r15APList xs) (Tree.num i)) y] r15APSetF
      (r15APList (xs.set i y)) k N ∧ N ≤ 3000 * (i + 1)
  | [], i, y, h => absurd h (by simp)
  | x :: xs, 0, y, _ =>
    r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl (.fork (.var rfl) (.var rfl))))))
      (by omega)
  | x :: xs, i + 1, y, h => by
    obtain ⟨k, N, hr, hN⟩ := r15APSBSet_run Q H xs i y (by simp at h; omega)
    exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl
      (.fork (.var rfl) (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) H.set hr))))))
      (by omega)

theorem r15APSBNext_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) (t : r15AffinePushTable G) :
    ∀ (es : List (Fin m)) (k : Nat), r15APConsec k es →
    ∃ k' N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APStateCode t) (r15APList (es.map (r15APEdgeCodeOf G b)))) (Tree.num k)]
      r15APNextF (r15APOpt ((r15AffinePushNext t es).1.map (r15APNextOut G))) k' N ∧
      N ≤ es.length * r15APSBNextK n + 2000
  | [], k, _ =>
    r15APLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf)))
      (by simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]; omega)
  | e :: es, k, ⟨hk, hc⟩ => by
    subst hk
    obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q H.nth (Tree.num (G.src e).val) (r15APStateCode t)
    obtain ⟨k2, N2, h2, hN2⟩ := r15APNth_run Q H.nth (Tree.num (G.dst e).val) (r15APStateCode t)
    rw [r15APNthT_state] at h1
    rw [r15APNthT_state] at h2
    rw [r15APSize_num] at hN1 hN2
    have hsl := (G.src e).isLt
    have hdl := (G.dst e).isLt
    obtain ⟨k3, N3, h3, hN3⟩ := r15APSBNext_run Q H G b t es (e.val + 1) hc
    rw [List.length_cons]
    cases hs : t (G.src e) with
    | none =>
      cases hd : t (G.dst e) with
      | none =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = (r15AffinePushNext t es).1 := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        refine ⟨_, _,
          (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
              (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
                (garCVL rfl (garCVL rfl
                  (.call (.fork (.fork (.var rfl) (.var rfl)) (.stem (.var rfl))) H.next h3)))))))))), ?_⟩
        exact r15APSB_arith_next (by omega) hN1 hN2 hsl hdl hN3
      | some y =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = some (e, false) := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        refine ⟨_, _,
          (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
              (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
                (garCVL rfl (garCVS rfl
                  (.stem (.fork (.fork (.var rfl) .leaf) (.fork (.var rfl) (.var rfl))))))))))))), ?_⟩
        exact r15APSB_arith_next (by omega) hN1 hN2 hsl hdl hN3
    | some x =>
      cases hd : t (G.dst e) with
      | none =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = some (e, true) := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        refine ⟨_, _,
          (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
              (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
                (garCVS rfl (garCVL rfl
                  (.stem (.fork (.fork (.var rfl) (.stem .leaf)) (.fork (.var rfl) (.var rfl))))))))))))), ?_⟩
        exact r15APSB_arith_next (by omega) hN1 hN2 hsl hdl hN3
      | some y =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = (r15AffinePushNext t es).1 := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        refine ⟨_, _,
          (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
              (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
                (garCVS rfl (garCVS rfl
                  (.call (.fork (.fork (.var rfl) (.var rfl)) (.stem (.var rfl))) H.next h3)))))))))), ?_⟩
        exact r15APSB_arith_next (by omega) hN1 hN2 hsl hdl hN3

theorem r15APSBExt2_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    {G : r15AffineGraph n m} (t : r15AffinePushTable G) (s : r15AffineForestStep m)
    (x : r15AffinePushEntry G (r15AffineForestFrom G s))
    (hx : t (r15AffineForestFrom G s) = some x) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APStateCode t) (r15APStepCode s))
        (.fork (Tree.num (r15AffineForestFrom G s).val) (Tree.num (r15AffineForestTo G s).val))]
      r15APExt2F (r15APStateCode (r15AffinePushExtend t s)) k N ∧ N ≤ 5000 * n + 6000 := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q H.nth (Tree.num (r15AffineForestFrom G s).val)
    (r15APStateCode t)
  rw [r15APNthT_state, hx] at h1
  rw [r15APSize_num] at hN1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APSBSet_run Q H (List.ofFn (fun w => r15APEntryCode (t w)))
    (r15AffineForestTo G s).val
    (.stem (.fork (Tree.num x.1.val)
      (.fork (r15APStepCode s) (r15APStepsCode (r15AffinePushErase x.2).reverse))))
    (by simp)
  have hres : r15APList ((List.ofFn (fun w => r15APEntryCode (t w))).set
      (r15AffineForestTo G s).val
      (.stem (.fork (Tree.num x.1.val)
        (.fork (r15APStepCode s) (r15APStepsCode (r15AffinePushErase x.2).reverse))))) =
      r15APStateCode (r15AffinePushExtend t s) := by
    rw [r15AffinePushExtend_eq t s x hx, r15APStateCode_insert]
    congr 2
    simp [r15APEntryCode, r15APStepsCode, r15AffinePushErase_append,
      r15AffinePushErase_stepWalk, r15APList]
  rw [hres] at h2
  have hf := (r15AffineForestFrom G s).isLt
  have ht := (r15AffineForestTo G s).isLt
  refine ⟨_, _,
    (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
        (garCVS rfl (garCVF rfl
          (.call (.fork (.fork (.var rfl) (.var rfl))
            (.stem (.fork (.var rfl) (.fork (.var rfl) (.var rfl))))) H.set h2))))))), ?_⟩
  omega

theorem r15APSBMissing_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    {G : r15AffineGraph n m} (t : r15AffinePushTable G) :
    ∀ (vs : List (Fin n)) (k : Nat), r15APConsec k vs →
    ∃ k' N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (vs.map (fun v => r15APEntryCode (t v)))) (Tree.num k)] r15APMissingF
      (r15APOpt ((vs.filter (fun v => (t v).isNone)).head?.map (fun v => Tree.num v.val))) k' N ∧
      N ≤ 2000 * (vs.length + 1)
  | [], k, _ => r15APLe (garCVF rfl (garCVL rfl .leaf)) (by simp only [List.length_nil]; omega)
  | v :: vs, k, ⟨hk, hc⟩ => by
    subst hk
    rw [List.length_cons]
    cases ht : t v with
    | none =>
      have hv : ((v :: vs).filter (fun v => (t v).isNone)).head?.map (fun v => Tree.num v.val) =
          some (Tree.num v.val) := by simp [ht]
      rw [hv]
      have hL : r15APList ((v :: vs).map (fun v => r15APEntryCode (t v))) =
          .fork .leaf (r15APList (vs.map (fun v => r15APEntryCode (t v)))) := by
        simp [r15APList, ht, r15APEntryCode]
      rw [hL]
      exact r15APLe (garCVF rfl (garCVF rfl (garCVL rfl (.stem (.var rfl))))) (by omega)
    | some x =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APSBMissing_run Q H t vs (v.val + 1) hc
      have hv : ((v :: vs).filter (fun v => (t v).isNone)).head?.map (fun v => Tree.num v.val) =
          (vs.filter (fun v => (t v).isNone)).head?.map (fun v => Tree.num v.val) := by
        simp [ht]
      rw [hv]
      have hL : r15APList ((v :: vs).map (fun v => r15APEntryCode (t v))) =
          .fork (.stem (.fork (Tree.num x.1.val) (r15APStepsCode (r15AffinePushErase x.2).reverse)))
            (r15APList (vs.map (fun v => r15APEntryCode (t v)))) := by
        simp [r15APList, ht, r15APEntryCode]
      rw [hL]
      exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl
        (.call (.fork (.var rfl) (.stem (.var rfl))) H.missing h1)))) (by omega)

theorem r15APSBInit_run (Q : List Tree.FO) (H : r15APSHyp Q) :
    ∀ k : Nat, ∃ k' N, Tree.gcRunC (garProg ++ Q) [Tree.num k] r15APInitF
      (r15APList (List.replicate k .leaf)) k' N ∧ N ≤ 1000 * (k + 1)
  | 0 => r15APLe (garCVL rfl .leaf) (by omega)
  | k + 1 => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APSBInit_run Q H k
    exact r15APLe (garCVS rfl (.fork .leaf (.call (.var rfl) H.init h1))) (by omega)

/-! ## The saturation loop -/

/-- **Saturation with fuel `f` costs at most `(f+1)·r15APSBSatStep n m`**, for every
table `t`, by the solver's own structural fuel recursion. -/
theorem r15APSBSat_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ (fuel : Nat) (t : r15AffinePushTable G), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (Tree.num fuel) (r15APList (r15APEdgeList G b))) (r15APStateCode t)]
      r15APSatF (r15APStateCode (r15AffinePushSaturate fuel t).1) k N ∧
      N ≤ (fuel + 1) * r15APSBSatStep n m
  | 0, t => by
    have hS : r15APSBSatStep n m = m * r15APSBNextK n + 5000 * n + 13000 := rfl
    have h01 : (0 + 1) * r15APSBSatStep n m = r15APSBSatStep n m := by
      rw [Nat.zero_add, Nat.one_mul]
    rw [h01]
    exact r15APLe (garCVF rfl (garCVF rfl (garCVL rfl (.var rfl)))) (by omega)
  | f + 1, t => by
    obtain ⟨k1, N1, h1, hN1⟩ :=
      r15APSBNext_run Q H G b t (List.finRange m) 0 (r15APConsec_finRange m)
    rw [r15APEdgeList_finRange] at h1
    rw [List.length_finRange] at hN1
    cases hn : (r15AffinePushNext t (List.finRange m)).1 with
    | some s =>
      rw [hn] at h1
      have hs := r15AffinePushNext_sound t (List.finRange m) s hn
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs.1
      obtain ⟨k2, N2, h2, hN2⟩ := r15APSBExt2_run Q H t s x hx
      obtain ⟨k3, N3, h3, hN3⟩ := r15APSBSat_run Q H G b f (r15AffinePushExtend t s)
      have hv : (r15AffinePushSaturate (f + 1) t).1 =
          (r15AffinePushSaturate f (r15AffinePushExtend t s)).1 := by
        simp [r15AffinePushSaturate, hn]
      rw [hv]
      refine ⟨_, _,
        (garCVF rfl (garCVF rfl (garCVS rfl
          (garCCS h1 H.next (.fork (.fork (.var rfl) (.var rfl)) .leaf)
            (garCVF rfl (.call (.fork (.fork (.var rfl) (.var rfl))
              (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) H.ext2 h2)) H.sat h3)))))), ?_⟩
      exact r15APSB_arith_sat (by omega) hN1 hN2 hN3
    | none =>
      rw [hn] at h1
      obtain ⟨k2, N2, h2, hN2⟩ :=
        r15APSBMissing_run Q H t (List.finRange n) 0 (r15APConsec_finRange n)
      rw [r15APState_finRange] at h2
      rw [List.length_finRange] at hN2
      cases hm : r15AffinePushMissing t with
      | nil =>
        have hm' : ((List.finRange n).filter (fun v => (t v).isNone)) = [] := hm
        rw [hm'] at h2
        have hv : (r15AffinePushSaturate (f + 1) t).1 = t := by
          simp [r15AffinePushSaturate, hn, hm]
        rw [hv]
        have hR : 0 ≤ (f + 1) * r15APSBSatStep n m := Nat.zero_le _
        refine ⟨_, _,
          (garCVF rfl (garCVF rfl (garCVS rfl
            (garCCL h1 H.next (.fork (.fork (.var rfl) (.var rfl)) .leaf)
              (garCCL h2 H.missing (.fork (.var rfl) .leaf) (.var rfl)))))), ?_⟩
        exact r15APSB_arith_sat (X := N2) (by omega) hN1 (by omega) hR
      | cons v vs =>
        have hm' : ((List.finRange n).filter (fun v => (t v).isNone)) = v :: vs := hm
        rw [hm'] at h2
        obtain ⟨k3, N3, h3, hN3⟩ := r15APSBSet_run Q H (List.ofFn (fun w => r15APEntryCode (t w)))
          v.val (.stem (.fork (Tree.num v.val) .leaf)) (by simp)
        have hres : r15APList ((List.ofFn (fun w => r15APEntryCode (t w))).set v.val
            (.stem (.fork (Tree.num v.val) .leaf))) = r15APStateCode (r15AffinePushNewRoot t v) :=
          (r15APStateCode_insert t v ⟨v, .nil v⟩).symm
        rw [hres] at h3
        obtain ⟨k4, N4, h4, hN4⟩ := r15APSBSat_run Q H G b f (r15AffinePushNewRoot t v)
        have hv : (r15AffinePushSaturate (f + 1) t).1 =
            (r15AffinePushSaturate f (r15AffinePushNewRoot t v)).1 := by
          simp [r15AffinePushSaturate, hn, hm]
        rw [hv]
        have hvl := v.isLt
        refine ⟨_, _,
          (garCVF rfl (garCVF rfl (garCVS rfl
            (garCCL h1 H.next (.fork (.fork (.var rfl) (.var rfl)) .leaf)
              (garCCS h2 H.missing (.fork (.var rfl) .leaf)
                (.call (.fork (.fork (.var rfl) (.var rfl))
                  (.call (.fork (.fork (.var rfl) (.var rfl)) (.stem (.fork (.var rfl) .leaf)))
                    H.set h3)) H.sat h4)))))), ?_⟩
        exact r15APSB_arith_sat (X := N2 + N3) (by omega) hN1 (by omega) hN4

/-! ## The saturation phase exactly as the solver runs it -/

/-- **Input-size bound for the forest phase of the actual solver.** From the
empty table (the output of F30 on ⌜n⌝) with fuel ⌜n⌝ (read from the instance),
one counted run of F24 returns the serialized computed forest, at weight at most
`(n+1)·r15APSBSatStep n m`; F30 itself costs at most `1000·(n+1)`. -/
theorem r15APSBForest_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    (∃ k N, Tree.gcRunC (garProg ++ Q) [Tree.num n] r15APInitF
      (r15APStateCode (r15AffinePushEmpty G)) k N ∧ N ≤ 1000 * (n + 1)) ∧
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (Tree.num n) (r15APList (r15APEdgeList G b)))
        (r15APStateCode (r15AffinePushEmpty G))]
      r15APSatF (r15APForestCode G) k N ∧ N ≤ (n + 1) * r15APSBSatStep n m := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, N, h, hN⟩ := r15APSBInit_run Q H n
    rw [← r15APStateCode_empty G] at h
    exact ⟨k, N, h, hN⟩
  · obtain ⟨k, N, h, hN⟩ := r15APSBSat_run Q H G b n (r15AffinePushEmpty G)
    rw [show r15AffinePushSaturate n (r15AffinePushEmpty G) = r15AffinePushForest G from rfl,
      r15APStateCode_forest] at h
    exact ⟨k, N, h, hN⟩

end Gat
end TreeCalculus

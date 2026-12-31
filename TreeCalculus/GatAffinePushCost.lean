/-
# Explicit EvalC bounds for the encoded solver and the composed driver

Each solver function's counted run is re-derived with the SAME first-order
derivation as in `GatAffinePushSolver`, now carrying its `gcRunC` weight
(= EvalC rule count minus the 18-step entry). Nothing is assumed about the
weight: every bound is closed by linear arithmetic over the weights produced by
the derivation constructors and the callees' proved bounds.

Where representation size enters. In this cost model a variable read costs
`14 i + 17` regardless of the size of the tree it names, so retained structure
(walk lists inside entries, the table, the instance) is shared and not copied.
What IS charged: every constructed node; every unary index walked by a lookup
(`nth` at ⌜v⌝ costs at most `2000 (v+1)`); every list spine rebuilt by `set`
(at most `5000 (i+1)`); every step of a walk visited by a parity computation;
every interpreter rule of a realized test (via the arena interpreter's 4000×
bound). Allocation, live/peak storage and serialized size are NOT bounded here
and are separate quantities.

Bounds (definitions below): one saturation round costs at most
`m·(4000n+100000) + 18000n + 300000`; one defect-scan edge at most
`2n(2000m+100000) + 20000n + 300000`; one table entry at most
`n(2000m+100000) + 100000`. Hence `r15APCSolveB n m` is a polynomial of degree
3, of order `n²m + nm²`. By EvalC determinism the frozen theorem
`r15APSolver_code` has exactly the step count bounded here
(`r15APCSolver_steps`).
-/
import TreeCalculus.GatAffinePushDrive

namespace TreeCalculus
namespace Gat

/-! ## Bound constants (kept folded so products stay single arithmetic atoms) -/

def r15APCNextB (n : Nat) : Nat := 4000 * n + 100000
def r15APCExt2B (n : Nat) : Nat := 8000 * n + 100000
def r15APCSatB (n m : Nat) : Nat := m * r15APCNextB n + 18000 * n + 300000
def r15APCParB (m : Nat) : Nat := 2000 * m + 100000
def r15APCTableB (n m : Nat) : Nat := n * r15APCParB m + 100000
def r15APCDefectB (n m : Nat) : Nat := 2 * (n * r15APCParB m) + 20000 * n + 300000

def r15APCSolveB (n m : Nat) : Nat :=
  1000 * (n + 1) + n * r15APCSatB n m + m * r15APCDefectB n m + n * r15APCTableB n m + 40000

macro "r15apc_bound" : tactic =>
  `(tactic| first
    | (simp only [List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul, Nat.zero_mul]
        at * <;> omega)
    | omega)

/-! ## Bounded canonical runs -/

theorem r15APCSet_run (Q : List Tree.FO) (H : r15APSHyp Q) :
    ∀ (xs : List Tree) (i : Nat) (y : Tree), i < xs.length →
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork (r15APList xs) (Tree.num i)) y] r15APSetF
      (r15APList (xs.set i y)) k N ∧ N ≤ 5000 * (i + 1)
  | [], i, y, h => absurd h (by simp)
  | x :: xs, 0, y, _ =>
    r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl (.fork (.var rfl) (.var rfl))))))
      (by omega)
  | x :: xs, i + 1, y, h => by
    obtain ⟨k, N, hr, hN⟩ := r15APCSet_run Q H xs i y (by simp at h; omega)
    exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl
      (.fork (.var rfl) (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) H.set hr))))))
      (by omega)

theorem r15APCNext_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (t : r15AffinePushTable G) :
    ∀ (es : List (Fin m)) (k : Nat), r15APConsec k es →
    ∃ k' N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APStateCode t) (r15APList (es.map (r15APEdgeCodeOf G b)))) (Tree.num k)]
      r15APNextF (r15APOpt ((r15AffinePushNext t es).1.map (r15APNextOut G))) k' N ∧
      N ≤ es.length * r15APCNextB n + 5000
  | [], k, _ => r15APLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf))) (by r15apc_bound)
  | e :: es, k, ⟨hk, hc⟩ => by
    subst hk
    obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q H.nth (Tree.num (G.src e).val) (r15APStateCode t)
    obtain ⟨k2, N2, h2, hN2⟩ := r15APNth_run Q H.nth (Tree.num (G.dst e).val) (r15APStateCode t)
    rw [r15APNthT_state] at h1
    rw [r15APNthT_state] at h2
    obtain ⟨k3, N3, h3, hN3⟩ := r15APCNext_run Q H G b t es (e.val + 1) hc
    have hs1 := r15APSize_num (G.src e).val
    have hs2 := r15APSize_num (G.dst e).val
    have hl1 := (G.src e).isLt
    have hl2 := (G.dst e).isLt
    have hB : r15APCNextB n = 4000 * n + 100000 := rfl
    cases hs : t (G.src e) with
    | none =>
      cases hd : t (G.dst e) with
      | none =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = (r15AffinePushNext t es).1 := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
              (garCVL rfl (garCVL rfl
                (.call (.fork (.fork (.var rfl) (.var rfl)) (.stem (.var rfl))) H.next h3))))))))))
          (by r15apc_bound)
      | some y =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = some (e, false) := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
              (garCVL rfl (garCVS rfl
                (.stem (.fork (.fork (.var rfl) .leaf) (.fork (.var rfl) (.var rfl)))))))))))))
          (by r15apc_bound)
    | some x =>
      cases hd : t (G.dst e) with
      | none =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = some (e, true) := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
              (garCVS rfl (garCVL rfl
                (.stem (.fork (.fork (.var rfl) (.stem .leaf)) (.fork (.var rfl) (.var rfl)))))))))))))
          (by r15apc_bound)
      | some y =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = (r15AffinePushNext t es).1 := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
              (garCVS rfl (garCVS rfl
                (.call (.fork (.fork (.var rfl) (.var rfl)) (.stem (.var rfl))) H.next h3))))))))))
          (by r15apc_bound)

theorem r15APCExt2_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (s : r15AffineForestStep m)
    (x : r15AffinePushEntry G (r15AffineForestFrom G s))
    (hx : t (r15AffineForestFrom G s) = some x) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APStateCode t) (r15APStepCode s))
        (.fork (Tree.num (r15AffineForestFrom G s).val) (Tree.num (r15AffineForestTo G s).val))]
      r15APExt2F (r15APStateCode (r15AffinePushExtend t s)) k N ∧ N ≤ r15APCExt2B n := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q H.nth (Tree.num (r15AffineForestFrom G s).val)
    (r15APStateCode t)
  rw [r15APNthT_state, hx] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APCSet_run Q H (List.ofFn (fun w => r15APEntryCode (t w)))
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
  have hs1 := r15APSize_num (r15AffineForestFrom G s).val
  have hl1 := (r15AffineForestFrom G s).isLt
  have hl2 := (r15AffineForestTo G s).isLt
  have hB : r15APCExt2B n = 8000 * n + 100000 := rfl
  exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
      (garCVS rfl (garCVF rfl
        (.call (.fork (.fork (.var rfl) (.var rfl))
          (.stem (.fork (.var rfl) (.fork (.var rfl) (.var rfl))))) H.set h2)))))))
    (by omega)

theorem r15APCMissing_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    {G : r15AffineGraph n m} (t : r15AffinePushTable G) :
    ∀ (vs : List (Fin n)) (k : Nat), r15APConsec k vs →
    ∃ k' N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (vs.map (fun v => r15APEntryCode (t v)))) (Tree.num k)] r15APMissingF
      (r15APOpt ((vs.filter (fun v => (t v).isNone)).head?.map (fun v => Tree.num v.val))) k' N ∧
      N ≤ vs.length * 5000 + 5000
  | [], k, _ => r15APLe (garCVF rfl (garCVL rfl .leaf)) (by r15apc_bound)
  | v :: vs, k, ⟨hk, hc⟩ => by
    subst hk
    cases ht : t v with
    | none =>
      have hv : ((v :: vs).filter (fun v => (t v).isNone)).head?.map (fun v => Tree.num v.val) =
          some (Tree.num v.val) := by simp [ht]
      rw [hv]
      have hL : r15APList ((v :: vs).map (fun v => r15APEntryCode (t v))) =
          .fork .leaf (r15APList (vs.map (fun v => r15APEntryCode (t v)))) := by
        simp [r15APList, ht, r15APEntryCode]
      rw [hL]
      exact r15APLe (garCVF rfl (garCVF rfl (garCVL rfl (.stem (.var rfl))))) (by r15apc_bound)
    | some x =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APCMissing_run Q H t vs (v.val + 1) hc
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
        (.call (.fork (.var rfl) (.stem (.var rfl))) H.missing h1)))) (by r15apc_bound)

theorem r15APCSat_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    ∀ (fuel : Nat) (t : r15AffinePushTable G), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (Tree.num fuel) (r15APList (r15APEdgeList G b))) (r15APStateCode t)]
      r15APSatF (r15APStateCode (r15AffinePushSaturate fuel t).1) k N ∧
      N ≤ fuel * r15APCSatB n m + 5000
  | 0, t => r15APLe (garCVF rfl (garCVF rfl (garCVL rfl (.var rfl)))) (by r15apc_bound)
  | f + 1, t => by
    obtain ⟨k1, N1, h1, hN1⟩ :=
      r15APCNext_run Q H G b t (List.finRange m) 0 (r15APConsec_finRange m)
    rw [r15APEdgeList_finRange] at h1
    rw [List.length_finRange] at hN1
    have hB : r15APCSatB n m = m * r15APCNextB n + 18000 * n + 300000 := rfl
    cases hn : (r15AffinePushNext t (List.finRange m)).1 with
    | some s =>
      rw [hn] at h1
      have hs := r15AffinePushNext_sound t (List.finRange m) s hn
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs.1
      obtain ⟨k2, N2, h2, hN2⟩ := r15APCExt2_run Q H t s x hx
      obtain ⟨k3, N3, h3, hN3⟩ := r15APCSat_run Q H G b f (r15AffinePushExtend t s)
      have hE : r15APCExt2B n = 8000 * n + 100000 := rfl
      have hv : (r15AffinePushSaturate (f + 1) t).1 =
          (r15AffinePushSaturate f (r15AffinePushExtend t s)).1 := by
        simp [r15AffinePushSaturate, hn]
      rw [hv]
      exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl
        (garCCS h1 H.next (.fork (.fork (.var rfl) (.var rfl)) .leaf)
          (garCVF rfl (.call (.fork (.fork (.var rfl) (.var rfl))
            (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) H.ext2 h2)) H.sat h3))))))
        (by r15apc_bound)
    | none =>
      rw [hn] at h1
      obtain ⟨k2, N2, h2, hN2⟩ :=
        r15APCMissing_run Q H t (List.finRange n) 0 (r15APConsec_finRange n)
      rw [r15APState_finRange] at h2
      rw [List.length_finRange] at hN2
      cases hm : r15AffinePushMissing t with
      | nil =>
        have hm' : ((List.finRange n).filter (fun v => (t v).isNone)) = [] := hm
        rw [hm'] at h2
        have hv : (r15AffinePushSaturate (f + 1) t).1 = t := by
          simp [r15AffinePushSaturate, hn, hm]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl
          (garCCL h1 H.next (.fork (.fork (.var rfl) (.var rfl)) .leaf)
            (garCCL h2 H.missing (.fork (.var rfl) .leaf) (.var rfl))))))
          (by r15apc_bound)
      | cons v vs =>
        have hm' : ((List.finRange n).filter (fun v => (t v).isNone)) = v :: vs := hm
        rw [hm'] at h2
        obtain ⟨k3, N3, h3, hN3⟩ := r15APCSet_run Q H (List.ofFn (fun w => r15APEntryCode (t w)))
          v.val (.stem (.fork (Tree.num v.val) .leaf)) (by simp)
        have hres : r15APList ((List.ofFn (fun w => r15APEntryCode (t w))).set v.val
            (.stem (.fork (Tree.num v.val) .leaf))) = r15APStateCode (r15AffinePushNewRoot t v) :=
          (r15APStateCode_insert t v ⟨v, .nil v⟩).symm
        rw [hres] at h3
        obtain ⟨k4, N4, h4, hN4⟩ := r15APCSat_run Q H G b f (r15AffinePushNewRoot t v)
        have hvl := v.isLt
        have hv : (r15AffinePushSaturate (f + 1) t).1 =
            (r15AffinePushSaturate f (r15AffinePushNewRoot t v)).1 := by
          simp [r15AffinePushSaturate, hn, hm]
        rw [hv]
        exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl
          (garCCL h1 H.next (.fork (.fork (.var rfl) (.var rfl)) .leaf)
            (garCCS h2 H.missing (.fork (.var rfl) .leaf)
              (.call (.fork (.fork (.var rfl) (.var rfl))
                (.call (.fork (.fork (.var rfl) (.var rfl)) (.stem (.fork (.var rfl) .leaf)))
                  H.set h3)) H.sat h4))))))
          (by r15apc_bound)

theorem r15APCPar_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    ∀ l : List (r15AffineForestStep m), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b)) (r15APStepsCode l)] r15APParF
      (gtBool (r15APStepsParity b l)) k N ∧ N ≤ l.length * r15APCParB m + 5000
  | [] => r15APLe (garCVF rfl (garCVL rfl .leaf)) (by r15apc_bound)
  | (e, dir) :: l => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q H.nth (Tree.num e.val)
      (r15APList (r15APEdgeList G b))
    rw [r15APNthT_edges] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APCPar_run Q H G b l
    obtain ⟨k3, N3, h3, hN3⟩ := r15APXor_run Q (gtBool (b e)) (gtBool (r15APStepsParity b l))
    rw [r15APXorT_gtBool] at h3
    have hs1 := r15APSize_num e.val
    have hl1 := e.isLt
    have hB : r15APCParB m = 2000 * m + 100000 := rfl
    exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
        (garCVF rfl (garCVF rfl
          (.call (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) H.par h2)) H.xor h3)))))))
      (by r15apc_bound)

/-- Stored walks have at most `n` steps (in fact `n-1`). -/
theorem r15APCPath_steps {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    (r15AffinePushErase (r15AffinePushPath G v)).reverse.length ≤ n := by
  rw [List.length_reverse, r15AffinePushErase_length]
  have := r15AffinePushPath_length G v
  omega

theorem r15APCTable_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ vs : List (Fin n), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b))
        (r15APList (vs.map (fun v => r15APEntryCode (some (r15AffinePushEntryOf G v)))))]
      r15APTableF (r15APList (vs.map (fun v => gtBool (r15AffinePushAssignment G b v)))) k N ∧
      N ≤ vs.length * r15APCTableB n m + 5000
  | [] => r15APLe (garCVF rfl (garCVL rfl .leaf)) (by r15apc_bound)
  | v :: vs => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APCPar_run Q H G b
      (r15AffinePushErase (r15AffinePushPath G v)).reverse
    rw [r15APParity_path] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APCTable_run Q H G b vs
    have hp := Nat.mul_le_mul_right (r15APCParB m) (r15APCPath_steps G v)
    have hB : r15APCTableB n m = n * r15APCParB m + 100000 := rfl
    exact r15APLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
      (.fork (.call (.fork (.var rfl) (.var rfl)) H.par h1)
        (.call (.fork (.var rfl) (.var rfl)) H.table h2))))))
      (by r15apc_bound)

theorem r15APCFlip_run (Q : List Tree.FO) (H : r15APSHyp Q) {m : Nat} :
    ∀ l : List (r15AffineForestStep m), ∃ k N,
    Tree.gcRunC (garProg ++ Q) [r15APStepsCode l] r15APFlipF
      (r15APStepsCode (l.map r15APFlipStep)) k N ∧ N ≤ l.length * 5000 + 1000
  | [] => r15APLe (garCVL rfl .leaf) (by r15apc_bound)
  | (e, dir) :: l => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APCFlip_run Q H l
    cases dir with
    | false =>
      exact r15APLe (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (garCVL rfl (.stem .leaf))) (.call (.var rfl) H.flip h1))))
        (by r15apc_bound)
    | true =>
      exact r15APLe (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (garCVS rfl .leaf)) (.call (.var rfl) H.flip h1))))
        (by r15apc_bound)

theorem r15APCRevApp_run (Q : List Tree.FO) (H : r15APSHyp Q) :
    ∀ (xs : List Tree) (acc : Tree), ∃ k N,
    Tree.gcRunC (garProg ++ Q) [.fork (r15APList xs) acc] r15APRevAppF (r15APRevAppL xs acc) k N ∧
      N ≤ xs.length * 5000 + 1000
  | [], acc => r15APLe (garCVF rfl (garCVL rfl (.var rfl))) (by r15apc_bound)
  | x :: xs, acc => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APCRevApp_run Q H xs (.fork x acc)
    exact r15APLe (garCVF rfl (garCVF rfl
      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) H.revApp h1))) (by r15apc_bound)

theorem r15APCDefect_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ (es : List (Fin m)) (k : Nat), r15APConsec k es →
    ∃ k' N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APForestCode G) (r15APList (es.map (r15APEdgeCodeOf G b))))
        (.fork (r15APList (r15APEdgeList G b)) (Tree.num k))]
      r15APDefectF
      (r15APOpt ((es.find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e))).map
        (r15APWalkOut G))) k' N ∧ N ≤ es.length * r15APCDefectB n m + 5000
  | [], k, _ => r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl .leaf))))
      (by r15apc_bound)
  | e :: es, k, ⟨hk, hc⟩ => by
    subst hk
    obtain ⟨k1, N1, h1, hN1⟩ := r15APNth_run Q H.nth (Tree.num (G.src e).val) (r15APForestCode G)
    obtain ⟨k2, N2, h2, hN2⟩ := r15APNth_run Q H.nth (Tree.num (G.dst e).val) (r15APForestCode G)
    rw [r15APNthT_forest] at h1
    rw [r15APNthT_forest] at h2
    obtain ⟨k3, N3, h3, hN3⟩ := r15APCPar_run Q H G b
      (r15AffinePushErase (r15AffinePushPath G (G.src e))).reverse
    obtain ⟨k4, N4, h4, hN4⟩ := r15APCPar_run Q H G b
      (r15AffinePushErase (r15AffinePushPath G (G.dst e))).reverse
    rw [r15APStepsParity_reverse, r15APStepsParity_erase] at h3
    rw [r15APStepsParity_reverse, r15APStepsParity_erase] at h4
    obtain ⟨k5, N5, h5, hN5⟩ := r15APXor_run Q (gtBool (b e))
      (gtBool (r15AffineWalkParity b (r15AffinePushPath G (G.dst e))))
    rw [r15APXorT_gtBool] at h5
    obtain ⟨k6, N6, h6, hN6⟩ := r15APXor_run Q
      (gtBool (r15AffineWalkParity b (r15AffinePushPath G (G.src e))))
      (gtBool (r15AffineXor (b e) (r15AffineWalkParity b (r15AffinePushPath G (G.dst e)))))
    rw [r15APXorT_gtBool, ← r15AffinePushCycle_parity] at h6
    have hs1 := r15APSize_num (G.src e).val
    have hs2 := r15APSize_num (G.dst e).val
    have hl1 := (G.src e).isLt
    have hl2 := (G.dst e).isLt
    have hp1 := Nat.mul_le_mul_right (r15APCParB m) (r15APCPath_steps G (G.src e))
    have hp2 := Nat.mul_le_mul_right (r15APCParB m) (r15APCPath_steps G (G.dst e))
    have hq1 := r15APCPath_steps G (G.src e)
    have hq2 := r15APCPath_steps G (G.dst e)
    have hB : r15APCDefectB n m = 2 * (n * r15APCParB m) + 20000 * n + 300000 := rfl
    cases hp : r15AffineWalkParity b (r15AffinePushCycle G e) with
    | false =>
      rw [hp] at h6
      obtain ⟨k7, N7, h7, hN7⟩ := r15APCDefect_run Q H G b es (e.val + 1) hc
      have hv : (e :: es).find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) =
          es.find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) := by
        simp [hp]
      rw [hv]
      exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
          (garCVS rfl (garCVF rfl
            (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
              (garCVS rfl (garCVF rfl
                (garCCL h6 H.xor
                  (.fork (.call (.fork (.var rfl) (.var rfl)) H.par h3)
                    (.call (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) H.par h4))
                      H.xor h5))
                  (.call (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) (.stem (.var rfl))))
                    H.defect h7))))))))))))))
        (by r15apc_bound)
    | true =>
      rw [hp] at h6
      obtain ⟨k7, N7, h7, hN7⟩ := r15APCFlip_run Q H
        (r15AffinePushErase (r15AffinePushPath G (G.dst e))).reverse
      obtain ⟨k8, N8, h8, hN8⟩ := r15APCRevApp_run Q H
        ((r15AffinePushErase (r15AffinePushPath G (G.src e))).reverse.map r15APStepCode)
        (.fork (r15APStepCode (e, true))
          (r15APStepsCode ((r15AffinePushErase (r15AffinePushPath G (G.dst e))).reverse.map
            r15APFlipStep)))
      rw [r15APWalk_revApp] at h8
      rw [List.length_map] at hN8
      have hv : (e :: es).find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) =
          some e := by
        simp [hp]
      rw [hv]
      exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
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
                      (.call (.var rfl) H.flip h7))) H.revApp h8))))))))))))))))
        (by r15apc_bound)

theorem r15APCInit_run (Q : List Tree.FO) (H : r15APSHyp Q) :
    ∀ k : Nat, ∃ k' N, Tree.gcRunC (garProg ++ Q) [Tree.num k] r15APInitF
      (r15APList (List.replicate k .leaf)) k' N ∧ N ≤ 1000 * (k + 1)
  | 0 => r15APLe (garCVL rfl .leaf) (by omega)
  | k + 1 => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APCInit_run Q H k
    exact r15APLe (garCVS rfl (.fork .leaf (.call (.var rfl) H.init h1))) (by omega)

theorem r15APCSolve2_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b)) (r15APStateCode (r15AffinePushForest G).1)]
      r15APSolve2F (r15APRawCode (r15AffinePushSolveRaw G b)) k N ∧
      N ≤ m * r15APCDefectB n m + n * r15APCTableB n m + 20000 := by
  rw [r15APStateCode_forest]
  obtain ⟨k1, N1, h1, hN1⟩ :=
    r15APCDefect_run Q H G b (List.finRange m) 0 (r15APConsec_finRange m)
  rw [r15APEdgeList_finRange] at h1
  rw [List.length_finRange] at hN1
  have hfd : (List.finRange m).find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) =
      r15AffinePushDefect G b := rfl
  rw [hfd] at h1
  cases hd : r15AffinePushDefect G b with
  | none =>
    rw [hd] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APCTable_run Q H G b (List.finRange n)
    rw [r15APTable_code] at h2
    rw [List.length_finRange] at hN2
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork .leaf (r15APTableCode (Array.ofFn (r15AffinePushAssignment G b))) := by
      simp only [r15AffinePushSolveRaw, r15AffinePushDecide, hd, r15APRawCode]
    rw [hraw]
    exact r15APLe (garCVF rfl
      (garCCL h1 H.defect (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) .leaf))
        (.fork .leaf (.call (.fork (.var rfl) (.var rfl)) H.table h2))))
      (by omega)
  | some e =>
    rw [hd] at h1
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork (.stem .leaf) (r15APWalkOut G e) := by
      simp only [r15AffinePushSolveRaw, r15AffinePushDecide, hd, r15APRawCode, r15APWalkOut,
        r15APStepsCode]
    rw [hraw]
    exact r15APLe (garCVF rfl
      (garCCS h1 H.defect (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) .leaf))
        (.fork (.stem .leaf) (.var rfl))))
      (by omega)

theorem r15APCSolve_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [r15APInstance G b] r15APSolveF
      (r15APRawCode (r15AffinePushSolveRaw G b)) k N ∧ N ≤ r15APCSolveB n m := by
  obtain ⟨k1, N1, h1, hN1⟩ := r15APCInit_run Q H n
  rw [← r15APStateCode_empty G] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APCSat_run Q H G b n (r15AffinePushEmpty G)
  obtain ⟨k3, N3, h3, hN3⟩ := r15APCSolve2_run Q H G b
  have hB : r15APCSolveB n m = 1000 * (n + 1) + n * r15APCSatB n m + m * r15APCDefectB n m +
      n * r15APCTableB n m + 40000 := rfl
  exact r15APLe (garCVF rfl
    (.call (.fork (.var rfl) (.call (.fork (.fork (.var rfl) (.var rfl))
      (.call (.var rfl) H.init h1)) H.sat h2)) H.solve2 h3))
    (by omega)

/-! ## The solver tree: bounded execution and exact step count -/

theorem r15APCSolver_bound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ N, Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
      (N + 18) ∧ N ≤ r15APCSolveB n m := by
  obtain ⟨k, N, h, hN⟩ := r15APCSolve_run r15APSolverQ r15APSolverQ_hyp' G b
  exact ⟨N, gcEntry_sim (show r15APSolverProg[31]? = some r15APSolveF from rfl) h, hN⟩

/-- Every execution of the solver tree on a serialized instance, in particular
the one of the frozen `r15APSolver_code`, uses at most the polynomial bound. -/
theorem r15APCSolver_steps {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (r : Tree) (steps : Nat) (h : Tree.EvalC r15APSolver (r15APInstance G b) r steps) :
    r = r15APRawCode (r15AffinePushSolveRaw G b) ∧ steps ≤ r15APCSolveB n m + 18 := by
  obtain ⟨N, hN, hle⟩ := r15APCSolver_bound G b
  obtain ⟨hr, hs⟩ := Tree.EvalC.det h hN
  exact ⟨hr, by omega⟩

/-! ## The composed driver -/

theorem r15APCSize_bools : ∀ l : List Bool, r15APSize (r15APList (l.map gtBool)) ≤ 3 * l.length + 1
  | [] => by simp [r15APList, r15APSize]
  | x :: l => by
    have ih := r15APCSize_bools l
    cases x <;> simp only [List.map_cons, r15APList, r15APSize, gtBool, List.length_cons] <;> omega

theorem r15APCSize_table {n : Nat} (x : r15AffineAssignment n) :
    r15APSize (r15APTableCode (Array.ofFn x)) ≤ 3 * n + 1 := by
  have h := r15APCSize_bools (Array.ofFn x).toList
  simpa [r15APTableCode] using h

/-- Realization with its bound inside any program extending the driver layout. -/
theorem r15APCRealize_run (Q : List Tree.FO) (H : r15APVHyp Q)
    (h18 : (garProg ++ Q)[18]? = some r15APTestsF) {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) (F : Nat) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (Tree.num F) (.fork (r15APInstance G b) (r15APTableCode (Array.ofFn x)))]
      r15APRealizeF
      (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F))
      k N ∧ N ≤ (m + 1) * r15APTestStep n + 3000 * (3 * n + 1) + 5000 := by
  obtain ⟨k1, N1, h1, hN1⟩ :=
    r15APLenOk_run Q H.lenOk (r15APTableCode (Array.ofFn x)) (Tree.num n)
  rw [r15APLenOkT_tableFn] at h1
  obtain ⟨k2, N2, h2, hN2⟩ := r15APTests_run Q H.nth h18 x (List.ofFn (r15APTriple G b)) F
  rw [r15APEdgeList_triples] at h2
  rw [List.length_ofFn] at hN2
  have hsz := r15APCSize_table x
  exact r15APLe (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCS h1 H.lenOk (.fork (.var rfl) (.var rfl))
      (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) h18 h2)))))
    (by omega)

def r15APCDriveB {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) : Nat :=
  r15APCSolveB n m + (m + 1) * r15APTestStep n + 3000 * (3 * n + 1) +
    r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n + 20000

/-- The composed one-run driver: solving plus realization or verification,
within the stated bound; every execution has exactly this output and count. -/
theorem r15APCDrive_bound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (F : Nat) :
    ∃ N, Tree.EvalC r15APDriver (.fork (Tree.num F) (r15APInstance G b))
      (r15APDriveOut G b F) (N + 18) ∧ N ≤ r15APCDriveB G b := by
  have HV := r15APFullQ_V
  have HS := r15APFullQ_S
  obtain ⟨k1, N1, h1, hN1⟩ := r15APCSolve_run r15APFullQ HS G b
  have hB : r15APCDriveB G b = r15APCSolveB n m + (m + 1) * r15APTestStep n + 3000 * (3 * n + 1) +
      r15APRawBound (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)) n + 20000 := rfl
  cases hd : r15AffinePushDecide G b with
  | assignment x =>
    rw [r15APSolveRaw_table G b x hd] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APCRealize_run r15APFullQ HV rfl G b x F
    have hout : r15APDriveOut G b F = .fork .leaf
        (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F)) := by
      simp only [r15APDriveOut, hd]
    rw [hout]
    have hrun : Tree.gcRunC r15APFullProg [.fork (Tree.num F) (r15APInstance G b)] r15APDriveF
        (.fork .leaf
          (r15APOptNum (r15APDebit ((List.ofFn (r15APTriple G b)).map (r15APTripleOutcome x)) F)))
        _ _ :=
      garCVF rfl (garCCF h1 HS.solve (.var rfl) (garCVL rfl
        (.fork .leaf (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl h2))))
    exact ⟨_, gcEntry_sim (show r15APFullProg[33]? = some r15APDriveF from rfl) hrun, by omega⟩
  | oddCycle r p =>
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork (.stem .leaf)
          (.fork (Tree.num r.val) (r15APList ((r15AffinePushErase p).map r15APStepCode))) := by
      simp only [r15AffinePushSolveRaw, hd, r15APRawCode]
    obtain ⟨k2, N2, h2, hN2⟩ := r15APChkRaw_run r15APFullQ HV (r15APInstance G b)
      (r15APRawCode (r15AffinePushSolveRaw G b)) n (r15APEndpointBound_instance G b)
    rw [r15APChkRawT_code, r15AffinePushSolveRaw_checked] at h2
    rw [hraw] at h1 h2
    have hout : r15APDriveOut G b F = .fork (.stem .leaf) Tree.tt := by
      simp only [r15APDriveOut, hd]
    rw [hout]
    have hrun : Tree.gcRunC r15APFullProg [.fork (Tree.num F) (r15APInstance G b)] r15APDriveF
        (.fork (.stem .leaf) Tree.tt) _ _ :=
      garCVF rfl (garCCF h1 HS.solve (.var rfl) (garCVS rfl
        (.fork (.stem .leaf) (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) HV.chkRaw h2))))
    exact ⟨_, gcEntry_sim (show r15APFullProg[33]? = some r15APDriveF from rfl) hrun, by omega⟩

theorem r15APCDrive_steps {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (F : Nat)
    (r : Tree) (steps : Nat)
    (h : Tree.EvalC r15APDriver (.fork (Tree.num F) (r15APInstance G b)) r steps) :
    r = r15APDriveOut G b F ∧ steps ≤ r15APCDriveB G b + 18 := by
  obtain ⟨N, hN, hle⟩ := r15APCDrive_bound G b F
  obtain ⟨hr, hs⟩ := Tree.EvalC.det h hN
  exact ⟨hr, by omega⟩

end Gat
end TreeCalculus

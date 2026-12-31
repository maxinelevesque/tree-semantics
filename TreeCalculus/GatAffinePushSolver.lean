/-
UNCOMPILED N2 push-wave draft (roadmap C, encoded solver). No local Lean/lake
was run; remote elaboration awaits a parent-coordinated grant.

# The all-component solver as first-order tree code

Thirteen further first-order functions (indices 20–32, after the verifier and
the realization driver) implement roadmap A's algorithm on the serialized
instance. A table entry is `leaf` (absent) or `stem (fork ⌜root⌝ R)`, where `R`
is the serialized step list of the stored walk in REVERSE order, so extending
a walk prepends one step. Saturation scans edges in order for a crossing edge
(returning the step and its endpoints), otherwise starts a component at the
first missing vertex; the defect scan computes each edge's fundamental-cycle
parity from the stored walks and, at the first odd edge, emits the walk
`reverse(R_src) ++ [(e,true)] ++ flip(R_dst)`.

Every run lemma is canonical: its input is the serialization of an actual
native state, and its output is the serialization of the native result. The
composite theorem `r15APSolver_code` states that one EvalC execution of the
actual solver tree maps `r15APInstance G b` to `r15APRawCode
(r15AffinePushSolveRaw G b)` for every finite graph, including `n = 0`.

Not proved here. The run lemmas give existence of the exact execution (its
weight is determined by EvalC determinism) but no closed-form polynomial bound
yet; the algorithm performs O(n·m) table lookups of unary cost per scan, and a
proved polynomial is the next obligation. Malformed instances are not given a
solver specification (the verifier module handles malformed input).
-/
import TreeCalculus.GatAffinePushRealize

namespace TreeCalculus
namespace Gat

/-! ## Native lemmas about erasure and parity of step lists -/

def r15APFlipStep {m : Nat} (s : r15AffineForestStep m) : r15AffineForestStep m := (s.1, !s.2)

theorem r15AffinePushErase_append {n m : Nat} {G : r15AffineGraph n m} {u v w : Fin n}
    (p : r15AffineWalk G u v) (q : r15AffineWalk G v w) :
    r15AffinePushErase (r15AffineWalkAppend p q) = r15AffinePushErase p ++ r15AffinePushErase q := by
  induction p with
  | nil v => rfl
  | forward e p ih => simp [r15AffineWalkAppend, r15AffinePushErase, ih]
  | backward e p ih => simp [r15AffineWalkAppend, r15AffinePushErase, ih]

theorem r15AffinePushErase_reverse {n m : Nat} {G : r15AffineGraph n m} {u v : Fin n}
    (p : r15AffineWalk G u v) :
    r15AffinePushErase (r15AffineWalkReverse p) = (r15AffinePushErase p).reverse.map r15APFlipStep := by
  induction p with
  | nil v => rfl
  | forward e p ih =>
    simp [r15AffineWalkReverse, r15AffinePushErase_append, r15AffinePushErase, ih, r15APFlipStep]
  | backward e p ih =>
    simp [r15AffineWalkReverse, r15AffinePushErase_append, r15AffinePushErase, ih, r15APFlipStep]

theorem r15AffinePushErase_recast {n m : Nat} {G : r15AffineGraph n m} {u u' v : Fin n}
    (h : u = u') (p : r15AffineWalk G u v) :
    r15AffinePushErase (r15AffinePushRecast h p) = r15AffinePushErase p := by
  subst h
  rfl

theorem r15AffinePushErase_stepWalk {n m : Nat} (G : r15AffineGraph n m)
    (s : r15AffineForestStep m) : r15AffinePushErase (r15AffineForestStepWalk G s) = [s] := by
  obtain ⟨e, dir⟩ := s
  cases dir <;> rfl

def r15APStepsParity {m : Nat} (b : r15AffineOffset m) : List (r15AffineForestStep m) → Bool
  | [] => false
  | s :: ss => r15AffineXor (b s.1) (r15APStepsParity b ss)

theorem r15APStepsParity_append {m : Nat} (b : r15AffineOffset m) :
    ∀ l l' : List (r15AffineForestStep m),
      r15APStepsParity b (l ++ l') = r15AffineXor (r15APStepsParity b l) (r15APStepsParity b l')
  | [], l' => by simp [r15APStepsParity]
  | s :: l, l' => by
    simp only [List.cons_append, r15APStepsParity, r15APStepsParity_append b l l']
    exact (r15AffineXor_assoc _ _ _).symm

theorem r15APStepsParity_reverse {m : Nat} (b : r15AffineOffset m) :
    ∀ l : List (r15AffineForestStep m), r15APStepsParity b l.reverse = r15APStepsParity b l
  | [] => rfl
  | s :: l => by
    rw [List.reverse_cons, r15APStepsParity_append, r15APStepsParity_reverse b l]
    simp only [r15APStepsParity, r15AffineXor_false]
    exact r15AffineXor_comm _ _

theorem r15APStepsParity_erase {n m : Nat} {G : r15AffineGraph n m} (b : r15AffineOffset m)
    {u v : Fin n} (p : r15AffineWalk G u v) :
    r15APStepsParity b (r15AffinePushErase p) = r15AffineWalkParity b p := by
  induction p with
  | nil v => rfl
  | forward e p ih => simp [r15AffinePushErase, r15APStepsParity, r15AffineWalkParity, ih]
  | backward e p ih => simp [r15AffinePushErase, r15APStepsParity, r15AffineWalkParity, ih]

theorem r15AffinePushCycle_parity {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (e : Fin m) : r15AffineWalkParity b (r15AffinePushCycle G e) =
      r15AffineXor (r15AffineWalkParity b (r15AffinePushPath G (G.src e)))
        (r15AffineXor (b e) (r15AffineWalkParity b (r15AffinePushPath G (G.dst e)))) := by
  simp only [r15AffinePushCycle, r15AffineWalkParity_append, r15AffineWalkParity,
    r15AffineWalkParity_reverse, r15AffinePushRecast_parity]

/-! ## Serialized states -/

def r15APStepsCode {m : Nat} (l : List (r15AffineForestStep m)) : Tree :=
  r15APList (l.map r15APStepCode)

def r15APEntryCode {n m : Nat} {G : r15AffineGraph n m} {v : Fin n} :
    Option (r15AffinePushEntry G v) → Tree
  | none => .leaf
  | some x => .stem (.fork (Tree.num x.1.val) (r15APStepsCode (r15AffinePushErase x.2).reverse))

def r15APStateCode {n m : Nat} {G : r15AffineGraph n m} (t : r15AffinePushTable G) : Tree :=
  r15APList (List.ofFn (fun v => r15APEntryCode (t v)))

def r15APEdgeCodeOf {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (e : Fin m) :
    Tree := r15APEdgeCode (G.src e).val (G.dst e).val (b e)

theorem r15APEdgeList_finRange {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    (List.finRange m).map (r15APEdgeCodeOf G b) = r15APEdgeList G b :=
  List.map_ofFn.trans rfl

theorem r15APNthT_state {n m : Nat} {G : r15AffineGraph n m} (t : r15AffinePushTable G)
    (v : Fin n) : r15APNthT (r15APStateCode t) (Tree.num v.val) = .stem (r15APEntryCode (t v)) := by
  unfold r15APStateCode
  rw [r15APNthT_list]
  simp [r15APOpt]

theorem r15APOfFn_set {n : Nat} (F : Fin n → Tree) (v : Fin n) (y : Tree) :
    (List.ofFn F).set v.val y = List.ofFn (fun w => if w = v then y else F w) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  by_cases hvi : v.val = i
  · subst hvi
    simp
  · by_cases hi : i < n
    · have hne : (⟨i, hi⟩ : Fin n) ≠ v := fun h => hvi (by rw [← h])
      simp [hvi, hi, hne]
    · simp [hvi, hi]

theorem r15APEntryCode_insert {n m : Nat} {G : r15AffineGraph n m} (t : r15AffinePushTable G)
    (v : Fin n) (x : r15AffinePushEntry G v) (w : Fin n) :
    r15APEntryCode (r15AffinePushInsert t v x w) =
      if w = v then r15APEntryCode (some x) else r15APEntryCode (t w) := by
  by_cases h : w = v
  · subst h
    rw [r15AffinePushInsert_self, ite_eq_left rfl]
  · rw [r15AffinePushInsert_other t v w x h, ite_eq_right h]

theorem r15APStateCode_insert {n m : Nat} {G : r15AffineGraph n m} (t : r15AffinePushTable G)
    (v : Fin n) (x : r15AffinePushEntry G v) :
    r15APStateCode (r15AffinePushInsert t v x) =
      r15APList ((List.ofFn (fun w => r15APEntryCode (t w))).set v.val (r15APEntryCode (some x))) := by
  unfold r15APStateCode
  rw [r15APOfFn_set]
  simp only [r15APEntryCode_insert]

/-! ## Consecutive index lists -/

def r15APConsec {p : Nat} : Nat → List (Fin p) → Prop
  | _, [] => True
  | k, e :: es => e.val = k ∧ r15APConsec (k + 1) es

theorem r15APConsec_succ {p : Nat} : ∀ (l : List (Fin p)) (k : Nat),
    r15APConsec k l → r15APConsec (k + 1) (l.map Fin.succ)
  | [], _, _ => trivial
  | e :: l, k, ⟨he, hl⟩ => ⟨by simp [he], r15APConsec_succ l (k + 1) hl⟩

theorem r15APConsec_finRange : ∀ p : Nat, r15APConsec 0 (List.finRange p)
  | 0 => by simp [r15APConsec]
  | p + 1 => by
    rw [List.finRange_succ]
    exact ⟨rfl, r15APConsec_succ _ 0 (r15APConsec_finRange p)⟩

/-! ## Solver functions (indices 20–32) -/

/-- F20: on `fork (fork L i) y`, replace the `i`-th element. -/
def r15APSetF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.var 2)
          (.fork (.var 4) (.var 0))
          (.fork (.var 2) (.call 20 (.fork (.fork (.var 1) (.var 0)) (.var 5))))
          (.var 5))))

/-- F21: on `fork (fork L E) ⌜k⌝`, the first crossing edge as
`stem (fork step (fork from to))`, otherwise `leaf`. -/
def r15APNextF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.var 0) .leaf .leaf
            (.case (.call 4 (.fork (.var 7) (.var 3))) .leaf
              (.case (.call 4 (.fork (.var 8) (.var 2))) .leaf
                (.case (.var 1)
                  (.case (.var 0)
                    (.call 21 (.fork (.fork (.var 9) (.var 6)) (.stem (.var 10))))
                    (.stem (.fork (.fork (.var 11) .leaf) (.fork (.var 4) (.var 6))))
                    (.call 21 (.fork (.fork (.var 11) (.var 8)) (.stem (.var 12)))))
                  (.case (.var 1)
                    (.stem (.fork (.fork (.var 11) (.stem .leaf)) (.fork (.var 6) (.var 4))))
                    (.call 21 (.fork (.fork (.var 11) (.var 8)) (.stem (.var 12))))
                    (.call 21 (.fork (.fork (.var 12) (.var 9)) (.stem (.var 13)))))
                  (.call 21 (.fork (.fork (.var 11) (.var 8)) (.stem (.var 12)))))
                .leaf)
              .leaf)))))

/-- F22: on `fork (fork L step) (fork from to)`, prepend `step` to the walk at
`from` and store it at `to`. -/
def r15APExt2F : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.call 4 (.fork (.var 3) (.var 1))) .leaf
          (.case (.var 0) .leaf
            (.case (.var 0) .leaf .leaf
              (.call 20 (.fork (.fork (.var 7) (.var 4))
                (.stem (.fork (.var 1) (.fork (.var 6) (.var 0)))))))
            .leaf)
          .leaf)))

/-- F23: on `fork L ⌜k⌝`, the index of the first absent entry. -/
def r15APMissingF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1)
        (.stem (.var 2))
        (.call 23 (.fork (.var 1) (.stem (.var 3))))
        (.call 23 (.fork (.var 2) (.stem (.var 4))))))

/-- F24: on `fork (fork ⌜fuel⌝ E) L`, saturation. -/
def r15APSatF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1)
        (.var 2)
        (.case (.call 21 (.fork (.fork (.var 3) (.var 1)) .leaf))
          (.case (.call 23 (.fork (.var 3) .leaf))
            (.var 3)
            (.call 24 (.fork (.fork (.var 1) (.var 2))
              (.call 20 (.fork (.fork (.var 4) (.var 0)) (.stem (.fork (.var 0) .leaf))))))
            .leaf)
          (.case (.var 0) .leaf .leaf
            (.call 24 (.fork (.fork (.var 3) (.var 4))
              (.call 22 (.fork (.fork (.var 6) (.var 1)) (.var 0))))))
          .leaf)
        .leaf))

/-- F25: on `fork E R`, the parity of a serialized step list. -/
def r15APParF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.call 4 (.fork (.var 5) (.var 1))) .leaf
          (.case (.var 0) .leaf .leaf
            (.case (.var 0) .leaf .leaf
              (.call 13 (.fork (.var 0) (.call 25 (.fork (.var 10) (.var 7)))))))
          .leaf)))

/-- F26: on `fork E L`, the list of root-parities of all entries. -/
def r15APTableF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf
        (.case (.var 0) .leaf .leaf
          (.fork (.call 25 (.fork (.var 6) (.var 0))) (.call 26 (.fork (.var 6) (.var 3)))))
        .leaf))

/-- F27: reverse the direction of every step. -/
def r15APFlipF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.fork (.fork (.var 1) (.case (.var 0) (.stem .leaf) .leaf .leaf)) (.call 27 (.var 2))))

/-- F28: on `fork R acc`, reverse `R` onto `acc`. -/
def r15APRevAppF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.var 0) .leaf
      (.call 28 (.fork (.var 0) (.fork (.var 1) (.var 2)))))

/-- F29: on `fork (fork L E) (fork E0 ⌜k⌝)`, the first edge whose fundamental
cycle is odd, as `stem (fork ⌜root⌝ walk)`, otherwise `leaf`. -/
def r15APDefectF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.var 2) .leaf .leaf
          (.case (.var 1) .leaf .leaf
            (.case (.var 0) .leaf .leaf
              (.case (.call 4 (.fork (.var 9) (.var 3))) .leaf
                (.case (.var 0) .leaf
                  (.case (.var 0) .leaf .leaf
                    (.case (.call 4 (.fork (.var 13) (.var 5))) .leaf
                      (.case (.var 0) .leaf
                        (.case (.var 0) .leaf .leaf
                          (.case (.call 13 (.fork (.call 25 (.fork (.var 15) (.var 4)))
                              (.call 13 (.fork (.var 8) (.call 25 (.fork (.var 15) (.var 0)))))))
                            (.call 29 (.fork (.fork (.var 17) (.var 12))
                              (.fork (.var 15) (.stem (.var 14)))))
                            (.stem (.fork (.var 6) (.call 28 (.fork (.var 5)
                              (.fork (.fork (.var 15) (.stem .leaf)) (.call 27 (.var 1)))))))
                            .leaf))
                        .leaf)
                      .leaf))
                  .leaf)
                .leaf))))))

/-- F30: `n` absent entries. -/
def r15APInitF : Tree.FO :=
  .case (.var 0) .leaf (.fork .leaf (.call 30 (.var 0))) .leaf

/-- F31: on `fork ⌜n⌝ E`, saturate with fuel `n` from the empty state. -/
def r15APSolveF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.call 32 (.fork (.var 0) (.call 24 (.fork (.fork (.var 1) (.var 0)) (.call 30 (.var 1))))))

/-- F32: on `fork E L`, odd walk if a defect exists, otherwise the table. -/
def r15APSolve2F : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 29 (.fork (.fork (.var 0) (.var 1)) (.fork (.var 1) .leaf)))
      (.fork .leaf (.call 26 (.fork (.var 1) (.var 0))))
      (.fork (.stem .leaf) (.var 0))
      .leaf)

def r15APSolverFns : List Tree.FO :=
  [r15APSetF, r15APNextF, r15APExt2F, r15APMissingF, r15APSatF, r15APParF, r15APTableF,
    r15APFlipF, r15APRevAppF, r15APDefectF, r15APInitF, r15APSolveF, r15APSolve2F]

def r15APSolverQ : List Tree.FO := r15APRealizeQ ++ r15APSolverFns

structure r15APSHyp (Q : List Tree.FO) : Prop where
  nth : (garProg ++ Q)[4]? = some r15APNthF
  xor : (garProg ++ Q)[13]? = some r15APXorF
  set : (garProg ++ Q)[20]? = some r15APSetF
  next : (garProg ++ Q)[21]? = some r15APNextF
  ext2 : (garProg ++ Q)[22]? = some r15APExt2F
  missing : (garProg ++ Q)[23]? = some r15APMissingF
  sat : (garProg ++ Q)[24]? = some r15APSatF
  par : (garProg ++ Q)[25]? = some r15APParF
  table : (garProg ++ Q)[26]? = some r15APTableF
  flip : (garProg ++ Q)[27]? = some r15APFlipF
  revApp : (garProg ++ Q)[28]? = some r15APRevAppF
  defect : (garProg ++ Q)[29]? = some r15APDefectF
  init : (garProg ++ Q)[30]? = some r15APInitF
  solve : (garProg ++ Q)[31]? = some r15APSolveF
  solve2 : (garProg ++ Q)[32]? = some r15APSolve2F

theorem r15APSolverQ_hyp (R : List Tree.FO) : r15APSHyp (r15APSolverQ ++ R) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r15APSolverQ_hyp' : r15APSHyp r15APSolverQ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r15APEx {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree} {k N : Nat}
    (h : Tree.gcRunC P env e r k N) : ∃ k N, Tree.gcRunC P env e r k N := ⟨k, N, h⟩

/-! ## Canonical runs -/

def r15APNextOut {n m : Nat} (G : r15AffineGraph n m) (s : r15AffineForestStep m) : Tree :=
  .fork (r15APStepCode s)
    (.fork (Tree.num (r15AffineForestFrom G s).val) (Tree.num (r15AffineForestTo G s).val))

def r15APRevAppL : List Tree → Tree → Tree
  | [], acc => acc
  | x :: xs, acc => r15APRevAppL xs (.fork x acc)

theorem r15APRevAppL_list : ∀ xs ys : List Tree,
    r15APRevAppL xs (r15APList ys) = r15APList (xs.reverse ++ ys)
  | [], ys => rfl
  | x :: xs, ys => by
    show r15APRevAppL xs (r15APList (x :: ys)) = _
    rw [r15APRevAppL_list xs (x :: ys)]
    simp

/-- The final forest table, serialized with its computed entries. -/
def r15APForestCode {n m : Nat} (G : r15AffineGraph n m) : Tree :=
  r15APList ((List.finRange n).map (fun v => r15APEntryCode (some (r15AffinePushEntryOf G v))))

theorem r15APNthT_forest {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    r15APNthT (r15APForestCode G) (Tree.num v.val) =
      .stem (r15APEntryCode (some (r15AffinePushEntryOf G v))) := by
  unfold r15APForestCode
  rw [r15APNthT_list]
  simp [r15APOpt, List.finRange]

theorem r15APStateCode_forest {n m : Nat} (G : r15AffineGraph n m) :
    r15APStateCode (r15AffinePushForest G).1 = r15APForestCode G := by
  have hf : (fun v => r15APEntryCode ((r15AffinePushForest G).1 v)) =
      (fun v => r15APEntryCode (some (r15AffinePushEntryOf G v))) := by
    funext v
    rw [r15AffinePushForest_entry]
  unfold r15APStateCode r15APForestCode
  rw [hf, List.finRange, List.map_ofFn] <;> rfl

theorem r15APStateCode_empty {n m : Nat} (G : r15AffineGraph n m) :
    r15APStateCode (r15AffinePushEmpty G) = r15APList (List.replicate n .leaf) := by
  unfold r15APStateCode
  congr 1
  apply List.ext_getElem?
  intro i
  simp [List.getElem?_ofFn, List.getElem?_replicate, r15AffinePushEmpty, r15APEntryCode]

theorem r15APState_finRange {n m : Nat} {G : r15AffineGraph n m} (t : r15AffinePushTable G) :
    r15APList ((List.finRange n).map (fun v => r15APEntryCode (t v))) = r15APStateCode t := by
  unfold r15APStateCode
  rw [List.finRange, List.map_ofFn] <;> rfl

theorem r15APParity_path {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) : r15APStepsParity b (r15AffinePushErase (r15AffinePushPath G v)).reverse =
      r15AffinePushAssignment G b v := by
  show r15APStepsParity b (r15AffinePushErase (r15AffinePushPath G v)).reverse =
    r15AffineWalkParity b (r15AffinePushPath G v)
  rw [r15APStepsParity_reverse, r15APStepsParity_erase]

theorem r15APSet_run (Q : List Tree.FO) (H : r15APSHyp Q) :
    ∀ (xs : List Tree) (i : Nat) (y : Tree), i < xs.length →
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork (r15APList xs) (Tree.num i)) y] r15APSetF
      (r15APList (xs.set i y)) k N
  | [], i, y, h => absurd h (by simp)
  | x :: xs, 0, y, _ =>
    r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl (.fork (.var rfl) (.var rfl))))))
  | x :: xs, i + 1, y, h => by
    obtain ⟨k, N, hr⟩ := r15APSet_run Q H xs i y (by simp at h; omega)
    exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl
      (.fork (.var rfl) (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) H.set hr))))))

theorem r15APNext_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (t : r15AffinePushTable G) :
    ∀ (es : List (Fin m)) (k : Nat), r15APConsec k es →
    ∃ k' N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APStateCode t) (r15APList (es.map (r15APEdgeCodeOf G b)))) (Tree.num k)]
      r15APNextF (r15APOpt ((r15AffinePushNext t es).1.map (r15APNextOut G))) k' N
  | [], k, _ => r15APEx (garCVF rfl (garCVF rfl (garCVL rfl .leaf)))
  | e :: es, k, ⟨hk, hc⟩ => by
    subst hk
    obtain ⟨k1, N1, h1, _⟩ := r15APNth_run Q H.nth (Tree.num (G.src e).val) (r15APStateCode t)
    obtain ⟨k2, N2, h2, _⟩ := r15APNth_run Q H.nth (Tree.num (G.dst e).val) (r15APStateCode t)
    rw [r15APNthT_state] at h1
    rw [r15APNthT_state] at h2
    obtain ⟨k3, N3, h3⟩ := r15APNext_run Q H G b t es (e.val + 1) hc
    cases hs : t (G.src e) with
    | none =>
      cases hd : t (G.dst e) with
      | none =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = (r15AffinePushNext t es).1 := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
              (garCVL rfl (garCVL rfl
                (.call (.fork (.fork (.var rfl) (.var rfl)) (.stem (.var rfl))) H.next h3))))))))))
      | some y =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = some (e, false) := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
              (garCVL rfl (garCVS rfl
                (.stem (.fork (.fork (.var rfl) .leaf) (.fork (.var rfl) (.var rfl)))))))))))))
    | some x =>
      cases hd : t (G.dst e) with
      | none =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = some (e, true) := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
              (garCVS rfl (garCVL rfl
                (.stem (.fork (.fork (.var rfl) (.stem .leaf)) (.fork (.var rfl) (.var rfl)))))))))))))
      | some y =>
        rw [hs] at h1
        rw [hd] at h2
        have hv : (r15AffinePushNext t (e :: es)).1 = (r15AffinePushNext t es).1 := by
          simp [r15AffinePushNext, hs, hd]
        rw [hv]
        exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.nth (.fork (.var rfl) (.var rfl))
              (garCVS rfl (garCVS rfl
                (.call (.fork (.fork (.var rfl) (.var rfl)) (.stem (.var rfl))) H.next h3))))))))))

theorem r15APExt2_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (s : r15AffineForestStep m)
    (x : r15AffinePushEntry G (r15AffineForestFrom G s))
    (hx : t (r15AffineForestFrom G s) = some x) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APStateCode t) (r15APStepCode s))
        (.fork (Tree.num (r15AffineForestFrom G s).val) (Tree.num (r15AffineForestTo G s).val))]
      r15APExt2F (r15APStateCode (r15AffinePushExtend t s)) k N := by
  obtain ⟨k1, N1, h1, _⟩ := r15APNth_run Q H.nth (Tree.num (r15AffineForestFrom G s).val)
    (r15APStateCode t)
  rw [r15APNthT_state, hx] at h1
  obtain ⟨k2, N2, h2⟩ := r15APSet_run Q H (List.ofFn (fun w => r15APEntryCode (t w)))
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
  exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
      (garCVS rfl (garCVF rfl
        (.call (.fork (.fork (.var rfl) (.var rfl))
          (.stem (.fork (.var rfl) (.fork (.var rfl) (.var rfl))))) H.set h2)))))))

theorem r15APMissing_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    {G : r15AffineGraph n m} (t : r15AffinePushTable G) :
    ∀ (vs : List (Fin n)) (k : Nat), r15APConsec k vs →
    ∃ k' N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (vs.map (fun v => r15APEntryCode (t v)))) (Tree.num k)] r15APMissingF
      (r15APOpt ((vs.filter (fun v => (t v).isNone)).head?.map (fun v => Tree.num v.val))) k' N
  | [], k, _ => r15APEx (garCVF rfl (garCVL rfl .leaf))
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
      exact r15APEx (garCVF rfl (garCVF rfl (garCVL rfl (.stem (.var rfl)))))
    | some x =>
      obtain ⟨k1, N1, h1⟩ := r15APMissing_run Q H t vs (v.val + 1) hc
      have hv : ((v :: vs).filter (fun v => (t v).isNone)).head?.map (fun v => Tree.num v.val) =
          (vs.filter (fun v => (t v).isNone)).head?.map (fun v => Tree.num v.val) := by
        simp [ht]
      rw [hv]
      have hL : r15APList ((v :: vs).map (fun v => r15APEntryCode (t v))) =
          .fork (.stem (.fork (Tree.num x.1.val) (r15APStepsCode (r15AffinePushErase x.2).reverse)))
            (r15APList (vs.map (fun v => r15APEntryCode (t v)))) := by
        simp [r15APList, ht, r15APEntryCode]
      rw [hL]
      exact r15APEx (garCVF rfl (garCVF rfl (garCVS rfl
        (.call (.fork (.var rfl) (.stem (.var rfl))) H.missing h1))))

theorem r15APSat_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    ∀ (fuel : Nat) (t : r15AffinePushTable G), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (Tree.num fuel) (r15APList (r15APEdgeList G b))) (r15APStateCode t)]
      r15APSatF (r15APStateCode (r15AffinePushSaturate fuel t).1) k N
  | 0, t => r15APEx (garCVF rfl (garCVF rfl (garCVL rfl (.var rfl))))
  | f + 1, t => by
    obtain ⟨k1, N1, h1⟩ := r15APNext_run Q H G b t (List.finRange m) 0 (r15APConsec_finRange m)
    rw [r15APEdgeList_finRange] at h1
    cases hn : (r15AffinePushNext t (List.finRange m)).1 with
    | some s =>
      rw [hn] at h1
      have hs := r15AffinePushNext_sound t (List.finRange m) s hn
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs.1
      obtain ⟨k2, N2, h2⟩ := r15APExt2_run Q H t s x hx
      obtain ⟨k3, N3, h3⟩ := r15APSat_run Q H G b f (r15AffinePushExtend t s)
      have hv : (r15AffinePushSaturate (f + 1) t).1 =
          (r15AffinePushSaturate f (r15AffinePushExtend t s)).1 := by
        simp [r15AffinePushSaturate, hn]
      rw [hv]
      exact r15APEx (garCVF rfl (garCVF rfl (garCVS rfl
        (garCCS h1 H.next (.fork (.fork (.var rfl) (.var rfl)) .leaf)
          (garCVF rfl (.call (.fork (.fork (.var rfl) (.var rfl))
            (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) H.ext2 h2)) H.sat h3))))))
    | none =>
      rw [hn] at h1
      obtain ⟨k2, N2, h2⟩ := r15APMissing_run Q H t (List.finRange n) 0 (r15APConsec_finRange n)
      rw [r15APState_finRange] at h2
      cases hm : r15AffinePushMissing t with
      | nil =>
        have hm' : ((List.finRange n).filter (fun v => (t v).isNone)) = [] := hm
        rw [hm'] at h2
        have hv : (r15AffinePushSaturate (f + 1) t).1 = t := by
          simp [r15AffinePushSaturate, hn, hm]
        rw [hv]
        exact r15APEx (garCVF rfl (garCVF rfl (garCVS rfl
          (garCCL h1 H.next (.fork (.fork (.var rfl) (.var rfl)) .leaf)
            (garCCL h2 H.missing (.fork (.var rfl) .leaf) (.var rfl))))))
      | cons v vs =>
        have hm' : ((List.finRange n).filter (fun v => (t v).isNone)) = v :: vs := hm
        rw [hm'] at h2
        obtain ⟨k3, N3, h3⟩ := r15APSet_run Q H (List.ofFn (fun w => r15APEntryCode (t w))) v.val
          (.stem (.fork (Tree.num v.val) .leaf)) (by simp)
        have hres : r15APList ((List.ofFn (fun w => r15APEntryCode (t w))).set v.val
            (.stem (.fork (Tree.num v.val) .leaf))) = r15APStateCode (r15AffinePushNewRoot t v) :=
          (r15APStateCode_insert t v ⟨v, .nil v⟩).symm
        rw [hres] at h3
        obtain ⟨k4, N4, h4⟩ := r15APSat_run Q H G b f (r15AffinePushNewRoot t v)
        have hv : (r15AffinePushSaturate (f + 1) t).1 =
            (r15AffinePushSaturate f (r15AffinePushNewRoot t v)).1 := by
          simp [r15AffinePushSaturate, hn, hm]
        rw [hv]
        exact r15APEx (garCVF rfl (garCVF rfl (garCVS rfl
          (garCCL h1 H.next (.fork (.fork (.var rfl) (.var rfl)) .leaf)
            (garCCS h2 H.missing (.fork (.var rfl) .leaf)
              (.call (.fork (.fork (.var rfl) (.var rfl))
                (.call (.fork (.fork (.var rfl) (.var rfl)) (.stem (.fork (.var rfl) .leaf)))
                  H.set h3)) H.sat h4))))))

theorem r15APPar_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    ∀ l : List (r15AffineForestStep m), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b)) (r15APStepsCode l)] r15APParF
      (gtBool (r15APStepsParity b l)) k N
  | [] => r15APEx (garCVF rfl (garCVL rfl .leaf))
  | (e, dir) :: l => by
    obtain ⟨k1, N1, h1, _⟩ := r15APNth_run Q H.nth (Tree.num e.val)
      (r15APList (r15APEdgeList G b))
    rw [r15APNthT_edges] at h1
    obtain ⟨k2, N2, h2⟩ := r15APPar_run Q H G b l
    obtain ⟨k3, N3, h3, _⟩ := r15APXor_run Q (gtBool (b e)) (gtBool (r15APStepsParity b l))
    rw [r15APXorT_gtBool] at h3
    exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS h1 H.nth (.fork (.var rfl) (.var rfl))
        (garCVF rfl (garCVF rfl
          (.call (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) H.par h2)) H.xor h3)))))))

theorem r15APTable_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ vs : List (Fin n), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b))
        (r15APList (vs.map (fun v => r15APEntryCode (some (r15AffinePushEntryOf G v)))))]
      r15APTableF (r15APList (vs.map (fun v => gtBool (r15AffinePushAssignment G b v)))) k N
  | [] => r15APEx (garCVF rfl (garCVL rfl .leaf))
  | v :: vs => by
    obtain ⟨k1, N1, h1⟩ := r15APPar_run Q H G b
      (r15AffinePushErase (r15AffinePushPath G v)).reverse
    rw [r15APParity_path] at h1
    obtain ⟨k2, N2, h2⟩ := r15APTable_run Q H G b vs
    exact r15APEx (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
      (.fork (.call (.fork (.var rfl) (.var rfl)) H.par h1)
        (.call (.fork (.var rfl) (.var rfl)) H.table h2))))))

theorem r15APFlip_run (Q : List Tree.FO) (H : r15APSHyp Q) {m : Nat} :
    ∀ l : List (r15AffineForestStep m), ∃ k N,
    Tree.gcRunC (garProg ++ Q) [r15APStepsCode l] r15APFlipF
      (r15APStepsCode (l.map r15APFlipStep)) k N
  | [] => r15APEx (garCVL rfl .leaf)
  | (e, dir) :: l => by
    obtain ⟨k1, N1, h1⟩ := r15APFlip_run Q H l
    cases dir with
    | false =>
      exact r15APEx (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (garCVL rfl (.stem .leaf))) (.call (.var rfl) H.flip h1))))
    | true =>
      exact r15APEx (garCVF rfl (garCVF rfl
        (.fork (.fork (.var rfl) (garCVS rfl .leaf)) (.call (.var rfl) H.flip h1))))

theorem r15APRevApp_run (Q : List Tree.FO) (H : r15APSHyp Q) :
    ∀ (xs : List Tree) (acc : Tree), ∃ k N,
    Tree.gcRunC (garProg ++ Q) [.fork (r15APList xs) acc] r15APRevAppF (r15APRevAppL xs acc) k N
  | [], acc => r15APEx (garCVF rfl (garCVL rfl (.var rfl)))
  | x :: xs, acc => by
    obtain ⟨k1, N1, h1⟩ := r15APRevApp_run Q H xs (.fork x acc)
    exact r15APEx (garCVF rfl (garCVF rfl
      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) H.revApp h1)))

/-- The serialized odd walk of an edge's fundamental cycle. -/
def r15APWalkOut {n m : Nat} (G : r15AffineGraph n m) (e : Fin m) : Tree :=
  .fork (Tree.num (r15AffinePushLabel G (G.src e)).val)
    (r15APStepsCode (r15AffinePushErase (r15AffinePushCycle G e)))

theorem r15APWalk_revApp {n m : Nat} (G : r15AffineGraph n m) (e : Fin m) :
    r15APRevAppL ((r15AffinePushErase (r15AffinePushPath G (G.src e))).reverse.map r15APStepCode)
      (.fork (r15APStepCode (e, true))
        (r15APStepsCode ((r15AffinePushErase (r15AffinePushPath G (G.dst e))).reverse.map
          r15APFlipStep))) =
      r15APStepsCode (r15AffinePushErase (r15AffinePushCycle G e)) := by
  show r15APRevAppL _ (r15APList (_ :: _)) = _
  rw [r15APRevAppL_list]
  simp [r15APStepsCode, r15AffinePushCycle, r15AffinePushErase_append, r15AffinePushErase,
    r15AffinePushErase_reverse, r15AffinePushErase_recast, List.map_append]

theorem r15APDefect_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ (es : List (Fin m)) (k : Nat), r15APConsec k es →
    ∃ k' N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APForestCode G) (r15APList (es.map (r15APEdgeCodeOf G b))))
        (.fork (r15APList (r15APEdgeList G b)) (Tree.num k))]
      r15APDefectF
      (r15APOpt ((es.find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e))).map
        (r15APWalkOut G))) k' N
  | [], k, _ => r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl .leaf))))
  | e :: es, k, ⟨hk, hc⟩ => by
    subst hk
    obtain ⟨k1, N1, h1, _⟩ := r15APNth_run Q H.nth (Tree.num (G.src e).val) (r15APForestCode G)
    obtain ⟨k2, N2, h2, _⟩ := r15APNth_run Q H.nth (Tree.num (G.dst e).val) (r15APForestCode G)
    rw [r15APNthT_forest] at h1
    rw [r15APNthT_forest] at h2
    obtain ⟨k3, N3, h3⟩ := r15APPar_run Q H G b
      (r15AffinePushErase (r15AffinePushPath G (G.src e))).reverse
    obtain ⟨k4, N4, h4⟩ := r15APPar_run Q H G b
      (r15AffinePushErase (r15AffinePushPath G (G.dst e))).reverse
    rw [r15APStepsParity_reverse, r15APStepsParity_erase] at h3
    rw [r15APStepsParity_reverse, r15APStepsParity_erase] at h4
    obtain ⟨k5, N5, h5, _⟩ := r15APXor_run Q (gtBool (b e))
      (gtBool (r15AffineWalkParity b (r15AffinePushPath G (G.dst e))))
    rw [r15APXorT_gtBool] at h5
    obtain ⟨k6, N6, h6, _⟩ := r15APXor_run Q
      (gtBool (r15AffineWalkParity b (r15AffinePushPath G (G.src e))))
      (gtBool (r15AffineXor (b e) (r15AffineWalkParity b (r15AffinePushPath G (G.dst e)))))
    rw [r15APXorT_gtBool, ← r15AffinePushCycle_parity] at h6
    cases hp : r15AffineWalkParity b (r15AffinePushCycle G e) with
    | false =>
      rw [hp] at h6
      obtain ⟨k7, N7, h7⟩ := r15APDefect_run Q H G b es (e.val + 1) hc
      have hv : (e :: es).find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) =
          es.find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) := by
        simp [hp]
      rw [hv]
      exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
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
    | true =>
      rw [hp] at h6
      obtain ⟨k7, N7, h7⟩ := r15APFlip_run Q H
        (r15AffinePushErase (r15AffinePushPath G (G.dst e))).reverse
      obtain ⟨k8, N8, h8⟩ := r15APRevApp_run Q H
        ((r15AffinePushErase (r15AffinePushPath G (G.src e))).reverse.map r15APStepCode)
        (.fork (r15APStepCode (e, true))
          (r15APStepsCode ((r15AffinePushErase (r15AffinePushPath G (G.dst e))).reverse.map
            r15APFlipStep)))
      rw [r15APWalk_revApp] at h8
      have hv : (e :: es).find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) =
          some e := by
        simp [hp]
      rw [hv]
      exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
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

theorem r15APInit_run (Q : List Tree.FO) (H : r15APSHyp Q) :
    ∀ k : Nat, ∃ k' N, Tree.gcRunC (garProg ++ Q) [Tree.num k] r15APInitF
      (r15APList (List.replicate k .leaf)) k' N
  | 0 => r15APEx (garCVL rfl .leaf)
  | k + 1 => by
    obtain ⟨k1, N1, h1⟩ := r15APInit_run Q H k
    exact r15APEx (garCVS rfl (.fork .leaf (.call (.var rfl) H.init h1)))

theorem r15APTable_code {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15APList ((List.finRange n).map (fun v => gtBool (r15AffinePushAssignment G b v))) =
      r15APTableCode (Array.ofFn (r15AffinePushAssignment G b)) := by
  unfold r15APTableCode
  congr 1
  simp [List.finRange, List.map_ofFn, Function.comp_def]

theorem r15APSolve2_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APList (r15APEdgeList G b)) (r15APStateCode (r15AffinePushForest G).1)]
      r15APSolve2F (r15APRawCode (r15AffinePushSolveRaw G b)) k N := by
  rw [r15APStateCode_forest]
  obtain ⟨k1, N1, h1⟩ := r15APDefect_run Q H G b (List.finRange m) 0 (r15APConsec_finRange m)
  rw [r15APEdgeList_finRange] at h1
  have hfd : (List.finRange m).find? (fun e => r15AffineWalkParity b (r15AffinePushCycle G e)) =
      r15AffinePushDefect G b := rfl
  rw [hfd] at h1
  cases hd : r15AffinePushDefect G b with
  | none =>
    rw [hd] at h1
    obtain ⟨k2, N2, h2⟩ := r15APTable_run Q H G b (List.finRange n)
    rw [r15APTable_code] at h2
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) =
        .fork .leaf (r15APTableCode (Array.ofFn (r15AffinePushAssignment G b))) := by
      simp only [r15AffinePushSolveRaw, r15AffinePushDecide, hd, r15APRawCode]
    rw [hraw]
    exact r15APEx (garCVF rfl
      (garCCL h1 H.defect (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) .leaf))
        (.fork .leaf (.call (.fork (.var rfl) (.var rfl)) H.table h2))))
  | some e =>
    rw [hd] at h1
    have hraw : r15APRawCode (r15AffinePushSolveRaw G b) = .fork (.stem .leaf) (r15APWalkOut G e) := by
      simp only [r15AffinePushSolveRaw, r15AffinePushDecide, hd, r15APRawCode, r15APWalkOut,
        r15APStepsCode]
    rw [hraw]
    exact r15APEx (garCVF rfl
      (garCCS h1 H.defect (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) .leaf))
        (.fork (.stem .leaf) (.var rfl))))

theorem r15APSolve_run (Q : List Tree.FO) (H : r15APSHyp Q) {n m : Nat}
    (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [r15APInstance G b] r15APSolveF
      (r15APRawCode (r15AffinePushSolveRaw G b)) k N := by
  obtain ⟨k1, N1, h1⟩ := r15APInit_run Q H n
  rw [← r15APStateCode_empty G] at h1
  obtain ⟨k2, N2, h2⟩ := r15APSat_run Q H G b n (r15AffinePushEmpty G)
  obtain ⟨k3, N3, h3⟩ := r15APSolve2_run Q H G b
  exact r15APEx (garCVF rfl
    (.call (.fork (.var rfl) (.call (.fork (.fork (.var rfl) (.var rfl))
      (.call (.var rfl) H.init h1)) H.sat h2)) H.solve2 h3))

/-! ## The compiled solver tree -/

def r15APSolverProg : List Tree.FO := garProg ++ r15APSolverQ

/-- The actual solver tree: entry 31 of the compiled program. -/
def r15APSolver : Tree := Tree.fxEntry r15APSolverProg 31

/-- One EvalC execution of the actual solver tree computes the serialized raw
answer of roadmap A for every finite instance. -/
theorem r15APSolver_code {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∃ N, Tree.EvalC r15APSolver (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))
      (N + 18) := by
  obtain ⟨k, N, h⟩ := r15APSolve_run r15APSolverQ r15APSolverQ_hyp' G b
  exact ⟨N, gcEntry_sim (show r15APSolverProg[31]? = some r15APSolveF from rfl) h⟩

end Gat
end TreeCalculus

/-
UNCOMPILED N2 push-wave draft (roadmap E): executed selection and validation
of one peer's final records before any solver. No local Lean/lake was run; no
remote check. Imports only `GatAffinePushRecordGossip`, whose closure
(Record, Log, Sched, Gossip, RecordGossip) is targeted-compiled. This module is
ONE new unchecked layer; it imports no solver/core module.

Functions 20–26, appended after F4–F19:
* F20 `statusOk`: a proper list whose every entry is exactly `⌜1⌝`;
* F21 `roundOk`: on `fork ⌜n⌝ peers`, exactly `n` status lists, each `statusOk`;
* F22 `histOk`: on `fork ⌜n⌝ hist`, a proper list of `roundOk` rounds;
* F23 `cover`: on `fork (fork ⌜n⌝ ⌜k⌝) (fork ⌜m⌝ R)`, the record list `R` has
  EXACTLY the keys `k, k+1, …, k+m-1` in order (compiled equality with a
  counter), and every record's endpoints are numerals `< n` with a canonical bit;
* F24 `select`: on `fork (fork ⌜n⌝ (fork ⌜m⌝ ⌜v⌝)) (fork snap hist)`: checks
  `hist`, looks up `snap[v]` (F13), checks that entry's own address is `⌜v⌝`,
  checks `cover` from key 0 for `m` keys, and only then strips keys (F18),
  returning `stem (fork ⌜n⌝ edges)`; any failure returns `leaf` (refusal);
* F25 `contentLt`: endpoint/bit check of one record content (uses F4 `cmp`);
* F26 `pipe`: on `fork params schedInput`, runs F17 `schedule` and then F24 on
  its output, in ONE executed run.

Supplied/trusted inputs (NOT computed or authenticated here): the numerals
`n`, `m`, `v`; the inbox table and round count given to the scheduler; the
host's initial incident-record distribution. The carried sender address is not
authenticated and replayed or forged well-formed messages are not excluded by
anything in this module. Status checking enforces that every RECORDED receive
has status `1` and that each round lists exactly `n` peers; it does not check
the number of rounds (an empty history is accepted; completeness is enforced by
`cover`, not by the history).

Proved here (as source): exact runs of F20–F26 on ALL argument trees (F24 with
a list-shaped snapshot and supplied numerals), with explicit weight bounds;
refusal whenever the history check fails; refusal whenever peer `v` misses
ANY key below `m` (no silent renumbering of a partial list); acceptance with
the full instance-format tree for canonical complete data; and, for the
Gossip-instantiated schedule, one pipeline run that returns
`stem (r15APRInstanceTree G b)` when `v` reaches every edge and `leaf` when some
edge is unreachable. EvalC runs are `N + 18` with `N` BOUNDED (not an exact count).

Not proved here: composition with the core solver/driver (separate, gated;
the review's F1–F5 limits apply there), any one-run solve+check+realize with a
retained witness, asynchrony, authentication or replay safety.
-/
import TreeCalculus.GatAffinePushRecordGossip

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Functions 20–26 -/

/-- F20: a list whose every entry is exactly the status `⌜1⌝ = stem leaf`. -/
def r15APRStatusOkF : Tree.FO :=
  .case (.var 0) (.stem .leaf) .leaf
    (.case (.var 1) .leaf
      (.case (.var 0) (.call 20 (.var 1)) .leaf .leaf)
      .leaf)

/-- F21: on `fork nT peers`, exactly `n` status lists, each all-`1`. -/
def r15APRRoundOkF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) .leaf .leaf)
      (.case (.var 1) .leaf .leaf
        (.case (.call 20 (.var 1)) .leaf
          (.call 21 (.fork (.var 3) (.var 1)))
          .leaf))
      .leaf)

/-- F22: on `fork nT hist`, a proper list of well-formed rounds. -/
def r15APRHistOkF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.stem .leaf) .leaf
      (.case (.call 21 (.fork (.var 3) (.var 1))) .leaf
        (.call 22 (.fork (.var 4) (.var 1)))
        .leaf))

/-- F23: on `fork (fork nT kT) (fork mT R)`, `R` lists exactly the keys
`k, k+1, …, k+m-1` in order, each with endpoints `< n` and a canonical bit. -/
def r15APRCoverF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.var 1)
          (.case (.var 0) (.stem .leaf) .leaf .leaf)
          (.case (.var 1) .leaf .leaf
            (.case (.var 1) .leaf .leaf
              (.case (.call 0 (.fork (.var 1) (.var 7))) .leaf
                (.case (.call 25 (.fork (.var 9) (.var 1))) .leaf
                  (.call 23 (.fork (.fork (.var 10) (.stem (.var 9))) (.fork (.var 6) (.var 4))))
                  .leaf)
                .leaf)))
          .leaf)))

/-- F24: on `fork (fork nT (fork mT vT)) (fork snap hist)`, the validated
instance of peer `v` as `stem (fork nT edges)`, or `leaf`. -/
def r15APRSelectF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 4) .leaf .leaf
          (.case (.call 22 (.fork (.var 5) (.var 0))) .leaf
            (.case (.call 13 (.fork (.var 2) (.var 3))) .leaf
              (.case (.var 0) .leaf .leaf
                (.case (.call 0 (.fork (.var 1) (.var 6))) .leaf
                  (.case (.call 23 (.fork (.fork (.var 10) .leaf) (.fork (.var 8) (.var 1)))) .leaf
                    (.stem (.fork (.var 11) (.call 18 (.var 2))))
                    .leaf)
                  .leaf))
              .leaf)
            .leaf))))

/-- F25: on `fork nT c`, both endpoints of the content `c` are numerals `< n`
and its bit is canonical. -/
def r15APRContentLtF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 4 (.fork (.var 3) (.var 5)))
          (.case (.call 4 (.fork (.var 1) (.var 5)))
            (.case (.var 0) (.stem .leaf)
              (.case (.var 0) (.stem .leaf) .leaf .leaf)
              .leaf)
            .leaf .leaf)
          .leaf .leaf)))

/-- F26: on `fork params schedInput`, schedule then select, in one run. -/
def r15APRPipeF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.call 24 (.fork (.var 1) (.call 17 (.var 0))))

def r15APRVQ : List Tree.FO :=
  r15APRSQ ++ [r15APRStatusOkF, r15APRRoundOkF, r15APRHistOkF, r15APRCoverF, r15APRSelectF,
    r15APRContentLtF, r15APRPipeF]

def r15APRVProg : List Tree.FO := garProg ++ r15APRVQ

def r15APRSelector : Tree := Tree.fxEntry r15APRVProg 24
def r15APRPipeline : Tree := Tree.fxEntry r15APRVProg 26

structure r15APRVHyp (Q : List Tree.FO) : Prop where
  base : r15APRSHyp Q
  statusOk : (garProg ++ Q)[20]? = some r15APRStatusOkF
  roundOk : (garProg ++ Q)[21]? = some r15APRRoundOkF
  histOk : (garProg ++ Q)[22]? = some r15APRHistOkF
  cover : (garProg ++ Q)[23]? = some r15APRCoverF
  select : (garProg ++ Q)[24]? = some r15APRSelectF
  contentLt : (garProg ++ Q)[25]? = some r15APRContentLtF
  pipe : (garProg ++ Q)[26]? = some r15APRPipeF

theorem r15APRVQ_hyp' : r15APRVHyp r15APRVQ :=
  ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Tree-level mirrors (same case structure as the FO bodies) -/

def r15APRStatusOkT : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork s rest =>
    match s with
    | .leaf => false
    | .stem w =>
      match w with
      | .leaf => r15APRStatusOkT rest
      | .stem _ => false
      | .fork _ _ => false
    | .fork _ _ => false

def r15APRRoundOkT : Tree → Tree → Bool
  | .leaf, peers =>
    match peers with
    | .leaf => true
    | .stem _ => false
    | .fork _ _ => false
  | .stem n', peers =>
    match peers with
    | .leaf => false
    | .stem _ => false
    | .fork pl rest => r15APRStatusOkT pl && r15APRRoundOkT n' rest
  | .fork _ _, _ => false

def r15APRHistOkT (nT : Tree) : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork rd rest => r15APRRoundOkT nT rd && r15APRHistOkT nT rest

def r15APRContentLtT (nT c : Tree) : Bool :=
  match c with
  | .leaf => false
  | .stem _ => false
  | .fork sT sub =>
    match sub with
    | .leaf => false
    | .stem _ => false
    | .fork dT bit =>
      match r15APRCmpT sT nT with
      | .leaf =>
        match r15APRCmpT dT nT with
        | .leaf => r15APRBoolOkT bit
        | .stem _ => false
        | .fork _ _ => false
      | .stem _ => false
      | .fork _ _ => false

/-- Cover check: `nT` fixed; counter `kT`, remaining count `mT`, list `R`. -/
def r15APRCoverT (nT : Tree) : Tree → Tree → Tree → Bool
  | _, .leaf, R =>
    match R with
    | .leaf => true
    | .stem _ => false
    | .fork _ _ => false
  | kT, .stem m', R =>
    match R with
    | .leaf => false
    | .stem _ => false
    | .fork r rest =>
      match r with
      | .leaf => false
      | .stem _ => false
      | .fork kr c =>
        decide (kr = kT) && (r15APRContentLtT nT c && r15APRCoverT nT (.stem kT) m' rest)
  | _, .fork _ _, _ => false

def r15APRStripT : Tree → Tree
  | .leaf => .leaf
  | .stem _ => .leaf
  | .fork r rest =>
    match r with
    | .leaf => .leaf
    | .stem _ => .leaf
    | .fork _ c => .fork c (r15APRStripT rest)

/-- The specified selector output on a list-shaped snapshot and supplied numerals. -/
def r15APRSelectSpec (n m v : Nat) (sts : List Tree) (hist : Tree) : Tree :=
  match r15APRHistOkT (Tree.num n) hist with
  | false => .leaf
  | true =>
    match r15APRGetT sts v with
    | .stem st =>
      match st with
      | .fork vT' R =>
        match decide (vT' = Tree.num v) with
        | false => .leaf
        | true =>
          match r15APRCoverT (Tree.num n) .leaf (Tree.num m) R with
          | false => .leaf
          | true => .stem (.fork (Tree.num n) (r15APRStripT R))
      | .leaf => .leaf
      | .stem _ => .leaf
    | .leaf => .leaf
    | .fork _ _ => .leaf

def r15APRHistB (nT : Tree) : Tree → Nat
  | .fork rd rest => 3000 * Tree.size nT + 3000 * Tree.size rd + 2000 + r15APRHistB nT rest
  | .leaf => 2000
  | .stem _ => 2000

def r15APRSelB (n m v : Nat) (sts : List Tree) (hist : Tree) : Nat :=
  r15APRHistB (Tree.num n) hist + 5000 * (v + 1) + 9000 * Tree.size (r15APRTList sts) +
    2000 * (m + 1) + 6000

/-! ## Counted runs on all argument trees -/

theorem r15APRStatusOk_run (Q : List Tree.FO) (V : r15APRVHyp Q) : ∀ L : Tree,
    ∃ k N, Tree.gcRunC (garProg ++ Q) [L] r15APRStatusOkF (gtBool (r15APRStatusOkT L)) k N ∧
      N ≤ 2000 * Tree.size L := by
  intro L
  induction L with
  | leaf => exact r15APRLe (garCVL rfl (.stem .leaf)) (by r15apr_bound)
  | stem _ _ => exact r15APRLe (garCVS rfl .leaf) (by r15apr_bound)
  | fork s rest _ ih =>
    obtain ⟨k, N, h, hN⟩ := ih
    cases s with
    | leaf => exact r15APRLe (garCVF rfl (garCVL rfl .leaf)) (by r15apr_bound)
    | fork _ _ => exact r15APRLe (garCVF rfl (garCVF rfl .leaf)) (by r15apr_bound)
    | stem w =>
      cases w with
      | leaf =>
        exact r15APRLe (garCVF rfl (garCVS rfl (garCVL rfl
          (.call (.var rfl) V.statusOk h)))) (by r15apr_bound)
      | stem _ => exact r15APRLe (garCVF rfl (garCVS rfl (garCVS rfl .leaf))) (by r15apr_bound)
      | fork _ _ => exact r15APRLe (garCVF rfl (garCVS rfl (garCVF rfl .leaf))) (by r15apr_bound)

theorem r15APRRoundOk_run (Q : List Tree.FO) (V : r15APRVHyp Q) : ∀ nT peers : Tree,
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork nT peers] r15APRRoundOkF
      (gtBool (r15APRRoundOkT nT peers)) k N ∧
      N ≤ 3000 * Tree.size nT + 3000 * Tree.size peers := by
  intro nT
  induction nT with
  | leaf =>
    intro peers
    cases peers with
    | leaf => exact r15APRLe (garCVF rfl (garCVL rfl (garCVL rfl (.stem .leaf)))) (by r15apr_bound)
    | stem _ => exact r15APRLe (garCVF rfl (garCVL rfl (garCVS rfl .leaf))) (by r15apr_bound)
    | fork _ _ => exact r15APRLe (garCVF rfl (garCVL rfl (garCVF rfl .leaf))) (by r15apr_bound)
  | fork _ _ _ _ =>
    intro peers
    exact r15APRLe (garCVF rfl (garCVF rfl .leaf)) (by r15apr_bound)
  | stem n' ih =>
    intro peers
    cases peers with
    | leaf => exact r15APRLe (garCVF rfl (garCVS rfl (garCVL rfl .leaf))) (by r15apr_bound)
    | stem _ => exact r15APRLe (garCVF rfl (garCVS rfl (garCVS rfl .leaf))) (by r15apr_bound)
    | fork pl rest =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APRStatusOk_run Q V pl
      obtain ⟨k2, N2, h2, hN2⟩ := ih rest
      cases hs : r15APRStatusOkT pl with
      | false =>
        rw [hs] at h1
        have hv : r15APRRoundOkT (.stem n') (.fork pl rest) = false := by
          simp [r15APRRoundOkT, hs]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCL h1 V.statusOk (.var rfl) .leaf)))) (by r15apr_bound)
      | true =>
        rw [hs] at h1
        have hv : r15APRRoundOkT (.stem n') (.fork pl rest) = r15APRRoundOkT n' rest := by
          simp [r15APRRoundOkT, hs]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCS h1 V.statusOk (.var rfl)
            (.call (.fork (.var rfl) (.var rfl)) V.roundOk h2))))) (by r15apr_bound)

theorem r15APRHistOk_run (Q : List Tree.FO) (V : r15APRVHyp Q) (nT : Tree) : ∀ hist : Tree,
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork nT hist] r15APRHistOkF
      (gtBool (r15APRHistOkT nT hist)) k N ∧ N ≤ r15APRHistB nT hist := by
  intro hist
  induction hist with
  | leaf =>
    exact r15APRLe (garCVF rfl (garCVL rfl (.stem .leaf))) (by show _ ≤ 2000; omega)
  | stem _ _ =>
    exact r15APRLe (garCVF rfl (garCVS rfl .leaf)) (by show _ ≤ 2000; omega)
  | fork rd rest _ ih =>
    obtain ⟨k1, N1, h1, hN1⟩ := r15APRRoundOk_run Q V nT rd
    obtain ⟨k2, N2, h2, hN2⟩ := ih
    cases hr : r15APRRoundOkT nT rd with
    | false =>
      rw [hr] at h1
      have hv : r15APRHistOkT nT (.fork rd rest) = false := by simp [r15APRHistOkT, hr]
      rw [hv]
      exact r15APRLe (garCVF rfl (garCVF rfl
        (garCCL h1 V.roundOk (.fork (.var rfl) (.var rfl)) .leaf)))
        (by show _ ≤ 3000 * Tree.size nT + 3000 * Tree.size rd + 2000 + r15APRHistB nT rest; omega)
    | true =>
      rw [hr] at h1
      have hv : r15APRHistOkT nT (.fork rd rest) = r15APRHistOkT nT rest := by
        simp [r15APRHistOkT, hr]
      rw [hv]
      exact r15APRLe (garCVF rfl (garCVF rfl
        (garCCS h1 V.roundOk (.fork (.var rfl) (.var rfl))
          (.call (.fork (.var rfl) (.var rfl)) V.histOk h2))))
        (by show _ ≤ 3000 * Tree.size nT + 3000 * Tree.size rd + 2000 + r15APRHistB nT rest; omega)

theorem r15APRContentLt_run (Q : List Tree.FO) (V : r15APRVHyp Q) (nT c : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork nT c] r15APRContentLtF
      (gtBool (r15APRContentLtT nT c)) k N ∧ N ≤ 3000 * Tree.size c := by
  have H := V.base.base.base
  cases c with
  | leaf => exact r15APRLe (garCVF rfl (garCVL rfl .leaf)) (by r15apr_bound)
  | stem _ => exact r15APRLe (garCVF rfl (garCVS rfl .leaf)) (by r15apr_bound)
  | fork sT sub =>
    cases sub with
    | leaf => exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf))) (by r15apr_bound)
    | stem _ => exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl .leaf))) (by r15apr_bound)
    | fork dT bit =>
      obtain ⟨k1, N1, h1, hN1, _⟩ := r15APRCmp_run Q H sT nT
      cases hc1 : r15APRCmpT sT nT with
      | stem u =>
        rw [hc1] at h1
        have hv : r15APRContentLtT nT (.fork sT (.fork dT bit)) = false := by
          simp [r15APRContentLtT, hc1]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl)) .leaf)))) (by r15apr_bound)
      | fork x y =>
        rw [hc1] at h1
        have hv : r15APRContentLtT nT (.fork sT (.fork dT bit)) = false := by
          simp [r15APRContentLtT, hc1]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCF h1 H.cmp (.fork (.var rfl) (.var rfl)) .leaf)))) (by r15apr_bound)
      | leaf =>
        rw [hc1] at h1
        obtain ⟨k2, N2, h2, hN2, _⟩ := r15APRCmp_run Q H dT nT
        cases hc2 : r15APRCmpT dT nT with
        | stem u =>
          rw [hc2] at h2
          have hv : r15APRContentLtT nT (.fork sT (.fork dT bit)) = false := by
            simp [r15APRContentLtT, hc1, hc2]
          rw [hv]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCCS h2 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15apr_bound)
        | fork x y =>
          rw [hc2] at h2
          have hv : r15APRContentLtT nT (.fork sT (.fork dT bit)) = false := by
            simp [r15APRContentLtT, hc1, hc2]
          rw [hv]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCCF h2 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15apr_bound)
        | leaf =>
          rw [hc2] at h2
          cases bit with
          | leaf =>
            have hv : r15APRContentLtT nT (.fork sT (.fork dT .leaf)) = true := by
              simp [r15APRContentLtT, hc1, hc2, r15APRBoolOkT]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
                (garCCL h2 H.cmp (.fork (.var rfl) (.var rfl)) (garCVL rfl (.stem .leaf)))))))
              (by r15apr_bound)
          | fork x y =>
            have hv : r15APRContentLtT nT (.fork sT (.fork dT (.fork x y))) = false := by
              simp [r15APRContentLtT, hc1, hc2, r15APRBoolOkT]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
                (garCCL h2 H.cmp (.fork (.var rfl) (.var rfl)) (garCVF rfl .leaf))))))
              (by r15apr_bound)
          | stem w =>
            cases w with
            | leaf =>
              have hv : r15APRContentLtT nT (.fork sT (.fork dT (.stem .leaf))) = true := by
                simp [r15APRContentLtT, hc1, hc2, r15APRBoolOkT]
              rw [hv]
              exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
                (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
                  (garCCL h2 H.cmp (.fork (.var rfl) (.var rfl))
                    (garCVS rfl (garCVL rfl (.stem .leaf))))))))
                (by r15apr_bound)
            | stem x =>
              have hv : r15APRContentLtT nT (.fork sT (.fork dT (.stem (.stem x)))) = false := by
                simp [r15APRContentLtT, hc1, hc2, r15APRBoolOkT]
              rw [hv]
              exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
                (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
                  (garCCL h2 H.cmp (.fork (.var rfl) (.var rfl))
                    (garCVS rfl (garCVS rfl .leaf)))))))
                (by r15apr_bound)
            | fork x y =>
              have hv : r15APRContentLtT nT (.fork sT (.fork dT (.stem (.fork x y)))) = false := by
                simp [r15APRContentLtT, hc1, hc2, r15APRBoolOkT]
              rw [hv]
              exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
                (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
                  (garCCL h2 H.cmp (.fork (.var rfl) (.var rfl))
                    (garCVS rfl (garCVF rfl .leaf)))))))
                (by r15apr_bound)

theorem r15APRCover_run (Q : List Tree.FO) (V : r15APRVHyp Q) (nT : Tree) :
    ∀ mT kT R : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork nT kT) (.fork mT R)]
      r15APRCoverF (gtBool (r15APRCoverT nT kT mT R)) k N ∧
      N ≤ 7000 * Tree.size R + 2000 * Tree.size mT := by
  intro mT
  induction mT with
  | leaf =>
    intro kT R
    cases R with
    | leaf =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl (garCVL rfl (.stem .leaf))))))
        (by r15apr_bound)
    | stem _ =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl (garCVS rfl .leaf)))))
        (by r15apr_bound)
    | fork _ _ =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl (garCVF rfl .leaf)))))
        (by r15apr_bound)
  | fork _ _ _ _ =>
    intro kT R
    exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl .leaf)))) (by r15apr_bound)
  | stem m' ih =>
    intro kT R
    cases R with
    | leaf =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVL rfl .leaf)))))
        (by r15apr_bound)
    | stem _ =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVS rfl .leaf)))))
        (by r15apr_bound)
    | fork r rest =>
      cases r with
      | leaf =>
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCVL rfl .leaf)))))) (by r15apr_bound)
      | stem _ =>
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCVS rfl .leaf)))))) (by r15apr_bound)
      | fork kr c =>
        obtain ⟨k1, N1, h1, hN1, _⟩ := r15APREq_run Q kr kT
        by_cases hk : kr = kT
        · rw [decide_eq_true hk] at h1
          obtain ⟨k2, N2, h2, hN2⟩ := r15APRContentLt_run Q V nT c
          cases hc : r15APRContentLtT nT c with
          | false =>
            rw [hc] at h2
            have hv : r15APRCoverT nT kT (.stem m') (.fork (.fork kr c) rest) = false := by
              simp [r15APRCoverT, hk, hc]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
              (garCVF rfl
                (garCCS h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
                  (garCCL h2 V.contentLt (.fork (.var rfl) (.var rfl)) .leaf))))))))
              (by r15apr_bound)
          | true =>
            rw [hc] at h2
            obtain ⟨k3, N3, h3, hN3⟩ := ih (.stem kT) rest
            have hv : r15APRCoverT nT kT (.stem m') (.fork (.fork kr c) rest) =
                r15APRCoverT nT (.stem kT) m' rest := by
              simp [r15APRCoverT, hk, hc]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
              (garCVF rfl
                (garCCS h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
                  (garCCS h2 V.contentLt (.fork (.var rfl) (.var rfl))
                    (.call (.fork (.fork (.var rfl) (.stem (.var rfl))) (.fork (.var rfl) (.var rfl)))
                      V.cover h3)))))))))
              (by r15apr_bound)
        · rw [decide_eq_false hk] at h1
          have hv : r15APRCoverT nT kT (.stem m') (.fork (.fork kr c) rest) = false := by
            simp [r15APRCoverT, hk]
          rw [hv]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
            (garCVF rfl
              (garCCL h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl)) .leaf)))))))
            (by r15apr_bound)

theorem r15APRStripAll_run (Q : List Tree.FO) (V : r15APRVHyp Q) : ∀ R : Tree,
    ∃ k N, Tree.gcRunC (garProg ++ Q) [R] r15APRStripF (r15APRStripT R) k N ∧
      N ≤ 2000 * Tree.size R := by
  intro R
  induction R with
  | leaf => exact r15APRLe (garCVL rfl .leaf) (by r15apr_bound)
  | stem _ _ => exact r15APRLe (garCVS rfl .leaf) (by r15apr_bound)
  | fork r rest _ ih =>
    cases r with
    | leaf => exact r15APRLe (garCVF rfl (garCVL rfl .leaf)) (by r15apr_bound)
    | stem _ => exact r15APRLe (garCVF rfl (garCVS rfl .leaf)) (by r15apr_bound)
    | fork kT c =>
      obtain ⟨k, N, h, hN⟩ := ih
      exact r15APRLe (garCVF rfl (garCVF rfl
        (.fork (.var rfl) (.call (.var rfl) V.base.strip h)))) (by r15apr_bound)

theorem r15APRGetT_size : ∀ (sts : List Tree) (v : Nat) (st : Tree),
    r15APRGetT sts v = .stem st → Tree.size st < Tree.size (r15APRTList sts)
  | [], _, _, h => by cases h
  | t :: ts, 0, st, h => by
    have e : t = st := Tree.stem.inj h
    rw [← e]
    show Tree.size t < Tree.size t + Tree.size (r15APRTList ts) + 1
    omega
  | _ :: ts, k + 1, st, h => by
    have := r15APRGetT_size ts k st h
    show _ < Tree.size _ + Tree.size (r15APRTList ts) + 1
    omega

/-! ## The selector on every history/entry, with list-shaped snapshot -/

theorem r15APRSelect_run (Q : List Tree.FO) (V : r15APRVHyp Q) (n m v : Nat)
    (sts : List Tree) (hist : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (Tree.num n) (.fork (Tree.num m) (Tree.num v))) (.fork (r15APRTList sts) hist)]
      r15APRSelectF (r15APRSelectSpec n m v sts hist) k N ∧ N ≤ r15APRSelB n m v sts hist := by
  have hsv := r15APRSize_num v
  have hsm := r15APRSize_num m
  obtain ⟨k1, N1, h1, hN1⟩ := r15APRHistOk_run Q V (Tree.num n) hist
  cases hh : r15APRHistOkT (Tree.num n) hist with
  | false =>
    rw [hh] at h1
    have hv : r15APRSelectSpec n m v sts hist = .leaf := by simp [r15APRSelectSpec, hh]
    rw [hv]
    exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCL h1 V.histOk (.fork (.var rfl) (.var rfl)) .leaf)))))
      (by unfold r15APRSelB; omega)
  | true =>
    rw [hh] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APRNth_run Q V.base.base v sts
    cases hg : r15APRGetT sts v with
    | leaf =>
      rw [hg] at h2
      have hv : r15APRSelectSpec n m v sts hist = .leaf := by simp [r15APRSelectSpec, hh, hg]
      rw [hv]
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (garCCS h1 V.histOk (.fork (.var rfl) (.var rfl))
          (garCCL h2 V.base.base.nth (.fork (.var rfl) (.var rfl)) .leaf))))))
        (by unfold r15APRSelB; omega)
    | fork a c =>
      rw [hg] at h2
      have hv : r15APRSelectSpec n m v sts hist = .leaf := by simp [r15APRSelectSpec, hh, hg]
      rw [hv]
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (garCCS h1 V.histOk (.fork (.var rfl) (.var rfl))
          (garCCF h2 V.base.base.nth (.fork (.var rfl) (.var rfl)) .leaf))))))
        (by unfold r15APRSelB; omega)
    | stem st =>
      rw [hg] at h2
      have hst := r15APRGetT_size sts v st hg
      cases st with
      | leaf =>
        have hv : r15APRSelectSpec n m v sts hist = .leaf := by simp [r15APRSelectSpec, hh, hg]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 V.histOk (.fork (.var rfl) (.var rfl))
            (garCCS h2 V.base.base.nth (.fork (.var rfl) (.var rfl)) (garCVL rfl .leaf)))))))
          (by unfold r15APRSelB; omega)
      | stem x =>
        have hv : r15APRSelectSpec n m v sts hist = .leaf := by simp [r15APRSelectSpec, hh, hg]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 V.histOk (.fork (.var rfl) (.var rfl))
            (garCCS h2 V.base.base.nth (.fork (.var rfl) (.var rfl)) (garCVS rfl .leaf)))))))
          (by unfold r15APRSelB; omega)
      | fork vT' R =>
        have hR : Tree.size R < Tree.size (r15APRTList sts) :=
          Nat.lt_of_le_of_lt (by show Tree.size R ≤ Tree.size vT' + Tree.size R + 1; omega) hst
        obtain ⟨k3, N3, h3, _, hN3⟩ := r15APREq_run Q vT' (Tree.num v)
        by_cases hd : vT' = Tree.num v
        · rw [decide_eq_true hd] at h3
          obtain ⟨k4, N4, h4, hN4⟩ := r15APRCover_run Q V (Tree.num n) (Tree.num m) .leaf R
          cases hc : r15APRCoverT (Tree.num n) .leaf (Tree.num m) R with
          | false =>
            rw [hc] at h4
            have hv : r15APRSelectSpec n m v sts hist = .leaf := by
              simp [r15APRSelectSpec, hh, hg, hd, hc]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 V.histOk (.fork (.var rfl) (.var rfl))
                (garCCS h2 V.base.base.nth (.fork (.var rfl) (.var rfl))
                  (garCVF rfl
                    (garCCS h3 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
                      (garCCL h4 V.cover (.fork (.fork (.var rfl) .leaf) (.fork (.var rfl) (.var rfl)))
                        .leaf)))))))))
              (by unfold r15APRSelB; omega)
          | true =>
            rw [hc] at h4
            obtain ⟨k5, N5, h5, hN5⟩ := r15APRStripAll_run Q V R
            have hv : r15APRSelectSpec n m v sts hist =
                .stem (.fork (Tree.num n) (r15APRStripT R)) := by
              simp [r15APRSelectSpec, hh, hg, hd, hc]
            rw [hv]
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCCS h1 V.histOk (.fork (.var rfl) (.var rfl))
                (garCCS h2 V.base.base.nth (.fork (.var rfl) (.var rfl))
                  (garCVF rfl
                    (garCCS h3 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
                      (garCCS h4 V.cover (.fork (.fork (.var rfl) .leaf) (.fork (.var rfl) (.var rfl)))
                        (.stem (.fork (.var rfl) (.call (.var rfl) V.base.strip h5))))))))))))
              (by unfold r15APRSelB; omega)
        · rw [decide_eq_false hd] at h3
          have hv : r15APRSelectSpec n m v sts hist = .leaf := by
            simp [r15APRSelectSpec, hh, hg, hd]
          rw [hv]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 V.histOk (.fork (.var rfl) (.var rfl))
              (garCCS h2 V.base.base.nth (.fork (.var rfl) (.var rfl))
                (garCVF rfl
                  (garCCL h3 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl)) .leaf))))))))
            (by unfold r15APRSelB; omega)

/-! ## Mirror facts: histories, coverage, stripping -/

theorem r15APRStatusOkT_ones : ∀ l : List Nat,
    r15APRStatusOkT (r15APRTList (l.map (fun _ => Tree.num 1))) = true
  | [] => rfl
  | _ :: l => r15APRStatusOkT_ones l

theorem r15APRRoundOkT_logs (ins : Nat → List Nat) : ∀ (c lo : Nat),
    r15APRRoundOkT (Tree.num c)
      (r15APRTList (r15APRStates (fun v => r15APRTList ((ins v).map (fun _ => Tree.num 1))) lo c)) = true
  | 0, _ => rfl
  | c + 1, lo => Bool.and_eq_true_iff.2 ⟨r15APRStatusOkT_ones (ins lo), r15APRRoundOkT_logs ins c (lo + 1)⟩

theorem r15APRHistOkT_replicate (nT x : Tree) (hx : r15APRRoundOkT nT x = true) :
    ∀ K : Nat, r15APRHistOkT nT (r15APRTList (List.replicate K x)) = true
  | 0 => rfl
  | K + 1 => Bool.and_eq_true_iff.2 ⟨hx, r15APRHistOkT_replicate nT x hx K⟩

theorem r15APRContentLtT_ok (n : Nat) (r : r15APRRec) (hs : r.src < n) (hd : r.dst < n) :
    r15APRContentLtT (Tree.num n) (r15APRContent r) = true := by
  have h1 := r15APRCmpT_lt r.src n hs
  have h2 := r15APRCmpT_lt r.dst n hd
  cases hb : r.bit <;>
    simp [r15APRContent, r15APRContentLtT, h1, h2, hb, gtBool, r15APRBoolOkT]

theorem r15APRCoverT_full (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k) (n : Nat) :
    ∀ (c lo : Nat), (∀ j, lo ≤ j → j < lo + c → (f j).src < n ∧ (f j).dst < n) →
      r15APRCoverT (Tree.num n) (Tree.num lo) (Tree.num c)
        (r15APRList (r15APRHeld f (fun _ => true) lo c)) = true
  | 0, _, _ => rfl
  | c + 1, lo, hB => by
    have e : r15APRHeld f (fun _ => true) lo (c + 1) =
        f lo :: r15APRHeld f (fun _ => true) (lo + 1) c := by simp [r15APRHeld]
    rw [e]
    have ih : r15APRCoverT (Tree.num n) (Tree.stem (Tree.num lo)) (Tree.num c)
        (r15APRList (r15APRHeld f (fun _ => true) (lo + 1) c)) = true :=
      r15APRCoverT_full f hf n c (lo + 1) (fun j h1 h2 => hB j (by omega) (by omega))
    obtain ⟨hs, hd⟩ := hB lo (Nat.le_refl _) (by omega)
    have hcl := r15APRContentLtT_ok n (f lo) hs hd
    show (decide (Tree.num (f lo).key = Tree.num lo) &&
      (r15APRContentLtT (Tree.num n) (r15APRContent (f lo)) &&
        r15APRCoverT (Tree.num n) (Tree.stem (Tree.num lo)) (Tree.num c)
          (r15APRList (r15APRHeld f (fun _ => true) (lo + 1) c)))) = true
    rw [hf lo]
    simp [hcl, ih]

/-- **Coverage forces completeness**: if the executed cover check accepts a held
list, every key in the range is actually held. -/
theorem r15APRCoverT_complete (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k) (n : Nat)
    (p : Nat → Bool) : ∀ (c lo : Nat),
      r15APRCoverT (Tree.num n) (Tree.num lo) (Tree.num c) (r15APRList (r15APRHeld f p lo c)) = true →
      ∀ j, lo ≤ j → j < lo + c → p j = true
  | 0, _, _, _, h1, h2 => absurd h2 (by omega)
  | c + 1, lo, h, j, h1, h2 => by
    cases hp : p lo with
    | true =>
      have e : r15APRHeld f p lo (c + 1) = f lo :: r15APRHeld f p (lo + 1) c := by
        simp [r15APRHeld, hp]
      rw [e] at h
      have h' : r15APRCoverT (Tree.num n) (Tree.num (lo + 1)) (Tree.num c)
          (r15APRList (r15APRHeld f p (lo + 1) c)) = true :=
        (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).2
      by_cases hj : j = lo
      · rw [hj]
        exact hp
      · exact r15APRCoverT_complete f hf n p c (lo + 1) h' j (by omega) (by omega)
    | false =>
      exfalso
      have e : r15APRHeld f p lo (c + 1) = r15APRHeld f p (lo + 1) c := by
        simp [r15APRHeld, hp]
      rw [e] at h
      cases hl : r15APRHeld f p (lo + 1) c with
      | nil =>
        rw [hl] at h
        have h0 : r15APRCoverT (Tree.num n) (Tree.num lo) (Tree.num (c + 1)) (r15APRList []) =
            false := rfl
        rw [h0] at h
        cases h
      | cons a A =>
        have ha := r15APRHeld_sound f hf p c (lo + 1) a (by rw [hl]; exact List.mem_cons_self ..)
        rw [hl] at h
        have hk : decide (Tree.num a.key = Tree.num lo) = true :=
          (Bool.and_eq_true_iff.1 h).1
        have hk' : a.key = lo := r15APRNum_inj _ _ (of_decide_eq_true hk)
        obtain ⟨_, _, ha3, _⟩ := ha
        omega

theorem r15APRStripT_list : ∀ L : List r15APRRec,
    r15APRStripT (r15APRList L) = r15APRTList (L.map r15APRContent)
  | [] => rfl
  | a :: L => by
    show Tree.fork (r15APRContent a) (r15APRStripT (r15APRList L)) =
      Tree.fork (r15APRContent a) (r15APRTList (L.map r15APRContent))
    rw [r15APRStripT_list L]

/-! ## Acceptance and refusal on schedule-shaped data -/

/-- **Canonical acceptance.** On a scheduler-shaped snapshot and history, if peer
`v` holds every key below `m` and every record's endpoints are `< n`, the
selector returns the full instance-format tree. -/
theorem r15APRSelectSpec_canonical (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k)
    (n m v : Nat) (hv : v < n) (P : Nat → Nat → Bool) (hP : ∀ j, j < m → P v j = true)
    (hB : ∀ j, j < m → (f j).src < n ∧ (f j).dst < n) (ins : Nat → List Nat) (K : Nat) :
    r15APRSelectSpec n m v
      (r15APRStates (fun w => r15APRState w (r15APRHeld f (P w) 0 m)) 0 n)
      (r15APRTList (List.replicate K (r15APRLogs ins 0 n))) =
      .stem (.fork (Tree.num n) (r15APRTList ((r15APRHeld f (fun _ => true) 0 m).map r15APRContent))) := by
  have hh : r15APRHistOkT (Tree.num n) (r15APRTList (List.replicate K (r15APRLogs ins 0 n))) = true :=
    r15APRHistOkT_replicate _ _ (r15APRRoundOkT_logs ins n 0) K
  have hg : r15APRGetT (r15APRStates (fun w => r15APRState w (r15APRHeld f (P w) 0 m)) 0 n) v =
      .stem (r15APRState v (r15APRHeld f (P v) 0 m)) := by
    rw [r15APRGetT_states _ n 0 v hv, Nat.zero_add]
  have he : r15APRHeld f (P v) 0 m = r15APRHeld f (fun _ => true) 0 m :=
    r15APRHeld_congr_lt f (P v) (fun _ => true) m 0 (fun k _ h2 => hP k (by omega))
  have hc : r15APRCoverT (Tree.num n) .leaf (Tree.num m)
      (r15APRList (r15APRHeld f (fun _ => true) 0 m)) = true :=
    r15APRCoverT_full f hf n m 0 (fun j _ h2 => hB j (by omega))
  have hs : ∀ L, r15APRState v L = .fork (Tree.num v) (r15APRList L) := fun _ => rfl
  simp [r15APRSelectSpec, hh, hg, hs, he, hc, r15APRStripT_list]

/-- **Incomplete data is refused**, whatever the history: if peer `v` misses any
key below `m`, the selector returns `leaf` (it never renumbers a partial list). -/
theorem r15APRSelectSpec_incomplete (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k)
    (n m v : Nat) (hv : v < n) (P : Nat → Nat → Bool) (j : Nat) (hj : j < m)
    (hpj : P v j = false) (hist : Tree) :
    r15APRSelectSpec n m v
      (r15APRStates (fun w => r15APRState w (r15APRHeld f (P w) 0 m)) 0 n) hist = .leaf := by
  have hg : r15APRGetT (r15APRStates (fun w => r15APRState w (r15APRHeld f (P w) 0 m)) 0 n) v =
      .stem (r15APRState v (r15APRHeld f (P v) 0 m)) := by
    rw [r15APRGetT_states _ n 0 v hv, Nat.zero_add]
  have hc : r15APRCoverT (Tree.num n) .leaf (Tree.num m)
      (r15APRList (r15APRHeld f (P v) 0 m)) = false := by
    cases hc' : r15APRCoverT (Tree.num n) .leaf (Tree.num m) (r15APRList (r15APRHeld f (P v) 0 m)) with
    | false => rfl
    | true =>
      have := r15APRCoverT_complete f hf n (P v) m 0 hc' j (Nat.zero_le _) (by omega)
      rw [hpj] at this
      cases this
  cases hh : r15APRHistOkT (Tree.num n) hist with
  | false => simp [r15APRSelectSpec, hh]
  | true =>
    have hs : ∀ L, r15APRState v L = .fork (Tree.num v) (r15APRList L) := fun _ => rfl
    simp [r15APRSelectSpec, hh, hg, hs, hc]

/-- A failed history check is refused, whatever the snapshot. -/
theorem r15APRSelectSpec_badHist (n m v : Nat) (sts : List Tree) (hist : Tree)
    (hh : r15APRHistOkT (Tree.num n) hist = false) :
    r15APRSelectSpec n m v sts hist = .leaf := by
  simp [r15APRSelectSpec, hh]

/-! ## One pipeline run: schedule, then select -/

theorem r15APRPipe_comp (Q : List Tree.FO) (V : r15APRVHyp Q)
    {params sin out res : Tree} {k1 N1 k2 N2 : Nat}
    (h1 : Tree.gcRunC (garProg ++ Q) [sin] r15APRScheduleF out k1 N1)
    (h2 : Tree.gcRunC (garProg ++ Q) [.fork params out] r15APRSelectF res k2 N2) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork params sin] r15APRPipeF res k N ∧
      N ≤ N1 + N2 + 1000 :=
  r15APRLe (garCVF rfl
    (.call (.fork (.var rfl) (.call (.var rfl) V.base.sched h1)) V.select h2))
    (by omega)

theorem r15APRArith_pipe {N N1 N2 A B : Nat} (hN : N ≤ N1 + N2 + 1000) (h1 : N1 ≤ A)
    (h2 : N2 ≤ B) : N ≤ A + B + 1000 :=
  Nat.le_trans hN (Nat.add_le_add_right (Nat.add_le_add h1 h2) 1000)

/-- **The executed pipeline on the SAME instance.** One EvalC run of
`r15APRPipeline` from the incident-record snapshot performs `n - 1` scheduled
rounds and then the selector for peer `v`, returning the selector's specified
output on the actual final snapshot and history. -/
theorem r15APRGossipPipeline_evalC {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) :
    ∃ N, Tree.EvalC r15APRPipeline
      (.fork (.fork (Tree.num n) (.fork (Tree.num m) (Tree.num v.val)))
        (.fork (Tree.num (n - 1)) (.fork (r15APRSnap (r15APRInstRec G b) m n (r15APRSenderPred G 0))
          (r15APRInboxes (r15APRSchedIns G) 0 n))))
      (r15APRSelectSpec n m v.val
        (r15APRStates (fun w => r15APRState w
          (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)
        (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n)))) (N + 18) ∧
      N ≤ r15APRSchedB (fun k => r15APRAllB (r15APRRoundB (r15APRInstRec G b) m n
            (r15APRSchedX n m) (r15APRSenderPred G k) (r15APRSchedIns G)) 0 n) 0 (n - 1) +
        r15APRSelB n m v.val
          (r15APRStates (fun w => r15APRState w
            (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)
          (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n))) + 1000 := by
  have V := r15APRVQ_hyp'
  obtain ⟨k1, N1, h1, hN1⟩ := r15APRSched_run r15APRVQ V.base (r15APRInstRec G b)
    (r15APRInstRec_key G b) n m (r15APRSenderPred G) (r15APRSchedIns G) (r15APRSchedIns_lt G)
    (r15APRSenderPred_rec G) (r15APRSchedX n m) (r15APRSchedX_ok G b) (n - 1) 0
  obtain ⟨k2, N2, h2, hN2⟩ := r15APRSelect_run r15APRVQ V n m v.val
    (r15APRStates (fun w => r15APRState w
      (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)
    (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n)))
  obtain ⟨k, N, h, hN⟩ := r15APRPipe_comp r15APRVQ V h1 h2
  exact ⟨N, gcEntry_sim V.pipe h, r15APRArith_pipe hN hN1 hN2⟩

/-- A peer reaching every edge gets exactly this instance in solver format. -/
theorem r15APRGossipSelect_ok {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    r15APRSelectSpec n m v.val
      (r15APRStates (fun w => r15APRState w
        (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)
      (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n))) =
      .stem (r15APRInstanceTree G b) := by
  have hP : ∀ j, j < m → r15APRSenderPred G (0 + (n - 1)) v.val j = true := by
    intro j hj
    rw [r15APRSenderPred_val_apply, Nat.zero_add]
    simp only [r15APRLift, dite_eq_left hj]
    exact (r15APKnow_component G v ⟨j, hj⟩).2 (hconn ⟨j, hj⟩)
  have hB : ∀ j, j < m → (r15APRInstRec G b j).src < n ∧ (r15APRInstRec G b j).dst < n := by
    intro j hj
    unfold r15APRInstRec
    simp [hj]
  have h := r15APRSelectSpec_canonical (r15APRInstRec G b) (r15APRInstRec_key G b) n m v.val
    v.isLt (r15APRSenderPred G (0 + (n - 1))) hP hB (r15APRSchedIns G) (n - 1)
  rw [h, r15APRInstRec_contents]
  rfl

/-- A peer that cannot reach some edge is refused (no partial instance). -/
theorem r15APRGossipSelect_refuse {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (e : Fin m) (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) (hist : Tree) :
    r15APRSelectSpec n m v.val
      (r15APRStates (fun w => r15APRState w
        (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n) hist =
      .leaf := by
  have hk : r15APKnow G (n - 1) v e = false := by
    cases h : r15APKnow G (n - 1) v e with
    | false => rfl
    | true => exact absurd ((r15APKnow_component G v e).1 h) he
  have hpj : r15APRSenderPred G (0 + (n - 1)) v.val e.val = false := by
    rw [r15APRSenderPred_val_apply, Nat.zero_add]
    simp only [r15APRLift, dite_eq_left e.isLt]
    exact hk
  exact r15APRSelectSpec_incomplete (r15APRInstRec G b) (r15APRInstRec_key G b) n m v.val v.isLt
    (r15APRSenderPred G (0 + (n - 1))) e.val e.isLt hpj hist

end Gat
end TreeCalculus

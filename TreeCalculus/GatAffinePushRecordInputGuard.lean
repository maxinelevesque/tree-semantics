/-
UNCOMPILED N2 push-wave draft (network S1/S3/S7, core F5/Z5 class). No local
Lean/lake was run; no remote check. Imports ONLY the reviewed,
targeted-compiled `GatAffinePushRecordFailRefuse` (and through it SolveExact,
the network files and the core five); changes no prior byte and no prior FO
body. One new layer.

# An executed raw-input recognizer in front of the unchanged pipeline

Program `r15APIVQ = r15APRVQ ++ [F27 … F33]`: the frozen functions F4–F26 at
their original indices, followed by seven NEW first-order functions:
* F27 `recDom` on `fork (fork nT mT) R`: every record `fork kT c` of the list `R`
  has `kT < mT` (F4 `cmp`) and endpoints `< nT` with a canonical bit (F25);
* F28 `entry` on `fork P (fork iT st)`: `st = fork vT R` with `vT = iT`
  (compiled equality), `R` passes the original payload validator F7 from key
  `0`, and F27 on `fork P R`;
* F29 `snap` on `fork (fork P iT) (fork cnt snap)`: `snap` lists EXACTLY `cnt`
  entries, the `j`-th satisfying F28 at address `iT + j`;
* F30 `row` on `fork nT row`: a proper list of numerals each `< nT`;
* F31 `ins` on `fork nT (fork cnt ins)`: EXACTLY `cnt` rows, each F30;
* F32 `input` on the pipeline input
  `fork (fork nT (fork mT vT)) (fork kT (fork snap ins))`: numerals `nT mT vT kT`,
  `vT < nT`, F29 with `P = fork nT mT`, address `0`, count `nT`, and F31 with
  count `nT`; any other shape is refused;
* F33 `guard`: runs F32; on acceptance calls the ORIGINAL pipeline F26 on the
  SAME input tree, otherwise returns `leaf`.

Proved here (as source): a run of F32 on EVERY tree computing its mirror
`r15APIVInputT` (total recognizer; existence of runs, no cost bound); the
host specification `r15APIVRaw.WF` with `r15APIVRaw.encode` and BOTH directions
(`r15APIVInputT_sound`, `r15APIVInputT_complete`, `r15APIVInputT_spec`), so every
accepted snapshot entry decodes to `State i R` with `R` sorted, keys `< m` and
endpoints `< n`, and every inbox entry is a numeral `< n` (no silently dropped
out-of-range entry passes); the compiled guard tree `r15APIVGuardPipe` refuses
every rejected input at a unique count, and on accepted input returns exactly
what an actual F26 run returns (same input); every canonical
`r15APRPipeInput G b v` is accepted (`r15APIVInputT_canonical`), so on canonical
input the guard returns the pipeline's validated instance (or refusal), and the
guarded solve/check wrapper returns the same solver witness and original
verifier acceptance; controls: the non-canonical S2 conflict input (`K = 2`) is
ACCEPTED structurally and still refused by the pipeline's history check;
out-of-range inbox, wrong entry address, out-of-domain record, wrong `n`
count, and `v ≥ n` are refused by the guard.

What `K` means here: only a STRUCTURAL check (a unary numeral). The canonical
policy `K = n − 1` is NOT imposed; nothing here authenticates `n m v K` or the
snapshot (input self-consistency is not authentication).

Not proved here (precise residual): a decode of the SELECTED instance for an
arbitrary accepted (non-canonical) input into some `r15APInstance G b` (the
selector's executed cover check F23 is the runtime validation; the bridge
lemma `cover-accepted ⇒ ∃ G b, fork ⌜n⌝ (strip R) = r15APInstance G b` is
missing), so solver/verifier statements apply on the canonical family only;
totality of the pipeline F26 on arbitrary accepted inputs; any cost bound for
F27–F33. EvalC counts are compiler-rule counts.
-/
import TreeCalculus.GatAffinePushRecordFailRefuse

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

theorem r15APIVEx {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree} {k N : Nat}
    (h : Tree.gcRunC P env e r k N) : ∃ k N, Tree.gcRunC P env e r k N := ⟨k, N, h⟩

/-! ## Functions 27–33 -/

/-- F27: on `fork (fork nT mT) R`, every record key `< mT`, endpoints `< nT`. -/
def r15APIVRecDomF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) (.stem .leaf) .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.call 4 (.fork (.var 1) (.var 4)))
            (.case (.call 25 (.fork (.var 5) (.var 0)))
              .leaf
              (.call 27 (.fork (.fork (.var 6) (.var 5)) (.var 3)))
              .leaf)
            .leaf .leaf))))

/-- F28: on `fork P (fork iT st)`, one snapshot entry at address `iT`. -/
def r15APIVEntryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 0 (.fork (.var 1) (.var 3)))
          .leaf
          (.case (.call 7 (.fork .leaf (.var 1)))
            .leaf
            (.call 27 (.fork (.var 7) (.var 2)))
            .leaf)
          .leaf)))

/-- F29: on `fork (fork P iT) (fork cnt snap)`, exactly `cnt` entries. -/
def r15APIVSnapF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.var 1)
          (.case (.var 0) (.stem .leaf) .leaf .leaf)
          (.case (.var 1) .leaf .leaf
            (.case (.call 28 (.fork (.var 6) (.fork (.var 5) (.var 1))))
              .leaf
              (.call 29 (.fork (.fork (.var 7) (.stem (.var 6))) (.fork (.var 3) (.var 1))))
              .leaf))
          .leaf)))

/-- F30: on `fork nT row`, a list of numerals each `< nT`. -/
def r15APIVRowF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.stem .leaf) .leaf
      (.case (.call 5 (.var 1))
        .leaf
        (.case (.call 4 (.fork (.var 2) (.var 4)))
          (.call 30 (.fork (.var 4) (.var 1)))
          .leaf .leaf)
        .leaf))

/-- F31: on `fork nT (fork cnt ins)`, exactly `cnt` rows. -/
def r15APIVInsF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1)
        (.case (.var 0) (.stem .leaf) .leaf .leaf)
        (.case (.var 1) .leaf .leaf
          (.case (.call 30 (.fork (.var 6) (.var 1)))
            .leaf
            (.call 31 (.fork (.var 7) (.fork (.var 3) (.var 1))))
            .leaf))
        .leaf))

/-- The checks of F32, in the environment after its five shape cases. -/
def r15APIVChecksE : Tree.FO :=
  .case (.call 5 (.var 7)) .leaf
    (.case (.call 5 (.var 6)) .leaf
      (.case (.call 5 (.var 6)) .leaf
        (.case (.call 4 (.fork (.var 7) (.var 10)))
          (.case (.call 5 (.var 6)) .leaf
            (.case (.call 29 (.fork (.fork (.fork (.var 11) (.var 9)) .leaf)
                (.fork (.var 11) (.var 5))))
              .leaf
              (.call 31 (.fork (.var 12) (.fork (.var 12) (.var 5))))
              .leaf)
            .leaf)
          .leaf .leaf)
        .leaf)
      .leaf)
    .leaf

/-- F32: the raw-input recognizer. -/
def r15APIVInputF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 4) .leaf .leaf
          (.case (.var 0) .leaf .leaf r15APIVChecksE))))

/-- F33: recognizer, then the ORIGINAL pipeline F26 on the same input. -/
def r15APIVGuardF : Tree.FO :=
  .case (.call 32 (.var 0)) .leaf (.call 26 (.var 1)) .leaf

def r15APIVQ : List Tree.FO :=
  r15APRVQ ++ [r15APIVRecDomF, r15APIVEntryF, r15APIVSnapF, r15APIVRowF, r15APIVInsF,
    r15APIVInputF, r15APIVGuardF]

def r15APIVProg : List Tree.FO := garProg ++ r15APIVQ

def r15APIVRecognizer : Tree := Tree.fxEntry r15APIVProg 32
def r15APIVGuardPipe : Tree := Tree.fxEntry r15APIVProg 33

/-- The guarded solve/check wrapper: same dispatcher, guarded pipeline. -/
def r15APIVGuardSolveCheck : Tree := gfbComp r15APRWc r15APIVGuardPipe

structure r15APIVHyp (Q : List Tree.FO) : Prop where
  base : r15APRVHyp Q
  recDom : (garProg ++ Q)[27]? = some r15APIVRecDomF
  entry : (garProg ++ Q)[28]? = some r15APIVEntryF
  snap : (garProg ++ Q)[29]? = some r15APIVSnapF
  row : (garProg ++ Q)[30]? = some r15APIVRowF
  ins : (garProg ++ Q)[31]? = some r15APIVInsF
  input : (garProg ++ Q)[32]? = some r15APIVInputF
  guard : (garProg ++ Q)[33]? = some r15APIVGuardF

theorem r15APIVQ_hyp' : r15APIVHyp r15APIVQ :=
  ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Tree-level mirrors (same case structure as the FO bodies) -/

def r15APIVRecDomT (nT mT : Tree) : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork r rest =>
    match r with
    | .leaf => false
    | .stem _ => false
    | .fork kT c =>
      match r15APRCmpT kT mT with
      | .leaf => r15APRContentLtT nT c && r15APIVRecDomT nT mT rest
      | .stem _ => false
      | .fork _ _ => false

def r15APIVRecDomPT (P R : Tree) : Bool :=
  match P with
  | .leaf => false
  | .stem _ => false
  | .fork nT mT => r15APIVRecDomT nT mT R

def r15APIVEntryT (P iT st : Tree) : Bool :=
  match st with
  | .leaf => false
  | .stem _ => false
  | .fork vT R => decide (vT = iT) && (r15APRValidT .leaf R && r15APIVRecDomPT P R)

def r15APIVSnapT (P : Tree) : Tree → Tree → Tree → Bool
  | _, .leaf, snap =>
    match snap with
    | .leaf => true
    | .stem _ => false
    | .fork _ _ => false
  | iT, .stem c', snap =>
    match snap with
    | .leaf => false
    | .stem _ => false
    | .fork st rest => r15APIVEntryT P iT st && r15APIVSnapT P (.stem iT) c' rest
  | _, .fork _ _, _ => false

def r15APIVRowT (nT : Tree) : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork w rest =>
    match r15APRIsNumT w with
    | false => false
    | true =>
      match r15APRCmpT w nT with
      | .leaf => r15APIVRowT nT rest
      | .stem _ => false
      | .fork _ _ => false

def r15APIVInsT (nT : Tree) : Tree → Tree → Bool
  | .leaf, ins =>
    match ins with
    | .leaf => true
    | .stem _ => false
    | .fork _ _ => false
  | .stem c', ins =>
    match ins with
    | .leaf => false
    | .stem _ => false
    | .fork row rest => r15APIVRowT nT row && r15APIVInsT nT c' rest
  | .fork _ _, _ => false

/-- `leaf` (the comparison's "less than") as a Boolean. -/
def r15APIVLtB (t : Tree) : Bool :=
  match t with
  | .leaf => true
  | .stem _ => false
  | .fork _ _ => false

theorem r15APIVLtB_true : ∀ {t : Tree}, r15APIVLtB t = true → t = .leaf
  | .leaf, _ => rfl
  | .stem _, h => absurd h Bool.false_ne_true
  | .fork _ _, h => absurd h Bool.false_ne_true

/-- The checks of F32 (each `false` branch of the FO body is `leaf`). -/
def r15APIVChecks (nT mT vT kT snap ins : Tree) : Bool :=
  r15APRIsNumT nT && (r15APRIsNumT mT && (r15APRIsNumT vT &&
    (r15APIVLtB (r15APRCmpT vT nT) && (r15APRIsNumT kT &&
      (r15APIVSnapT (.fork nT mT) .leaf nT snap && r15APIVInsT nT nT ins)))))

def r15APIVInputT (I : Tree) : Bool :=
  match I with
  | .leaf => false
  | .stem _ => false
  | .fork A B =>
    match A with
    | .leaf => false
    | .stem _ => false
    | .fork nT X =>
      match X with
      | .leaf => false
      | .stem _ => false
      | .fork mT vT =>
        match B with
        | .leaf => false
        | .stem _ => false
        | .fork kT C =>
          match C with
          | .leaf => false
          | .stem _ => false
          | .fork snap ins => r15APIVChecks nT mT vT kT snap ins

/-! ## Runs of F27–F32 on every argument tree -/

theorem r15APIVRecDom_run (Q : List Tree.FO) (V : r15APIVHyp Q) (nT mT : Tree) :
    ∀ R : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork nT mT) R] r15APIVRecDomF
      (gtBool (r15APIVRecDomT nT mT R)) k N := by
  have H := V.base.base.base.base
  intro R
  induction R with
  | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVL rfl (.stem .leaf))))
  | stem _ _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVS rfl .leaf)))
  | fork r rest _ ih =>
    cases r with
    | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl .leaf))))
    | stem _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl .leaf))))
    | fork kT c =>
      obtain ⟨k1, N1, h1, _, _⟩ := r15APRCmp_run Q H kT mT
      cases hc : r15APRCmpT kT mT with
      | stem u =>
        rw [hc] at h1
        have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = false := by
          simp [r15APIVRecDomT, hc]
        rw [hv]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl)) .leaf)))))
      | fork u w =>
        rw [hc] at h1
        have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = false := by
          simp [r15APIVRecDomT, hc]
        rw [hv]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCF h1 H.cmp (.fork (.var rfl) (.var rfl)) .leaf)))))
      | leaf =>
        rw [hc] at h1
        obtain ⟨k2, N2, h2, _⟩ := r15APRContentLt_run Q V.base nT c
        cases hl : r15APRContentLtT nT c with
        | false =>
          rw [hl] at h2
          have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = false := by
            simp [r15APIVRecDomT, hc, hl]
          rw [hv]
          exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCCL h2 V.base.contentLt (.fork (.var rfl) (.var rfl)) .leaf))))))
        | true =>
          rw [hl] at h2
          obtain ⟨k3, N3, h3⟩ := ih
          have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = r15APIVRecDomT nT mT rest := by
            simp [r15APIVRecDomT, hc, hl]
          rw [hv]
          exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCCS h2 V.base.contentLt (.fork (.var rfl) (.var rfl))
                (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) V.recDom h3)))))))

theorem r15APIVRecDomP_run (Q : List Tree.FO) (V : r15APIVHyp Q) (P R : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork P R] r15APIVRecDomF
      (gtBool (r15APIVRecDomPT P R)) k N := by
  cases P with
  | leaf => exact r15APIVEx (garCVF rfl (garCVL rfl .leaf))
  | stem _ => exact r15APIVEx (garCVF rfl (garCVS rfl .leaf))
  | fork nT mT => exact r15APIVRecDom_run Q V nT mT R

theorem r15APIVEntry_run (Q : List Tree.FO) (V : r15APIVHyp Q) (P iT st : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork P (.fork iT st)] r15APIVEntryF
      (gtBool (r15APIVEntryT P iT st)) k N := by
  have H := V.base.base.base.base
  cases st with
  | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVL rfl .leaf)))
  | stem _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVS rfl .leaf)))
  | fork vT R =>
    obtain ⟨k1, N1, h1, _, _⟩ := r15APREq_run Q vT iT
    by_cases he : vT = iT
    · rw [decide_eq_true he] at h1
      obtain ⟨k2, N2, h2, _⟩ := r15APRValid_run Q H R .leaf
      cases hv : r15APRValidT .leaf R with
      | false =>
        rw [hv] at h2
        have e : r15APIVEntryT P iT (.fork vT R) = false := by simp [r15APIVEntryT, he, hv]
        rw [e]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
            (garCCL h2 H.valid (.fork .leaf (.var rfl)) .leaf)))))
      | true =>
        rw [hv] at h2
        obtain ⟨k3, N3, h3⟩ := r15APIVRecDomP_run Q V P R
        have e : r15APIVEntryT P iT (.fork vT R) = r15APIVRecDomPT P R := by
          simp [r15APIVEntryT, he, hv]
        rw [e]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.valid (.fork .leaf (.var rfl))
              (.call (.fork (.var rfl) (.var rfl)) V.recDom h3))))))
    · rw [decide_eq_false he] at h1
      have e : r15APIVEntryT P iT (.fork vT R) = false := by simp [r15APIVEntryT, he]
      rw [e]
      exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl
        (garCCL h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl)) .leaf))))

theorem r15APIVSnap_run (Q : List Tree.FO) (V : r15APIVHyp Q) (P : Tree) :
    ∀ cnt iT snap : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork P iT) (.fork cnt snap)] r15APIVSnapF
      (gtBool (r15APIVSnapT P iT cnt snap)) k N := by
  intro cnt
  induction cnt with
  | leaf =>
    intro iT snap
    cases snap with
    | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVL rfl (garCVL rfl (.stem .leaf))))))
    | stem _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVL rfl (garCVS rfl .leaf)))))
    | fork _ _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVL rfl (garCVF rfl .leaf)))))
  | fork _ _ _ _ =>
    intro iT snap
    exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl .leaf))))
  | stem c' ih =>
    intro iT snap
    cases snap with
    | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVS rfl (garCVL rfl .leaf)))))
    | stem _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVS rfl (garCVS rfl .leaf)))))
    | fork st rest =>
      obtain ⟨k1, N1, h1⟩ := r15APIVEntry_run Q V P iT st
      cases he : r15APIVEntryT P iT st with
      | false =>
        rw [he] at h1
        have e : r15APIVSnapT P iT (.stem c') (.fork st rest) = false := by
          simp [r15APIVSnapT, he]
        rw [e]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCL h1 V.entry (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) .leaf))))))
      | true =>
        rw [he] at h1
        obtain ⟨k2, N2, h2⟩ := ih (.stem iT) rest
        have e : r15APIVSnapT P iT (.stem c') (.fork st rest) =
            r15APIVSnapT P (.stem iT) c' rest := by
          simp [r15APIVSnapT, he]
        rw [e]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCS h1 V.entry (.fork (.var rfl) (.fork (.var rfl) (.var rfl)))
            (.call (.fork (.fork (.var rfl) (.stem (.var rfl))) (.fork (.var rfl) (.var rfl)))
              V.snap h2)))))))

theorem r15APIVRow_run (Q : List Tree.FO) (V : r15APIVHyp Q) (nT : Tree) :
    ∀ row : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork nT row] r15APIVRowF
      (gtBool (r15APIVRowT nT row)) k N := by
  have H := V.base.base.base.base
  intro row
  induction row with
  | leaf => exact r15APIVEx (garCVF rfl (garCVL rfl (.stem .leaf)))
  | stem _ _ => exact r15APIVEx (garCVF rfl (garCVS rfl .leaf))
  | fork w rest _ ih =>
    obtain ⟨k1, N1, h1, _⟩ := r15APRIsNum_run Q H w
    cases hn : r15APRIsNumT w with
    | false =>
      rw [hn] at h1
      have e : r15APIVRowT nT (.fork w rest) = false := by simp [r15APIVRowT, hn]
      rw [e]
      exact r15APIVEx (garCVF rfl (garCVF rfl (garCCL h1 H.isNum (.var rfl) .leaf)))
    | true =>
      rw [hn] at h1
      obtain ⟨k2, N2, h2, _, _⟩ := r15APRCmp_run Q H w nT
      cases hc : r15APRCmpT w nT with
      | leaf =>
        rw [hc] at h2
        obtain ⟨k3, N3, h3⟩ := ih
        have e : r15APIVRowT nT (.fork w rest) = r15APIVRowT nT rest := by
          simp [r15APIVRowT, hn, hc]
        rw [e]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
          (garCCL h2 H.cmp (.fork (.var rfl) (.var rfl))
            (.call (.fork (.var rfl) (.var rfl)) V.row h3)))))
      | stem u =>
        rw [hc] at h2
        have e : r15APIVRowT nT (.fork w rest) = false := by simp [r15APIVRowT, hn, hc]
        rw [e]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
          (garCCS h2 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))
      | fork u u' =>
        rw [hc] at h2
        have e : r15APIVRowT nT (.fork w rest) = false := by simp [r15APIVRowT, hn, hc]
        rw [e]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
          (garCCF h2 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))

theorem r15APIVIns_run (Q : List Tree.FO) (V : r15APIVHyp Q) (nT : Tree) :
    ∀ cnt ins : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork nT (.fork cnt ins)] r15APIVInsF
      (gtBool (r15APIVInsT nT cnt ins)) k N := by
  intro cnt
  induction cnt with
  | leaf =>
    intro ins
    cases ins with
    | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVL rfl (garCVL rfl (.stem .leaf)))))
    | stem _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVL rfl (garCVS rfl .leaf))))
    | fork _ _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVL rfl (garCVF rfl .leaf))))
  | fork _ _ _ _ =>
    intro ins
    exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl .leaf)))
  | stem c' ih =>
    intro ins
    cases ins with
    | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVS rfl (garCVL rfl .leaf))))
    | stem _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVS rfl (garCVS rfl .leaf))))
    | fork row rest =>
      obtain ⟨k1, N1, h1⟩ := r15APIVRow_run Q V nT row
      cases hr : r15APIVRowT nT row with
      | false =>
        rw [hr] at h1
        have e : r15APIVInsT nT (.stem c') (.fork row rest) = false := by
          simp [r15APIVInsT, hr]
        rw [e]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCL h1 V.row (.fork (.var rfl) (.var rfl)) .leaf)))))
      | true =>
        rw [hr] at h1
        obtain ⟨k2, N2, h2⟩ := ih rest
        have e : r15APIVInsT nT (.stem c') (.fork row rest) = r15APIVInsT nT c' rest := by
          simp [r15APIVInsT, hr]
        rw [e]
        exact r15APIVEx (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCS h1 V.row (.fork (.var rfl) (.var rfl))
            (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) V.ins h2))))))

theorem r15APIVChecks_run (Q : List Tree.FO) (V : r15APIVHyp Q)
    (nT mT vT kT snap ins : Tree) (rest : List Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      (ins :: snap :: .fork snap ins :: kT :: vT :: mT :: .fork mT vT :: nT :: rest)
      r15APIVChecksE (gtBool (r15APIVChecks nT mT vT kT snap ins)) k N := by
  have H := V.base.base.base.base
  obtain ⟨k1, N1, h1, _⟩ := r15APRIsNum_run Q H nT
  cases e1 : r15APRIsNumT nT with
  | false =>
    rw [e1] at h1
    have e : r15APIVChecks nT mT vT kT snap ins = false := by simp [r15APIVChecks, e1]
    rw [e]
    exact r15APIVEx (garCCL h1 H.isNum (.var rfl) .leaf)
  | true =>
    rw [e1] at h1
    obtain ⟨k2, N2, h2, _⟩ := r15APRIsNum_run Q H mT
    cases e2 : r15APRIsNumT mT with
    | false =>
      rw [e2] at h2
      have e : r15APIVChecks nT mT vT kT snap ins = false := by simp [r15APIVChecks, e1, e2]
      rw [e]
      exact r15APIVEx (garCCS h1 H.isNum (.var rfl) (garCCL h2 H.isNum (.var rfl) .leaf))
    | true =>
      rw [e2] at h2
      obtain ⟨k3, N3, h3, _⟩ := r15APRIsNum_run Q H vT
      cases e3 : r15APRIsNumT vT with
      | false =>
        rw [e3] at h3
        have e : r15APIVChecks nT mT vT kT snap ins = false := by
          simp [r15APIVChecks, e1, e2, e3]
        rw [e]
        exact r15APIVEx (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
          (garCCL h3 H.isNum (.var rfl) .leaf)))
      | true =>
        rw [e3] at h3
        obtain ⟨k4, N4, h4, _, _⟩ := r15APRCmp_run Q H vT nT
        cases e4 : r15APRCmpT vT nT with
        | stem u =>
          rw [e4] at h4
          have e : r15APIVChecks nT mT vT kT snap ins = false := by
            simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4]
          rw [e]
          exact r15APIVEx (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
            (garCCS h3 H.isNum (.var rfl) (garCCS h4 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))
        | fork u u' =>
          rw [e4] at h4
          have e : r15APIVChecks nT mT vT kT snap ins = false := by
            simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4]
          rw [e]
          exact r15APIVEx (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
            (garCCS h3 H.isNum (.var rfl) (garCCF h4 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))
        | leaf =>
          rw [e4] at h4
          obtain ⟨k5, N5, h5, _⟩ := r15APRIsNum_run Q H kT
          cases e5 : r15APRIsNumT kT with
          | false =>
            rw [e5] at h5
            have e : r15APIVChecks nT mT vT kT snap ins = false := by
              simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4, e5]
            rw [e]
            exact r15APIVEx (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
              (garCCS h3 H.isNum (.var rfl) (garCCL h4 H.cmp (.fork (.var rfl) (.var rfl))
                (garCCL h5 H.isNum (.var rfl) .leaf)))))
          | true =>
            rw [e5] at h5
            obtain ⟨k6, N6, h6⟩ := r15APIVSnap_run Q V (.fork nT mT) nT .leaf snap
            cases e6 : r15APIVSnapT (.fork nT mT) .leaf nT snap with
            | false =>
              rw [e6] at h6
              have e : r15APIVChecks nT mT vT kT snap ins = false := by
                simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4, e5, e6]
              rw [e]
              exact r15APIVEx (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
                (garCCS h3 H.isNum (.var rfl) (garCCL h4 H.cmp (.fork (.var rfl) (.var rfl))
                  (garCCS h5 H.isNum (.var rfl)
                    (garCCL h6 V.snap (.fork (.fork (.fork (.var rfl) (.var rfl)) .leaf)
                      (.fork (.var rfl) (.var rfl))) .leaf))))))
            | true =>
              rw [e6] at h6
              obtain ⟨k7, N7, h7⟩ := r15APIVIns_run Q V nT nT ins
              have e : r15APIVChecks nT mT vT kT snap ins = r15APIVInsT nT nT ins := by
                simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4, e5, e6]
              rw [e]
              exact r15APIVEx (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
                (garCCS h3 H.isNum (.var rfl) (garCCL h4 H.cmp (.fork (.var rfl) (.var rfl))
                  (garCCS h5 H.isNum (.var rfl)
                    (garCCS h6 V.snap (.fork (.fork (.fork (.var rfl) (.var rfl)) .leaf)
                      (.fork (.var rfl) (.var rfl)))
                      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) V.ins h7)))))))

/-- **The recognizer runs on every tree** and returns its mirror. -/
theorem r15APIVInput_run (Q : List Tree.FO) (V : r15APIVHyp Q) (I : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [I] r15APIVInputF (gtBool (r15APIVInputT I)) k N := by
  cases I with
  | leaf => exact r15APIVEx (garCVL rfl .leaf)
  | stem _ => exact r15APIVEx (garCVS rfl .leaf)
  | fork A B =>
    cases A with
    | leaf => exact r15APIVEx (garCVF rfl (garCVL rfl .leaf))
    | stem _ => exact r15APIVEx (garCVF rfl (garCVS rfl .leaf))
    | fork nT X =>
      cases X with
      | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVL rfl .leaf)))
      | stem _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVS rfl .leaf)))
      | fork mT vT =>
        cases B with
        | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl .leaf))))
        | stem _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl .leaf))))
        | fork kT C =>
          cases C with
          | leaf => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCVL rfl .leaf)))))
          | stem _ => exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCVS rfl .leaf)))))
          | fork snap ins =>
            obtain ⟨k, N, h⟩ := r15APIVChecks_run Q V nT mT vT kT snap ins
              [.fork kT (.fork snap ins), .fork nT (.fork mT vT),
                .fork (.fork nT (.fork mT vT)) (.fork kT (.fork snap ins))]
            exact r15APIVEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl h)))))

/-! ## The host specification and both directions -/

/-- Record domain: key `< m`, endpoints `< n`. -/
abbrev r15APIVRecOk (n m : Nat) (r : r15APRRec) : Prop := r.key < m ∧ r.src < n ∧ r.dst < n

def r15APIVStatesL : Nat → List (List r15APRRec) → List Tree
  | _, [] => []
  | i, R :: Rs => r15APRState i R :: r15APIVStatesL (i + 1) Rs

def r15APIVInsTree (rows : List (List Nat)) : Tree :=
  r15APRTList (rows.map (fun row => r15APRTList (row.map Tree.num)))

/-- A raw network input as host data. -/
structure r15APIVRaw where
  n : Nat
  m : Nat
  v : Nat
  K : Nat
  Rs : List (List r15APRRec)
  ins : List (List Nat)

/-- Its serialization: the pipeline input shape. -/
def r15APIVRaw.encode (x : r15APIVRaw) : Tree :=
  .fork (.fork (Tree.num x.n) (.fork (Tree.num x.m) (Tree.num x.v)))
    (.fork (Tree.num x.K) (.fork (r15APRTList (r15APIVStatesL 0 x.Rs)) (r15APIVInsTree x.ins)))

/-- The input domain (structural; `K` is any numeral, no policy). -/
def r15APIVRaw.WF (x : r15APIVRaw) : Prop :=
  x.v < x.n ∧ x.Rs.length = x.n ∧ x.ins.length = x.n ∧
    (∀ R ∈ x.Rs, r15APRSorted 0 R = true ∧ ∀ r ∈ R, r15APIVRecOk x.n x.m r) ∧
    (∀ row ∈ x.ins, ∀ w ∈ row, w < x.n)

theorem r15APIV_cmp_leaf {a b : Nat} (h : r15APRCmpT (Tree.num a) (Tree.num b) = .leaf) :
    a < b := by
  rcases Nat.lt_or_ge a b with h' | h'
  · exact h'
  · obtain ⟨u, hu⟩ := r15APRCmpT_ge a b h'
    rw [hu] at h
    cases h

theorem r15APIV_contentLt_dec (n : Nat) (r : r15APRRec)
    (h : r15APRContentLtT (Tree.num n) (r15APRContent r) = true) : r.src < n ∧ r.dst < n := by
  cases hs : r15APRCmpT (Tree.num r.src) (Tree.num n) with
  | leaf =>
    cases hd : r15APRCmpT (Tree.num r.dst) (Tree.num n) with
    | leaf => exact ⟨r15APIV_cmp_leaf hs, r15APIV_cmp_leaf hd⟩
    | stem _ => simp [r15APRContentLtT, r15APRContent, hs, hd] at h
    | fork _ _ => simp [r15APRContentLtT, r15APRContent, hs, hd] at h
  | stem _ => simp [r15APRContentLtT, r15APRContent, hs] at h
  | fork _ _ => simp [r15APRContentLtT, r15APRContent, hs] at h

theorem r15APIVRecDomT_list (n m : Nat) : ∀ L : List r15APRRec,
    r15APIVRecDomT (Tree.num n) (Tree.num m) (r15APRList L) = true ↔
      ∀ r ∈ L, r15APIVRecOk n m r
  | [] => by simp [r15APIVRecDomT, r15APRList]
  | a :: L => by
    have ih := r15APIVRecDomT_list n m L
    rw [List.forall_mem_cons]
    by_cases hk : a.key < m
    · have hc := r15APRCmpT_lt a.key m hk
      have e : r15APIVRecDomT (Tree.num n) (Tree.num m) (r15APRList (a :: L)) =
          (r15APRContentLtT (Tree.num n) (r15APRContent a) &&
            r15APIVRecDomT (Tree.num n) (Tree.num m) (r15APRList L)) := by
        simp [r15APRList, r15APRCode, r15APIVRecDomT, hc]
      rw [e, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hk, r15APIV_contentLt_dec n a h1⟩, h2⟩
      · rintro ⟨⟨_, hs, hd⟩, h2⟩
        exact ⟨r15APRContentLtT_ok n a hs hd, h2⟩
    · obtain ⟨u, hu⟩ := r15APRCmpT_ge a.key m (by omega)
      have e : r15APIVRecDomT (Tree.num n) (Tree.num m) (r15APRList (a :: L)) = false := by
        simp [r15APRList, r15APRCode, r15APIVRecDomT, hu]
      rw [e]
      constructor
      · intro h
        exact absurd h Bool.false_ne_true
      · rintro ⟨⟨hk', _⟩, _⟩
        exact absurd hk' hk

theorem r15APIVEntryT_ok (n m w : Nat) (R : List r15APRRec) (hs : r15APRSorted 0 R = true)
    (hr : ∀ r ∈ R, r15APIVRecOk n m r) :
    r15APIVEntryT (.fork (Tree.num n) (Tree.num m)) (Tree.num w) (r15APRState w R) = true := by
  have h1 : r15APRValidT .leaf (r15APRList R) = true := (r15APRValidT_list R 0).trans hs
  have h2 : r15APIVRecDomT (Tree.num n) (Tree.num m) (r15APRList R) = true :=
    (r15APIVRecDomT_list n m R).2 hr
  show (decide (Tree.num w = Tree.num w) &&
    (r15APRValidT .leaf (r15APRList R) && r15APIVRecDomT (Tree.num n) (Tree.num m) (r15APRList R)))
      = true
  simp [h1, h2]

theorem r15APIVEntryT_dec (n m w : Nat) (st : Tree)
    (h : r15APIVEntryT (.fork (Tree.num n) (Tree.num m)) (Tree.num w) st = true) :
    ∃ R, st = r15APRState w R ∧ r15APRSorted 0 R = true ∧ ∀ r ∈ R, r15APIVRecOk n m r := by
  cases st with
  | leaf => exact absurd (show false = true from h) Bool.false_ne_true
  | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
  | fork vT R' =>
    have h' : (decide (vT = Tree.num w) && (r15APRValidT .leaf R' &&
        r15APIVRecDomT (Tree.num n) (Tree.num m) R')) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨hv, hval, hdom⟩ := h'
    have hv' : vT = Tree.num w := of_decide_eq_true hv
    subst hv'
    obtain ⟨L, rfl, hs⟩ := r15APRValidT_decode R' 0 hval
    exact ⟨L, rfl, hs, (r15APIVRecDomT_list n m L).1 hdom⟩

theorem r15APIVSnapT_enc (n m : Nat) : ∀ (Rs : List (List r15APRRec)) (i : Nat),
    (∀ R ∈ Rs, r15APRSorted 0 R = true ∧ ∀ r ∈ R, r15APIVRecOk n m r) →
    r15APIVSnapT (.fork (Tree.num n) (Tree.num m)) (Tree.num i) (Tree.num Rs.length)
      (r15APRTList (r15APIVStatesL i Rs)) = true
  | [], _, _ => rfl
  | R :: Rs, i, h => by
    have h1 := h R List.mem_cons_self
    have he := r15APIVEntryT_ok n m i R h1.1 h1.2
    have ih := r15APIVSnapT_enc n m Rs (i + 1) (fun R' hR' => h R' (List.mem_cons_of_mem _ hR'))
    show (r15APIVEntryT (.fork (Tree.num n) (Tree.num m)) (Tree.num i) (r15APRState i R) &&
      r15APIVSnapT (.fork (Tree.num n) (Tree.num m)) (.stem (Tree.num i)) (Tree.num Rs.length)
        (r15APRTList (r15APIVStatesL (i + 1) Rs))) = true
    rw [he]
    exact ih

theorem r15APIVSnapT_dec (n m : Nat) : ∀ (c i : Nat) (snap : Tree),
    r15APIVSnapT (.fork (Tree.num n) (Tree.num m)) (Tree.num i) (Tree.num c) snap = true →
    ∃ Rs : List (List r15APRRec), Rs.length = c ∧ snap = r15APRTList (r15APIVStatesL i Rs) ∧
      ∀ R ∈ Rs, r15APRSorted 0 R = true ∧ ∀ r ∈ R, r15APIVRecOk n m r
  | 0, i, snap, h => by
    cases snap with
    | leaf => exact ⟨[], rfl, rfl, by simp⟩
    | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
    | fork _ _ => exact absurd (show false = true from h) Bool.false_ne_true
  | c + 1, i, snap, h => by
    cases snap with
    | leaf => exact absurd (show false = true from h) Bool.false_ne_true
    | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
    | fork st rest =>
      have h2 : (r15APIVEntryT (.fork (Tree.num n) (Tree.num m)) (Tree.num i) st &&
          r15APIVSnapT (.fork (Tree.num n) (Tree.num m)) (.stem (Tree.num i)) (Tree.num c) rest)
            = true := h
      rw [Bool.and_eq_true] at h2
      obtain ⟨he, hr⟩ := h2
      obtain ⟨R, rfl, hs, hd⟩ := r15APIVEntryT_dec n m i st he
      obtain ⟨Rs, hl, rfl, hall⟩ := r15APIVSnapT_dec n m c (i + 1) rest hr
      refine ⟨R :: Rs, by simp [hl], rfl, ?_⟩
      intro R' hR'
      rcases List.mem_cons.1 hR' with e | e
      · subst e
        exact ⟨hs, hd⟩
      · exact hall R' e

theorem r15APIVRowT_enc (n : Nat) : ∀ ws : List Nat, (∀ w ∈ ws, w < n) →
    r15APIVRowT (Tree.num n) (r15APRTList (ws.map Tree.num)) = true
  | [], _ => rfl
  | w :: ws, h => by
    have hw := h w List.mem_cons_self
    have ih := r15APIVRowT_enc n ws (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hc := r15APRCmpT_lt w n hw
    simp only [List.map_cons, r15APRTList, r15APIVRowT, r15APRIsNumT_num, hc]
    exact ih

theorem r15APIVRowT_dec (n : Nat) : ∀ row : Tree, r15APIVRowT (Tree.num n) row = true →
    ∃ ws : List Nat, row = r15APRTList (ws.map Tree.num) ∧ ∀ w ∈ ws, w < n := by
  intro row
  induction row with
  | leaf => intro _; exact ⟨[], rfl, by simp⟩
  | stem _ _ => intro h; exact absurd (show false = true from h) Bool.false_ne_true
  | fork w rest _ ih =>
    intro h
    cases hn : r15APRIsNumT w with
    | false => simp [r15APIVRowT, hn] at h
    | true =>
      obtain ⟨k, rfl⟩ := r15APRIsNumT_decode w hn
      cases hc : r15APRCmpT (Tree.num k) (Tree.num n) with
      | leaf =>
        have hr : r15APIVRowT (Tree.num n) rest = true := by
          simpa [r15APIVRowT, hn, hc] using h
        obtain ⟨ws, rfl, hws⟩ := ih hr
        refine ⟨k :: ws, rfl, ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with e | e
        · subst e
          exact r15APIV_cmp_leaf hc
        · exact hws x e
      | stem _ => simp [r15APIVRowT, hn, hc] at h
      | fork _ _ => simp [r15APIVRowT, hn, hc] at h

theorem r15APIVInsT_enc (n : Nat) : ∀ rows : List (List Nat), (∀ row ∈ rows, ∀ w ∈ row, w < n) →
    r15APIVInsT (Tree.num n) (Tree.num rows.length) (r15APIVInsTree rows) = true
  | [], _ => rfl
  | row :: rows, h => by
    have h1 := r15APIVRowT_enc n row (h row List.mem_cons_self)
    have ih := r15APIVInsT_enc n rows (fun r hr => h r (List.mem_cons_of_mem _ hr))
    show (r15APIVRowT (Tree.num n) (r15APRTList (row.map Tree.num)) &&
      r15APIVInsT (Tree.num n) (Tree.num rows.length) (r15APIVInsTree rows)) = true
    rw [h1]
    exact ih

theorem r15APIVInsT_dec (n : Nat) : ∀ (c : Nat) (ins : Tree),
    r15APIVInsT (Tree.num n) (Tree.num c) ins = true →
    ∃ rows : List (List Nat), rows.length = c ∧ ins = r15APIVInsTree rows ∧
      ∀ row ∈ rows, ∀ w ∈ row, w < n
  | 0, ins, h => by
    cases ins with
    | leaf => exact ⟨[], rfl, rfl, by simp⟩
    | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
    | fork _ _ => exact absurd (show false = true from h) Bool.false_ne_true
  | c + 1, ins, h => by
    cases ins with
    | leaf => exact absurd (show false = true from h) Bool.false_ne_true
    | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
    | fork row rest =>
      have h2 : (r15APIVRowT (Tree.num n) row && r15APIVInsT (Tree.num n) (Tree.num c) rest)
          = true := h
      rw [Bool.and_eq_true] at h2
      obtain ⟨ws, rfl, hws⟩ := r15APIVRowT_dec n row h2.1
      obtain ⟨rows, hl, rfl, hall⟩ := r15APIVInsT_dec n c rest h2.2
      refine ⟨ws :: rows, by simp [hl], rfl, ?_⟩
      intro r hr
      rcases List.mem_cons.1 hr with e | e
      · subst e
        exact hws
      · exact hall r e

/-- **Completeness**: every well-formed raw input's serialization is accepted. -/
theorem r15APIVInputT_complete (x : r15APIVRaw) (hx : x.WF) : r15APIVInputT x.encode = true := by
  obtain ⟨hv, hR, hI, hRs, hins⟩ := hx
  have hs : r15APIVSnapT (.fork (Tree.num x.n) (Tree.num x.m)) .leaf (Tree.num x.n)
      (r15APRTList (r15APIVStatesL 0 x.Rs)) = true := by
    have h0 := r15APIVSnapT_enc x.n x.m x.Rs 0 hRs
    rw [hR] at h0
    exact h0
  have hi : r15APIVInsT (Tree.num x.n) (Tree.num x.n) (r15APIVInsTree x.ins) = true := by
    have h0 := r15APIVInsT_enc x.n x.ins hins
    rw [hI] at h0
    exact h0
  have hc := r15APRCmpT_lt x.v x.n hv
  show r15APIVChecks (Tree.num x.n) (Tree.num x.m) (Tree.num x.v) (Tree.num x.K)
    (r15APRTList (r15APIVStatesL 0 x.Rs)) (r15APIVInsTree x.ins) = true
  simp [r15APIVChecks, r15APIVLtB, r15APRIsNumT_num, hc, hs, hi]

/-- **Soundness**: every accepted tree is the serialization of a well-formed raw input. -/
theorem r15APIVInputT_sound (I : Tree) (h : r15APIVInputT I = true) :
    ∃ x : r15APIVRaw, x.WF ∧ I = x.encode := by
  cases I with
  | leaf => exact absurd (show false = true from h) Bool.false_ne_true
  | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
  | fork A B =>
    cases A with
    | leaf => exact absurd (show false = true from h) Bool.false_ne_true
    | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
    | fork nT X =>
      cases X with
      | leaf => exact absurd (show false = true from h) Bool.false_ne_true
      | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
      | fork mT vT =>
        cases B with
        | leaf => exact absurd (show false = true from h) Bool.false_ne_true
        | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
        | fork kT C =>
          cases C with
          | leaf => exact absurd (show false = true from h) Bool.false_ne_true
          | stem _ => exact absurd (show false = true from h) Bool.false_ne_true
          | fork snap ins =>
            have hc : r15APIVChecks nT mT vT kT snap ins = true := h
            simp only [r15APIVChecks, Bool.and_eq_true] at hc
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hc
            obtain ⟨n, rfl⟩ := r15APRIsNumT_decode nT e1
            obtain ⟨m, rfl⟩ := r15APRIsNumT_decode mT e2
            obtain ⟨v, rfl⟩ := r15APRIsNumT_decode vT e3
            obtain ⟨K, rfl⟩ := r15APRIsNumT_decode kT e5
            have hv := r15APIV_cmp_leaf (r15APIVLtB_true e4)
            obtain ⟨Rs, hl, rfl, hRs⟩ := r15APIVSnapT_dec n m n 0 snap e6
            obtain ⟨rows, hl', rfl, hrows⟩ := r15APIVInsT_dec n n ins e7
            exact ⟨⟨n, m, v, K, Rs, rows⟩, ⟨hv, hl, hl', hRs, hrows⟩, rfl⟩

/-- **The executed recognizer decides exactly the host input domain.** -/
theorem r15APIVInputT_spec (I : Tree) :
    r15APIVInputT I = true ↔ ∃ x : r15APIVRaw, x.WF ∧ I = x.encode := by
  constructor
  · exact r15APIVInputT_sound I
  · rintro ⟨x, hx, rfl⟩
    exact r15APIVInputT_complete x hx

/-! ## The canonical family is accepted -/

theorem r15APIVSnapT_states (P : Tree) (S : Nat → Tree) : ∀ (c lo : Nat),
    (∀ w, lo ≤ w → w < lo + c → r15APIVEntryT P (Tree.num w) (S w) = true) →
    r15APIVSnapT P (Tree.num lo) (Tree.num c) (r15APRTList (r15APRStates S lo c)) = true
  | 0, _, _ => rfl
  | c + 1, lo, h => by
    have ih := r15APIVSnapT_states P S c (lo + 1) (fun w h1 h2 => h w (by omega) (by omega))
    have he := h lo (Nat.le_refl _) (by omega)
    show (r15APIVEntryT P (Tree.num lo) (S lo) &&
      r15APIVSnapT P (.stem (Tree.num lo)) (Tree.num c)
        (r15APRTList (r15APRStates S (lo + 1) c))) = true
    rw [he]
    exact ih

theorem r15APIVInsT_states (n : Nat) (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n) :
    ∀ (c lo : Nat), r15APIVInsT (Tree.num n) (Tree.num c) (r15APRInboxes ins lo c) = true
  | 0, _ => rfl
  | c + 1, lo => by
    have h1 := r15APIVRowT_enc n (ins lo) (hins lo)
    have ih := r15APIVInsT_states n ins hins c (lo + 1)
    show (r15APIVRowT (Tree.num n) (r15APRTList ((ins lo).map Tree.num)) &&
      r15APIVInsT (Tree.num n) (Tree.num c) (r15APRInboxes ins (lo + 1) c)) = true
    rw [h1]
    exact ih

theorem r15APIVEntryT_held {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (p : Nat → Bool) (w : Nat) :
    r15APIVEntryT (.fork (Tree.num n) (Tree.num m)) (Tree.num w)
      (r15APRState w (r15APRHeld (r15APRInstRec G b) p 0 m)) = true := by
  have hB : ∀ j, j < m → (r15APRInstRec G b j).src < n ∧ (r15APRInstRec G b j).dst < n := by
    intro j hj
    unfold r15APRInstRec
    simp [hj]
  apply r15APIVEntryT_ok n m w
  · exact r15APRHeld_sorted (r15APRInstRec G b) (r15APRInstRec_key G b) p m 0 0 (Nat.le_refl _)
  · intro r hr
    obtain ⟨_, hrf, _, hk⟩ :=
      r15APRHeld_sound (r15APRInstRec G b) (r15APRInstRec_key G b) p m 0 r hr
    have hk' : r.key < m := by omega
    have hsd := hB r.key hk'
    rw [← hrf] at hsd
    exact ⟨hk', hsd⟩

/-- **Every canonical pipeline input is accepted by the recognizer.** -/
theorem r15APIVInputT_canonical {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) : r15APIVInputT (r15APRPipeInput G b v) = true := by
  have hc := r15APRCmpT_lt v.val n v.isLt
  have hs : r15APIVSnapT (.fork (Tree.num n) (Tree.num m)) .leaf (Tree.num n)
      (r15APRSnap (r15APRInstRec G b) m n (r15APRSenderPred G 0)) = true :=
    r15APIVSnapT_states (.fork (Tree.num n) (Tree.num m))
      (fun w => r15APRState w (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G 0 w) 0 m)) n 0
      (fun w _ _ => r15APIVEntryT_held G b (r15APRSenderPred G 0 w) w)
  have hi : r15APIVInsT (Tree.num n) (Tree.num n) (r15APRInboxes (r15APRSchedIns G) 0 n) = true :=
    r15APIVInsT_states n (r15APRSchedIns G) (r15APRSchedIns_lt G) n 0
  show r15APIVChecks (Tree.num n) (Tree.num m) (Tree.num v.val) (Tree.num (n - 1))
    (r15APRSnap (r15APRInstRec G b) m n (r15APRSenderPred G 0))
    (r15APRInboxes (r15APRSchedIns G) 0 n) = true
  simp [r15APIVChecks, r15APIVLtB, r15APRIsNumT_num, hc, hs, hi]

/-! ## The compiled guard -/

/-- **Refusal**: a rejected input gives `leaf`, on every run, at a unique count. -/
theorem r15APIVGuard_refuse (I : Tree) (h : r15APIVInputT I = false) :
    ∃ N, Tree.EvalC r15APIVGuardPipe I .leaf (N + 18) ∧
      ∀ {r : Tree} {c : Nat}, Tree.EvalC r15APIVGuardPipe I r c → r = .leaf ∧ c = N + 18 := by
  have V := r15APIVQ_hyp'
  obtain ⟨k1, N1, h1⟩ := r15APIVInput_run r15APIVQ V I
  rw [h] at h1
  obtain ⟨k2, N2, hg⟩ : ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVGuardF .leaf k N :=
    r15APIVEx (garCCL h1 V.input (.var rfl) .leaf)
  have hP : Tree.EvalC r15APIVGuardPipe I .leaf (N2 + 18) := gcEntry_sim V.guard hg
  exact ⟨N2, hP, fun h' => h'.det hP⟩

/-- **Pass-through**: on an accepted input the guard returns what the ORIGINAL
pipeline F26 returns on the SAME input tree, on every run. -/
theorem r15APIVGuard_pass (I : Tree) (h : r15APIVInputT I = true) {r : Tree} {k N : Nat}
    (hp : Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APRPipeF r k N) :
    ∃ M, Tree.EvalC r15APIVGuardPipe I r (M + 18) ∧
      ∀ {r' : Tree} {c : Nat}, Tree.EvalC r15APIVGuardPipe I r' c → r' = r ∧ c = M + 18 := by
  have V := r15APIVQ_hyp'
  obtain ⟨k1, N1, h1⟩ := r15APIVInput_run r15APIVQ V I
  rw [h] at h1
  obtain ⟨k2, N2, hg⟩ : ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVGuardF r k N :=
    r15APIVEx (garCCS h1 V.input (.var rfl) (.call (.var rfl) V.base.pipe hp))
  have hP : Tree.EvalC r15APIVGuardPipe I r (N2 + 18) := gcEntry_sim V.guard hg
  exact ⟨N2, hP, fun h' => h'.det hP⟩

/-- The original pipeline F26, inside the guard's program, on canonical input. -/
theorem r15APIVPipe_canonical {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) :
    ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [r15APRPipeInput G b v] r15APRPipeF
      (r15APRSelectSpec n m v.val
        (r15APRStates (fun w => r15APRState w
          (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)
        (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n)))) k N := by
  have V := r15APIVQ_hyp'.base
  obtain ⟨k1, N1, h1, _⟩ := r15APRSched_run r15APIVQ V.base (r15APRInstRec G b)
    (r15APRInstRec_key G b) n m (r15APRSenderPred G) (r15APRSchedIns G) (r15APRSchedIns_lt G)
    (r15APRSenderPred_rec G) (r15APRSchedX n m) (r15APRSchedX_ok G b) (n - 1) 0
  obtain ⟨k2, N2, h2, _⟩ := r15APRSelect_run r15APIVQ V n m v.val
    (r15APRStates (fun w => r15APRState w
      (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G (0 + (n - 1)) w) 0 m)) 0 n)
    (r15APRTList (List.replicate (n - 1) (r15APRLogs (r15APRSchedIns G) 0 n)))
  obtain ⟨k, N, h, _⟩ := r15APRPipe_comp r15APIVQ V h1 h2
  exact ⟨k, N, h⟩

/-- **Canonical success through the guard**: the validated instance, every run. -/
theorem r15APIVGuard_canonical_ok {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ M, Tree.EvalC r15APIVGuardPipe (r15APRPipeInput G b v) (.stem (r15APInstance G b)) (M + 18) ∧
      ∀ {r' : Tree} {c : Nat}, Tree.EvalC r15APIVGuardPipe (r15APRPipeInput G b v) r' c →
        r' = .stem (r15APInstance G b) ∧ c = M + 18 := by
  obtain ⟨k, N, h⟩ := r15APIVPipe_canonical G b v
  rw [r15APRGossipSelect_ok G b v hconn, r15APRInstanceTree_eq] at h
  exact r15APIVGuard_pass _ (r15APIVInputT_canonical G b v) h

/-- **Canonical refusal through the guard** (some edge unreachable from `v`). -/
theorem r15APIVGuard_canonical_refuse {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n) (e : Fin m)
    (he : ¬ Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ M, Tree.EvalC r15APIVGuardPipe (r15APRPipeInput G b v) .leaf (M + 18) ∧
      ∀ {r' : Tree} {c : Nat}, Tree.EvalC r15APIVGuardPipe (r15APRPipeInput G b v) r' c →
        r' = .leaf ∧ c = M + 18 := by
  obtain ⟨k, N, h⟩ := r15APIVPipe_canonical G b v
  rw [r15APRGossipSelect_refuse G b v e he] at h
  exact r15APIVGuard_pass _ (r15APIVInputT_canonical G b v) h

/-- **The guarded solve/check wrapper on canonical input**: the same solver
witness and the ORIGINAL verifier's acceptance, on every run. -/
theorem r15APIVGuardSolveCheck_canonical {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (v : Fin n)
    (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ c, Tree.EvalC r15APIVGuardSolveCheck (r15APRPipeInput G b v)
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt) c ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck (r15APRPipeInput G b v) r' c' →
        r' = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt ∧
          c' = c := by
  obtain ⟨M, hG, _⟩ := r15APIVGuard_canonical_ok G b v hconn
  obtain ⟨Ns, hs⟩ := r15APSolver_code G b
  obtain ⟨Nv, hv, _⟩ := r15APVerifier_solver G b
  have hsc := r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv)
  have hW := r15APRWc_stem hsc
  have hT : Tree.EvalC r15APIVGuardSolveCheck (r15APRPipeInput G b v)
      (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
      ((M + 18) + (((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) + 2) :=
    r15NetCompose_cost (u := M + 18) (v := ((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) hG hW
  exact ⟨_, hT, fun h' => h'.det hT⟩

/-! ## Controls -/

/-- Malformed controls on the two-peer shape (`n = 2`, `m = 1`, peer `0`). -/
def r15APIVCtl (nT vT : Tree) (S : Tree) (ins : Tree) : Tree :=
  .fork (.fork nT (.fork (Tree.num 1) vT)) (.fork (Tree.num 1) (.fork S ins))

/-- The S2 conflict input (`K = 2`, conflicting records) is structurally VALID. -/
theorem r15APIV_ctl_s2_accepted :
    r15APIVInputT (r15APS2Input [r15APS2RecA] [r15APS2RecB]) = true := by decide

/-- The consistent two-peer input at the canonical round count `K = 1` is accepted. -/
theorem r15APIV_ctl_ok_accepted :
    r15APIVInputT (r15APIVCtl (Tree.num 2) (Tree.num 0) (r15APS2States [r15APS2RecA] [r15APS2RecA])
      r15APS2Inboxes) = true := by decide

/-- An out-of-range inbox entry (`5 ≥ n`) is refused (not silently dropped). -/
theorem r15APIV_ctl_inbox_range :
    r15APIVInputT (r15APIVCtl (Tree.num 2) (Tree.num 0) (r15APS2States [r15APS2RecA] [r15APS2RecA])
      (r15APRTList [r15APRTList [Tree.num 5], r15APRTList [Tree.num 0]])) = false := by decide

/-- A snapshot entry carrying the wrong own address is refused. -/
theorem r15APIV_ctl_entry_address :
    r15APIVInputT (r15APIVCtl (Tree.num 2) (Tree.num 0)
      (r15APRTList [r15APRState 1 [r15APS2RecA], r15APRState 1 [r15APS2RecA]])
      r15APS2Inboxes) = false := by decide

/-- A record whose endpoint is outside `n` is refused. -/
theorem r15APIV_ctl_record_domain :
    r15APIVInputT (r15APIVCtl (Tree.num 2) (Tree.num 0)
      (r15APRTList [r15APRState 0 [⟨0, 0, 5, false⟩], r15APRState 1 [r15APS2RecA]])
      r15APS2Inboxes) = false := by decide

/-- A peer count `n = 3` that does not match the two serialized entries is refused. -/
theorem r15APIV_ctl_count :
    r15APIVInputT (r15APIVCtl (Tree.num 3) (Tree.num 0) (r15APS2States [r15APS2RecA] [r15APS2RecA])
      r15APS2Inboxes) = false := by decide

/-- A selected peer `v = n` is refused. -/
theorem r15APIV_ctl_peer :
    r15APIVInputT (r15APIVCtl (Tree.num 2) (Tree.num 2) (r15APS2States [r15APS2RecA] [r15APS2RecA])
      r15APS2Inboxes) = false := by decide

/-- The guard refuses the out-of-range inbox control on every run. -/
theorem r15APIV_ctl_inbox_guard :
    ∃ N, Tree.EvalC r15APIVGuardPipe
      (r15APIVCtl (Tree.num 2) (Tree.num 0) (r15APS2States [r15APS2RecA] [r15APS2RecA])
        (r15APRTList [r15APRTList [Tree.num 5], r15APRTList [Tree.num 0]])) .leaf (N + 18) :=
  let ⟨N, h, _⟩ := r15APIVGuard_refuse _ r15APIV_ctl_inbox_range
  ⟨N, h⟩

/-- **Independent non-canonical failure retained**: the structurally valid S2
conflict input passes the recognizer, and the guard still returns `leaf`
because the ORIGINAL pipeline refuses it on its retained history. -/
theorem r15APIV_ctl_s2_guard :
    ∃ N, Tree.EvalC r15APIVGuardPipe (r15APS2Input [r15APS2RecA] [r15APS2RecB]) .leaf (N + 18) ∧
      ∀ {r : Tree} {c : Nat},
        Tree.EvalC r15APIVGuardPipe (r15APS2Input [r15APS2RecA] [r15APS2RecB]) r c →
        r = .leaf ∧ c = N + 18 := by
  have V := r15APIVQ_hyp'
  obtain ⟨k, N, h⟩ := r15APS2Fail_allRound r15APIVQ V.base.base
  obtain ⟨k', N', h'⟩ := r15APS2Sched1 r15APIVQ V.base.base h
  obtain ⟨_, _, k2, N2, hp, _⟩ := r15APS2Pipe_refuse_run r15APIVQ V.base
    (mT := Tree.num 1) (vT := Tree.num 0) h r15APS2Fail_roundOk h'
  exact r15APIVGuard_pass _ r15APIV_ctl_s2_accepted hp

end Gat
end TreeCalculus

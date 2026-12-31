/-
UNCOMPILED N2 push-wave draft (GuardCost review GC1/GC4, IG6). No local
Lean/lake was run; no remote check. Imports ONLY the reviewed,
targeted-compiled `GatAffinePushRecordGuardCost` (and its reviewed closure);
changes no prior byte and no FO body. One new layer.

# The recognizer's weight, and every-tree bounds for the guarded trees

Same frozen program `garProg ++ r15APIVQ` and trees `r15APIVRecognizer`,
`r15APIVGuardPipe`, `r15APIVGuardSolveCheck`.

* Weighted runs of F27–F32 on EVERY argument tree, accepted and rejected, every
  early exit, re-derived with the same case structure as InputGuard and charged
  by the ORIGINAL helper bounds (`r15APRIsNum_run` `≤ 1000·size`,
  `r15APRCmp_run` `≤ 2000·size` of the left argument, `r15APRValid_run`
  `≤ 7000·size`, `r15APRContentLt_run` `≤ 3000·size`, `r15APREq_run`
  `≤ 3000·size` of the left argument): `r15APQCRecDom_run` (`≤ 6000·size R`),
  `r15APQCEntry_run` (`≤ 16000·size st`), `r15APQCSnap_run`
  (`≤ 17000·size snap + 3000·size cnt`), `r15APQCRow_run` (`≤ 5000·size row`),
  `r15APQCIns_run` (`≤ 6000·size ins + 3000·size cnt`), `r15APQCChecks_run`,
  `r15APQCInput_run`: the actual F32 run on every tree `I` has weight
  `≤ r15APQCRecB (Tree.size I) = 20000·size I + 20000`. The parameters `n, m` that
  the checks pass around are bounded by the accessed subtrees of `I` itself.
* `r15APQCRecognizer`: the compiled recognizer tree has, on every `I`, a unique
  EvalC count `N + 18` with `N ≤ r15APQCRecB (size I)` and result
  `gtBool (r15APIVInputT I)` (IG6/GC4). `r15APQC_N32`: every actual F32 run
  weight `N32` (in particular the one carried by GuardCost) is `≤ r15APQCRecB`,
  by `gcEntry_sim` and `EvalC.det`.
* `r15APQCGuard_every`, `r15APQCWrap_every`: for EVERY tree `I`, ONE statement:
  the unique guard count is `≤ r15APQCRecB (size I) + r15APCGGuardC (size I) + 18`
  and the unique wrapper count is `≤ r15APQCRecB (size I) + r15APCGWrapC (size I)`;
  rejected inputs give `leaf`; accepted inputs decode to `x` (`x.WF`, `I =
  x.encode`) and give `leaf` or the decoded instance (guard) / the original
  solver's witness with the original verifier's `tt` on it (wrapper), with
  `G : r15AffineGraph x.n x.m`.
* Controls: the rejected tree `leaf`, and a NON-canonical accepted input with a
  `stem` outcome (one peer, one odd self-loop record, `K = 0`, empty inbox)
  whose actual guard run returns the decoded selection within the bound.

Scope. All totals are UPPER BOUNDS (closed polynomials in the unary node count
`Tree.size I`; the recognizer part is linear, the rest is GuardCost's closed
`r15APCGGuardC`/`r15APCGWrapC`), not count equalities. Counts are EvalC tree-calculus reduction-rule steps; FO weight
`+ 18` at a closed entry; not FO node counts, serialized sizes, copying, space or
physical cost. `K` charged, not checked; no provenance, trace, refusal reason,
authentication or funding claim; GuardCost's `Classical.axiomOfChoice` remains a
dependency of the accepted branch.
-/
import TreeCalculus.GatAffinePushRecordGuardCost

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Weighted runs of F27–F31 on every argument tree -/

theorem r15APQCRecDom_run (Q : List Tree.FO) (V : r15APIVHyp Q) (nT mT : Tree) :
    ∀ R : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork nT mT) R] r15APIVRecDomF
      (gtBool (r15APIVRecDomT nT mT R)) k N ∧ N ≤ 6000 * Tree.size R := by
  have H := V.base.base.base.base
  intro R
  induction R with
  | leaf => exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl (.stem .leaf)))) (by r15apr_bound)
  | stem _ _ => exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl .leaf))) (by r15apr_bound)
  | fork r rest _ ih =>
    cases r with
    | leaf =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl .leaf)))) (by r15apr_bound)
    | stem _ =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl .leaf)))) (by r15apr_bound)
    | fork kT c =>
      obtain ⟨k1, N1, h1, hN1, _⟩ := r15APRCmp_run Q H kT mT
      cases hc : r15APRCmpT kT mT with
      | stem u =>
        rw [hc] at h1
        have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = false := by
          simp [r15APIVRecDomT, hc]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15apr_bound)
      | fork u w =>
        rw [hc] at h1
        have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = false := by
          simp [r15APIVRecDomT, hc]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCF h1 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15apr_bound)
      | leaf =>
        rw [hc] at h1
        obtain ⟨k2, N2, h2, hN2⟩ := r15APRContentLt_run Q V.base nT c
        cases hl : r15APRContentLtT nT c with
        | false =>
          rw [hl] at h2
          have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = false := by
            simp [r15APIVRecDomT, hc, hl]
          rw [hv]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCCL h2 V.base.contentLt (.fork (.var rfl) (.var rfl)) .leaf))))))
            (by r15apr_bound)
        | true =>
          rw [hl] at h2
          obtain ⟨k3, N3, h3, hN3⟩ := ih
          have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) =
              r15APIVRecDomT nT mT rest := by
            simp [r15APIVRecDomT, hc, hl]
          rw [hv]
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCCS h2 V.base.contentLt (.fork (.var rfl) (.var rfl))
                (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) V.recDom h3)))))))
            (by r15apr_bound)

theorem r15APQCRecDomP_run (Q : List Tree.FO) (V : r15APIVHyp Q) (P R : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork P R] r15APIVRecDomF
      (gtBool (r15APIVRecDomPT P R)) k N ∧ N ≤ 6000 * Tree.size R := by
  have hR := r15APRSize_pos R
  cases P with
  | leaf => exact r15APRLe (garCVF rfl (garCVL rfl .leaf)) (by omega)
  | stem _ => exact r15APRLe (garCVF rfl (garCVS rfl .leaf)) (by omega)
  | fork nT mT => exact r15APQCRecDom_run Q V nT mT R

theorem r15APQCEntry_run (Q : List Tree.FO) (V : r15APIVHyp Q) (P iT st : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork P (.fork iT st)] r15APIVEntryF
      (gtBool (r15APIVEntryT P iT st)) k N ∧ N ≤ 16000 * Tree.size st := by
  have H := V.base.base.base.base
  cases st with
  | leaf => exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf))) (by r15apr_bound)
  | stem _ => exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl .leaf))) (by r15apr_bound)
  | fork vT R =>
    obtain ⟨k1, N1, h1, hN1, _⟩ := r15APREq_run Q vT iT
    by_cases he : vT = iT
    · rw [decide_eq_true he] at h1
      obtain ⟨k2, N2, h2, hN2⟩ := r15APRValid_run Q H R .leaf
      cases hv : r15APRValidT .leaf R with
      | false =>
        rw [hv] at h2
        have e : r15APIVEntryT P iT (.fork vT R) = false := by simp [r15APIVEntryT, he, hv]
        rw [e]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
            (garCCL h2 H.valid (.fork .leaf (.var rfl)) .leaf))))) (by r15apr_bound)
      | true =>
        rw [hv] at h2
        obtain ⟨k3, N3, h3, hN3⟩ := r15APQCRecDomP_run Q V P R
        have e : r15APIVEntryT P iT (.fork vT R) = r15APIVRecDomPT P R := by
          simp [r15APIVEntryT, he, hv]
        rw [e]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.valid (.fork .leaf (.var rfl))
              (.call (.fork (.var rfl) (.var rfl)) V.recDom h3)))))) (by r15apr_bound)
    · rw [decide_eq_false he] at h1
      have e : r15APIVEntryT P iT (.fork vT R) = false := by simp [r15APIVEntryT, he]
      rw [e]
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
        (garCCL h1 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl)) .leaf)))) (by r15apr_bound)

theorem r15APQCSnap_run (Q : List Tree.FO) (V : r15APIVHyp Q) (P : Tree) :
    ∀ cnt iT snap : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork P iT) (.fork cnt snap)] r15APIVSnapF
      (gtBool (r15APIVSnapT P iT cnt snap)) k N ∧
      N ≤ 17000 * Tree.size snap + 3000 * Tree.size cnt := by
  intro cnt
  induction cnt with
  | leaf =>
    intro iT snap
    cases snap with
    | leaf => exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVL rfl (garCVL rfl (.stem .leaf)))))) (by r15apr_bound)
    | stem _ => exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVL rfl (garCVS rfl .leaf))))) (by r15apr_bound)
    | fork _ _ => exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVL rfl (garCVF rfl .leaf))))) (by r15apr_bound)
  | fork _ _ _ _ =>
    intro iT snap
    exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl .leaf)))) (by r15apr_bound)
  | stem c' ih =>
    intro iT snap
    cases snap with
    | leaf => exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVS rfl (garCVL rfl .leaf))))) (by r15apr_bound)
    | stem _ => exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
        (garCVS rfl (garCVS rfl .leaf))))) (by r15apr_bound)
    | fork st rest =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APQCEntry_run Q V P iT st
      cases he : r15APIVEntryT P iT st with
      | false =>
        rw [he] at h1
        have e : r15APIVSnapT P iT (.stem c') (.fork st rest) = false := by
          simp [r15APIVSnapT, he]
        rw [e]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCL h1 V.entry (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) .leaf))))))
          (by r15apr_bound)
      | true =>
        rw [he] at h1
        obtain ⟨k2, N2, h2, hN2⟩ := ih (.stem iT) rest
        have e : r15APIVSnapT P iT (.stem c') (.fork st rest) =
            r15APIVSnapT P (.stem iT) c' rest := by
          simp [r15APIVSnapT, he]
        rw [e]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCS h1 V.entry (.fork (.var rfl) (.fork (.var rfl) (.var rfl)))
            (.call (.fork (.fork (.var rfl) (.stem (.var rfl))) (.fork (.var rfl) (.var rfl)))
              V.snap h2)))))))
          (by r15apr_bound)

theorem r15APQCRow_run (Q : List Tree.FO) (V : r15APIVHyp Q) (nT : Tree) :
    ∀ row : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork nT row] r15APIVRowF
      (gtBool (r15APIVRowT nT row)) k N ∧ N ≤ 5000 * Tree.size row := by
  have H := V.base.base.base.base
  intro row
  induction row with
  | leaf => exact r15APRLe (garCVF rfl (garCVL rfl (.stem .leaf))) (by r15apr_bound)
  | stem _ _ => exact r15APRLe (garCVF rfl (garCVS rfl .leaf)) (by r15apr_bound)
  | fork w rest _ ih =>
    obtain ⟨k1, N1, h1, hN1⟩ := r15APRIsNum_run Q H w
    cases hn : r15APRIsNumT w with
    | false =>
      rw [hn] at h1
      have e : r15APIVRowT nT (.fork w rest) = false := by simp [r15APIVRowT, hn]
      rw [e]
      exact r15APRLe (garCVF rfl (garCVF rfl (garCCL h1 H.isNum (.var rfl) .leaf)))
        (by r15apr_bound)
    | true =>
      rw [hn] at h1
      obtain ⟨k2, N2, h2, hN2, _⟩ := r15APRCmp_run Q H w nT
      cases hc : r15APRCmpT w nT with
      | leaf =>
        rw [hc] at h2
        obtain ⟨k3, N3, h3, hN3⟩ := ih
        have e : r15APIVRowT nT (.fork w rest) = r15APIVRowT nT rest := by
          simp [r15APIVRowT, hn, hc]
        rw [e]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
          (garCCL h2 H.cmp (.fork (.var rfl) (.var rfl))
            (.call (.fork (.var rfl) (.var rfl)) V.row h3))))) (by r15apr_bound)
      | stem u =>
        rw [hc] at h2
        have e : r15APIVRowT nT (.fork w rest) = false := by simp [r15APIVRowT, hn, hc]
        rw [e]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
          (garCCS h2 H.cmp (.fork (.var rfl) (.var rfl)) .leaf)))) (by r15apr_bound)
      | fork u u' =>
        rw [hc] at h2
        have e : r15APIVRowT nT (.fork w rest) = false := by simp [r15APIVRowT, hn, hc]
        rw [e]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCCS h1 H.isNum (.var rfl)
          (garCCF h2 H.cmp (.fork (.var rfl) (.var rfl)) .leaf)))) (by r15apr_bound)

theorem r15APQCIns_run (Q : List Tree.FO) (V : r15APIVHyp Q) (nT : Tree) :
    ∀ cnt ins : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork nT (.fork cnt ins)] r15APIVInsF
      (gtBool (r15APIVInsT nT cnt ins)) k N ∧
      N ≤ 6000 * Tree.size ins + 3000 * Tree.size cnt := by
  intro cnt
  induction cnt with
  | leaf =>
    intro ins
    cases ins with
    | leaf =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl (garCVL rfl (.stem .leaf)))))
        (by r15apr_bound)
    | stem _ =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl (garCVS rfl .leaf))))
        (by r15apr_bound)
    | fork _ _ =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl (garCVF rfl .leaf))))
        (by r15apr_bound)
  | fork _ _ _ _ =>
    intro ins
    exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl .leaf))) (by r15apr_bound)
  | stem c' ih =>
    intro ins
    cases ins with
    | leaf =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVL rfl .leaf))))
        (by r15apr_bound)
    | stem _ =>
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVS rfl .leaf))))
        (by r15apr_bound)
    | fork row rest =>
      obtain ⟨k1, N1, h1, hN1⟩ := r15APQCRow_run Q V nT row
      cases hr : r15APIVRowT nT row with
      | false =>
        rw [hr] at h1
        have e : r15APIVInsT nT (.stem c') (.fork row rest) = false := by
          simp [r15APIVInsT, hr]
        rw [e]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCL h1 V.row (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15apr_bound)
      | true =>
        rw [hr] at h1
        obtain ⟨k2, N2, h2, hN2⟩ := ih rest
        have e : r15APIVInsT nT (.stem c') (.fork row rest) = r15APIVInsT nT c' rest := by
          simp [r15APIVInsT, hr]
        rw [e]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl (garCVF rfl
          (garCCS h1 V.row (.fork (.var rfl) (.var rfl))
            (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) V.ins h2))))))
          (by r15apr_bound)

/-! ## The checks and the recognizer F32 on every tree -/

/-- The weight bound of the checks, by the sizes of the accessed subtrees. -/
def r15APQCChecksB (nT mT vT kT snap ins : Tree) : Nat :=
  8000 * Tree.size nT + 1000 * Tree.size mT + 3000 * Tree.size vT + 1000 * Tree.size kT +
    17000 * Tree.size snap + 6000 * Tree.size ins + 10000

theorem r15APQCChecks_run (Q : List Tree.FO) (V : r15APIVHyp Q)
    (nT mT vT kT snap ins : Tree) (rest : List Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      (ins :: snap :: .fork snap ins :: kT :: vT :: mT :: .fork mT vT :: nT :: rest)
      r15APIVChecksE (gtBool (r15APIVChecks nT mT vT kT snap ins)) k N ∧
      N ≤ r15APQCChecksB nT mT vT kT snap ins := by
  have H := V.base.base.base.base
  have eB : r15APQCChecksB nT mT vT kT snap ins =
      8000 * Tree.size nT + 1000 * Tree.size mT + 3000 * Tree.size vT + 1000 * Tree.size kT +
        17000 * Tree.size snap + 6000 * Tree.size ins + 10000 := rfl
  obtain ⟨k1, N1, h1, hN1⟩ := r15APRIsNum_run Q H nT
  cases e1 : r15APRIsNumT nT with
  | false =>
    rw [e1] at h1
    have e : r15APIVChecks nT mT vT kT snap ins = false := by simp [r15APIVChecks, e1]
    rw [e]
    exact r15APRLe (garCCL h1 H.isNum (.var rfl) .leaf) (by omega)
  | true =>
    rw [e1] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APRIsNum_run Q H mT
    cases e2 : r15APRIsNumT mT with
    | false =>
      rw [e2] at h2
      have e : r15APIVChecks nT mT vT kT snap ins = false := by simp [r15APIVChecks, e1, e2]
      rw [e]
      exact r15APRLe (garCCS h1 H.isNum (.var rfl) (garCCL h2 H.isNum (.var rfl) .leaf))
        (by omega)
    | true =>
      rw [e2] at h2
      obtain ⟨k3, N3, h3, hN3⟩ := r15APRIsNum_run Q H vT
      cases e3 : r15APRIsNumT vT with
      | false =>
        rw [e3] at h3
        have e : r15APIVChecks nT mT vT kT snap ins = false := by
          simp [r15APIVChecks, e1, e2, e3]
        rw [e]
        exact r15APRLe (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
          (garCCL h3 H.isNum (.var rfl) .leaf))) (by omega)
      | true =>
        rw [e3] at h3
        obtain ⟨k4, N4, h4, hN4, _⟩ := r15APRCmp_run Q H vT nT
        cases e4 : r15APRCmpT vT nT with
        | stem u =>
          rw [e4] at h4
          have e : r15APIVChecks nT mT vT kT snap ins = false := by
            simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4]
          rw [e]
          exact r15APRLe (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
            (garCCS h3 H.isNum (.var rfl) (garCCS h4 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))
            (by omega)
        | fork u u' =>
          rw [e4] at h4
          have e : r15APIVChecks nT mT vT kT snap ins = false := by
            simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4]
          rw [e]
          exact r15APRLe (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
            (garCCS h3 H.isNum (.var rfl) (garCCF h4 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))
            (by omega)
        | leaf =>
          rw [e4] at h4
          obtain ⟨k5, N5, h5, hN5⟩ := r15APRIsNum_run Q H kT
          cases e5 : r15APRIsNumT kT with
          | false =>
            rw [e5] at h5
            have e : r15APIVChecks nT mT vT kT snap ins = false := by
              simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4, e5]
            rw [e]
            exact r15APRLe (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
              (garCCS h3 H.isNum (.var rfl) (garCCL h4 H.cmp (.fork (.var rfl) (.var rfl))
                (garCCL h5 H.isNum (.var rfl) .leaf))))) (by omega)
          | true =>
            rw [e5] at h5
            obtain ⟨k6, N6, h6, hN6⟩ := r15APQCSnap_run Q V (.fork nT mT) nT .leaf snap
            cases e6 : r15APIVSnapT (.fork nT mT) .leaf nT snap with
            | false =>
              rw [e6] at h6
              have e : r15APIVChecks nT mT vT kT snap ins = false := by
                simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4, e5, e6]
              rw [e]
              exact r15APRLe (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
                (garCCS h3 H.isNum (.var rfl) (garCCL h4 H.cmp (.fork (.var rfl) (.var rfl))
                  (garCCS h5 H.isNum (.var rfl)
                    (garCCL h6 V.snap (.fork (.fork (.fork (.var rfl) (.var rfl)) .leaf)
                      (.fork (.var rfl) (.var rfl))) .leaf)))))) (by omega)
            | true =>
              rw [e6] at h6
              obtain ⟨k7, N7, h7, hN7⟩ := r15APQCIns_run Q V nT nT ins
              have e : r15APIVChecks nT mT vT kT snap ins = r15APIVInsT nT nT ins := by
                simp [r15APIVChecks, r15APIVLtB, e1, e2, e3, e4, e5, e6]
              rw [e]
              exact r15APRLe (garCCS h1 H.isNum (.var rfl) (garCCS h2 H.isNum (.var rfl)
                (garCCS h3 H.isNum (.var rfl) (garCCL h4 H.cmp (.fork (.var rfl) (.var rfl))
                  (garCCS h5 H.isNum (.var rfl)
                    (garCCS h6 V.snap (.fork (.fork (.fork (.var rfl) (.var rfl)) .leaf)
                      (.fork (.var rfl) (.var rfl)))
                      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) V.ins h7)))))))
                (by omega)

/-- The closed linear bound of the recognizer. -/
def r15APQCRecB (s : Nat) : Nat := 20000 * s + 20000

/-- **The recognizer F32 on every tree** (accepted or rejected, every early
exit): weight `≤ 20000·size I + 20000`. -/
theorem r15APQCInput_run (Q : List Tree.FO) (V : r15APIVHyp Q) (I : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [I] r15APIVInputF (gtBool (r15APIVInputT I)) k N ∧
      N ≤ r15APQCRecB (Tree.size I) := by
  have eR : r15APQCRecB (Tree.size I) = 20000 * Tree.size I + 20000 := rfl
  rw [eR]
  cases I with
  | leaf => exact r15APRLe (garCVL rfl .leaf) (by r15apr_bound)
  | stem _ => exact r15APRLe (garCVS rfl .leaf) (by r15apr_bound)
  | fork A B =>
    cases A with
    | leaf => exact r15APRLe (garCVF rfl (garCVL rfl .leaf)) (by r15apr_bound)
    | stem _ => exact r15APRLe (garCVF rfl (garCVS rfl .leaf)) (by r15apr_bound)
    | fork nT X =>
      cases X with
      | leaf => exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl .leaf))) (by r15apr_bound)
      | stem _ => exact r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl .leaf))) (by r15apr_bound)
      | fork mT vT =>
        cases B with
        | leaf =>
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl .leaf))))
            (by r15apr_bound)
        | stem _ =>
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl .leaf))))
            (by r15apr_bound)
        | fork kT C =>
          cases C with
          | leaf => exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCVL rfl .leaf))))) (by r15apr_bound)
          | stem _ => exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
              (garCVS rfl .leaf))))) (by r15apr_bound)
          | fork snap ins =>
            obtain ⟨k, N, h, hN⟩ := r15APQCChecks_run Q V nT mT vT kT snap ins
              [.fork kT (.fork snap ins), .fork nT (.fork mT vT),
                .fork (.fork nT (.fork mT vT)) (.fork kT (.fork snap ins))]
            have eB : r15APQCChecksB nT mT vT kT snap ins =
                8000 * Tree.size nT + 1000 * Tree.size mT + 3000 * Tree.size vT +
                  1000 * Tree.size kT + 17000 * Tree.size snap + 6000 * Tree.size ins + 10000 := rfl
            have eS : Tree.size (.fork (.fork nT (.fork mT vT)) (.fork kT (.fork snap ins))) =
                (Tree.size nT + (Tree.size mT + Tree.size vT + 1) + 1) +
                  (Tree.size kT + (Tree.size snap + Tree.size ins + 1) + 1) + 1 := rfl
            exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl h)))))
              (by omega)

/-! ## The recognizer tree, and the identification of every F32 weight -/

/-- **The compiled recognizer on every tree**: unique count `N + 18`,
`N ≤ r15APQCRecB (size I)`, result `gtBool (r15APIVInputT I)`. -/
theorem r15APQCRecognizer (I : Tree) :
    ∃ N, Tree.EvalC r15APIVRecognizer I (gtBool (r15APIVInputT I)) (N + 18) ∧
      N ≤ r15APQCRecB (Tree.size I) ∧
      ∀ {r : Tree} {c : Nat}, Tree.EvalC r15APIVRecognizer I r c →
        r = gtBool (r15APIVInputT I) ∧ c = N + 18 := by
  have V := r15APIVQ_hyp'
  obtain ⟨k, N, h, hN⟩ := r15APQCInput_run r15APIVQ V I
  have hR : Tree.EvalC r15APIVRecognizer I (gtBool (r15APIVInputT I)) (N + 18) :=
    gcEntry_sim V.input h
  exact ⟨N, hR, hN, fun h' => h'.det hR⟩

/-- Every actual F32 weight on `I` is bounded (EvalC determinism). -/
theorem r15APQC_N32 (I : Tree) {b : Bool} {k N32 : Nat}
    (h : Tree.gcRunC (garProg ++ r15APIVQ) [I] r15APIVInputF (gtBool b) k N32) :
    N32 ≤ r15APQCRecB (Tree.size I) := by
  have V := r15APIVQ_hyp'
  have hR : Tree.EvalC r15APIVRecognizer I (gtBool b) (N32 + 18) := gcEntry_sim V.input h
  obtain ⟨N, _, hN, hu⟩ := r15APQCRecognizer I
  have hc := (hu hR).2
  omega

/-! ## Every tree: the guard and the guarded wrapper -/

/-- **The guard on every tree**, one statement: unique count
`≤ r15APQCRecB (size I) + r15APCGGuardC (size I) + 18`; `leaf` on rejection;
on acceptance the decoded input and `leaf` or the decoded instance. -/
theorem r15APQCGuard_every (I : Tree) :
    ∃ (r : Tree) (c : Nat), Tree.EvalC r15APIVGuardPipe I r c ∧
      c ≤ r15APQCRecB (Tree.size I) + r15APCGGuardC (Tree.size I) + 18 ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe I r' c' → r' = r ∧ c' = c) ∧
      (r15APIVInputT I = false → r = .leaf) ∧
      (r15APIVInputT I = true → ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧
        (r = .leaf ∨ ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
          r = .stem (r15APInstance G b))) := by
  cases hI : r15APIVInputT I with
  | false =>
    obtain ⟨N32, M, ⟨k, h32⟩, hM, hG, hu⟩ := r15APCGGuard_rejected I hI
    have hb := r15APQC_N32 I h32
    have eG : r15APCGGuardC (Tree.size I) = r15APCGPipeC (Tree.size I) (Tree.size I)
        (Tree.size I) (Tree.size I) + 1000 := rfl
    exact ⟨.leaf, M + 18, hG, by omega, hu, fun _ => rfl,
      fun h => absurd h Bool.false_ne_true⟩
  | true =>
    obtain ⟨x, hx, hIx, r, N32, M, ⟨k, h32⟩, _, hM', hG, hu, hcls⟩ := r15APCGGuard_accepted I hI
    have hb := r15APQC_N32 I h32
    exact ⟨r, M + 18, hG, by omega, hu, fun h => absurd h.symm Bool.false_ne_true,
      fun _ => ⟨x, hx, hIx, hcls⟩⟩

/-- **The guarded wrapper on every tree**, one statement: unique count
`≤ r15APQCRecB (size I) + r15APCGWrapC (size I)`; `leaf` on rejection; on
acceptance the decoded input and `leaf` or the original solver's witness with
the original verifier's acceptance on the decoded instance. -/
theorem r15APQCWrap_every (I : Tree) :
    ∃ (r : Tree) (c : Nat), Tree.EvalC r15APIVGuardSolveCheck I r c ∧
      c ≤ r15APQCRecB (Tree.size I) + r15APCGWrapC (Tree.size I) ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' → r' = r ∧ c' = c) ∧
      (r15APIVInputT I = false → r = .leaf) ∧
      (r15APIVInputT I = true → ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧
        (r = .leaf ∨ ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
          r = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)))
            Tree.tt)) := by
  have eW : r15APCGWrapC (Tree.size I) = r15APCGGuardC (Tree.size I) +
      r15APSTSolveB (Tree.size I) (Tree.size I) + r15APPCVerC (Tree.size I) (Tree.size I) +
        2000 := rfl
  cases hI : r15APIVInputT I with
  | false =>
    obtain ⟨N32, c, ⟨k, h32⟩, hc, hT, hu⟩ := r15APCGGuardSolveCheck_rejected I hI
    have hb := r15APQC_N32 I h32
    exact ⟨.leaf, c, hT, by omega, hu, fun _ => rfl, fun h => absurd h Bool.false_ne_true⟩
  | true =>
    obtain ⟨x, hx, hIx, N32, ⟨k, h32⟩, hcase⟩ := r15APCGGuardSolveCheck_accepted I hI
    have hb := r15APQC_N32 I h32
    rcases hcase with ⟨c, hT, _, hc, hu⟩ | ⟨G, b, c, hT, _, hc, hu⟩
    · exact ⟨.leaf, c, hT, by omega, hu, fun h => absurd h.symm Bool.false_ne_true,
        fun _ => ⟨x, hx, hIx, Or.inl rfl⟩⟩
    · exact ⟨_, c, hT, by omega, hu, fun h => absurd h.symm Bool.false_ne_true,
        fun _ => ⟨x, hx, hIx, Or.inr ⟨G, b, rfl⟩⟩⟩

/-! ## Controls -/

/-- Rejected control: the tree `leaf` is refused by the guard within the bound. -/
theorem r15APQC_ctl_reject :
    ∃ c, Tree.EvalC r15APIVGuardPipe .leaf .leaf c ∧
      c ≤ r15APQCRecB (Tree.size Tree.leaf) + r15APCGGuardC (Tree.size Tree.leaf) + 18 := by
  obtain ⟨r, c, hc, hb, _, hrej, _⟩ := r15APQCGuard_every .leaf
  have hr : r = .leaf := hrej rfl
  subst hr
  exact ⟨c, hc, hb⟩

def r15APQCLoopRec : r15APRRec := ⟨0, 0, 0, true⟩

/-- A NON-canonical accepted input: one peer holding one odd self-loop record,
`K = 0` (the tree `leaf`), an empty inbox, selection for peer `0`, `n = m = 1`. -/
def r15APQCLoopInput : Tree :=
  .fork (.fork (Tree.num 1) (.fork (Tree.num 1) (Tree.num 0)))
    (.fork .leaf (.fork (r15APRTList [r15APRState 0 [r15APQCLoopRec]])
      (r15APRTList [r15APRTList []])))

theorem r15APQC_ctl_loop_accepted : r15APIVInputT r15APQCLoopInput = true := by decide

theorem r15APQC_ctl_loop_select :
    r15APRSelectSpec 1 1 0 [r15APRState 0 [r15APQCLoopRec]] .leaf =
      .stem (.fork (Tree.num 1) (r15APRStripT (r15APRList [r15APQCLoopRec]))) := by decide

/-- Success control: the actual guard run on the self-loop input returns the
decoded selection, within the every-tree bound. -/
theorem r15APQC_ctl_loop_guard :
    ∃ c, Tree.EvalC r15APIVGuardPipe r15APQCLoopInput
        (.stem (.fork (Tree.num 1) (r15APRStripT (r15APRList [r15APQCLoopRec])))) c ∧
      c ≤ r15APQCRecB (Tree.size r15APQCLoopInput) +
        r15APCGGuardC (Tree.size r15APQCLoopInput) + 18 := by
  have V := r15APIVQ_hyp'
  obtain ⟨k1, N1, h1, _⟩ := r15APRSched_zero r15APIVQ
    (r15APRTList [r15APRState 0 [r15APQCLoopRec]]) (r15APRTList [r15APRTList []])
  obtain ⟨k2, N2, h2, _⟩ := r15APRSelect_run r15APIVQ V.base 1 1 0
    [r15APRState 0 [r15APQCLoopRec]] .leaf
  rw [r15APQC_ctl_loop_select] at h2
  obtain ⟨k, N, h, _⟩ := r15APRPipe_comp r15APIVQ V.base h1 h2
  obtain ⟨M, hG, _⟩ := r15APIVGuard_pass r15APQCLoopInput r15APQC_ctl_loop_accepted h
  obtain ⟨r, c, _, hb, hu, _, _⟩ := r15APQCGuard_every r15APQCLoopInput
  obtain ⟨_, hcM⟩ := hu hG
  exact ⟨M + 18, hG, Nat.le_trans (Nat.le_of_eq hcM) hb⟩

end Gat
end TreeCalculus

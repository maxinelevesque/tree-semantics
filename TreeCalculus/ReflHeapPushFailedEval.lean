/-
# Failure refinement through actual recursive calls

Failure means an elementary path to the machine's explicit failed control.
The endpoint retains the runtime and continuation stack reached BEFORE the
failure. It does not invent a source state after Option.none, unwind pending
frames, or erase allocation spent by successful prefixes.

Not proved here: a polynomial bound for arbitrary failed programs, or physical
host runtime.
-/
import TreeCalculus.ReflHeapPushFailedPrepare

namespace TreeCalculus
namespace Tree

/-- A witnessed finite failure, rather than an assumed adequacy field. -/
def rhpRRejects (c : rhpRCfg) : Prop :=
  ∃ D k, rhpRPath c ⟨D, .failed, k⟩

theorem rhpRRejects_after {c d : rhpRCfg} (h : rhpRPath c d)
    (g : rhpRRejects d) : rhpRRejects c := by
  obtain ⟨D, k, hg⟩ := g
  exact ⟨D, k, rhpRPath_trans h hg⟩

theorem rhpRRejects_terminal {D E : rhpRuntime} {f : rhpCall}
    (h : rhpEPath ⟨D, .call f⟩ ⟨E, .invalid⟩) (k : rhpRStack) :
    rhpRRejects ⟨D, .start f, k⟩ := by
  obtain ⟨t, a, ht⟩ := h
  have h0 : rhpRStep ⟨D, .start f, k⟩ 0 ⟨D, .terminal (.call f) f, k⟩ :=
    .control (by rfl)
  have h1 : rhpRStep ⟨E, .terminal .invalid f, k⟩ 0 ⟨E, .failed, k⟩ :=
    .control (by rfl)
  exact ⟨E, k, t + 2, a,
    by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_zero, Nat.zero_add] using
      rhpRExec.cons h0 (rhpRExec_trans (rhpRExec_terminal ht f k) (rhpRExec_one h1))⟩

/-- Preparation can fail at exactly these raw descriptor reads. Full-key
memo lookup and frame setup themselves always return a source state. -/
theorem rhpPrepare_none_classify {S : r15HeapMachine} {p : Pos} {a b : Nat}
    (h : r15HeapPrepareM p a b S = none) :
    r15HeapLookup S.store a = none ∨ r15HeapLookup S.store b = none ∨
      ∃ u v, r15HeapLookup S.store a = some (.fork u v) ∧
        r15HeapLookup S.store u = none := by
  cases ha : r15HeapLookup S.store a with
  | none => exact Or.inl rfl
  | some ca =>
    cases hb : r15HeapLookup S.store b with
    | none => exact Or.inr (Or.inl rfl)
    | some cb =>
      cases ca with
      | leaf =>
        exfalso
        unfold r15HeapLookup at ha hb
        cases p <;> cases hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 <;>
          simp only [r15HeapPrepareM, r15HeapKRootM, r15HeapConsultM,
            r15HeapPushM, r15HeapReadM, r15HeapMemoM, r15HeapPay, r15HeapCharge,
            r15HeapFixture_bind_result, r15HeapFixture_pure, ha, hb, hm,
            Option.bind_some] at h <;> cases h
      | stem u =>
        exfalso
        unfold r15HeapLookup at ha hb
        cases p <;> cases hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 <;>
          simp only [r15HeapPrepareM, r15HeapKRootM, r15HeapConsultM,
            r15HeapPushM, r15HeapReadM, r15HeapMemoM, r15HeapPay, r15HeapCharge,
            r15HeapFixture_bind_result, r15HeapFixture_pure, ha, hb, hm,
            Option.bind_some] at h <;> cases h
      | fork u v =>
        cases hu : r15HeapLookup S.store u with
        | none => exact Or.inr (Or.inr ⟨u, v, rfl, hu⟩)
        | some head =>
          exfalso
          unfold r15HeapLookup at ha hb hu
          cases head <;> cases p <;> cases hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 <;>
            simp only [r15HeapPrepareM, r15HeapKRootM, r15HeapConsultM,
              r15HeapPushM, r15HeapReadM, r15HeapMemoM, r15HeapPay, r15HeapCharge,
              r15HeapFixture_bind_result, r15HeapFixture_pure, ha, hb, hu, hm,
              Option.bind_some] at h <;> cases h

theorem rhpPrepare_failed_path {S : r15HeapMachine} {fuel : Nat} {p : Pos} {a b : Nat}
    (h : r15HeapPrepareM p a b S = none) (k : rhpRStack) :
    rhpRRejects ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩ := by
  rcases rhpPrepare_none_classify h with ha | hb | ⟨u, v, ha, hu⟩
  · obtain ⟨t, alloc, hp, _⟩ := rhpFull_bad_function S fuel p a b ha k
    exact ⟨rhpRuntimeOf S, k, t, alloc, hp⟩
  · cases ha : r15HeapLookup S.store a with
    | none =>
      obtain ⟨t, alloc, hp, _⟩ := rhpFull_bad_function S fuel p a b ha k
      exact ⟨rhpRuntimeOf S, k, t, alloc, hp⟩
    | some ca =>
      obtain ⟨t, alloc, _, hp, _⟩ := rhpFull_bad_argument S fuel p a b ca ha hb k
      exact ⟨rhpRuntimeOf S, k, t, alloc, hp⟩
  · cases hb : r15HeapLookup S.store b with
    | none =>
      obtain ⟨t, alloc, _, hp, _⟩ := rhpFull_bad_argument S fuel p a b (.fork u v) ha hb k
      exact ⟨rhpRuntimeOf S, k, t, alloc, hp⟩
    | some cb =>
      obtain ⟨t, alloc, _, hp, _⟩ := rhpFull_bad_K_head S fuel p a b u v cb ha hb hu k
      exact ⟨rhpRuntimeOf S, k, t, alloc, hp⟩

/-- A malformed computed S result rejects after its actual descriptor
inspection, including a second failed scan when its fork head is invalid. -/
theorem rhpRSInspect_failed_runs (S : r15HeapMachine) (f : rhpCall) (y xz : Nat)
    (hK : r15HeapKRoot S.store xz = none) (k : rhpRStack) :
    rhpRRuns ⟨rhpRuntimeOf S, .returning (rhpUnaryOf xz), .sLeft f (rhpUnaryOf y) :: k⟩
      ⟨rhpRuntimeOf S, .failed, k⟩ (rhpSInspectBudget S.store xz) := by
  let D := rhpRuntimeOf S
  let resume := rhpRResume.sInspect f (rhpUnaryOf y) (rhpUnaryOf xz)
  have h0 : (rhpRControl
      ⟨D, .returning (rhpUnaryOf xz), .sLeft f (rhpUnaryOf y) :: k⟩).map
      (fun q => (q.1.val, q.2)) = some (0,
        ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf xz) []) resume, k⟩) := rfl
  cases ha : r15HeapLookup S.store xz with
  | none =>
    have hread : (r15HeapRead S.store xz).1 = none := ha
    have hp := rhpRRuns_primitive
      (by simpa only [hread, Option.map_none] using rhpRead_runs S.store xz []) D resume k
    have hc : (rhpRControl
        ⟨D, .primitive (.ret (.read none) []) resume, k⟩).map
        (fun q => (q.1.val, q.2)) = some (0, ⟨D, .failed, k⟩) := rfl
    apply rhpRRuns_mono (rhpRRuns_trans (rhpRRuns_trans (rhpRRuns_control h0) hp)
      (rhpRRuns_control hc))
    simp only [rhpSInspectBudget, ha]; omega
  | some c =>
    cases c with
    | leaf => simp [r15HeapKRoot, ha] at hK
    | stem u => simp [r15HeapKRoot, ha] at hK
    | fork u v =>
      have hread : (r15HeapRead S.store xz).1 = some (.fork u v) := ha
      have hp := rhpRRuns_primitive
        (by simpa only [hread, Option.map_some] using rhpRead_runs S.store xz []) D resume k
      let next := rhpRResume.sInspectLeft f (rhpUnaryOf y) (rhpUnaryOf xz) (rhpUnaryOf v)
      have h1 : (rhpRControl
          ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork u v)))) []) resume, k⟩).map
          (fun q => (q.1.val, q.2)) = some (0,
            ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf u) []) next, k⟩) := rfl
      cases hu : r15HeapLookup S.store u with
      | some head => cases head <;> simp [r15HeapKRoot, ha, hu] at hK
      | none =>
        have hreadU : (r15HeapRead S.store u).1 = none := hu
        have hU := rhpRRuns_primitive
          (by simpa only [hreadU, Option.map_none] using rhpRead_runs S.store u []) D next k
        have hc : (rhpRControl
            ⟨D, .primitive (.ret (.read none) []) next, k⟩).map
            (fun q => (q.1.val, q.2)) = some (0, ⟨D, .failed, k⟩) := rfl
        have hs := rhpRRuns_trans (rhpRRuns_trans (rhpRRuns_trans
          (rhpRRuns_trans (rhpRRuns_control h0) hp) (rhpRRuns_control h1)) hU)
          (rhpRRuns_control hc)
        apply rhpRRuns_mono hs
        have hb : rhpSInspectBudget S.store xz =
            (r15HeapRead S.store xz).2 + (r15HeapRead S.store u).2 + 3 := by
          simp only [rhpSInspectBudget, ha, Nat.add_assoc]
        rw [hb]; omega

theorem rhpKRootM_none_raw {S : r15HeapMachine} {a : Nat}
    (h : r15HeapKRootM a S = none) : r15HeapKRoot S.store a = none := by
  cases hk : r15HeapKRoot S.store a with
  | none => rfl
  | some q =>
    obtain ⟨T, hT⟩ := r15HeapKRootM_exists hk
    rw [hT] at h
    cases h

theorem rhpInternM_none_raw {S : r15HeapMachine} {c : r15HeapCell}
    (h : r15HeapInternM c S = none) : r15HeapIntern S.store c = none := by
  unfold r15HeapInternM at h
  cases hi : r15HeapIntern S.store c with
  | none => rfl
  | some q => rw [hi] at h; cases h

/-- Failed constructor validation still executes preparation, the entire
ordered memo miss and the actual intern validation microsteps. -/
theorem rhpTerminal_failed_path (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b : Nat) (c d : r15HeapCell) (ht : rhpTerminal c)
    (ha : r15HeapLookup S.store a = some c) (hb : r15HeapLookup S.store b = some d)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none)
    (hi : r15HeapIntern S.store (rhpResultCell c b) = none) (k : rhpRStack) :
    rhpRRejects ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩ := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf fuel p a b
  have hprep := rhpEPath_ofRuns (rhpPrepare_constructor_runs S fuel p a b c d ht ha hb)
  have hmem := rhpEPath_ofRuns (rhpERuns_primitive
    (by simpa only [hm, Option.map_none] using rhpMemo_runs S.memo ⟨a, b⟩ [])
      D (.consulted f (rhpCellOf c)))
  have hpre := rhpEPath_trans hprep hmem
  have hfinish (h : rhpEPath
      ⟨D, .primitive (.ret (.address none) []) (.consulted f (rhpCellOf c))⟩
      ⟨D, .primitive (.intern D.store D.capacity (rhpCellOf (rhpResultCell c b)) [])
        (.interned f)⟩) : rhpRRejects ⟨D, .start (rhpCallOf (fuel + 1) p a b), k⟩ := by
    have hiPath := rhpEPath_ofRuns (rhpERuns_primitive
      (by simpa only [hi, Option.map_none] using rhpIntern_runs S.store (rhpResultCell c b) [])
        D (.interned f))
    have hc : rhpEControl
        ⟨D, .primitive (.ret (.intern none) []) (.interned f)⟩ = some (0, ⟨D, .invalid⟩) := rfl
    exact rhpRRejects_terminal
      (rhpEPath_trans (rhpEPath_trans (rhpEPath_trans hpre h) hiPath) (rhpEPath_control hc)) k
  apply hfinish
  rcases ht with rfl | ⟨u, rfl⟩
  · exact rhpEPath_control (a := 2) rfl
  · exact rhpEPath_control (a := 3) rfl

/-- Every source None has a real finite failed execution. The induction is
on the source fuel and uses its actual smaller-fuel calls; successful earlier
children are simulated with their exact grown heap, memo and counter. No
failure resource, restoration state or evaluator adequacy is a premise. -/
theorem rhpFull_none_simulates (fuel : Nat) :
    ∀ p S a b, r15HeapEval fuel p a b S = none → ∀ k,
      rhpRRejects ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), k⟩ := by
  induction fuel with
  | zero =>
    intro p S a b _ k
    exact ⟨rhpRuntimeOf S, k, 3, 0, rhpFull_zero (rhpRuntimeOf S) p a b k⟩
  | succ fuel ih =>
    intro p S a b h k
    cases hp : r15HeapPrepareM p a b S with
    | none => exact rhpPrepare_failed_path hp k
    | some pair =>
      rcases pair with ⟨request, U⟩
      cases request with
      | answer r =>
        simp only [r15HeapEval, r15HeapFixture_bind_result, hp, Option.bind_some,
          r15HeapReturnM, r15HeapPay, r15HeapFixture_pure] at h
        cases h
      | dispatch ca cb =>
        obtain ⟨hsU, ha, hb, hm, lit, hk, hguard⟩ := rhpPrepare_dispatch_raw hp
        have hbody : r15HeapBodyM (r15HeapEval fuel) ca cb b U = none := by
          cases hbd : r15HeapBodyM (r15HeapEval fuel) ca cb b U with
          | none => rfl
          | some pair =>
            rcases pair with ⟨⟨r, dispatch⟩, V⟩
            simp only [r15HeapEval, r15HeapFixture_bind_result, hp, hbd,
              Option.bind_some, r15HeapRecordM, r15HeapReturnM, r15HeapPay,
              r15HeapFixture_pure] at h
            cases h
        cases ca with
        | leaf =>
          have hi : r15HeapInternM (.stem b) U = none := by
            cases he : r15HeapInternM (.stem b) U with
            | none => rfl
            | some pair =>
              rcases pair with ⟨r, V⟩
              simp only [r15HeapBodyM, r15HeapFixture_bind_result, he,
                Option.bind_some, r15HeapFixture_pure] at hbody
              cases hbody
          have hi' : r15HeapIntern S.store (rhpResultCell .leaf b) = none := by
            simpa only [hsU.1, rhpResultCell] using rhpInternM_none_raw hi
          exact rhpTerminal_failed_path S fuel p a b .leaf cb (Or.inl rfl) ha hb hm hi' k
        | stem u =>
          have hi : r15HeapInternM (.fork u b) U = none := by
            cases he : r15HeapInternM (.fork u b) U with
            | none => rfl
            | some pair =>
              rcases pair with ⟨r, V⟩
              simp only [r15HeapBodyM, r15HeapFixture_bind_result, he,
                Option.bind_some, r15HeapFixture_pure] at hbody
              cases hbody
          have hi' : r15HeapIntern S.store (rhpResultCell (.stem u) b) = none := by
            simpa only [hsU.1, rhpResultCell] using rhpInternM_none_raw hi
          exact rhpTerminal_failed_path S fuel p a b (.stem u) cb (Or.inr ⟨u, rfl⟩) ha hb hm hi' k
        | fork u v =>
          cases hu : r15HeapLookup S.store u with
          | none => simp [r15HeapKRoot, ha, hu] at hk
          | some head =>
            have huU : r15HeapLookup U.store u = some head := by simpa only [hsU.1] using hu
            obtain ⟨A, hread⟩ := r15HeapReadM_exists huU
            have hSA := r15HeapStable_trans hsU (r15HeapReadM_spec hread).2
            have repA : rhpRuntimeOf A = rhpRuntimeOf S := rhpRuntimeOf_stable hSA
            simp only [r15HeapBodyM, r15HeapFixture_bind_result, hread, Option.bind_some] at hbody
            let f := rhpCallOf (fuel + 1) p a b
            cases head with
            | leaf => cases hbody
            | stem x =>
              have hpref := rhpRPath_ofRuns (rhpRFork_prefix_runs S fuel p a b u v (.stem x) cb
                ha hb hu hm (Or.inr (by intro h; cases h)) k)
              have henter : (rhpRControl
                  ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.stem x)))) [])
                    (.head f (rhpUnaryOf v)), k⟩).map (fun q => (q.1.val, q.2)) =
                  some (16, ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .branch x b),
                    .sLeft f (rhpUnaryOf v) :: k⟩) := rfl
              have hleftStart := rhpRPath_trans hpref (rhpRPath_control henter)
              cases hleft : r15HeapEval fuel .branch x b A with
              | none =>
                exact rhpRRejects_after hleftStart
                  (by simpa only [repA] using ih .branch A x b hleft (.sLeft f (rhpUnaryOf v) :: k))
              | some pair =>
                rcases pair with ⟨xz, B⟩
                have hleftPath := rhpFull_simulates fuel .branch A B x b xz hleft
                  (.sLeft f (rhpUnaryOf v) :: k)
                have hfirst := rhpRPath_trans hleftStart
                  (by simpa only [repA] using hleftPath)
                obtain ⟨C, hhold⟩ : ∃ C, r15HeapHoldM xz B = some ((), C) := ⟨_, rfl⟩
                have hBC := r15HeapHold_spec hhold
                have hcombine : r15HeapSCombineM (r15HeapEval fuel) xz v b C = none := by
                  cases he : r15HeapSCombineM (r15HeapEval fuel) xz v b C with
                  | none => rfl
                  | some pair =>
                    rcases pair with ⟨result, D⟩
                    simp only [r15HeapFixture_bind_result, hleft, hhold, he, Option.bind_some,
                      r15HeapDropM, r15HeapPay, r15HeapFixture_pure] at hbody
                    cases hbody
                cases hinspect : r15HeapKRootM xz C with
                | none =>
                  have hbad : r15HeapKRoot B.store xz = none := by
                    simpa only [hBC.1] using rhpKRootM_none_raw hinspect
                  have hfail := rhpRPath_ofRuns (rhpRSInspect_failed_runs B f v xz hbad k)
                  exact ⟨rhpRuntimeOf B, k, rhpRPath_trans hfirst hfail⟩
                | some pair =>
                  rcases pair with ⟨shortcut, K⟩
                  obtain ⟨hshortcut, hCK⟩ := r15HeapKRootM_spec hinspect
                  have hshortcutB : r15HeapKRoot B.store xz = some shortcut := by
                    simpa only [hBC.1] using hshortcut
                  have repK : rhpRuntimeOf K = rhpRuntimeOf B :=
                    rhpRuntimeOf_stable (r15HeapStable_trans hBC hCK)
                  have hinspectPath := rhpRPath_ofRuns (rhpRSInspect_runs B f v xz shortcut hshortcutB k)
                  have hafterInspect := rhpRPath_trans hfirst hinspectPath
                  cases shortcut with
                  | some w =>
                    simp only [r15HeapSCombineM, r15HeapFixture_bind_result, hinspect,
                      Option.bind_some, r15HeapFixture_pure] at hcombine
                    cases hcombine
                  | none =>
                    cases hright : r15HeapEval fuel .branch v b K with
                    | none =>
                      apply rhpRRejects_after (c := ⟨rhpRuntimeOf S, .start f, k⟩)
                        (by simpa only [rhpSAfterInspect] using hafterInspect)
                      simpa only [repK, rhpSRight, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using
                        ih .branch K v b hright (.sRight f (rhpUnaryOf xz) :: k)
                    | some pair =>
                      rcases pair with ⟨yz, A2⟩
                      have hrightPath := rhpFull_simulates fuel .branch K A2 v b yz hright
                        (.sRight f (rhpUnaryOf xz) :: k)
                      have hsecond := rhpRPath_trans
                        (by simpa only [rhpSAfterInspect] using hafterInspect)
                        (by simpa only [repK, rhpSRight, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using hrightPath)
                      obtain ⟨B2, hhold2⟩ : ∃ B2, r15HeapHoldM yz A2 = some ((), B2) := ⟨_, rfl⟩
                      have repB2 := rhpRuntimeOf_stable (r15HeapHold_spec hhold2)
                      have happly : r15HeapEval fuel .app xz yz B2 = none := by
                        cases he : r15HeapEval fuel .app xz yz B2 with
                        | none => rfl
                        | some pair =>
                          rcases pair with ⟨result, A3⟩
                          simp only [r15HeapSCombineM, r15HeapFixture_bind_result, hinspect,
                            hright, hhold2, he, Option.bind_some, r15HeapDropM,
                            r15HeapPay, r15HeapFixture_pure] at hcombine
                          cases hcombine
                      have hnext : rhpRPath
                          ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf yz), .sRight f (rhpUnaryOf xz) :: k⟩
                          ⟨rhpRuntimeOf A2, .start (rhpChild f .app (rhpUnaryOf xz) (rhpUnaryOf yz)),
                            .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩ :=
                        ⟨1, 16, rhpRSApply_enter _ _ _ _ _⟩
                      exact rhpRRejects_after (rhpRPath_trans hsecond hnext)
                        (by simpa only [repB2, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using
                          ih .app B2 xz yz happly (.sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k))
            | fork w x =>
              have hpref := rhpRPath_ofRuns (rhpRFork_prefix_runs S fuel p a b u v (.fork w x) cb
                ha hb hu hm (Or.inr (by intro h; cases h)) k)
              let resume := rhpRResume.triage f (rhpUnaryOf v) (rhpUnaryOf w) (rhpUnaryOf x)
              have h0 : (rhpRControl
                  ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.fork w x)))) [])
                    (.head f (rhpUnaryOf v)), k⟩).map (fun q => (q.1.val, q.2)) =
                  some (0, ⟨rhpRuntimeOf S, .primitive
                    (.read (rhpRuntimeOf S).store (rhpRuntimeOf S).capacity (rhpUnaryOf b) []) resume, k⟩) := rfl
              have hreadB : (r15HeapRead S.store b).1 = some cb := hb
              have harg := rhpRPath_ofRuns (rhpRRuns_primitive
                (by simpa only [hreadB, Option.map_some] using rhpRead_runs S.store b [])
                  (rhpRuntimeOf S) resume k)
              have htriage := rhpRPath_trans (rhpRPath_trans hpref (rhpRPath_control h0)) harg
              cases cb with
              | leaf => cases hbody
              | stem z =>
                have hchild : r15HeapEval fuel .app x z A = none := by
                  cases he : r15HeapEval fuel .app x z A with
                  | none => rfl
                  | some pair =>
                    rcases pair with ⟨result, B⟩
                    simp only [r15HeapFixture_bind_result, he, Option.bind_some,
                      r15HeapFixture_pure] at hbody
                    cases hbody
                have henter : (rhpRControl
                    ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.stem z)))) []) resume, k⟩).map
                    (fun q => (q.1.val, q.2)) =
                    some (16, ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app x z), .tStem f :: k⟩) := rfl
                exact rhpRRejects_after (rhpRPath_trans htriage (rhpRPath_control henter))
                  (by simpa only [repA] using ih .app A x z hchild (.tStem f :: k))
              | fork z t =>
                have henter : (rhpRControl
                    ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.fork z t)))) []) resume, k⟩).map
                    (fun q => (q.1.val, q.2)) =
                    some (16, ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app v z),
                      .tLeft f (rhpUnaryOf t) :: k⟩) := rfl
                have hfirstStart := rhpRPath_trans htriage (rhpRPath_control henter)
                cases hfirst : r15HeapEval fuel .app v z A with
                | none =>
                  exact rhpRRejects_after hfirstStart
                    (by simpa only [repA] using ih .app A v z hfirst (.tLeft f (rhpUnaryOf t) :: k))
                | some pair =>
                  rcases pair with ⟨yz, A1⟩
                  have hfirstPath := rhpFull_simulates fuel .app A A1 v z yz hfirst
                    (.tLeft f (rhpUnaryOf t) :: k)
                  have hleftPath := rhpRPath_trans hfirstStart
                    (by simpa only [repA] using hfirstPath)
                  obtain ⟨B1, hhold⟩ : ∃ B1, r15HeapHoldM yz A1 = some ((), B1) := ⟨_, rfl⟩
                  have repB1 := rhpRuntimeOf_stable (r15HeapHold_spec hhold)
                  have hsecond : r15HeapEval fuel .app yz t B1 = none := by
                    cases he : r15HeapEval fuel .app yz t B1 with
                    | none => rfl
                    | some pair =>
                      rcases pair with ⟨result, A2⟩
                      simp only [r15HeapFixture_bind_result, hfirst, hhold, he,
                        Option.bind_some, r15HeapDropM, r15HeapPay, r15HeapFixture_pure] at hbody
                      cases hbody
                  have hnext : rhpRPath
                      ⟨rhpRuntimeOf A1, .returning (rhpUnaryOf yz), .tLeft f (rhpUnaryOf t) :: k⟩
                      ⟨rhpRuntimeOf A1, .start (rhpChild f .app (rhpUnaryOf yz) (rhpUnaryOf t)),
                        .tRight f (rhpUnaryOf yz) :: k⟩ := ⟨1, 16, rhpRTApply_enter _ _ _ _ _⟩
                  exact rhpRRejects_after (rhpRPath_trans hleftPath hnext)
                    (by simpa only [repB1, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using
                      ih .app B1 yz t hsecond (.tRight f (rhpUnaryOf yz) :: k))

/-- Source Option failure is joined to executable failure and chronological
spent allocation on exactly the path produced by the fuel induction. The
possibly nonempty failed stack is deliberately retained in the endpoint. -/
theorem rhpFull_none_resources {fuel : Nat} {p : Pos} {S : r15HeapMachine} {a b : Nat}
    (h : r15HeapEval fuel p a b S = none) :
    ∃ D k steps allocated, ∃ es : r15HeapTrace,
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ steps allocated
        ⟨D, .failed, k⟩ ∧
      rhpRRunFor steps ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ =
        (allocated, ⟨D, .failed, k⟩) ∧
      allocated ≤ 16 * steps ∧ es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpRInitialFootprint S fuel a b) es ∧
      r15HeapTrace_peak (rhpRInitialFootprint S fuel a b) es =
        rhpRInitialFootprint S fuel a b + allocated := by
  obtain ⟨D, k, steps, allocated, hp⟩ := rhpFull_none_simulates fuel p S a b h []
  obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpRExec_chronological hp
  obtain ⟨hv, hf, hpeak⟩ := hflow (rhpRInitialFootprint S fuel a b)
  exact ⟨D, k, steps, allocated, es, hp, rhpRExec_runFor hp,
    rhpRExec_allocation hp, hn, hsum, hv, hpeak⟩

/-- Every raw finite-fuel request terminates on the explicit machine. A raw
source success returns its EXACT heap/memo/counter/root; source failure ends
in explicit failed control. This is total raw ALGORITHM correspondence,
not well-formed semantic adequacy or a polynomial bound for arbitrary code. -/
theorem rhpFull_raw_total (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b : Nat) :
    ∃ terminal steps allocated, ∃ es : r15HeapTrace,
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ steps allocated terminal ∧
      rhpRRunFor steps ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ = (allocated, terminal) ∧
      (match r15HeapEval fuel p a b S with
       | none => terminal.code = .failed
       | some (r, T) => terminal = ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩) ∧
      allocated ≤ 16 * steps ∧ es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpRInitialFootprint S fuel a b) es ∧
      r15HeapTrace_peak (rhpRInitialFootprint S fuel a b) es =
        rhpRInitialFootprint S fuel a b + allocated := by
  cases he : r15HeapEval fuel p a b S with
  | none =>
    obtain ⟨D, k, steps, allocated, es, hp, hrun, ha, hn, hsum, hv, hpeak⟩ :=
      rhpFull_none_resources he
    exact ⟨⟨D, .failed, k⟩, steps, allocated, es, hp, hrun,
      rfl, ha, hn, hsum, hv, hpeak⟩
  | some pair =>
    rcases pair with ⟨r, T⟩
    obtain ⟨steps, allocated, hp, hrun⟩ := rhpFull_success_done he
    obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpRExec_chronological hp
    obtain ⟨hv, hf, hpeak⟩ := hflow (rhpRInitialFootprint S fuel a b)
    exact ⟨⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩, steps, allocated, es, hp, hrun,
      rfl, rhpRExec_allocation hp, hn, hsum, hv, hpeak⟩

end Tree
end TreeCalculus

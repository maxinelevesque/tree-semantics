/-
# Full recursive transition work paid by fresh source events

The induction follows actual smaller-fuel source calls and composes concrete
machine paths. All wrapper re-reads, continuation enters/pops, unary memo
copies and dispatch increments are included. No polynomial cost field or
recursive machine adequacy premise is assumed.

Not proved here: paid external layout/fuel construction, wire emission/read,
all raw source failure outcomes or host runtime. This c1 module is unchecked
and excluded from the independently green four-module Space checkpoint.
-/
import TreeCalculus.ReflHeapPushRated

namespace TreeCalculus
namespace Tree

/-- Every successful source run pays the actual recursive machine path with
only its NEW source-event work, even with arbitrary pre-existing history. -/
theorem rhpFull_paid (fuel : Nat) :
    ∀ p S T a b r, r15HeapEval fuel p a b S = some (r, T) → ∀ k,
      rhpRated S T ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), k⟩
        ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩ := by
  induction fuel with
  | zero => intro p S T a b r h k; cases h
  | succ fuel ih =>
    intro p S T a b r h k
    have hwhole := h
    simp only [r15HeapEval, r15HeapBind_iff] at h
    obtain ⟨request, U, hprepare, h⟩ := h
    cases request with
    | answer rr => exact rhpAnswer_rated hprepare h k
    | dispatch ca cb =>
      obtain ⟨hsU, ha, hb, hm, lit, hk, hguard⟩ := rhpPrepare_dispatch_raw hprepare
      simp only [r15HeapBind_iff] at h
      obtain ⟨⟨rr, dispatch⟩, V, hbody, recordUnit, W, hrecord, hreturn⟩ := h
      cases ca with
      | leaf =>
        simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
        obtain ⟨rr0, A, hi, ⟨rfl, rfl⟩, rfl⟩ := hbody
        exact rhpTerminal_rated hwhole hprepare hi hrecord hreturn (Or.inl rfl) k
      | stem u =>
        simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
        obtain ⟨rr0, A, hi, ⟨rfl, rfl⟩, rfl⟩ := hbody
        exact rhpTerminal_rated hwhole hprepare hi hrecord hreturn (Or.inr ⟨u, rfl⟩) k
      | fork u v =>
        simp only [r15HeapBodyM, r15HeapBind_iff] at hbody
        obtain ⟨head, A, hread, hbody⟩ := hbody
        obtain ⟨hu, hUA⟩ := r15HeapReadM_spec hread
        have hSA := r15HeapStable_trans hsU hUA
        have repA : rhpRuntimeOf A = rhpRuntimeOf S := rhpRuntimeOf_stable hSA
        let f := rhpCallOf (fuel + 1) p a b
        cases head with
        | leaf =>
          have hpure := (r15HeapPure_iff (v, 1) (rr, dispatch) A V).1 hbody
          have erBody : rr = v := (congrArg Prod.fst hpure.1).symm
          have edBody : dispatch = 1 := (congrArg Prod.snd hpure.1).symm
          have eV : V = A := hpure.2.symm
          subst rr
          subst dispatch
          subst V
          have hc : (rhpRControl
              ⟨rhpRuntimeOf S, .primitive (.ret (.read (some .leaf)) [])
                (.head f (rhpUnaryOf v)), k⟩).map (fun q => (q.1.val, q.2)) =
              some (0, ⟨rhpRuntimeOf S, .record f (rhpUnaryOf v), k⟩) := rfl
          have hprefix := rhpFork_enter_rated hprepare hread k
            (rhpRRuns_mono (rhpRRuns_control hc) (by omega))
          have hfinish := rhpFinish_rated (fuel := fuel + 1) (p := p)
            hrecord hreturn k (rhpRRuns_refl_one _)
          exact rhpRated_trans hprefix (by simpa only [repA] using hfinish)
        | stem x =>
          simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
          obtain ⟨xz, B, hleft, holdUnit, C, hhold, combined, D, hcombine,
            dropUnit, E, hdrop, ⟨hResult, hDispatch⟩, hBodyState⟩ := hbody
          subst rr
          subst dispatch
          subst E
          have h0 : (rhpRControl
              ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.stem x)))) [])
                (.head f (rhpUnaryOf v)), k⟩).map (fun q => (q.1.val, q.2)) =
              some (16, ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .branch x b),
                .sLeft f (rhpUnaryOf v) :: k⟩) := rfl
          have hprefix := rhpFork_enter_rated hprepare hread k
            (rhpRRuns_mono (rhpRRuns_control h0) (by omega))
          have hleftPath := ih .branch A B x b xz hleft (.sLeft f (rhpUnaryOf v) :: k)
          have hleftPath' : rhpRated A B
              ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .branch x b), .sLeft f (rhpUnaryOf v) :: k⟩
              ⟨rhpRuntimeOf B, .returning (rhpUnaryOf xz), .sLeft f (rhpUnaryOf v) :: k⟩ := by
            simpa only [repA] using hleftPath
          have hfirst := rhpRated_trans hprefix hleftPath'
          have hBC := r15HeapHold_spec hhold
          simp only [r15HeapSCombineM, r15HeapBind_iff] at hcombine
          obtain ⟨shortcut, K, hinspect, hcombine⟩ := hcombine
          have hCK := (r15HeapKRootM_spec hinspect).2
          have repK : rhpRuntimeOf K = rhpRuntimeOf B :=
            rhpRuntimeOf_stable (r15HeapStable_trans hBC hCK)
          have hinspect := rhpRated_trans hfirst (rhpSInspect_rated hhold hinspect f k)
          cases shortcut with
          | some w =>
            obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 hcombine
            have hBV := r15HeapStable_trans hBC
              (r15HeapStable_trans hCK (r15HeapDrop_spec hdrop))
            have repV := rhpRuntimeOf_stable hBV
            have hfinish := rhpRated_before
              (rhpFinish_rated (fuel := fuel + 1) (p := p)
                hrecord hreturn k (rhpRRuns_refl_one _)) (rhpDrop_work hdrop)
            exact rhpRated_trans (by simpa only [rhpSAfterInspect] using hinspect)
              (by simpa only [repV] using hfinish)
          | none =>
            simp only [r15HeapBind_iff, r15HeapPure_iff] at hcombine
            obtain ⟨yz, A2, hright, holdUnit2, B2, hhold2, result, A3, happly,
              dropUnit2, B3, hdrop2, rfl, rfl⟩ := hcombine
            have hrightPath := ih .branch K A2 v b yz hright (.sRight f (rhpUnaryOf xz) :: k)
            have hrightPath' : rhpRated K A2
                (rhpSRight (rhpRuntimeOf B) f (rhpUnaryOf v) (rhpUnaryOf xz) k)
                ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf yz), .sRight f (rhpUnaryOf xz) :: k⟩ := by
              simpa only [repK, rhpSRight, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using hrightPath
            have hsecond := rhpRated_trans
              (by simpa only [rhpSAfterInspect] using hinspect) hrightPath'
            have henter : rhpRated A2 B2
                ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf yz), .sRight f (rhpUnaryOf xz) :: k⟩
                ⟨rhpRuntimeOf A2, .start (rhpChild f .app (rhpUnaryOf xz) (rhpUnaryOf yz)),
                  .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩ :=
              rhpHold_step_rated hhold2 (.control (by rfl))
            have repB2 := rhpRuntimeOf_stable (r15HeapHold_spec hhold2)
            have happlyPath := ih .app B2 A3 xz yz result happly
              (.sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k)
            have happlyPath' : rhpRated B2 A3
                ⟨rhpRuntimeOf A2, .start (rhpChild f .app (rhpUnaryOf xz) (rhpUnaryOf yz)),
                  .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩
                ⟨rhpRuntimeOf A3, .returning (rhpUnaryOf result),
                  .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩ := by
              simpa only [repB2, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using happlyPath
            have hthird := rhpRated_trans (rhpRated_trans hsecond henter) happlyPath'
            have hc : (rhpRControl
                ⟨rhpRuntimeOf A3, .returning (rhpUnaryOf result),
                  .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (0, ⟨rhpRuntimeOf A3, .record f (rhpUnaryOf result), k⟩) := rfl
            have repV := rhpRuntimeOf_stable
              (r15HeapStable_trans (r15HeapDrop_spec hdrop2) (r15HeapDrop_spec hdrop))
            have hpop : rhpRRuns
                ⟨rhpRuntimeOf A3, .returning (rhpUnaryOf result),
                  .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩
                ⟨rhpRuntimeOf V, .record f (rhpUnaryOf result), k⟩ 1 := by
              simpa only [repV] using rhpRRuns_control hc
            have hfinish := rhpFinish_rated (fuel := fuel + 1) (p := p) hrecord hreturn k hpop
            have hw : rhpSourceWork A3 ≤ rhpSourceWork V :=
              Nat.le_trans (rhpDrop_work hdrop2) (rhpDrop_work hdrop)
            exact rhpRated_trans hthird (rhpRated_before hfinish hw)
        | fork w x =>
          let resume := rhpRResume.triage f (rhpUnaryOf v) (rhpUnaryOf w) (rhpUnaryOf x)
          have h0 : (rhpRControl
              ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.fork w x)))) [])
                (.head f (rhpUnaryOf v)), k⟩).map (fun q => (q.1.val, q.2)) =
              some (0, ⟨rhpRuntimeOf S, .primitive
                (.read (rhpRuntimeOf S).store (rhpRuntimeOf S).capacity (rhpUnaryOf b) []) resume, k⟩) := rfl
          have hreadB : (r15HeapRead S.store b).1 = some cb := hb
          have harg := rhpRRuns_primitive
            (by simpa only [hreadB, Option.map_some] using rhpRead_runs S.store b [])
              (rhpRuntimeOf S) resume k
          have htriage := rhpRRuns_trans (rhpRRuns_control h0) harg
          cases cb with
          | leaf =>
            have hpure := (r15HeapPure_iff (w, 1) (rr, dispatch) A V).1 hbody
            have erBody : rr = w := (congrArg Prod.fst hpure.1).symm
            have edBody : dispatch = 1 := (congrArg Prod.snd hpure.1).symm
            have eV : V = A := hpure.2.symm
            subst rr
            subst dispatch
            subst V
            have hc : (rhpRControl
                ⟨rhpRuntimeOf S, .primitive (.ret (.read (some .leaf)) []) resume, k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (0, ⟨rhpRuntimeOf S, .record f (rhpUnaryOf w), k⟩) := rfl
            have hprefix := rhpFork_enter_rated hprepare hread k
              (rhpRRuns_mono (rhpRRuns_trans htriage (rhpRRuns_control hc)) (by omega))
            have hfinish := rhpFinish_rated (fuel := fuel + 1) (p := p)
              hrecord hreturn k (rhpRRuns_refl_one _)
            exact rhpRated_trans hprefix (by simpa only [repA] using hfinish)
          | stem z =>
            simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
            obtain ⟨result, B, hchild, ⟨rfl, rfl⟩, rfl⟩ := hbody
            have henter : (rhpRControl
                ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.stem z)))) []) resume, k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (16, ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app x z), .tStem f :: k⟩) := rfl
            have hprefix := rhpFork_enter_rated hprepare hread k
              (rhpRRuns_mono (rhpRRuns_trans htriage (rhpRRuns_control henter)) (by omega))
            have hchildPath := ih .app A B x z result hchild (.tStem f :: k)
            have hchildPath' : rhpRated A B
                ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app x z), .tStem f :: k⟩
                ⟨rhpRuntimeOf B, .returning (rhpUnaryOf result), .tStem f :: k⟩ := by
              simpa only [repA] using hchildPath
            have hbodyPath := rhpRated_trans hprefix hchildPath'
            have hc : (rhpRControl
                ⟨rhpRuntimeOf B, .returning (rhpUnaryOf result), .tStem f :: k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (0, ⟨rhpRuntimeOf B, .record f (rhpUnaryOf result), k⟩) := rfl
            exact rhpRated_trans hbodyPath
              (rhpFinish_rated (fuel := fuel + 1) (p := p) hrecord hreturn k (rhpRRuns_control hc))
          | fork z t =>
            simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
            obtain ⟨yz, A1, hfirst, holdUnit, B1, hhold, result, A2, hsecond,
              dropUnit, B2, hdrop, ⟨hResult, hDispatch⟩, hBodyState⟩ := hbody
            subst rr
            subst dispatch
            subst B2
            have henter : (rhpRControl
                ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.fork z t)))) []) resume, k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (16, ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app v z),
                  .tLeft f (rhpUnaryOf t) :: k⟩) := rfl
            have hprefix := rhpFork_enter_rated hprepare hread k
              (rhpRRuns_mono (rhpRRuns_trans htriage (rhpRRuns_control henter)) (by omega))
            have hfirstPath := ih .app A A1 v z yz hfirst (.tLeft f (rhpUnaryOf t) :: k)
            have hfirstPath' : rhpRated A A1
                ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app v z), .tLeft f (rhpUnaryOf t) :: k⟩
                ⟨rhpRuntimeOf A1, .returning (rhpUnaryOf yz), .tLeft f (rhpUnaryOf t) :: k⟩ := by
              simpa only [repA] using hfirstPath
            have hleft := rhpRated_trans hprefix hfirstPath'
            have hnext : rhpRated A1 B1
                ⟨rhpRuntimeOf A1, .returning (rhpUnaryOf yz), .tLeft f (rhpUnaryOf t) :: k⟩
                ⟨rhpRuntimeOf A1, .start (rhpChild f .app (rhpUnaryOf yz) (rhpUnaryOf t)),
                  .tRight f (rhpUnaryOf yz) :: k⟩ :=
              rhpHold_step_rated hhold (.control (by rfl))
            have repB1 := rhpRuntimeOf_stable (r15HeapHold_spec hhold)
            have hsecondPath := ih .app B1 A2 yz t result hsecond (.tRight f (rhpUnaryOf yz) :: k)
            have hsecondPath' : rhpRated B1 A2
                ⟨rhpRuntimeOf A1, .start (rhpChild f .app (rhpUnaryOf yz) (rhpUnaryOf t)),
                  .tRight f (rhpUnaryOf yz) :: k⟩
                ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf result), .tRight f (rhpUnaryOf yz) :: k⟩ := by
              simpa only [repB1, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using hsecondPath
            have hright := rhpRated_trans (rhpRated_trans hleft hnext) hsecondPath'
            have hc : (rhpRControl
                ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf result), .tRight f (rhpUnaryOf yz) :: k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (0, ⟨rhpRuntimeOf A2, .record f (rhpUnaryOf result), k⟩) := rfl
            have repV := rhpRuntimeOf_stable (r15HeapDrop_spec hdrop)
            have hpop : rhpRRuns
                ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf result), .tRight f (rhpUnaryOf yz) :: k⟩
                ⟨rhpRuntimeOf V, .record f (rhpUnaryOf result), k⟩ 1 := by
              simpa only [repV] using rhpRRuns_control hc
            have hfinish := rhpFinish_rated (fuel := fuel + 1) (p := p) hrecord hreturn k hpop
            exact rhpRated_trans hright (rhpRated_before hfinish (rhpDrop_work hdrop))


theorem rhpTrace_sum_reverse (f : r15HeapEvent → Nat) (es : r15HeapTrace) :
    r15HeapTrace_sum f es.reverse = r15HeapTrace_sum f es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.reverse_cons, r15HeapTrace_sum_append, ih, r15HeapTrace_sum]
    omega

theorem rhpSourceWork_delta {S T : r15HeapMachine} {es : r15HeapTrace}
    (h : T.traceRev = es.reverse ++ S.traceRev) :
    rhpSourceWork T = rhpSourceWork S + r15HeapTrace_sum r15HeapEvent.steps es := by
  simp only [rhpSourceWork, h, r15HeapTrace_sum_append, rhpTrace_sum_reverse]
  omega

/-- The final observer transition costs one additional step. This theorem
retains the exact source clocks so it can be used for a subphase of the same
fixed pipeline without replacing or recharging its earlier source history. -/
theorem rhpFull_paid_done {fuel : Nat} {p : Pos} {S T : r15HeapMachine}
    {a b r : Nat} (h : r15HeapEval fuel p a b S = some (r, T)) :
    ∃ steps allocated,
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ ∧
      rhpRRunFor steps ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ =
        (allocated, ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩) ∧
      steps + 32 * rhpSourceWork S ≤ 32 * rhpSourceWork T + 1 ∧
      allocated ≤ 16 * steps := by
  obtain ⟨t, alloc, ht, hw⟩ := rhpFull_paid fuel p S T a b r h []
  have hc : rhpRStep ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), []⟩ 0
      ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ := .control (by rfl)
  have hp := rhpRExec_trans ht (rhpRExec_one hc)
  have hp' : rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ (t + 1) alloc
      ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ := by simpa only [Nat.add_zero] using hp
  exact ⟨t + 1, alloc, hp', rhpRExec_runFor hp', by omega, rhpRExec_allocation hp'⟩

/-- An explicit polynomial in initial heap/memo size and actual dispatch
count. This bounds the elementary recursive transitions, not merely ghost
events or a chosen resource record. -/
def rhpEvalWorkBound (S : r15HeapMachine) (n : Nat) : Nat :=
  32 * (16 * (3 * n + 1) *
    r15HeapEventLimit 0 (S.store.length + 3 * n + 1) (S.memo.length + 3 * n + 1)) + 1

theorem rhpEvalWorkBound_formula (S : r15HeapMachine) (n : Nat) :
    rhpEvalWorkBound S n =
      32 * (16 * (3 * n + 1) *
        (100 * ((S.store.length + 3 * n + 1) + (S.memo.length + 3 * n + 1) + 1) ^ 4)) + 1 := by
  simp only [rhpEvalWorkBound, r15HeapEventLimit, Nat.zero_add]

/-- Canonical well-formed initial heap and authentic memo give the accepted
same-run source polynomial; the fresh-event simulation then transfers it to
actual transitions and their derived chronological allocation trace. -/
theorem rhpFull_quantitative {fuel : Nat} {p : Pos} {S T : r15HeapMachine}
    {M : Memo} {a b r n : Nat} (hS : r15HeapModel S M)
    (ha : a < S.store.length) (hb : b < S.store.length)
    (h : r15HeapEval fuel p a b S = some (r, T))
    (hc : T.dispatches = S.dispatches + n) :
    ∃ steps allocated es,
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ ∧
      rhpRRunFor steps ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ =
        (allocated, ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩) ∧
      steps ≤ rhpEvalWorkBound S n ∧ allocated ≤ 16 * rhpEvalWorkBound S n ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.steps es = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpRInitialFootprint S fuel a b) es ∧
      r15HeapTrace_peak (rhpRInitialFootprint S fuel a b) es =
        rhpRInitialFootprint S fuel a b + allocated ∧
      rhpRInitialFootprint S fuel a b + allocated ≤
        rhpRInitialFootprint S fuel a b + 16 * rhpEvalWorkBound S n := by
  obtain ⟨sourceEvents, htrace, hcount, hsource, hsourceAlloc, hsourceFlow⟩ :=
    r15HeapEval_numerical_resources hS ha hb h hc
  have hdelta := rhpSourceWork_delta htrace
  obtain ⟨steps, allocated, hpath, hrun, hpaid, halloc⟩ := rhpFull_paid_done h
  have hs : steps ≤ rhpEvalWorkBound S n := by
    dsimp only [rhpEvalWorkBound]
    omega
  have hA := Nat.le_trans halloc (Nat.mul_le_mul_left 16 hs)
  obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpRExec_chronological hpath
  obtain ⟨hvalid, hfinal, hpeak⟩ := hflow (rhpRInitialFootprint S fuel a b)
  exact ⟨steps, allocated, es, hpath, hrun, hs, hA, hn, hsteps, hsum,
    hvalid, hpeak, Nat.add_le_add_left hA _⟩

/-- Adequate fuel is n+1 from the ACTUAL source derivation, not a premise of
machine adequacy. The same final Model, expansion, counter and path carry the
polynomial transition/allocation/peak conclusions. -/
theorem rhpEvalMS_quantitative {p : Pos} {M N : Memo} {f z v : Tree} {n : Nat}
    (he : EvalMS p M f z v n N) (S : r15HeapMachine) (a b : Nat)
    (hS : r15HeapModel S M) (hf : r15HeapExpand S.store a = some f)
    (hz : r15HeapExpand S.store b = some z) :
    ∃ r T steps allocated es,
      r15HeapRun (n + 1) p S a b r T ∧ r15HeapModel T N ∧
      r15HeapExpand T.store r = some v ∧ r15HeapExtends S.store T.store ∧
      T.dispatches = S.dispatches + n ∧
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf (n + 1) p a b), []⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ ∧
      rhpRRunFor steps ⟨rhpRuntimeOf S, .start (rhpCallOf (n + 1) p a b), []⟩ =
        (allocated, ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩) ∧
      steps ≤ rhpEvalWorkBound S n ∧ allocated ≤ 16 * rhpEvalWorkBound S n ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.steps es = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpRInitialFootprint S (n + 1) a b) es ∧
      r15HeapTrace_peak (rhpRInitialFootprint S (n + 1) a b) es =
        rhpRInitialFootprint S (n + 1) a b + allocated ∧
      rhpRInitialFootprint S (n + 1) a b + allocated ≤
        rhpRInitialFootprint S (n + 1) a b + 16 * rhpEvalWorkBound S n := by
  obtain ⟨r, T, hrun, hmodel, hvalue, hext, hcounter⟩ :=
    r15HeapEvalMS_realize he S a b hS hf hz
  obtain ⟨steps, allocated, es, hpath, hexec, hs, hA, hn, hsteps, hsum, hv, hp, hb⟩ :=
    rhpFull_quantitative hS (r15HeapExpand_address hf) (r15HeapExpand_address hz) hrun hcounter
  exact ⟨r, T, steps, allocated, es, hrun, hmodel, hvalue, hext, hcounter,
    hpath, hexec, hs, hA, hn, hsteps, hsum, hv, hp, hb⟩

end Tree
end TreeCalculus

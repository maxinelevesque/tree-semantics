/-
# Forming in two phases, and Elim frames

`FormWalk`'s symbolic former runs the family and the body as one program,
`pairT B c`, on a symbol of the domain. disp forms the codomain first, on the
hypothesis, and then judges the body against what it formed. This module
models that order. Phase 1 runs the family `B` alone on the symbol, by the
symbolic machine, and splits the symbol where `B` needs it. Each finished
branch holds a formed codomain `T`, a value that may still mention the symbol.
Phase 2 judges the body `c` on that branch's input against `T`. It is the
proved search (`smSearch`) on the body, with `T` held in a frame, so a split
the body needs is substituted into `T` as well. The judge reads `T` as a type
(`codV`): a known type, `Tree` (`△ u`), or `Eq a b`, which it accepts with
`refl` when the three-valued `tree_eq` (`teqV`) decides `a` and `b` equal.
A formed codomain with no shape is not a type: phase 1 splits it if it is a
symbol with a split table, and is `Open` otherwise. That rule is this model's,
not read from disp. The two-phase former is sound in the same three senses as
the one-program former, and the two never contradict each other.

disp's walker does not split a hypothesis it eliminates. On an eliminator head
applied to a neutral, it collects the head's arity of arms (`elim_stuck`) and
pushes an `Elim` frame onto the neutral (kernel.disp:329–335, 452–453), and
`respond_face` types the frame by judging each arm at the gate's types and
giving the result the motive at the scrutinee (kernel.disp:515–524). The
second half models this for `Bool` and `Nat`.

* `codV`, `piV2`, `piV2_stable`     the judge of a body against a formed codomain, and its
                                    stability
* `symPi2`, `symPi2_sound`, `symPi2_refuted`   the one-program former with the same judge
* `formSearch`, `judgeBody`, `twoPi`   **the two-phase former**: phase 1 forms the codomain on
                                    the symbol, phase 2 judges the body against it
* `formSearch_proved`, `formSearch_total`, `formSearch_refuted`   the two-phase search is
                                    sound from any state with an input that has no neutral
* `twoPi_sound`, `twoPi_total`, `twoPi_refuted`   **the two-phase former is sound**: a proved
                                    `Π` claim holds at every member (totally, if no call was
                                    made); a refutation is a ground counterexample
* `twoPi_symPi_compat`              the two-phase and one-program formers never give a proof
                                    and a refutation of the same claim
* `two_rowB`, `two_dep`             on row B and `depFam` the two-phase former gives
                                    `FormWalk`'s verdicts
* `two_eqSelf`, `two_fuel`          `Π n. Eq n n` with `refl`: `symPi` leaves it `Open`, the
                                    two-phase former proves it with no split, and needs less fuel
                                    than the one-program former with the same judge
* `two_codSplit`                    `Π (b : Bool). b`: the formed codomain is the hypothesis;
                                    phase 1 splits it and refutes at `true`, where both
                                    one-program formers stay `Open`
* `two_stuck`                       a codomain that reads a call answer's shape is stuck in
                                    phase 1, before the body runs
* `two_forge`                       `Π n. Eq n e`, with `e` the stand-in: the native former
                                    accepts `refl`, the claim is false, and the two-phase former
                                    does not accept it
* `EHead`, `NFrame`, `Neutral`, `WV`, `wElim`, `wFeed`   the walker's eliminator branch on a
                                    neutral: an arity-0 head pushes an `Elim` frame at once; else
                                    the arms are collected and the frame pushed after the last
* `walker_push`                     **the walker pushes one `Elim` frame holding exactly the
                                    arms, after the head's arity of arguments**
* `boolElimT`, `natElimT`           model eliminators for `Bool` and `Nat` with the arms built
                                    in, as programs of the scrutinee (`Nat` by a fixed point);
                                    not disp's compiled `Bool.elim`/`Nat.elim`
* `FormsMem`, `StepOK`, `ArmsOK`    the arms judged at the gate's types: `B true` and
                                    `B false`; `B zero` and `Π k. B k → B (succ k)` (the step
                                    judged totally)
* `elim_total`, `elim_sound`, `elimFrame_sound`   **the `Elim` frame is sound**: with the arms
                                    judged, at every member filling the hypothesis, the frame's
                                    instance (the eliminator run on the member) finishes in the
                                    motive's type there
* `armsCheck`, `armsCheck_sound`, `bool_elim_examples`   a decided check of `Bool` arms; the
                                    frame proves a dependent `Bool` claim with no split, which the
                                    symbolic former proves by splitting
* `natElim_eqSelf`, `natElim_samples`   `Π n. Eq n n` by `nat_rec` with `refl` arms; the
                                    eliminator copies its scrutinee with arms `zero` and `succ`
* `natElim_partial_unsound`         **with disp's K-discard, judging the step only partially is
                                    not enough** (for the model eliminator): a step whose
                                    application to `0` and the hypothesis never finishes, and is
                                    `K w` above, with `B 1` empty, passes, and `nat_rec 2`
                                    answers `w`, outside `B 2`

The rows of `FormWalk` with the two phases. Row B: `two_rowB`. Row B′: phase 1
is a run of the symbolic machine from `.run (.known B) (.sym A 0) []`, so
`no_neutrality_reader` and `program_syms` apply to it as stated there. Row C:
`two_forge` is the case shown for the two-phase former; `forge_symbolic` is
about `checkClaim`, and is not restated for phase 2, whose judge `piV2`, codomain
frame and carried input differ. Row D (`WalkerElim`, the eliminator branch on a
scrutinee that is not neutral) remains an independent result, not connected to
the `Elim` frame model here, which is the branch on a neutral.

Not proved here. The two-phase former is not proved to agree with the
one-program former beyond never contradicting it. They differ in fuel (each
phase has its own), in depth (`d1` for phase 1, `d2` for phase 2), in the
judge (`symPi`'s `piV` reads only known codomains and `Tree`), and in splitting
a formed codomain that is a symbol, which the one-program search never does
(its search splits only at `Need`). Phase 1 here is the symbolic machine, not
disp's `form` walker, so it has none of row B's unsoundness; it models disp's
order, not disp's former. Phase 2 judges by `piV2` on the pair of the codomain
and the body's value. The body's own value is not judged by a type-directed
walker (disp's `vcheck`). A codomain `Eq a b` that `teqV` decides different is
rejected, not refuted, while the input is symbolic. Nested `Π`, `Point` and
the equation ledger are not modelled. The universe is still `False`, `Tree`
and `Eq a b`.

For `Elim` frames: the walker model is the eliminator branch on a neutral,
abstracted (`WV`). Heads, neutrals and frames are records, not disp's `wait`
trees, signatures or `make_hyp` histories. The walker's other branches and
`Acc` frames are not modelled. The arity is the head's field, not computed from
the gate (`elim_arity`). Only `Bool` and `Nat` have arms (`ArmsOK`), two each,
the length of their gates. The type of the frame, the motive at the
hypothesis, is not formed here (`FormWalk3` forms it): `elimFrame_sound` states membership at every
filling directly. `boolElimT` and `natElimT` take the arms as built in, where
disp passes them after the scrutinee. `natElimT` is this repository's fixed
point of a step written here, not disp's compiled `Nat.elim`. Its recursion is
`s k (self k)` through an `S` node, so disp's K-discard (`EvalDisp`) applies to
it. `natElim_partial_unsound` is about this model eliminator and this model's
partial judgement. Run against disp (docs/out/for-disp/elim-partial/), disp's
`Nat.elim` skips the call in the same way, but disp's checker judges a step arm
by one symbolic run on hypotheses `k` and `ih`, uniform in `k`, and rejects the
counterexample: the vacuous cases `StepPartial` grants are not granted there. The `Nat` step arm
is judged totally (`StepOK`), and that judgement is a `Prop`, not decided;
`armsCheck` decides `Bool` arms only. How disp's `vcheck` judges an arm, and
whether its verdict is total, is not modelled. Its computation rules
(`natElim_zero`, `natElim_succ`, `natElim_succK`) are proved forward only: they
build the eliminator's run from the arms' runs, which is what the soundness
proofs need. The motive is a program on trees, as `FormWalk`'s families are.
-/
import TreeCalculus.FormWalk
import TreeCalculus.Streams
import TreeCalculus.Total

namespace TreeCalculus
namespace Tree
namespace FormWalk2
open SymM Expr FormWalk

/-! ## The judge of a body against a formed codomain -/

/-- The check of a body's value `v` against a formed codomain `T` read as a
type: a known codomain judges a known value by membership and any value when it
is `Tree`; `△ u` is `Tree`; `Eq a b` is inhabited by `refl` when the
three-valued `tree_eq` decides `a` and `b` equal; anything else is not a type. -/
def codV : Val → Val → Bool
  | .known T, .known v => tyMemB T v
  | .known T, _ => allTy T
  | .hstem _, _ => true
  | .hfork a b, v => teqV a b == .eq && ground v == some .leaf
  | _, _ => false

/-- What `codV` accepts is a member at every typed filling. -/
theorem codV_sound {σ φ} (hσ : SymM.Typed σ) : ∀ {T v : Val}, codV T v = true →
    TyMem (inst σ φ T) (inst σ φ v)
  | .known T, .known v, h => h
  | .known T, .sym _ _, h | .known T, .hstem _, h | .known T, .hfork _ _, h
  | .known T, .app _ _, h | .known T, .nk _, h => tyMem_of_allTy h _
  | .hstem _, _, _ => rfl
  | .hfork a b, v, h => by
    simp only [codV, Bool.and_eq_true, beq_iff_eq] at h
    have e := (teqV_sound (φ := φ) hσ a b).1 h.1
    simp only [inst, TyMem, tyMemB, e, ground_inst h.2]
    simp

/-- The pair check over the codomain and the body's value. -/
def piV2 : Val → Bool
  | .known (.fork T v) => tyMemB T v
  | .hfork T v => codV T v
  | _ => false

/-- The pair check is stable. -/
theorem piV2_stable : Stable piV2 PiP := by
  intro v h σ φ hσ _
  match v, h with
  | .known (.fork T w), h => exact ⟨T, w, rfl, h⟩
  | .hfork T w, h => exact ⟨_, _, rfl, codV_sound hσ h⟩

/-- On a known pair, the check is membership. -/
theorem piV2_known (T v : Tree) : piV2 (.known (.fork T v)) = tyMemB T v := rfl

/-- **The one-program former with the same judge**: `FormWalk.symPi` with
`piV2` for `piV`. -/
def symPi2 (fuel depth : Nat) (A : Code) (B c : Tree) : Verdict :=
  checkClaim piV2 fuel depth (FormWalk.pairT B c) A

theorem symPi2_sound {fuel depth : Nat} {A : Code} {B c : Tree} {b : Bool}
    (h : symPi2 fuel depth A B c = .proved b) : PiHolds A B c := by
  intro n hn T v k₁ k₂ hB hc
  obtain ⟨K, hK⟩ := (FormWalk.pairT_eval hB.evalD hc.evalD).disp
  obtain ⟨T', v', hR, hT⟩ := checkClaim_proved h piV2_stable hn hK
  cases hR
  exact hT

theorem symPi2_refuted {fuel depth : Nat} {A : Code} {B c t : Tree}
    (h : symPi2 fuel depth A B c = .refuted t) :
    A.Mem t ∧ ∃ T v k₁ k₂, EvalDisp B t T k₁ ∧ EvalDisp c t v k₂ ∧ ¬ TyMem T v := by
  obtain ⟨ht, r, k, hr, hc⟩ := checkClaim_refuted h
  obtain ⟨T, v, hB, hcv, rfl⟩ := FormWalk.pairT_inv hr.evalD
  obtain ⟨k₁, hB'⟩ := hB.disp
  obtain ⟨k₂, hc'⟩ := hcv.disp
  refine ⟨ht, T, v, k₁, k₂, hB', hc', fun hm => ?_⟩
  rw [piV2_known] at hc
  rw [hm] at hc
  cases hc

/-! ## The two-phase former -/

/-- A name above every name in the state and in the tracked input: phase 1
keeps the input to hand it to phase 2, so a split must not reuse its names. -/
def freshFor (m : SMachine) (inp : Val) : Nat := max (freshK m) (freshK (.done inp))

theorem fresh_freshFor (m : SMachine) (inp : Val) : Fresh (freshFor m inp) m :=
  fun s hs => Nat.lt_of_lt_of_le (fresh_freshK m s hs) (Nat.le_max_left _ _)

theorem fresh_freshFor_inp (m : SMachine) (inp : Val) : ∀ s ∈ inp.syms, s.2 < freshFor m inp :=
  fun s hs => Nat.lt_of_lt_of_le (fresh_freshK (.done inp) s hs) (Nat.le_max_right _ _)

/-- **Phase 2**: the body `c` run on the branch's input, its value delivered to
the frame `△ T` that holds the formed codomain, and the pair judged by `piV2`,
by the proved search. A split the body needs is substituted into `T` too. A
refutation re-runs `pairT B c` concretely. -/
def judgeBody (fuel depth : Nat) (A : Code) (B c : Tree) (T inp : Val) : Verdict :=
  smSearch piV2 fuel (FormWalk.pairT B c) A depth (.run (.known c) inp [.res (.hstem T)]) inp

/-- **Phase 1**: run the family; at `Need` split the symbol by its table (or
the K split) in the state and in the tracked input; at `Done T` hand a codomain
with a shape to phase 2, split a codomain that is a symbol with a split table,
and stop at any other. -/
def formSearch (fuel d2 : Nat) (A : Code) (B c : Tree) : Nat → SMachine → Val → Verdict
  | 0, _, _ => .open_ .depth
  | d + 1, m, inp =>
    match smRun fuel m with
    | ⟨.live (.done T), _, calls⟩ =>
      match view T with
      | some _ => andFree calls.isEmpty (judgeBody fuel d2 A B c T inp)
      | none =>
        match block T with
        | .need s =>
          match s.1.alts (freshFor (.done T) inp) with
          | some alts => andFree calls.isEmpty
              (combine (alts.map fun alt =>
                formSearch fuel d2 A B c d (substM s alt (.done T)) (substV s alt inp)))
          | none => .open_ (.opaque (.sym s.1 s.2))
        | .stuck w => .open_ w
    | ⟨.need s m', _, calls⟩ =>
      match s.1.alts (freshFor m' inp) with
      | some alts => andFree calls.isEmpty
          (combine (alts.map fun alt => formSearch fuel d2 A B c d (substM s alt m') (substV s alt inp)))
      | none => .open_ (.opaque (.sym s.1 s.2))
    | ⟨.stuck w _, _, _⟩ => .open_ w
    | ⟨.live _, _, _⟩ => .open_ .fuel

/-- **The two-phase former**: phase 1 at depth `d1` from the family run on a
symbol of the domain, phase 2 at depth `d2` on each formed codomain. -/
def twoPi (fuel d1 d2 : Nat) (A : Code) (B c : Tree) : Verdict :=
  formSearch fuel d2 A B c d1 (.run (.known B) (.sym A 0) []) (.sym A 0)

/-! ### Soundness -/

/-- A branch of a split of `s`, at a typed filling: some alternative and filling
give the same instance of the state and of the input, keep the neutrals
answered, and leave the input without neutrals. -/
theorem branch_inst {σ φ} (hσ : SymM.Typed σ) {s : SymId} {m' : SMachine} {inp : Val}
    {alts : List Val} (ht : s.1.alts (freshFor m' inp) = some alts) (hAm : Answered σ φ m')
    (hinp : inp.nbs = []) :
    ∃ alt ∈ alts, ∃ σ', SymM.Typed σ' ∧ Answered σ' φ (substM s alt m') ∧
      instM σ' φ (substM s alt m') = instM σ φ m' ∧ inst σ' φ (substV s alt inp) = inst σ φ inp ∧
      (substV s alt inp).nbs = [] := by
  obtain ⟨alt, ha, σ', hb⟩ := split_cover_alts hσ ht (φ := φ)
  refine ⟨alt, ha, σ', hb.1, answered_subst (fresh_freshFor m' inp) hb (alts_nbs ht ha) hAm,
    split_inst (fresh_freshFor m' inp) hb, inst_branch (fresh_freshFor_inp m' inp) hb, ?_⟩
  cases e : (substV s alt inp).nbs with
  | nil => rfl
  | cons p _ =>
    obtain ⟨q, hq, _⟩ := nbs_substV (alts_nbs ht ha) inp p (by rw [e]; exact List.mem_cons_self ..)
    rw [hinp] at hq
    cases hq

/-- The concrete phase 2: the body's run, then its value paired with the codomain. -/
theorem judge_reach {c n v T : Tree} {k : Nat} (h : EvalDisp c n v k) :
    mSettle (mAdvance (.run c n [.res (.stem T)]) k) = .done (.fork T v) :=
  (h.reach [.res (.stem T)]).1

/-- A finished phase 2 is the body's run and the pair. -/
theorem judge_back {c n T R : Tree} {N : Nat}
    (h : mSettle (mAdvance (.run c n [.res (.stem T)]) N) = .done R) :
    ∃ v k, EvalDisp c n v k ∧ R = .fork T v := by
  obtain ⟨v, k, hv, _, e⟩ := reach_back N c n _ R h
  refine ⟨v, k, hv, ?_⟩
  have := mAdvance_congr (m := mDeliver v [.res (.stem T)]) (m' := .done (.fork T v)) rfl (N - k)
  rw [this, mAdvance_done] at e
  cases e
  rfl

/-- Phase 2's start has the input's neutrals and the codomain's. -/
theorem answered_judge {σ φ} {c : Tree} {T inp : Val} (hinp : inp.nbs = [])
    (hT : Answered σ φ (.done T)) : Answered σ φ (.run (.known c) inp [.res (.hstem T)]) := by
  intro p hp
  simp only [SMachine.nbs, SMachine.vals, stVals, SFrame.vals, List.flatMap_cons, Val.nbs, hinp,
    List.nil_append, List.append_nil, List.flatMap_nil] at hp
  exact hT p (by simpa [SMachine.nbs, SMachine.vals] using hp)

/-- **The two-phase search is sound (partial correctness).** If it proves the
claim from a phase-1 state `m` with input `inp`, then at every typed filling
and disp's answers, wherever the instance of `m` finishes with a type `T` and
the body finishes on the instance of `inp` with `v`, `v` is a member of `T`. -/
theorem formSearch_proved {fuel d2 : Nat} {A : Code} {B c : Tree} :
    ∀ (d : Nat) (m : SMachine) (inp : Val) (b : Bool),
    formSearch fuel d2 A B c d m inp = .proved b → inp.nbs = [] →
    ∀ σ φ, SymM.Typed σ → Truthful φ → Answered σ φ m →
    ∀ N T, mSettle (mAdvance (instM σ φ m) N) = .done T →
    ∀ v k, EvalDisp c (inst σ φ inp) v k → TyMem T v
  | 0, _, _, _, h => by simp [formSearch] at h
  | d + 1, m, inp, b, h => by
    intro hinp σ φ hσ hT hAm N T hN v kv hc
    have hsim := smRun_sim fuel m
    have hcov := smRun_cover fuel m
    simp only [formSearch] at h
    split at h
    · rename_i T0 k calls e
      rw [e] at hsim hcov
      obtain ⟨h1, h2⟩ := hsim σ φ
      have hC := h2 hT ⟨N, T, hN⟩
      have hT0 := ((h1 hC).done_of hN).2
      simp only [instM, Outcome.machine, mAdvance_done, mSettle_done, Machine.done.injEq] at hT0
      subst hT0
      have hA0 : Answered σ φ (.done T0) := answered_cover hcov hAm hC
      split at h
      · obtain ⟨b', hj, _⟩ := andFree_proved h
        obtain ⟨T', v', e', hm⟩ := smSearch_proved piV2_stable d2 _ _ b' hj σ φ hσ hT
          (answered_judge hinp hA0) kv _ (judge_reach hc)
        cases e'
        exact hm
      · split at h
        · split at h
          · rename_i alts ht
            obtain ⟨b', hcomb, _⟩ := andFree_proved h
            obtain ⟨alt, ha, σ', hσ', hA', hm', hi', hn'⟩ := branch_inst hσ ht hA0 hinp
            obtain ⟨b'', hbr, _⟩ := combine_proved hcomb _ (List.mem_map_of_mem ha)
            refine formSearch_proved d _ _ _ hbr hn' σ' φ hσ' hT hA' 0 _ ?_ v kv (by rw [hi']; exact hc)
            rw [hm']
            rfl
          · simp at h
        · simp at h
    · rename_i s m' k calls e
      rw [e] at hsim hcov
      obtain ⟨h1, h2⟩ := hsim σ φ
      have hC := h2 hT ⟨N, T, hN⟩
      have hAm' : Answered σ φ m' := answered_cover hcov hAm hC
      have hN' := ((h1 hC).done_of hN).2
      simp only [Outcome.machine] at hN'
      split at h
      · rename_i alts ht
        obtain ⟨b', hcomb, _⟩ := andFree_proved h
        obtain ⟨alt, ha, σ', hσ', hA', hm', hi', hn'⟩ := branch_inst hσ ht hAm' hinp
        obtain ⟨b'', hbr, _⟩ := combine_proved hcomb _ (List.mem_map_of_mem ha)
        refine formSearch_proved d _ _ _ hbr hn' σ' φ hσ' hT hA' (N - (k + charges σ φ calls)) T ?_ v kv (by rw [hi']; exact hc)
        rw [hm']
        exact hN'
      · simp at h
    · simp at h
    · simp at h

/-- **Proved without calls, the two-phase search is total**: the instance of
the family finishes with a type, the body finishes, and its value is a member. -/
theorem formSearch_total {fuel d2 : Nat} {A : Code} {B c : Tree} :
    ∀ (d : Nat) (m : SMachine) (inp : Val),
    formSearch fuel d2 A B c d m inp = .proved true → inp.nbs = [] →
    ∀ σ φ, SymM.Typed σ → Answered σ φ m →
    ∃ N T, mSettle (mAdvance (instM σ φ m) N) = .done T ∧
      ∃ v k, EvalDisp c (inst σ φ inp) v k ∧ TyMem T v
  | 0, _, _, h => by simp [formSearch] at h
  | d + 1, m, inp, h => by
    intro hinp σ φ hσ hAm
    have hsim := smRun_sim fuel m
    have hcov := smRun_cover fuel m
    simp only [formSearch] at h
    split at h
    · rename_i T0 k calls e
      rw [e] at hsim hcov
      have hcalls : calls = [] := by
        split at h
        · obtain ⟨_, _, hb⟩ := andFree_proved h
          simpa using (hb rfl).1
        · split at h
          · split at h
            · obtain ⟨_, _, hb⟩ := andFree_proved h
              simpa using (hb rfl).1
            · simp at h
          · simp at h
      subst hcalls
      have hR := (hsim σ φ).1 (answers_nil σ φ)
      have hA0 : Answered σ φ (.done T0) := answered_cover hcov hAm (answers_nil σ φ)
      refine ⟨_, inst σ φ T0, hR.1, ?_⟩
      split at h
      · obtain ⟨b', hj, hb⟩ := andFree_proved h
        obtain ⟨_, rfl⟩ := hb rfl
        obtain ⟨N2, R, hN2, T', v', e', hm⟩ :=
          smSearch_total piV2_stable d2 _ _ hj σ φ hσ (answered_judge hinp hA0)
        obtain ⟨v, kv, hv, rfl⟩ := judge_back hN2
        simp only [Tree.fork.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact ⟨v, kv, hv, hm⟩
      · split at h
        · split at h
          · rename_i alts ht
            obtain ⟨b', hcomb, hb⟩ := andFree_proved h
            obtain ⟨_, rfl⟩ := hb rfl
            obtain ⟨alt, ha, σ', hσ', hA', hm', hi', hn'⟩ := branch_inst hσ ht hA0 hinp
            obtain ⟨b'', hbr, hb3⟩ := combine_proved hcomb _ (List.mem_map_of_mem ha)
            obtain rfl := hb3 rfl
            obtain ⟨N', T', hN', v, kv, hv, hm⟩ := formSearch_total d _ _ hbr hn' σ' φ hσ' hA'
            rw [hm'] at hN'
            simp only [instM, mAdvance_done, mSettle_done, Machine.done.injEq] at hN'
            subst hN'
            rw [hi'] at hv
            exact ⟨v, kv, hv, hm⟩
          · simp at h
        · simp at h
    · rename_i s m' k calls e
      rw [e] at hsim hcov
      split at h
      · rename_i alts ht
        obtain ⟨b', hcomb, hb'⟩ := andFree_proved h
        obtain ⟨hcalls, rfl⟩ := hb' rfl
        have hc0 : calls = [] := by simpa using hcalls
        subst hc0
        have hR := (hsim σ φ).1 (answers_nil σ φ)
        have hAm' : Answered σ φ m' := answered_cover hcov hAm (answers_nil σ φ)
        obtain ⟨alt, ha, σ', hσ', hA', hm', hi', hn'⟩ := branch_inst hσ ht hAm' hinp
        obtain ⟨b'', hbr, hb3⟩ := combine_proved hcomb _ (List.mem_map_of_mem ha)
        obtain rfl := hb3 rfl
        obtain ⟨N, T, hN, v, kv, hv, hm⟩ := formSearch_total d _ _ hbr hn' σ' φ hσ' hA'
        rw [hm'] at hN
        rw [hi'] at hv
        refine ⟨k + charges σ φ [] + N, T, ?_, v, kv, hv, hm⟩
        rw [mAdvance_add, mAdvance_congr hR.1]
        exact hN
      · simp at h
    · simp at h
    · simp at h

/-- **A refutation is a ground rejection**: a member on which disp's evaluator
runs `pairT B c` to a pair the judge rejects. -/
theorem formSearch_refuted {fuel d2 : Nat} {A : Code} {B c : Tree} :
    ∀ (d : Nat) (m : SMachine) (inp : Val) (t : Tree),
    formSearch fuel d2 A B c d m inp = .refuted t →
    A.Mem t ∧ ∃ r k, EvalDisp (FormWalk.pairT B c) t r k ∧ piV2 (.known r) = false
  | 0, _, _, _, h => by simp [formSearch] at h
  | d + 1, m, inp, t, h => by
    simp only [formSearch] at h
    split at h
    · split at h
      · exact smSearch_refuted d2 _ _ t (andFree_refuted h)
      · split at h
        · split at h
          · obtain ⟨alt, _, e⟩ := List.mem_map.1 (combine_refuted (andFree_refuted h))
            exact formSearch_refuted d _ _ t e
          · simp at h
        · simp at h
    · split at h
      · obtain ⟨alt, _, e⟩ := List.mem_map.1 (combine_refuted (andFree_refuted h))
        exact formSearch_refuted d _ _ t e
      · simp at h
    · simp at h
    · simp at h

theorem inst_claim (A : Code) (n : Tree) (φ : Tree → Tree → Tree × Nat) :
    inst (claimFill A n) φ (.sym A 0) = n := by
  simp [inst, claimFill, upd]

/-- **The two-phase former is sound.** A `Π` claim it proves holds at every
member of the domain (as partial correctness). -/
theorem twoPi_sound {fuel d1 d2 : Nat} {A : Code} {B c : Tree} {b : Bool}
    (h : twoPi fuel d1 d2 A B c = .proved b) : PiHolds A B c := by
  intro n hn T v k₁ k₂ hB hc
  refine formSearch_proved d1 _ _ b h rfl (claimFill A n) dispAns (typed_claimFill hn)
    dispAns_truthful (answered_claim _ _ B A) k₁ T ?_ v k₂ (by rw [inst_claim]; exact hc)
  rw [instM_claim]
  exact (evalDisp_iff_reach.1 hB).1

/-- **Proved without calls, it is total.** -/
theorem twoPi_total {fuel d1 d2 : Nat} {A : Code} {B c : Tree}
    (h : twoPi fuel d1 d2 A B c = .proved true) :
    ∀ n, A.Mem n → ∃ T v k₁ k₂, EvalDisp B n T k₁ ∧ EvalDisp c n v k₂ ∧ TyMem T v := by
  intro n hn
  obtain ⟨N, T, hN, v, k₂, hv, hm⟩ := formSearch_total d1 _ _ h rfl (claimFill A n) dispAns
    (typed_claimFill hn) (answered_claim _ _ B A)
  rw [instM_claim] at hN
  rw [inst_claim] at hv
  obtain ⟨r, k₁, hE, _, e⟩ := reach_back N B n [] T hN
  simp only [mDeliver, mAdvance_done, mSettle_done, Machine.done.injEq] at e
  subst e
  exact ⟨r, v, k₁, k₂, hE, hv, hm⟩

/-- **A refutation is a ground counterexample.** -/
theorem twoPi_refuted {fuel d1 d2 : Nat} {A : Code} {B c t : Tree}
    (h : twoPi fuel d1 d2 A B c = .refuted t) :
    A.Mem t ∧ ∃ T v k₁ k₂, EvalDisp B t T k₁ ∧ EvalDisp c t v k₂ ∧ ¬ TyMem T v := by
  obtain ⟨ht, r, k, hr, hc⟩ := formSearch_refuted d1 _ _ t h
  obtain ⟨T, v, hB, hcv, rfl⟩ := FormWalk.pairT_inv hr.evalD
  obtain ⟨k₁, hB'⟩ := hB.disp
  obtain ⟨k₂, hc'⟩ := hcv.disp
  refine ⟨ht, T, v, k₁, k₂, hB', hc', fun hm => ?_⟩
  rw [piV2_known, hm] at hc
  cases hc

/-- A ground counterexample refutes the claim. -/
theorem refutes {A : Code} {B c t : Tree}
    (h : A.Mem t ∧ ∃ T v k₁ k₂, EvalDisp B t T k₁ ∧ EvalDisp c t v k₂ ∧ ¬ TyMem T v) :
    ¬ PiHolds A B c := by
  obtain ⟨ht, T, v, k₁, k₂, hB, hc, hT⟩ := h
  exact not_piHolds ht hB hc hT

/-- **The two-phase and one-program formers never contradict each other**: at
any fuels and depths, neither proves a claim the other refutes. -/
theorem twoPi_symPi_compat {fuel d1 d2 fuel' depth : Nat} {A : Code} {B c t : Tree} {b : Bool} :
    (twoPi fuel d1 d2 A B c = .proved b → symPi fuel' depth A B c ≠ .refuted t ∧
      symPi2 fuel' depth A B c ≠ .refuted t) ∧
    (symPi fuel' depth A B c = .proved b → twoPi fuel d1 d2 A B c ≠ .refuted t) ∧
    (symPi2 fuel' depth A B c = .proved b → twoPi fuel d1 d2 A B c ≠ .refuted t) := by
  refine ⟨fun h => ⟨fun h' => refutes (symPi_refuted h') (twoPi_sound h),
      fun h' => refutes (symPi2_refuted h') (twoPi_sound h)⟩,
    fun h h' => refutes (twoPi_refuted h') (symPi_sound h),
    fun h h' => refutes (twoPi_refuted h') (symPi2_sound h)⟩

/-! ### Where the phases agree and where they differ -/

/-- **On row B and `depFam` the two-phase former gives `FormWalk`'s verdicts**:
both row-B claims refuted at `zero`. -/
theorem two_rowB :
    twoPi 30 3 3 .nat rowB reflFn = .refuted .leaf ∧
    twoPi 30 3 3 .nat rowBIf reflFn = .refuted .leaf := by
  refine ⟨by decide, by decide⟩

/-- The dependent claim of `FormWalk.dep_symbolic`, proved with no call, on
naturals and on all trees: phase 1 splits where `depFam` compares the
hypothesis, and phase 2 judges `refl` on each branch. -/
theorem two_dep :
    twoPi 40 3 3 .nat depFam reflFn = .proved true ∧
    twoPi 40 3 3 .tree depFam reflFn = .proved true := by
  refine ⟨by decide, by decide⟩

/-- `{n} => Eq n n`, as `λx. △ x x`. -/
def eqSelf : Tree := FormWalk.pairT dispI dispI

/-- **`Π n. Eq n n` with `refl`.** The codomain formed on the symbol is
`Eq h h`. `symPi`'s judge reads only known codomains and `Tree`, so it leaves
the claim `Open`; the two-phase former, whose judge reads `Eq h h` by `teqV`,
proves it at depth `1`, so with no split, and so does the one-program former
with the same judge. The difference is the judge's, not the phases'. -/
theorem two_eqSelf :
    twoPi 30 1 1 .nat eqSelf reflFn = .proved true ∧
    symPi2 30 1 .nat eqSelf reflFn = .proved true ∧
    symPi 30 3 .nat eqSelf reflFn =
      .open_ (.rejected (.hfork (.hfork (.sym .nat 0) (.sym .nat 0)) (.known .leaf))) := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Fuel per phase.** Each phase has its own fuel, and phase 1 does not run
`pairT`'s own steps: at fuel `5` the two-phase former proves `Π n. Eq n n`,
where the one-program former with the same judge runs out until fuel `7`. -/
theorem two_fuel :
    twoPi 5 3 3 .nat eqSelf reflFn = .proved true ∧
    symPi2 6 3 .nat eqSelf reflFn = .open_ .fuel ∧
    symPi2 7 3 .nat eqSelf reflFn = .proved true := by
  refine ⟨by decide, by decide, by decide⟩

/-- **A codomain that is the hypothesis is split in phase 1.**
`Π (b : Bool). b` with `{_} => refl`: the codomain formed is the symbol, not a
type; phase 1 splits it, and `true` (`△`) is `False`, so the claim is refuted
at `true`. Both one-program formers finish with the pair `△ b refl`, which their
search does not split, and stay `Open`. The same holds over `Nat`, at `zero`. -/
theorem two_codSplit :
    twoPi 30 3 3 .bool dispI reflFn = .refuted .leaf ∧
    symPi 30 3 .bool dispI reflFn = .open_ (.rejected (.hfork (.sym .bool 0) (.known .leaf))) ∧
    symPi2 30 3 .bool dispI reflFn = .open_ (.rejected (.hfork (.sym .bool 0) (.known .leaf))) ∧
    twoPi 30 3 3 .nat dispI reflFn = .refuted .leaf := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- `{f} => tree_eq (f t) zero` on a function hypothesis, with `t = △`: disp's
`{f} => f t` (`dispApply`) followed by `isZeroT`, as `λx. isZeroT (dispApply x)`. -/
def readCall : Tree := .fork (.stem (.fork .leaf isZeroT)) dispApply

/-- **Phase 1 can be stuck before the body runs.** A codomain that reads the
shape of a call answer, `{f} => tree_eq (f t) zero` at `f : Nat → Nat`, stops
at the neutral `f t`, which is never split. The two-phase former is `Open`
there, with the same reason as the one-program former. -/
theorem two_stuck :
    twoPi 30 3 3 (.arr .nat .nat) readCall reflFn =
      .open_ (.opaque (.app (.sym (.arr .nat .nat) 0) (.known .leaf))) ∧
    symPi 30 3 (.arr .nat .nat) readCall reflFn =
      .open_ (.opaque (.app (.sym (.arr .nat .nat) 0) (.known .leaf))) := by
  refine ⟨by decide, by decide⟩

/-- **A codomain that compares the hypothesis with its stand-in.**
`Π (n : Nat). Eq n e`, with `e = hypEnc`, `WalkModel`'s schematic stand-in, is
false at every natural, as `e` is not one. The native former forms `Eq e e` on
the stand-in and accepts `{n} => refl`. Phase 1 forms `Eq h e`, which `teqV`
decides different (`e` is outside `Nat`), so phase 2 does not accept `refl`;
the claim stays `Open`, as no ground input has been reached. -/
theorem two_forge :
    nativePi 20 3 hypEnc .nat (eqFam dispI hypEnc) reflFn = true ∧
    ¬ PiHolds .nat (eqFam dispI hypEnc) reflFn ∧
    twoPi 30 3 3 .nat (eqFam dispI hypEnc) reflFn =
      .open_ (.rejected (.hfork (.hfork (.sym .nat 0) (.known hypEnc)) (.known .leaf))) := by
  refine ⟨by decide, ?_, by decide⟩
  obtain ⟨k₁, h₁⟩ := (eqFam_eval (k := hypEnc) (dispI_eval .leaf).evalD).disp
  obtain ⟨k₂, h₂⟩ := (reflFn_eval .leaf).disp
  exact not_piHolds IsNat.zero h₁ h₂ (by decide)

/-! ## Elim frames -/

/-! ### The walker's eliminator branch on a neutral -/

/-- An eliminator head as the walker reads it (`elim_ind`, `elim_motive`,
`elim_arity`): the inductive type's code, the motive, and the number of arms. -/
structure EHead where
  ind : Code
  motive : Tree
  arity : Nat
  deriving DecidableEq, Repr

/-- A frame on a neutral: `Elim (pair E arms)`. -/
inductive NFrame where
  | elim (E : EHead) (arms : List Tree)
  deriving DecidableEq, Repr

/-- A neutral: a hypothesis of a code, its name, and the frames pushed on it. -/
structure Neutral where
  code : Code
  name : Nat
  frames : List NFrame
  deriving DecidableEq, Repr

/-- Push a frame. -/
def Neutral.push (x : Neutral) (fr : NFrame) : Neutral := { x with frames := x.frames ++ [fr] }

/-- What the walker holds in its eliminator branch: a tree, a neutral, an
eliminator head, or the pending `elim_stuck` state `(E, scrutinee, arms so far)`. -/
inductive WV where
  | tree (t : Tree)
  | neu (x : Neutral)
  | head (E : EHead)
  | chain (E : EHead) (x : Neutral) (args : List Tree)
  deriving DecidableEq, Repr

/-- **The walker's eliminator branch on a neutral** (kernel.disp:452–453, and
`elim_stuck`, 329–335): an eliminator head applied to a neutral pushes
`Elim (E, [])` at arity `0` and otherwise starts collecting; each further
argument is appended, and when there are `arity` of them the frame
`Elim (E, args)` is pushed on the scrutinee. Other applications are not
modelled here. -/
def wElim : WV → WV → Option WV
  | .head E, .neu x => some (if E.arity = 0 then .neu (x.push (.elim E [])) else .chain E x [])
  | .chain E x args, .tree a =>
    some (if (args ++ [a]).length = E.arity then .neu (x.push (.elim E (args ++ [a])))
      else .chain E x (args ++ [a]))
  | _, _ => none

/-- Feed the walker trees one at a time. -/
def wFeed : Option WV → List Tree → Option WV
  | w, [] => w
  | w, a :: as => wFeed (w.bind fun v => wElim v (.tree a)) as

theorem wFeed_chain (E : EHead) (x : Neutral) :
    ∀ (rest args : List Tree), (args ++ rest).length = E.arity → args.length < E.arity →
    wFeed (some (.chain E x args)) rest = some (.neu (x.push (.elim E (args ++ rest))))
  | [], args, h1, h2 => by simp at h1; omega
  | [a], args, h1, _ => by
    have he : (args ++ [a]).length = E.arity := by simpa using h1
    show wFeed ((some (WV.chain E x args)).bind fun v => wElim v (.tree a)) [] = _
    simp only [Option.bind_some, wElim, he, ↓reduceIte]
    rfl
  | a :: b :: rest, args, h1, h2 => by
    have hne : (args ++ [a]).length ≠ E.arity := by simp at h1 ⊢; omega
    have step : wFeed (some (.chain E x args)) (a :: b :: rest) =
        wFeed (some (.chain E x (args ++ [a]))) (b :: rest) := by
      show wFeed ((some (WV.chain E x args)).bind fun v => wElim v (.tree a)) (b :: rest) = _
      simp only [Option.bind_some, wElim, hne, ↓reduceIte]
    rw [step, wFeed_chain E x (b :: rest) (args ++ [a]) (by simpa using h1)
      (by simp at h1 ⊢; omega)]
    simp

/-- **The walker pushes one `Elim` frame holding exactly the arms**: an
eliminator head of arity `n > 0` applied to a neutral, then to `n` trees, leaves
the neutral with the frame `Elim (E, arms)` pushed. -/
theorem walker_push (E : EHead) (x : Neutral) (arms : List Tree) (hlen : arms.length = E.arity)
    (hpos : 0 < E.arity) :
    wFeed (wElim (.head E) (.neu x)) arms = some (.neu (x.push (.elim E arms))) := by
  have h0 : wElim (.head E) (.neu x) = some (.chain E x []) := by
    simp [wElim, Nat.pos_iff_ne_zero.1 hpos]
  rw [h0]
  simpa using wFeed_chain E x arms [] (by simpa using hlen) (by simpa using hpos)

/-! ### Eliminators with their arms -/

/-- disp's `Bool.elim` with the arms applied, as a program of the scrutinee:
`{b} => triage tc ({_} => fc) ({_, _} => tc) b`, the triage
`△ (△ tc (K fc)) (K (K tc))`. -/
def boolElimT (tc fc : Tree) : Tree := .fork (.fork tc (.fork .leaf fc)) (.fork .leaf (.fork .leaf tc))

theorem boolElimT_true (tc fc : Tree) : EvalDisp (boolElimT tc fc) trueT tc 1 := .tleaf _ _ _

theorem boolElimT_false (tc fc : Tree) : EvalDisp (boolElimT tc fc) falseT fc 2 := .tstem (.k _ _)

/-- The triage of the model Nat eliminator (after disp's `Nat.elim`) on the scrutinee, for the eliminator
`self`: `triage z ({_} => z) ({_, k} => s k (self k)) n`, with `s k (self k)`
as `S s self k`: `△ (△ z (K z)) (K (S s self))`. -/
def natBody (z s self : Tree) : Tree := .fork (.fork z (.fork .leaf z)) (.fork .leaf (.fork (.stem s) self))

/-- The step whose fixed point is the model Nat eliminator with the arms `z` and `s` built
in: `S (K (△ (△ z (K z)))) (S (K (△ △)) (△ (△ s)))`, which on `self` builds
`natBody z s self`. -/
def natElimStep (z s : Tree) : Tree :=
  .fork (.stem (.fork .leaf (.stem (.fork z (.fork .leaf z)))))
    (.fork (.stem (.fork .leaf (.stem .leaf))) (.stem (.stem s)))

theorem natElimStep_eval (z s self : Tree) : EvalD (natElimStep z s) self (natBody z s self) :=
  .s (.k _ _) (fun _ e => by cases e)
    (.s (.k _ _) (fun _ e => by cases e) (.stem _ _) (.stem _ _)) (.stem _ _)

/-- **The model Nat eliminator with the arms `z` and `s`** (a model of `nat_rec` with
built-in arms, not disp's compiled `Nat.elim`), as a program of the scrutinee:
the fixed point of `natElimStep z s`. -/
def natElimT (z s : Tree) : Tree := fixOf (natElimStep z s)

theorem natElim_fold {z s n r : Tree} {m : Nat} (h : EvalDisp (natBody z s (natElimT z s)) n r m) :
    ∃ k, EvalDisp (natElimT z s) n r k := by
  obtain ⟨m1, h1⟩ := (natElimStep_eval z s (natElimT z s)).disp
  obtain ⟨k, hk, _⟩ := fixT_fold_disp h1 h
  exact ⟨k, hk⟩

/-- On `zero` it answers the base. -/
theorem natElim_zero (z s : Tree) : ∃ k, EvalDisp (natElimT z s) .leaf z k :=
  natElim_fold (.tleaf _ _ _)

/-- On `succ k` it answers `s k (self k)`. -/
theorem natElim_succ {z s k ih g r : Tree} {a b c : Nat} (hE : EvalDisp (natElimT z s) k ih a)
    (hs : EvalDisp s k g b) (hg : EvalDisp g ih r c) :
    ∃ n, EvalDisp (natElimT z s) (.fork .leaf k) r n := by
  have hS : ∃ n, EvalDisp (.fork (.stem s) (natElimT z s)) k r n := by
    by_cases hK : ∃ w, g = .fork .leaf w
    · obtain ⟨w, rfl⟩ := hK
      cases hg
      exact ⟨_, .sk hs⟩
    · exact ⟨_, .s hs (fun w e => hK ⟨w, e⟩) hE hg⟩
  obtain ⟨n, hn⟩ := hS
  exact natElim_fold (.tfork (.k _ _) hn)

/-- **The K-discard**: when `s k` is `K w`, `succ k` answers `w`, and
`self k` is not run. -/
theorem natElim_succK {z s k w : Tree} {b : Nat} (hs : EvalDisp s k (.fork .leaf w) b) :
    ∃ n, EvalDisp (natElimT z s) (.fork .leaf k) w n :=
  natElim_fold (.tfork (.k _ _) (.sk hs))

/-! ### The arms judged at the gate's types -/

/-- The family `B` forms, on `n`, a type of which `v` is a member. -/
def FormsMem (B n v : Tree) : Prop := ∃ T k, EvalDisp B n T k ∧ TyMem T v

/-- The step arm judged at `Π k. B k → B (succ k)`, **totally**: on every
natural `k` and every member `ih` of `B k`, `s k ih` finishes in `B (succ k)`. -/
def StepOK (B s : Tree) : Prop :=
  ∀ k, IsNat k → ∀ ih, FormsMem B k ih →
    ∃ g r a b, EvalDisp s k g a ∧ EvalDisp g ih r b ∧ FormsMem B (.fork .leaf k) r

/-- **The arms an `Elim` frame holds, judged at the gate's types** (disp's
`respond_face` on an `Elim` frame, with `Bool.gate` and `Nat.gate`):
`B true` and `B false` for `Bool`; `B zero` and `Π k. B k → B (succ k)` for
`Nat`. Other codes have no eliminator here. -/
def ArmsOK : Code → Tree → List Tree → Prop
  | .bool, B, [tc, fc] => FormsMem B trueT tc ∧ FormsMem B falseT fc
  | .nat, B, [z, s] => FormsMem B .leaf z ∧ StepOK B s
  | _, _, _ => False

/-- The eliminator with its arms, as a program of the scrutinee. -/
def elimProg : Code → List Tree → Option Tree
  | .bool, [tc, fc] => some (boolElimT tc fc)
  | .nat, [z, s] => some (natElimT z s)
  | _, _ => none

theorem boolElim_total {B tc fc : Tree} (h : FormsMem B trueT tc ∧ FormsMem B falseT fc) :
    ∀ n, Code.Mem .bool n → ∃ r k, EvalDisp (boolElimT tc fc) n r k ∧ FormsMem B n r := by
  intro n hn
  rcases hn with rfl | rfl
  · exact ⟨tc, 1, boolElimT_true tc fc, h.1⟩
  · exact ⟨fc, 2, boolElimT_false tc fc, h.2⟩

theorem natElim_total {B z s : Tree} (hz : FormsMem B .leaf z) (hs : StepOK B s) :
    ∀ n, IsNat n → ∃ r k, EvalDisp (natElimT z s) n r k ∧ FormsMem B n r := by
  intro n hn
  induction hn with
  | zero =>
    obtain ⟨k, hk⟩ := natElim_zero z s
    exact ⟨z, k, hk, hz⟩
  | @succ k hk ih =>
    obtain ⟨r, a, hE, hm⟩ := ih
    obtain ⟨g, r', b, c, hsg, hg, hm'⟩ := hs k hk r hm
    obtain ⟨n, hn⟩ := natElim_succ hE hsg hg
    exact ⟨r', n, hn, hm'⟩

/-- **The eliminator is total and lands in the motive**: with the arms judged,
on every member `n` the eliminator finishes, and its answer is a member of the
type `B n`, which is formed. -/
theorem elim_total {c : Code} {B : Tree} {arms : List Tree} (h : ArmsOK c B arms) :
    ∃ E, elimProg c arms = some E ∧ ∀ n, c.Mem n → ∃ r k, EvalDisp E n r k ∧ FormsMem B n r := by
  cases c with
  | bool =>
    match arms, h with
    | [tc, fc], h => exact ⟨_, rfl, boolElim_total h⟩
  | nat =>
    match arms, h with
    | [z, s], h => exact ⟨_, rfl, natElim_total h.1 h.2⟩
  | tree => exact h.elim
  | arr _ _ => exact h.elim
  | quot _ _ => exact h.elim

/-- **And so it inhabits `Π n. B n`**, as partial correctness. -/
theorem elim_sound {c : Code} {B : Tree} {arms : List Tree} (h : ArmsOK c B arms) :
    ∃ E, elimProg c arms = some E ∧ PiHolds c B E := by
  obtain ⟨E, hE, hT⟩ := elim_total h
  refine ⟨E, hE, fun n hn T v k₁ k₂ hB hv => ?_⟩
  obtain ⟨r, k, hr, T', k', hB', hm⟩ := hT n hn
  rw [(hv.det hr).1, (hB.det hB').1]
  exact hm

/-- The instance of a neutral's frames at a filling `n` of its hypothesis: each
`Elim` frame runs the eliminator with its arms on the value so far. -/
def FramesInst : List NFrame → Tree → Tree → Prop
  | [], n, r => r = n
  | .elim E arms :: rest, n, r =>
    ∃ P m k, elimProg E.ind arms = some P ∧ EvalDisp P n m k ∧ FramesInst rest m r

/-- **The `Elim` frame is sound.** Let the walker eliminate a hypothesis `x`
of code `E.ind`, with no frames, by a head of arity `n > 0`, given `n` arms:
it pushes `Elim (E, arms)` (`walker_push`). If the arms are judged at the
gate's types for the motive `E.motive`, then at every member filling the
hypothesis, the frame's instance, the eliminator run on the member, is a
member of the motive's type there. The neutral is typed `B h` without a split
of `h`. -/
theorem elimFrame_sound (E : EHead) (k : Nat) (arms : List Tree) (hlen : arms.length = E.arity)
    (hpos : 0 < E.arity) (hA : ArmsOK E.ind E.motive arms) :
    wFeed (wElim (.head E) (.neu ⟨E.ind, k, []⟩)) arms =
      some (.neu ⟨E.ind, k, [.elim E arms]⟩) ∧
    ∀ n, E.ind.Mem n → ∀ r, FramesInst [.elim E arms] n r →
      ∀ T k', EvalDisp E.motive n T k' → TyMem T r := by
  refine ⟨walker_push E _ arms hlen hpos, ?_⟩
  intro n hn r hr T k' hB
  obtain ⟨P, m, kp, hP, hm, e⟩ := hr
  simp only [FramesInst] at e
  subst e
  obtain ⟨P', hP', hT⟩ := elim_total hA
  rw [hP] at hP'
  cases hP'
  obtain ⟨r', k'', hr', T', k''', hB', hmem⟩ := hT n hn
  rw [(hm.det hr').1, (hB.det hB').1]
  exact hmem

/-! ### A decided check of `Bool` arms, and examples -/

/-- The `Bool` arms checked by running the motive on `true` and `false`. -/
def armsCheck (fuel : Nat) (B tc fc : Tree) : Bool :=
  match runDisp fuel B trueT, runDisp fuel B falseT with
  | some (T₁, _), some (T₂, _) => tyMemB T₁ tc && tyMemB T₂ fc
  | _, _ => false

theorem armsCheck_sound {fuel : Nat} {B tc fc : Tree} (h : armsCheck fuel B tc fc = true) :
    ArmsOK .bool B [tc, fc] := by
  unfold armsCheck at h
  split at h
  · rename_i T₁ k₁ T₂ k₂ h₁ h₂
    simp only [Bool.and_eq_true] at h
    exact ⟨⟨T₁, k₁, runDisp_sound _ _ _ _ _ h₁, h.1⟩, ⟨T₂, k₂, runDisp_sound _ _ _ _ _ h₂, h.2⟩⟩
  · cases h

/-- The motive `{b} => if b { Eq Bool b true } else { Tree }`, as the triage
`△ (△ (Eq true true) (K Tree)) (K (K Tree))`. -/
def boolMotive : Tree := .fork (.fork (eqTy trueT trueT) (.fork .leaf treeTy)) (.fork .leaf (.fork .leaf treeTy))

/-- An eliminator head for `Bool` with that motive. -/
def boolHead : EHead := ⟨.bool, boolMotive, 2⟩

/-- **A dependent `Bool` claim by an `Elim` frame, and by splitting.** The
walker pushes `Elim (E, [refl, false])` after two arms; the arms check at
`Eq true true` and `Tree`, so the frame is typed with no split. The symbolic
former proves the same claim by splitting `b`: at depth `1`, with no split, it
is `Open`. With the arms swapped, the check fails, and the symbolic former
refutes at `true`. -/
theorem bool_elim_examples :
    wFeed (wElim (.head boolHead) (.neu ⟨.bool, 0, []⟩)) [reflT, falseT] =
      some (.neu ⟨.bool, 0, [.elim boolHead [reflT, falseT]]⟩) ∧
    wFeed (wElim (.head boolHead) (.neu ⟨.bool, 0, []⟩)) [reflT] =
      some (.chain boolHead ⟨.bool, 0, []⟩ [reflT]) ∧
    armsCheck 10 boolMotive reflT falseT = true ∧
    symPi 20 3 .bool boolMotive (boolElimT reflT falseT) = .proved true ∧
    symPi 20 1 .bool boolMotive (boolElimT reflT falseT) = .open_ .depth ∧
    armsCheck 10 boolMotive falseT reflT = false ∧
    symPi 20 3 .bool boolMotive (boolElimT falseT reflT) = .refuted .leaf := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem bool_elim_holds : PiHolds .bool boolMotive (boolElimT reflT falseT) := by
  obtain ⟨E, hE, h⟩ := elim_sound (armsCheck_sound (fuel := 10) (by decide) :
    ArmsOK .bool boolMotive [reflT, falseT])
  cases hE
  exact h

/-- **`Π n. Eq n n` by `nat_rec`**, with the arms `refl` and `{_, _} => refl`:
the step arm is judged totally, and the eliminator is a member. -/
theorem natElim_eqSelf : PiHolds .nat eqSelf (natElimT reflT (.fork .leaf (.fork .leaf reflT))) := by
  have hm : ∀ n, FormsMem eqSelf n reflT := fun n => by
    obtain ⟨k, h⟩ := (FormWalk.pairT_eval (dispI_eval n).evalD (dispI_eval n).evalD).disp
    exact ⟨_, _, h, by simp [TyMem, tyMemB, reflT]⟩
  obtain ⟨E, hE, h⟩ := elim_sound (c := .nat) (B := eqSelf)
    (arms := [reflT, .fork .leaf (.fork .leaf reflT)])
    ⟨hm .leaf, fun k _ ih _ => ⟨_, reflT, 1, 1, .k _ _, .k _ _, hm _⟩⟩
  cases hE
  exact h

/-- **The eliminator computes `nat_rec`, on samples**: with the arms `zero`
and `{_, ih} => succ ih` (`FormWalk.succArm`), it copies `0`, `1`, `2`. -/
theorem natElim_samples :
    [Tree.leaf, oneD, twoD].all (fun x =>
      (runDisp 3000 (natElimT .leaf succArm) x).map Prod.fst == some x) = true := by
  decide

/-- The motive `{n} => if (tree_eq n zero) { Tree } else { False }`, on natural
inputs (on a stem it answers `Tree`). -/
def zeroTreeFam : Tree := .fork (.fork treeTy (.fork .leaf treeTy)) (.fork .leaf (.fork .leaf falseTy))

/-- A step arm with `divArm 0 ih` never finishing, and `K △` above:
`triage (fix idS) △ (K (K (K △)))`. -/
def divArm : Tree := .fork (.fork (fixOf idS) .leaf) (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))

/-- The step arm judged at `Π k. B k → B (succ k)` as partial correctness only. -/
def StepPartial (B s : Tree) : Prop :=
  ∀ k, IsNat k → ∀ ih, FormsMem B k ih →
    ∀ g r a b, EvalDisp s k g a → EvalDisp g ih r b → FormsMem B (.fork .leaf k) r

/-- **Judging the step only partially is not enough, with disp's K-discard**, for
the model Nat eliminator. For the motive `{n} => if (tree_eq n zero) { Tree }
else { False }` on naturals, the base `△` is a member of `B 0`, and `divArm`
passes the partial step judgement: `divArm 0 ih` never finishes, and above `0` the type `B k` is `False`. But
`nat_rec 2 △ divArm` answers `△`, because `divArm 1` is `K △` and the
K-discard skips `nat_rec 1`, which never finishes; `△` is not a member of
`B 2 = False`. -/
theorem natElim_partial_unsound :
    FormsMem zeroTreeFam .leaf .leaf ∧ StepPartial zeroTreeFam divArm ∧
      ¬ PiHolds .nat zeroTreeFam (natElimT .leaf divArm) := by
  refine ⟨⟨treeTy, 1, .tleaf _ _ _, rfl⟩, ?_, ?_⟩
  · intro k hk ih hih g r a b hs hg
    cases hk with
    | zero =>
      cases hs
      exact absurd hg (fixOf_idS_diverges _ _ _)
    | @succ k' _ =>
      obtain ⟨T, kT, hT, hm⟩ := hih
      have : EvalDisp zeroTreeFam (.fork .leaf k') falseTy 3 := .tfork (.k _ _) (.k _ _)
      rw [(hT.det this).1] at hm
      cases hm
  · obtain ⟨n, hn⟩ := natElim_succK (z := .leaf) (k := oneD) (w := .leaf)
      (s := divArm) (b := 3) (.tfork (.k _ _) (.k _ _))
    exact not_piHolds (IsNat.succ (IsNat.succ IsNat.zero)) (.tfork (.k _ _) (.k _ _) :
      EvalDisp zeroTreeFam twoD falseTy 3) hn (by decide)


end FormWalk2
end Tree
end TreeCalculus

/-
# The symbolic machine and the concrete one: a stuttering bisimulation

`SymReverse` relates the two machines by a lag, conditionally: its clauses
assume the calls of each symbolic step are answered, and a step with a call
that diverges has no concrete counterpart. Here the gap is closed one filling at
a time, by modelling calls in progress and divergence. **The run under a
filling** (`SStep`) is a transition system on configurations (`SCfg`): a
symbolic state with the filling it is read under, or a step pending on a call
that does not return. A step whose calls disp's evaluator finishes goes on as
the symbolic machine does; at a `Need` it goes on to the one branch the filling
follows, under a branch filling (`BranchInst`); a step with a call that never
finishes is pending, and stays pending. The concrete side is disp's paused
machine (`CStep`: `m_step` until finished). The relation (`InstR`) is
"instantiate the symbols" with the position inside a step: a concrete state is
related to a configuration when it is `i` steps into the configuration's step,
at its instance or strictly before the step's end (`InStep`; a call in progress
is such a state, strictly inside the step that takes the call whole), and a
pending configuration is related to the states of its instance's run, which
never finishes.

With disp's answers (or any truthful ones), `InstR` is a **stuttering
bisimulation in well-founded form** (`WFBisim`, `instR_wfBisim`) between the run
under a typed filling, on configurations whose run is never stuck, and the
concrete machine: related states show the same answer; a symbolic step is
matched by finitely many concrete steps (none when it costs nothing; from the
step's start, its dispatches plus its calls' charges, and from a concrete state
inside the step, what is left of it); a concrete step is matched by finitely
many symbolic steps, all free but at most the last; and neither side can take
infinitely many unmatched stuttering steps, the rank being the symbolic
measure, then what is left of the step in progress. (A pending configuration
waits forever, matched step by step by its diverging instance.) The relation is symmetric in the standard sense: its inverse
is one with the systems swapped (`WFBisim.symm`).

**The measure** (`sMeas`) is what the symbols of a state hide under the filling
(the sizes of their fillings, outside `nk`), plus the weight. A step that costs
the instance nothing lowers it (`sStep_meas`): a free live step hides no more
and is lighter (`sMeas_live`), and a split replaces a symbol read at a shape
position by an alternative that hides less than the symbol's filling
(`sMeas_split`). So under one filling, splits cannot follow one another forever
without a dispatch or a charged call between them; this is what makes the
backward clause finite.

* `vsz`, `msz`, `Val.vs`, `smStep_msz`   hidden size; a step counting no dispatch hides no
                                    more, and a `Need` names a symbol outside `nk` (`VisOK`)
* `msz_subst`, `alts_vsz`, `sMeas`, `sMeas_live`, `sMeas_split`, `sStep_meas`   **free steps
                                    lower the measure**, splits always
* `Star`, `InfPath`, `WFBisim`      finite and infinite runs; **stuttering bisimulation in
                                    well-founded form**: observations agree, each step of either
                                    side is matched by one step of the other, or by none at a
                                    lower rank on either side
* `WFBisim.symm`, `reach_bwd`, `reach_fwd`, `stop_fwd`, `inf_iff`   its inverse is one; finite
                                    runs of either side are matched, a stop is reached against a
                                    stop, and **infinite runs correspond**
* `CStep`, `cobs`, `SCfg`, `SStep`, `NeverStuck`, `stepCost`, `InStep`, `InstR`, `sobs`, `bisimRank`
                                    the concrete machine, **the run under a filling** with pending
                                    calls, the relation with steps in progress, and the rank
* `step_core`, `call_rel`, `pend_rel`   a step whose calls are answered, from a related pair,
                                    ends with the concrete step, contains it, or costs nothing; a
                                    step with an unanswered call is pending, and the instance
                                    diverges
* `instR_wfBisim`                   **the bisimulation**, for truthful answers
* `instR_inst`, `instR_progress`    the start of the relation; a related configuration without
                                    a step is `Done`
* `instR_result`                    **termination and results agree**: the concrete side
                                    finishes with `R` exactly when the run under the filling
                                    reaches `Done v`, under a branch filling `σ'`, with
                                    `inst σ' v = R`
* `instR_diverge`, `instR_pend`, `sStep_pend`   **divergence agrees**: the concrete side never
                                    finishes exactly when the run under the filling has an
                                    infinite path; a pending configuration means divergence, and a
                                    step is pending only on a call disp's evaluator does not finish
* `callOmega_pend`                  a function symbol filled with `omegaT` and applied: the
                                    step takes the call whole, the run is pending, the pair is
                                    related, and the instance diverges

Not proved here. The run under a filling is defined, not computed: whether a
step is pending asks whether a call finishes, and the branch at a split is the
one the filling follows. The symbolic machine (`smStep`) decides neither, and
the search (`smSearch`) runs every branch; how the run under a filling relates
to the search's paths (`Path`) is not proved here (it is in `SymBisimSearch`). The bisimulation covers only
configurations under a typed filling whose run is never stuck (`NeverStuck`), a
sufficient restriction that gives the symbolic side progress: a `Stuck` step
has no successor, and where its instance goes on, the run is not bisimilar to
it (where the instance stops too, e.g. a quotient symbol applied to `△`, whose
instance is `△ △`, it may be). "Never stuck" is a hypothesis, derived from
nothing (as in `SymReverse`; `SymProgress` derives it from the search tree). Typing is used only at splits. The
observation of a symbolic configuration is its instance's answer after settling
(`sobs`), so that a pending delivery such as `ret v []` counts as finished;
`instR_result` states the end syntactically (`Done v`). `WFBisim` is a sound
variant of Namjoshi's well-founded characterization of stuttering bisimulation,
asked in both directions: its rank is on pairs, where Namjoshi's also carries
the chosen successor, and its third alternative omits his guard that the
successor is unrelated. Its equivalence with the path-based definition is not
proved here, nor is its completeness; only the consequences above. The measure bounds the splits between
two steps that cost something, not the splits along a run: a counted step can
copy a value (the S rule copies its argument), so the measure can grow, and the
depth of the search tree is still not bounded here (`SymProgress` bounds it). The rank's second component
is classical (`gtop`, the furthest position a concrete state holds in a step: a
concrete run can come back to a state). Answers that are not truthful are not
covered: the bisimulation and the result and divergence correspondences
(`instR_wfBisim`, `instR_result`, `instR_diverge`, `instR_pend`) assume
`Truthful φ`; the matching lemmas assume instead that the calls concerned are
answered.
-/
import TreeCalculus.SymReverse

namespace TreeCalculus
namespace Tree
namespace SymM

/-! ## Hidden size: what the symbols of a state still hide -/

/-- Number of nodes. -/
def tsz : Tree → Nat
  | .leaf => 1
  | .stem t => tsz t + 1
  | .fork a b => tsz a + tsz b + 1

theorem tsz_pos (t : Tree) : 1 ≤ tsz t := by cases t <;> simp [tsz]

section
variable (g : SymId → Nat)

/-- The size a value hides behind its symbols, each weighed by `g`; a value
`nk f` hides nothing more (its K test is decided, and it is never split). -/
def vsz : Val → Nat
  | .known _ => 0
  | .sym c n => g (c, n)
  | .hstem a => vsz a
  | .hfork a b => vsz a + vsz b
  | .app f a => vsz f + vsz a
  | .nk _ => 0

def fsz : SFrame → Nat
  | .to a => vsz g a
  | .res f => vsz g f
  | .s b x => vsz g b + vsz g x

def ssz : List SFrame → Nat
  | [] => 0
  | fr :: rest => fsz g fr + ssz rest

/-- The hidden size of a state, in every register and frame. -/
def msz : SMachine → Nat
  | .done v => vsz g v
  | .run f x st => vsz g f + vsz g x + ssz g st
  | .ret v st => vsz g v + ssz g st

end

/-- The symbols of a value outside `nk`: those its hidden size counts. -/
def Val.vs : Val → List SymId
  | .known _ => []
  | .sym c n => [(c, n)]
  | .hstem a => a.vs
  | .hfork a b => a.vs ++ b.vs
  | .app f a => f.vs ++ a.vs
  | .nk _ => []

def SFrame.vs : SFrame → List SymId
  | .to a => a.vs
  | .res f => f.vs
  | .s b x => b.vs ++ x.vs

def stVs : List SFrame → List SymId
  | [] => []
  | fr :: rest => fr.vs ++ stVs rest

def SMachine.vs : SMachine → List SymId
  | .done v => v.vs
  | .run f x st => f.vs ++ x.vs ++ stVs st
  | .ret v st => v.vs ++ stVs st

section
variable {g : SymId → Nat}

theorem vsz_mkStem (a : Val) : vsz g (mkStem a) = vsz g a := by cases a <;> rfl

theorem vsz_mkFork (a b : Val) : vsz g (mkFork a b) = vsz g a + vsz g b := by
  cases a <;> cases b <;> rfl

theorem vsz_view_stem {v a : Val} (h : view v = some (.stem a)) : vsz g v = vsz g a := by
  cases v with
  | known t => cases t <;> simp_all [view, vsz] <;> (subst h; rfl)
  | hstem b => simp only [view, Option.some.injEq, VShape.stem.injEq] at h; subst h; rfl
  | _ => simp_all [view]

theorem vsz_view_fork {v a b : Val} (h : view v = some (.fork a b)) :
    vsz g v = vsz g a + vsz g b := by
  cases v with
  | known t =>
    cases t <;> simp only [view, Option.some.injEq, VShape.fork.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | hfork c d => simp only [view, Option.some.injEq, VShape.fork.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | _ => simp_all [view]

theorem vs_view_stem {v a : Val} (h : view v = some (.stem a)) : ∀ s ∈ a.vs, s ∈ v.vs := by
  cases v with
  | known t => cases t <;> simp only [view, Option.some.injEq, VShape.stem.injEq, reduceCtorEq] at h <;> subst h <;> simp [Val.vs]
  | hstem b => simp only [view, Option.some.injEq, VShape.stem.injEq] at h; subst h; exact fun _ h => h
  | _ => simp_all [view]

theorem vs_view_fork {v a b : Val} (h : view v = some (.fork a b)) :
    (∀ s ∈ a.vs, s ∈ v.vs) ∧ ∀ s ∈ b.vs, s ∈ v.vs := by
  cases v with
  | known t =>
    cases t <;> simp only [view, Option.some.injEq, VShape.fork.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Val.vs]
  | hfork c d =>
    simp only [view, Option.some.injEq, VShape.fork.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_right _ h⟩
  | _ => simp_all [view]

theorem kProbe_yes_vsz {v w : Val} (h : kProbe v = .yes w) : vsz g w ≤ vsz g v := by
  cases hv : view v with
  | none => simp only [kProbe, hv] at h; split at h <;> cases h
  | some s =>
    cases s with
    | leaf => simp [kProbe, hv] at h
    | stem a => simp [kProbe, hv] at h
    | fork a w' =>
      rw [vsz_view_fork hv]
      cases ha : view a with
      | none => simp [kProbe, hv, ha] at h
      | some s' =>
        cases s' with
        | leaf => simp only [kProbe, hv, ha, Probe.yes.injEq] at h; subst h; omega
        | stem c => simp [kProbe, hv, ha] at h
        | fork c d => simp [kProbe, hv, ha] at h

theorem block_vs {v : Val} {s : SymId} (h : block v = .need s) : s ∈ v.vs := by
  cases v with
  | sym c n =>
    simp only [block] at h
    split at h
    · cases h; exact List.mem_singleton_self _
    · cases h
  | _ => simp [block] at h

theorem kProbe_vs {v : Val} {s : SymId} (h : kProbe v = .blk (.need s)) : s ∈ v.vs := by
  cases hv : view v with
  | none =>
    simp only [kProbe, hv] at h
    split at h
    · cases h
    · simp only [Probe.blk.injEq] at h; exact block_vs h
  | some sh =>
    cases sh with
    | leaf => simp [kProbe, hv] at h
    | stem a => simp [kProbe, hv] at h
    | fork a w =>
      cases ha : view a with
      | none =>
        simp only [kProbe, hv, ha, Probe.blk.injEq] at h
        exact (vs_view_fork hv).1 _ (block_vs h)
      | some sh' => cases sh' <;> simp [kProbe, hv, ha] at h

/-! ### Settling and a dispatch that counts nothing hide no more -/

/-- A needed symbol is outside `nk` in the held state. -/
def VisOK : Outcome → Prop
  | .need s m => s ∈ m.vs
  | _ => True

theorem visOK_ofBlk {b : Blk} {m : SMachine} (h : ∀ s, b = .need s → s ∈ m.vs) :
    VisOK (.ofBlk b m) := by
  cases b with
  | need s => exact h s rfl
  | stuck _ => trivial

theorem sTail_msz (v b x : Val) (rest : List SFrame) :
    msz g (sTail v b x rest (.ret v (.s b x :: rest))).1.machine ≤
      vsz g v + (vsz g b + vsz g x) + ssz g rest ∧
    VisOK (sTail v b x rest (.ret v (.s b x :: rest))).1 := by
  unfold sTail
  split
  · rename_i u hb
    have := kProbe_yes_vsz (g := g) hb
    exact ⟨by simp only [Outcome.machine, msz]; omega, trivial⟩
  · exact ⟨by simp only [Outcome.machine, msz, ssz, fsz]; omega, trivial⟩
  · rename_i bl hb
    split
    · exact ⟨by simp only [Outcome.machine, msz, vsz]; omega, trivial⟩
    · refine ⟨by rw [Outcome.ofBlk_machine]; simp only [msz, ssz, fsz]; omega, ?_⟩
      refine visOK_ofBlk fun s e => ?_
      subst e
      simp [SMachine.vs, stVs, SFrame.vs, kProbe_vs hb]

theorem sDiscard_msz (v b x : Val) (rest : List SFrame) (bl : Blk)
    (hbl : ∀ s, bl = .need s → s ∈ (SMachine.ret v (.s b x :: rest)).vs) :
    msz g (sDiscard v b rest bl (.ret v (.s b x :: rest))).1.machine ≤
      vsz g v + (vsz g b + vsz g x) + ssz g rest ∧
    VisOK (sDiscard v b rest bl (.ret v (.s b x :: rest))).1 := by
  unfold sDiscard
  split
  · rename_i u hb
    have := kProbe_yes_vsz (g := g) hb
    split
    · exact ⟨by simp only [Outcome.machine, msz, vsz]; omega, trivial⟩
    · exact ⟨by rw [Outcome.ofBlk_machine]; simp only [msz, ssz, fsz]; omega, visOK_ofBlk hbl⟩
  · split
    · split
      · exact ⟨by simp only [Outcome.machine, msz, ssz, fsz]; omega, by simp [VisOK, SMachine.vs, Val.vs]⟩
      · exact ⟨by rw [Outcome.ofBlk_machine]; simp only [msz, ssz, fsz]; omega, visOK_ofBlk hbl⟩
    · exact ⟨by rw [Outcome.ofBlk_machine]; simp only [msz, ssz, fsz]; omega, visOK_ofBlk hbl⟩

theorem sDeliver_msz : ∀ (st : List SFrame) (v : Val),
    msz g (sDeliver v st).1.machine ≤ vsz g v + ssz g st ∧ VisOK (sDeliver v st).1
  | [], _ => ⟨by simp [sDeliver, Outcome.machine, msz, ssz], trivial⟩
  | .to _ :: _, _ => ⟨by simp [sDeliver, Outcome.machine, msz, ssz, fsz]; omega, trivial⟩
  | .res _ :: _, _ => ⟨by simp [sDeliver, Outcome.machine, msz, ssz, fsz]; omega, trivial⟩
  | .s b x :: rest, v => by
    simp only [sDeliver, ssz, fsz]
    split
    · rename_i w hv
      have := kProbe_yes_vsz (g := g) hv
      have ih := sDeliver_msz rest w
      exact ⟨by omega, ih.2⟩
    · have := sTail_msz (g := g) v b x rest
      exact ⟨by omega, this.2⟩
    · rename_i bl hv
      have := sDiscard_msz (g := g) v b x rest bl fun s e => by
        subst e
        exact List.mem_append_left _ (kProbe_vs hv)
      exact ⟨by omega, this.2⟩

theorem sSettleF_msz : ∀ (n : Nat) (m : SMachine),
    msz g (sSettleF n m).1.machine ≤ msz g m ∧ VisOK (sSettleF n m).1
  | 0, _ => ⟨Nat.le_refl _, trivial⟩
  | _ + 1, .done _ => ⟨Nat.le_refl _, trivial⟩
  | n + 1, .ret v st => by
    have h1 := sDeliver_msz (g := g) st v
    simp only [sSettleF]
    rcases e : sDeliver v st with ⟨o, cs⟩
    rw [e] at h1
    cases o with
    | live m' =>
      have := sSettleF_msz n m'
      simp only [Outcome.machine] at h1
      exact ⟨Nat.le_trans this.1 h1.1, this.2⟩
    | need s m' => exact ⟨by simpa [msz] using h1.1, h1.2⟩
    | stuck w m' => exact ⟨by simpa [msz] using h1.1, trivial⟩
  | n + 1, .run f x st => by
    simp only [sSettleF]
    split
    · rename_i hf
      have := sSettleF_msz n (.ret (mkStem x) st)
      simp only [msz, vsz_mkStem] at this ⊢
      exact ⟨by omega, this.2⟩
    · rename_i u hf
      have := sSettleF_msz n (.ret (mkFork u x) st)
      simp only [msz, vsz_mkFork, vsz_view_stem hf] at this ⊢
      exact ⟨by omega, this.2⟩
    · exact ⟨Nat.le_refl _, trivial⟩

theorem sDispatchR_msz (f x : Val) (st : List SFrame) :
    ((sDispatchR f x st).steps = 0 → msz g (sDispatchR f x st).out.machine ≤ msz g (.run f x st)) ∧
    VisOK (sDispatchR f x st).out := by
  have hf' : ∀ s ∈ f.vs, s ∈ (SMachine.run f x st).vs := fun s h => by
    simp [SMachine.vs, h]
  have hx' : ∀ s ∈ x.vs, s ∈ (SMachine.run f x st).vs := fun s h => by
    simp [SMachine.vs, h]
  unfold sDispatchR
  split
  · split
    · exact ⟨fun _ => by simp only [Outcome.machine, msz, vsz]; omega, trivial⟩
    · exact ⟨fun _ => by rw [Outcome.ofBlk_machine]; exact Nat.le_refl _,
        visOK_ofBlk fun s e => hf' _ (block_vs e)⟩
  · rename_i a b hf
    have ha' := (vs_view_fork hf).1
    split
    · exact ⟨fun _ => by rw [Outcome.ofBlk_machine]; exact Nat.le_refl _,
        visOK_ofBlk fun s e => hf' _ (ha' _ (block_vs e))⟩
    · exact ⟨fun h => by simp at h, trivial⟩
    · rename_i c ha
      split
      · exact ⟨fun h => by simp at h, trivial⟩
      · exact ⟨fun h => by simp at h, trivial⟩
      · rename_i bl hc
        split
        · exact ⟨fun h => by simp at h, trivial⟩
        · refine ⟨fun _ => by rw [Outcome.ofBlk_machine]; exact Nat.le_refl _, visOK_ofBlk fun s e => ?_⟩
          subst e
          exact hf' _ (ha' _ (vs_view_stem ha _ (kProbe_vs hc)))
    · split
      · exact ⟨fun h => by simp at h, trivial⟩
      · exact ⟨fun h => by simp at h, trivial⟩
      · exact ⟨fun h => by simp at h, trivial⟩
      · split
        · exact ⟨fun h => by simp at h, trivial⟩
        · exact ⟨fun _ => by rw [Outcome.ofBlk_machine]; exact Nat.le_refl _,
            visOK_ofBlk fun s e => hx' _ (block_vs e)⟩
  · exact ⟨fun _ => Nat.le_refl _, trivial⟩

theorem sDispatch_msz (f x : Val) (st : List SFrame) :
    ((sDispatch f x st).steps = 0 → msz g (sDispatch f x st).out.machine ≤ msz g (.run f x st)) ∧
    VisOK (sDispatch f x st).out := by
  unfold sDispatch
  split
  · exact ⟨fun _ => by simp only [Outcome.machine, msz, vsz]; omega, trivial⟩
  · exact sDispatchR_msz f x st

/-- **A step that counts no dispatch hides no more**, and a `Need` names a
symbol outside `nk`. -/
theorem smStep_msz (m : SMachine) :
    ((smStep m).steps = 0 → msz g (smStep m).out.machine ≤ msz g m) ∧ VisOK (smStep m).out := by
  have hs := sSettleF_msz (g := g) (m.weight + 1) m
  unfold smStep
  split
  · rename_i f x st cs e
    unfold sSettle at e
    rw [e] at hs
    have hd := sDispatch_msz (g := g) f x st
    exact ⟨fun h => Nat.le_trans (hd.1 h) hs.1, hd.2⟩
  · rename_i o cs _ e
    unfold sSettle at e
    rw [e] at hs
    exact ⟨fun _ => hs.1, hs.2⟩

end

/-! ### A split hides strictly less -/

section
variable {g g' : SymId → Nat} {s : SymId} {alt : Val}

theorem vsz_subst (halt : vsz g' alt < g s) : ∀ v : Val, (∀ t ∈ v.syms, t ≠ s → g' t = g t) →
    vsz g' (substV s alt v) ≤ vsz g v ∧ (s ∈ v.vs → vsz g' (substV s alt v) < vsz g v)
  | .known _, _ => ⟨Nat.le_refl _, by simp [Val.vs]⟩
  | .sym c n, h => by
    simp only [substV]
    split
    · rename_i e
      subst e
      exact ⟨Nat.le_of_lt halt, fun _ => halt⟩
    · rename_i e
      have := h (c, n) (List.mem_singleton_self _) e
      refine ⟨by simp only [vsz]; omega, fun hs => ?_⟩
      simp only [Val.vs, List.mem_singleton] at hs
      exact absurd hs.symm e
  | .hstem a, h => by
    have := vsz_subst halt a h
    simp only [substV, vsz_mkStem, vsz, Val.vs]
    exact this
  | .hfork a b, h => by
    have ha := vsz_subst halt a fun t ht => h t (List.mem_append_left _ ht)
    have hb := vsz_subst halt b fun t ht => h t (List.mem_append_right _ ht)
    simp only [substV, vsz_mkFork, vsz, Val.vs, List.mem_append]
    refine ⟨by omega, fun hs => ?_⟩
    rcases hs with hs | hs
    · have := ha.2 hs; omega
    · have := hb.2 hs; omega
  | .app f a, h => by
    have hf := vsz_subst halt f fun t ht => h t (List.mem_append_left _ ht)
    have ha := vsz_subst halt a fun t ht => h t (List.mem_append_right _ ht)
    simp only [substV, vsz, Val.vs, List.mem_append]
    refine ⟨by omega, fun hs => ?_⟩
    rcases hs with hs | hs
    · have := hf.2 hs; omega
    · have := ha.2 hs; omega
  | .nk _, _ => ⟨Nat.le_refl _, by simp [Val.vs]⟩

theorem fsz_subst (halt : vsz g' alt < g s) (fr : SFrame) (h : ∀ t ∈ fr.syms, t ≠ s → g' t = g t) :
    fsz g' (substF s alt fr) ≤ fsz g fr ∧ (s ∈ fr.vs → fsz g' (substF s alt fr) < fsz g fr) := by
  cases fr with
  | to a => exact vsz_subst halt a h
  | res f => exact vsz_subst halt f h
  | s b x =>
    have hb := vsz_subst halt b fun t ht => h t (List.mem_append_left _ ht)
    have hx := vsz_subst halt x fun t ht => h t (List.mem_append_right _ ht)
    simp only [substF, fsz, SFrame.vs, List.mem_append]
    refine ⟨by omega, fun hs => ?_⟩
    rcases hs with hs | hs
    · have := hb.2 hs; omega
    · have := hx.2 hs; omega

theorem ssz_subst (halt : vsz g' alt < g s) : ∀ st : List SFrame, (∀ t ∈ stSyms st, t ≠ s → g' t = g t) →
    ssz g' (st.map (substF s alt)) ≤ ssz g st ∧ (s ∈ stVs st → ssz g' (st.map (substF s alt)) < ssz g st)
  | [], _ => ⟨Nat.le_refl _, by simp [stVs]⟩
  | fr :: rest, h => by
    have h1 := fsz_subst halt fr fun t ht => h t (List.mem_append_left _ ht)
    have h2 := ssz_subst halt rest fun t ht => h t (List.mem_append_right _ ht)
    simp only [List.map_cons, ssz, stVs, List.mem_append]
    refine ⟨by omega, fun hs => ?_⟩
    rcases hs with hs | hs
    · have := h1.2 hs; omega
    · have := h2.2 hs; omega

/-- **Substituting a smaller alternative hides strictly less**, when the
symbol occurs outside `nk`. -/
theorem msz_subst (halt : vsz g' alt < g s) (m : SMachine) (h : ∀ t ∈ m.syms, t ≠ s → g' t = g t)
    (hs : s ∈ m.vs) : msz g' (substM s alt m) < msz g m := by
  cases m with
  | done v => exact (vsz_subst halt v h).2 hs
  | run f x st =>
    have hf := vsz_subst halt f fun t ht => h t (by simp [SMachine.syms, ht])
    have hx := vsz_subst halt x fun t ht => h t (by simp [SMachine.syms, ht])
    have hst := ssz_subst halt st fun t ht => h t (by simp [SMachine.syms, ht])
    simp only [substM, msz]
    simp only [SMachine.vs, List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · have := hf.2 hs; omega
    · have := hx.2 hs; omega
    · have := hst.2 hs; omega
  | ret v st =>
    have hv := vsz_subst halt v fun t ht => h t (by simp [SMachine.syms, ht])
    have hst := ssz_subst halt st fun t ht => h t (by simp [SMachine.syms, ht])
    simp only [substM, msz]
    simp only [SMachine.vs, List.mem_append] at hs
    rcases hs with hs | hs
    · have := hv.2 hs; omega
    · have := hst.2 hs; omega

end

/-- Each symbol weighed by the size of its filling. -/
def gw (σ : Code → Nat → Tree) (t : SymId) : Nat := tsz (σ t.1 t.2)

/-- An alternative hides less than its instance's size. -/
theorem alts_vsz {c : Code} {k : Nat} {alts : List Val} (h : c.alts k = some alts) {alt : Val}
    (ha : alt ∈ alts) (σ φ) : vsz (gw σ) alt < tsz (inst σ φ alt) := by
  cases c <;> simp only [Code.alts, Code.table, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  · rcases ha with rfl | rfl <;> simp [vsz, inst, tsz, gw] <;> omega
  · rcases ha with rfl | rfl <;> simp [vsz, inst, tsz]
  · rcases ha with rfl | rfl | rfl <;> simp [vsz, inst, tsz, gw] <;> omega
  · rcases ha with rfl | rfl
    · simp [vsz, inst, tsz, gw]; omega
    · simp only [vsz]; exact tsz_pos _

/-- **The measure of a symbolic state under a filling**: what its symbols hide,
plus its weight (the settling fuel). -/
def sMeas (σ : Code → Nat → Tree) (m : SMachine) : Nat := msz (gw σ) m + m.weight

/-- **A free live step lowers the measure.** -/
theorem sMeas_live {σ : Code → Nat → Tree} {m m' : SMachine} (hm : ∀ v, m ≠ .done v)
    (ho : (smStep m).out = .live m') (h0 : (smStep m).steps = 0) : sMeas σ m' < sMeas σ m := by
  have h1 := (smStep_msz (g := gw σ) m).1 h0
  rw [ho] at h1
  rcases smStep_weight hm with ⟨m1, e, _, hw⟩ | ⟨_, _, hno⟩
  · rw [ho] at e; cases e
    rw [h0] at hw
    simp only [sMeas, Outcome.machine] at h1 ⊢
    omega
  · exact absurd ho (hno m')

/-- **A split lowers the measure**, whatever the step's cost. -/
theorem sMeas_split {σ σ' φ} {m m' : SMachine} {s : SymId} (hm : ∀ v, m ≠ .done v)
    (ho : (smStep m).out = .need s m') {alts : List Val} (ht : s.1.alts (freshK m') = some alts)
    {alt : Val} (ha : alt ∈ alts) (hb : BranchInst σ φ s (freshK m') alt σ') :
    sMeas σ' (substM s alt m') < sMeas σ m := by
  have hv := (smStep_msz (g := gw σ) m).2
  rw [ho] at hv
  have hw := smStep_weight hm
  have h0 : (smStep m).steps = 0 := by
    rcases hw with ⟨_, e, _⟩ | ⟨e, _⟩
    · rw [ho] at e; cases e
    · exact e
  have hle := (smStep_msz (g := gw σ) m).1 h0
  rw [ho] at hle
  have hwt : m'.weight ≤ m.weight := by
    rcases hw with ⟨_, e, _⟩ | ⟨_, e, _⟩
    · rw [ho] at e; cases e
    · rw [ho] at e; exact e
  have halt : vsz (gw σ') alt < gw σ s := by
    have := alts_vsz ht ha σ' φ
    rw [hb.2.1] at this
    exact this
  have hlt := msz_subst halt m' (fun t ht' hne => by
    simp only [gw]
    rw [hb.2.2 t.1 t.2 hne (fresh_freshK m' t ht')]) hv
  simp only [sMeas, substM_weight, Outcome.machine] at hle hlt ⊢
  omega

/-! ## Stuttering bisimulation, in well-founded form -/

/-- Reflexive-transitive closure. -/
inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Star r a a
  | step {a b c : α} : r a b → Star r b c → Star r a c

theorem Star.trans {α : Type} {r : α → α → Prop} {a b c : α} (h1 : Star r a b) (h2 : Star r b c) :
    Star r a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

/-- An infinite path from `a`. -/
def InfPath {α : Type} (r : α → α → Prop) (a : α) : Prop :=
  ∃ f : Nat → α, f 0 = a ∧ ∀ n, r (f n) (f (n + 1))

/-- A property every holder of which steps to another holder gives infinite paths. -/
theorem inf_of_step {α : Type} {r : α → α → Prop} {Q : α → Prop} (h : ∀ a, Q a → ∃ a', r a a' ∧ Q a')
    {a : α} (ha : Q a) : InfPath r a := by
  let next : Subtype Q → Subtype Q := fun x =>
    ⟨Classical.choose (h x.1 x.2), (Classical.choose_spec (h x.1 x.2)).2⟩
  let f : Nat → Subtype Q := fun n => Nat.rec ⟨a, ha⟩ (fun _ x => next x) n
  exact ⟨fun n => (f n).1, rfl, fun n => (Classical.choose_spec (h (f n).1 (f n).2)).1⟩

/-- **A stuttering bisimulation, in well-founded form.** `R` relates states of
two transition systems `S` and `T` with observations `oa` and `ob`; related
states observe alike, and each step of either side is matched in one of three
ways: by one step of the other side to a related pair; by no step of the other
side, the stepping side landing related to the same state at a lower rank; or
by one step of the other side alone, landing related to the unmoved state at a
lower rank. The rank lives in a well-founded order, so neither side takes
infinitely many unmatched steps against a state the other side holds. The
clauses are a sound variant of Namjoshi's well-founded characterization of
stuttering bisimulation (the rank on pairs, without his guard in the third
alternative), asked in both
directions (so the inverse relation is one too, `WFBisim.symm`); its
equivalence with the path-based definition is not proved here, and the
consequences used are proved below, not cited: matching of finite runs
(`reach_bwd`, `reach_fwd`), of runs to a stop (`stop_fwd`), and of infinite
runs (`inf_iff`). -/
structure WFBisim {α β O W : Type} (S : α → α → Prop) (T : β → β → Prop) (oa : α → O) (ob : β → O)
    (lt : W → W → Prop) (R : α → β → Prop) (rk : α → β → W) : Prop where
  wf : WellFounded lt
  obs : ∀ {a b}, R a b → oa a = ob b
  fwd : ∀ {a b a'}, R a b → S a a' →
    (∃ b', T b b' ∧ R a' b') ∨ (R a' b ∧ lt (rk a' b) (rk a b)) ∨
    (∃ b', T b b' ∧ R a b' ∧ lt (rk a b') (rk a b))
  bwd : ∀ {a b b'}, R a b → T b b' →
    (∃ a', S a a' ∧ R a' b') ∨ (R a b' ∧ lt (rk a b') (rk a b)) ∨
    (∃ a', S a a' ∧ R a' b ∧ lt (rk a' b) (rk a b))

namespace WFBisim
variable {α β O W : Type} {S : α → α → Prop} {T : β → β → Prop} {oa : α → O} {ob : β → O}
  {lt : W → W → Prop} {R : α → β → Prop} {rk : α → β → W}

/-- The inverse relation, with the systems swapped, is one too. -/
theorem symm (h : WFBisim S T oa ob lt R rk) :
    WFBisim T S ob oa lt (fun b a => R a b) (fun b a => rk a b) where
  wf := h.wf
  obs hr := (h.obs hr).symm
  fwd hr hs := h.bwd hr hs
  bwd hr ht := h.fwd hr ht

/-- One step of `T` is matched by finitely many steps of `S`. -/
theorem step_bwd (h : WFBisim S T oa ob lt R rk) {b b' : β} (ht : T b b') {a : α} (hr : R a b) :
    ∃ a', Star S a a' ∧ R a' b' := by
  have key : ∀ w a, rk a b = w → R a b → ∃ a', Star S a a' ∧ R a' b' := fun w =>
    h.wf.induction (C := fun w => ∀ a, rk a b = w → R a b → ∃ a', Star S a a' ∧ R a' b') w
      fun w ih a hw hr => by
        rcases h.bwd hr ht with ⟨a', hs, hr'⟩ | ⟨hr', _⟩ | ⟨a', hs, hr', hlt⟩
        · exact ⟨a', .step hs (.refl _), hr'⟩
        · exact ⟨a, .refl _, hr'⟩
        · obtain ⟨a'', h1, h2⟩ := ih _ (hw ▸ hlt) a' rfl hr'
          exact ⟨a'', .step hs h1, h2⟩
  exact key _ a rfl hr

/-- **Finite runs of `T` are matched** by finite runs of `S`. -/
theorem reach_bwd (h : WFBisim S T oa ob lt R rk) {b b' : β} (ht : Star T b b') :
    ∀ {a : α}, R a b → ∃ a', Star S a a' ∧ R a' b' := by
  induction ht with
  | refl => exact fun hr => ⟨_, .refl _, hr⟩
  | step h1 _ ih =>
    intro a hr
    obtain ⟨a1, r1, hr1⟩ := h.step_bwd h1 hr
    obtain ⟨a2, r2, hr2⟩ := ih hr1
    exact ⟨a2, r1.trans r2, hr2⟩

/-- **Finite runs of `S` are matched** by finite runs of `T`. -/
theorem reach_fwd (h : WFBisim S T oa ob lt R rk) {a a' : α} (hs : Star S a a') {b : β}
    (hr : R a b) : ∃ b', Star T b b' ∧ R a' b' :=
  h.symm.reach_bwd hs hr

/-- Against a state of `T` with no step, `S` runs, related throughout, to a
state with no step. -/
theorem stop_fwd (h : WFBisim S T oa ob lt R rk) {a : α} {b : β} (hr : R a b)
    (hb : ∀ b', ¬ T b b') : ∃ a', Star S a a' ∧ R a' b ∧ ∀ a'', ¬ S a' a'' := by
  have key : ∀ w a, rk a b = w → R a b → ∃ a', Star S a a' ∧ R a' b ∧ ∀ a'', ¬ S a' a'' := fun w =>
    h.wf.induction (C := fun w => ∀ a, rk a b = w → R a b →
        ∃ a', Star S a a' ∧ R a' b ∧ ∀ a'', ¬ S a' a'') w
      fun w ih a hw hr => by
        by_cases hs : ∃ a1, S a a1
        · obtain ⟨a1, hs⟩ := hs
          rcases h.fwd hr hs with ⟨b', ht, _⟩ | ⟨hr', hlt⟩ | ⟨b', ht, _⟩
          · exact absurd ht (hb b')
          · obtain ⟨a', h1, h2⟩ := ih _ (hw ▸ hlt) a1 rfl hr'
            exact ⟨a', .step hs h1, h2⟩
          · exact absurd ht (hb b')
        · exact ⟨a, .refl _, hr, fun a'' h' => hs ⟨a'', h'⟩⟩
  exact key _ a rfl hr

/-- An infinite run of `S` is matched by an infinite run of `T`. -/
theorem inf_fwd (h : WFBisim S T oa ob lt R rk) {a : α} {b : β} (hr : R a b) (hi : InfPath S a) :
    InfPath T b := by
  refine inf_of_step (Q := fun b => ∃ a, R a b ∧ InfPath S a) ?_ ⟨a, hr, hi⟩
  rintro b ⟨a, hr, hi⟩
  have key : ∀ w a, rk a b = w → R a b → InfPath S a → ∃ b', T b b' ∧ ∃ a, R a b' ∧ InfPath S a := fun w =>
    h.wf.induction (C := fun w => ∀ a, rk a b = w → R a b → InfPath S a →
        ∃ b', T b b' ∧ ∃ a, R a b' ∧ InfPath S a) w
      fun w ih a hw hr hi => by
        obtain ⟨f, hf0, hf⟩ := hi
        have hs : S a (f 1) := hf0 ▸ hf 0
        have hi1 : InfPath S (f 1) := ⟨fun n => f (n + 1), rfl, fun n => hf (n + 1)⟩
        rcases h.fwd hr hs with ⟨b', ht, hr'⟩ | ⟨hr', hlt⟩ | ⟨b', ht, hr', _⟩
        · exact ⟨b', ht, f 1, hr', hi1⟩
        · exact ih _ (hw ▸ hlt) (f 1) rfl hr' hi1
        · exact ⟨b', ht, a, hr', ⟨f, hf0, hf⟩⟩
  exact key _ a rfl hr hi

/-- **Infinite runs correspond**: divergence is preserved both ways. -/
theorem inf_iff (h : WFBisim S T oa ob lt R rk) {a : α} {b : β} (hr : R a b) :
    InfPath S a ↔ InfPath T b :=
  ⟨h.inf_fwd hr, h.symm.inf_fwd hr⟩

end WFBisim

/-! ## The two systems -/

/-- The concrete machine as a transition system: a state that is not finished
(after settling) steps by `m_step`. -/
def CStep (M M' : Machine) : Prop := (∀ v, mSettle M ≠ .done v) ∧ M' = mStep M

/-- What the concrete side shows: its answer, once finished. -/
def cobs (M : Machine) : Option Tree :=
  match mSettle M with
  | .done R => some R
  | .run _ _ _ => none

/-- Configurations of the symbolic run under a filling: a symbolic state with
the filling it is read under, or **a step pending on a call that does not
return** (`pend`): the symbolic machine took the step whole, and the concrete
machine is inside a call of it that never finishes. -/
inductive SCfg where
  | sm (σ : Code → Nat → Tree) (m : SMachine)
  | pend (σ : Code → Nat → Tree) (m : SMachine)

section Run
variable (φ : Tree → Tree → Tree × Nat)

/-- **The symbolic run under a filling**, one step. A step whose calls `φ`
answers goes on (`live`), or at a `Need` goes on to the one branch the filling
follows, under a branch filling (`split`); a step with a call `φ` does not
answer is pending (`call`), and stays pending (`wait`). A `Stuck` step has no
successor. With `φ` truthful, "answers" is "disp's evaluator finishes the
call", so this run is defined, not computed. -/
inductive SStep : SCfg → SCfg → Prop where
  | live {σ : Code → Nat → Tree} {m m' : SMachine} : (∀ v, m ≠ .done v) →
      (smStep m).out = .live m' → Answers σ φ (smStep m).calls → SStep (.sm σ m) (.sm σ m')
  | split {σ σ' : Code → Nat → Tree} {m m' : SMachine} {s : SymId} {alts : List Val} {alt : Val} :
      (smStep m).out = .need s m' → Answers σ φ (smStep m).calls →
      s.1.alts (freshK m') = some alts → alt ∈ alts → BranchInst σ φ s (freshK m') alt σ' →
      SStep (.sm σ m) (.sm σ' (substM s alt m'))
  | call {σ : Code → Nat → Tree} {m : SMachine} : ¬ Answers σ φ (smStep m).calls →
      SStep (.sm σ m) (.pend σ m)
  | wait {σ : Code → Nat → Tree} {m : SMachine} : SStep (.pend σ m) (.pend σ m)

/-- A configuration whose step is answered and stuck. -/
def SStuck : SCfg → Prop
  | .sm σ m => Answers σ φ (smStep m).calls ∧ ∃ w m', (smStep m).out = .stuck w m'
  | .pend _ _ => False

/-- The symbolic run under its filling never reaches a stuck step. -/
def NeverStuck (c : SCfg) : Prop := ∀ c', Star (SStep φ) c c' → ¬ SStuck φ c'

/-- What a symbolic step costs the instance: its dispatches and its calls' charges. -/
def stepCost (σ : Code → Nat → Tree) (m : SMachine) : Nat :=
  (smStep m).steps + charges σ φ (smStep m).calls

/-- `M` is `i` concrete steps into the step of `m`: at the instance, or, when
the step's calls are answered, strictly before its end. -/
def InStep (σ : Code → Nat → Tree) (m : SMachine) (M : Machine) (i : Nat) : Prop :=
  MReach (instM σ φ m) i M ∧ (i = 0 ∨ (Answers σ φ (smStep m).calls ∧ i < stepCost φ σ m))

/-- **"Instantiate the symbols", with steps in progress.** A symbolic
configuration under a typed filling whose run is never stuck is related to the
concrete states inside its step (`InStep`); a pending one is related to the
states on its instance's run, which never finishes. -/
def InstR : SCfg → Machine → Prop
  | .sm σ m, M => Typed σ ∧ NeverStuck φ (.sm σ m) ∧ ∃ i, InStep φ σ m M i
  | .pend σ m, M => ¬ Terminates M ∧ ∃ i, MReach (instM σ φ m) i M

/-- What the symbolic side shows: its instance's answer, once finished (a
pending delivery `ret v []` is finished); a pending call shows nothing. -/
def sobs : SCfg → Option Tree
  | .sm σ m => cobs (instM σ φ m)
  | .pend _ _ => none

end Run

/-- The greatest `i ≤ n` with `P i` (or `0`). -/
noncomputable def gtop (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => @ite _ (P (n + 1)) (Classical.propDecidable _) (n + 1) (gtop P n)

theorem gtop_le (P : Nat → Prop) : ∀ n, gtop P n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    show @ite _ (P (n + 1)) (Classical.propDecidable _) (n + 1) (gtop P n) ≤ n + 1
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (gtop_le P n)

theorem gtop_spec {P : Nat → Prop} {i : Nat} (hi : P i) : ∀ n, i ≤ n → i ≤ gtop P n ∧ P (gtop P n)
  | 0, h => by
    obtain rfl : i = 0 := by omega
    exact ⟨Nat.le_refl _, hi⟩
  | n + 1, h => by
    show i ≤ @ite _ (P (n + 1)) (Classical.propDecidable _) (n + 1) (gtop P n) ∧
      P (@ite _ (P (n + 1)) (Classical.propDecidable _) (n + 1) (gtop P n))
    split
    · rename_i hp; exact ⟨h, hp⟩
    · rename_i hp
      have : i ≠ n + 1 := fun e => hp (e ▸ hi)
      exact gtop_spec hi n (by omega)

/-- The rank: the symbolic measure, then how much of the step is left after
the furthest position `M` holds in it. -/
noncomputable def bisimRank (φ : Tree → Tree → Tree × Nat) : SCfg → Machine → Nat × Nat
  | .sm σ m, M => (sMeas σ m, stepCost φ σ m - gtop (InStep φ σ m M) (stepCost φ σ m))
  | .pend _ _, _ => (0, 0)

/-! ## The bisimulation -/

theorem terminates_congr {M M' : Machine} (h : mSettle M = mSettle M') :
    Terminates M ↔ Terminates M' := by
  constructor
  · rintro ⟨N, R, hN⟩; exact ⟨N, R, (mAdvance_congr h N).symm.trans hN⟩
  · rintro ⟨N, R, hN⟩; exact ⟨N, R, (mAdvance_congr h N).trans hN⟩

theorem terminates_of_step {M : Machine} (h : Terminates (mStep M)) : Terminates M := by
  obtain ⟨N, R, hN⟩ := h
  exact ⟨N + 1, R, by rw [mAdvance_succ]; exact hN⟩

theorem not_done_of_not_term {M : Machine} (h : ¬ Terminates M) : ∀ v, mSettle M ≠ .done v :=
  fun v e => h ⟨0, v, e⟩

theorem cobs_congr {M M' : Machine} (h : mSettle M = mSettle M') : cobs M = cobs M' := by
  unfold cobs; rw [h]

theorem cobs_none {M : Machine} (h : ∀ v, mSettle M ≠ .done v) : cobs M = none := by
  unfold cobs
  split
  · rename_i R e; exact absurd e (h R)
  · rfl

theorem cobs_some {M : Machine} {R : Tree} (h : cobs M = some R) : mSettle M = .done R := by
  unfold cobs at h
  split at h
  · rename_i R' e; cases h; exact e
  · cases h

section
variable {φ : Tree → Tree → Tree × Nat}

theorem NeverStuck.step {c c' : SCfg} (h : NeverStuck φ c) (hs : SStep φ c c') : NeverStuck φ c' :=
  fun c'' hr => h c'' (.step hs hr)

theorem SStep.typed {σ σ' : Code → Nat → Tree} {m m' : SMachine} (hs : SStep φ (.sm σ m) (.sm σ' m'))
    (hσ : Typed σ) : Typed σ' := by
  cases hs with
  | live => exact hσ
  | split _ _ _ _ hb => exact hb.1

theorem need_not_done {m m' : SMachine} {s : SymId} (ho : (smStep m).out = .need s m') :
    ∀ v, m ≠ .done v := by
  rintro v rfl
  simp [smStep, sSettle, sSettleF] at ho

theorem stepCost_done (σ : Code → Nat → Tree) (v : Val) : stepCost φ σ (.done v) = 0 := rfl

/-- **Free steps of the run under a filling are finitely many in a row**: a
step that costs the instance nothing lowers the measure, and a split always
does. -/
theorem sStep_meas {σ σ' : Code → Nat → Tree} {m m' : SMachine} (hs : SStep φ (.sm σ m) (.sm σ' m')) :
    (stepCost φ σ m = 0 → sMeas σ' m' < sMeas σ m) ∧
    (∀ s m'', (smStep m).out = .need s m'' → sMeas σ' m' < sMeas σ m) := by
  cases hs with
  | live hm ho _ =>
    exact ⟨fun hc => sMeas_live hm ho (by unfold stepCost at hc; omega),
      fun s m'' e => by rw [ho] at e; cases e⟩
  | split ho _ ht ha hb =>
    have := sMeas_split (need_not_done ho) ho ht ha hb
    exact ⟨fun _ => this, fun _ _ _ => this⟩

/-- The instance of a step whose calls are answered reaches the instance of
where it lands, at its cost. -/
theorem tgt_live {σ : Code → Nat → Tree} {m m' : SMachine} (hA : Answers σ φ (smStep m).calls)
    (ho : (smStep m).out = .live m') : MReach (instM σ φ m) (stepCost φ σ m) (instM σ φ m') := by
  have := ((smStep_sim m) σ φ).1 hA
  rw [ho] at this
  exact this

theorem tgt_split {σ σ' : Code → Nat → Tree} {m m' : SMachine} {s : SymId} {alt : Val}
    (hA : Answers σ φ (smStep m).calls) (ho : (smStep m).out = .need s m')
    (hb : BranchInst σ φ s (freshK m') alt σ') :
    MReach (instM σ φ m) (stepCost φ σ m) (instM σ' φ (substM s alt m')) := by
  have := ((smStep_sim m) σ φ).1 hA
  rw [ho] at this
  rw [split_inst (fresh_freshK m') hb]
  exact this

/-- A step with a call that is not answered: the instance never finishes, and
the pending configuration is related to the instance's next state. -/
theorem call_rel (hT : Truthful φ) {σ : Code → Nat → Tree} {m : SMachine} {M : Machine}
    (h : InstR φ (.sm σ m) M) (hA : ¬ Answers σ φ (smStep m).calls) :
    CStep M (mStep M) ∧ InstR φ (.pend σ m) (mStep M) := by
  obtain ⟨_, _, i, hi1, hi2⟩ := h
  obtain rfl : i = 0 := by
    rcases hi2 with h0 | ⟨hA', _⟩
    · exact h0
    · exact absurd hA' hA
  have hnt : ¬ Terminates (instM σ φ m) := fun ht => hA (((smStep_sim m) σ φ).2 hT ht)
  have hnt' : ¬ Terminates M := fun ht => hnt ((terminates_congr hi1.1).2 ht)
  have hM := not_done_of_not_term hnt'
  exact ⟨⟨hM, rfl⟩, fun ht => hnt' (terminates_of_step ht), _, hi1.trans (MReach.step hM)⟩

theorem pend_rel {σ : Code → Nat → Tree} {m : SMachine} {M : Machine} (h : InstR φ (.pend σ m) M) :
    CStep M (mStep M) ∧ InstR φ (.pend σ m) (mStep M) := by
  obtain ⟨hnt, i, hi⟩ := h
  have hM := not_done_of_not_term hnt
  exact ⟨⟨hM, rfl⟩, fun ht => hnt (terminates_of_step ht), _, hi.trans (MReach.step hM)⟩

/-- **The core of both directions.** A symbolic step whose calls are answered,
from a related pair: it costs nothing and the symbolic side lands related to the
same concrete state, lower in rank; or the concrete step ends it, and the pair of
successors is related; or the concrete step is inside it, the symbolic side
waiting, lower in rank. -/
theorem step_core {σ σ' : Code → Nat → Tree} {m m'' : SMachine} {M : Machine}
    (h : InstR φ (.sm σ m) M) (hA : Answers σ φ (smStep m).calls)
    (hn : SStep φ (.sm σ m) (.sm σ' m''))
    (htgt : MReach (instM σ φ m) (stepCost φ σ m) (instM σ' φ m''))
    (hμ : stepCost φ σ m = 0 → sMeas σ' m'' < sMeas σ m) :
    (InstR φ (.sm σ' m'') M ∧
      Prod.Lex (· < ·) (· < ·) (bisimRank φ (.sm σ' m'') M) (bisimRank φ (.sm σ m) M)) ∨
    (CStep M (mStep M) ∧ InstR φ (.sm σ' m'') (mStep M)) ∨
    (CStep M (mStep M) ∧ InstR φ (.sm σ m) (mStep M) ∧
      Prod.Lex (· < ·) (· < ·) (bisimRank φ (.sm σ m) (mStep M)) (bisimRank φ (.sm σ m) M)) := by
  obtain ⟨hσ, hsafe, i, hi⟩ := h
  have hσ' := hn.typed hσ
  have hsafe' := hsafe.step hn
  have hile : i ≤ stepCost φ σ m := by rcases hi.2 with h0 | ⟨_, h1⟩ <;> omega
  obtain ⟨_, hj⟩ := gtop_spec hi _ hile
  have hjc := gtop_le (InStep φ σ m M) (stepCost φ σ m)
  obtain ⟨j, hJ⟩ : ∃ j, gtop (InStep φ σ m M) (stepCost φ σ m) = j := ⟨_, rfl⟩
  rw [hJ] at hj hjc
  by_cases hc : stepCost φ σ m = 0
  · left
    have hj0 : j = 0 := by omega
    subst hj0
    refine ⟨⟨hσ', hsafe', 0, MReach.of_settle ?_, .inl rfl⟩, Prod.Lex.left _ _ (hμ hc)⟩
    have e1 := htgt.1
    rw [hc] at e1
    exact e1.symm.trans hj.1.1
  · have hjlt : j < stepCost φ σ m := by rcases hj.2 with h0 | ⟨_, h1⟩ <;> omega
    have hM : ∀ v, mSettle M ≠ .done v := fun v e => htgt.2 j hjlt v (hj.1.1.trans e)
    have hstep : MReach (instM σ φ m) (j + 1) (mStep M) := hj.1.trans (MReach.step hM)
    by_cases hj1 : j + 1 = stepCost φ σ m
    · right; left
      refine ⟨⟨hM, rfl⟩, hσ', hsafe', 0, MReach.of_settle ?_, .inl rfl⟩
      have e1 := htgt.1
      rw [← hj1] at e1
      exact e1.symm.trans hstep.1
    · right; right
      have hp : InStep φ σ m (mStep M) (j + 1) := ⟨hstep, .inr ⟨hA, by omega⟩⟩
      refine ⟨⟨hM, rfl⟩, ⟨hσ, hsafe, j + 1, hp⟩, ?_⟩
      have := (gtop_spec hp (stepCost φ σ m) (by omega)).1
      show Prod.Lex _ _ (sMeas σ m, stepCost φ σ m - gtop (InStep φ σ m (mStep M)) (stepCost φ σ m))
        (sMeas σ m, stepCost φ σ m - gtop (InStep φ σ m M) (stepCost φ σ m))
      rw [hJ]
      exact Prod.Lex.right _ (by omega)

end

/-- **The symbolic run under a filling and the concrete machine are
stuttering bisimilar**, for truthful answers (disp's): "instantiate the
symbols", with the position inside a step and with pending calls, is a
well-founded stuttering bisimulation (`WFBisim`) between the symbolic run
(`SStep`), on configurations under a typed filling whose run is never stuck,
and the concrete machine (`CStep`), observing finished answers. The rank is
the symbolic measure (`sMeas`: what the symbols hide, plus the weight), then
what is left of the step in progress. -/
theorem instR_wfBisim {φ : Tree → Tree → Tree × Nat} (hT : Truthful φ) :
    WFBisim (SStep φ) CStep (sobs φ) cobs (Prod.Lex (· < ·) (· < ·)) (InstR φ) (bisimRank φ) where
  wf := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  obs {a M} hr := by
    cases a with
    | sm σ m =>
      obtain ⟨_, _, i, hi1, hi2⟩ := hr
      rcases hi2 with rfl | ⟨hA, hlt⟩
      · exact cobs_congr hi1.1
      · have ht := ((smStep_sim m) σ φ).1 hA
        show cobs (instM σ φ m) = cobs M
        rw [cobs_none (M := instM σ φ m) (fun v e => ht.2 0 (Nat.lt_of_le_of_lt (Nat.zero_le i) hlt) v e),
          cobs_none (fun v e => ht.2 i hlt v (hi1.1.trans e))]
    | pend σ m => exact (cobs_none (not_done_of_not_term hr.1)).symm
  fwd {a M a'} hr hs := by
    cases hs with
    | live hm ho hA =>
      rcases step_core hr hA (.live hm ho hA) (tgt_live hA ho)
          (fun hc => sMeas_live hm ho (by unfold stepCost at hc; omega)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inl ⟨_, h1, h2⟩
      · exact .inr (.inr ⟨_, h1, h2, h3⟩)
    | split ho hA ht ha hb =>
      rcases step_core hr hA (.split ho hA ht ha hb) (tgt_split hA ho hb)
          (fun _ => sMeas_split (need_not_done ho) ho ht ha hb) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inl ⟨_, h1, h2⟩
      · exact .inr (.inr ⟨_, h1, h2, h3⟩)
    | call hA =>
      obtain ⟨h1, h2⟩ := call_rel hT hr hA
      exact .inl ⟨_, h1, h2⟩
    | wait =>
      obtain ⟨h1, h2⟩ := pend_rel hr
      exact .inl ⟨_, h1, h2⟩
  bwd {a M M'} hr ht := by
    obtain ⟨hM, rfl⟩ := ht
    cases a with
    | pend σ m => exact .inl ⟨_, .wait, (pend_rel hr).2⟩
    | sm σ m =>
      by_cases hA : Answers σ φ (smStep m).calls
      · cases ho : (smStep m).out with
        | live m' =>
          by_cases hd : ∃ v, m = .done v
          · obtain ⟨v, rfl⟩ := hd
            exfalso
            obtain ⟨_, _, i, hi1, hi2⟩ := hr
            obtain rfl : i = 0 := by
              rcases hi2 with h0 | ⟨_, h1⟩
              · exact h0
              · rw [stepCost_done] at h1; omega
            exact hM _ hi1.1.symm
          · have hm : ∀ v, m ≠ .done v := fun v e => hd ⟨v, e⟩
            rcases step_core hr hA (.live hm ho hA) (tgt_live hA ho)
                (fun hc => sMeas_live hm ho (by unfold stepCost at hc; omega)) with
              ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2, h3⟩
            · exact .inr (.inr ⟨_, .live hm ho hA, h1, h2⟩)
            · exact .inl ⟨_, .live hm ho hA, h2⟩
            · exact .inr (.inl ⟨h2, h3⟩)
        | need s m' =>
          have hneed := smStep_need m
          rw [ho] at hneed
          obtain ⟨alts, ht⟩ := Code.alts_some (k := freshK m') hneed.2
          obtain ⟨alt, ha, σ', hb⟩ := split_cover_alts hr.1 ht (φ := φ)
          rcases step_core hr hA (.split ho hA ht ha hb) (tgt_split hA ho hb)
              (fun _ => sMeas_split (need_not_done ho) ho ht ha hb) with
            ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2, h3⟩
          · exact .inr (.inr ⟨_, .split ho hA ht ha hb, h1, h2⟩)
          · exact .inl ⟨_, .split ho hA ht ha hb, h2⟩
          · exact .inr (.inl ⟨h2, h3⟩)
        | stuck w m' => exact absurd ⟨hA, w, m', ho⟩ (hr.2.1 _ (.refl _))
      · exact .inl ⟨_, .call hA, (call_rel hT hr hA).2⟩

/-! ## Consequences: termination, results, divergence -/

/-- The start of the relation: a symbolic state under a typed filling whose run
is never stuck, and its instance. -/
theorem instR_inst {φ : Tree → Tree → Tree × Nat} {σ : Code → Nat → Tree} {m : SMachine}
    (hσ : Typed σ) (hs : NeverStuck φ (.sm σ m)) : InstR φ (.sm σ m) (instM σ φ m) :=
  ⟨hσ, hs, 0, MReach.refl _, .inl rfl⟩

/-- A concrete run is an advance. -/
theorem cstep_reach {M M' : Machine} (h : Star CStep M M') : ∃ n, mAdvance M n = M' := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step h1 _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨_, rfl⟩ := h1
    exact ⟨n + 1, by rw [mAdvance_succ]; exact hn⟩

/-- A concrete state that finishes runs to a state showing its answer. -/
theorem reach_of_settle : ∀ (N : Nat) (M : Machine) {R : Tree}, mSettle (mAdvance M N) = .done R →
    ∃ M', Star CStep M M' ∧ cobs M' = some R
  | 0, M, R, h => ⟨M, .refl _, by unfold cobs; rw [show mSettle M = .done R from h]⟩
  | N + 1, M, R, h => by
    by_cases hM : ∀ v, mSettle M ≠ .done v
    · rw [mAdvance_succ] at h
      obtain ⟨M', h1, h2⟩ := reach_of_settle N (mStep M) h
      exact ⟨M', .step ⟨hM, rfl⟩ h1, h2⟩
    · obtain ⟨v, hv⟩ : ∃ v, mSettle M = .done v :=
        Classical.byContradiction fun hn => hM fun v e => hn ⟨v, e⟩
      have := settle_done_mono (M := M) (a := 0) hv (Nat.zero_le (N + 1))
      rw [h, Machine.done.injEq] at this
      subst this
      exact ⟨M, .refl _, by unfold cobs; rw [hv]⟩

/-- The concrete machine runs forever exactly when it never finishes. -/
theorem cinf_iff {M : Machine} : InfPath CStep M ↔ ¬ Terminates M := by
  constructor
  · rintro ⟨f, hf0, hf⟩ ⟨N, R, hN⟩
    have key : ∀ n k, mAdvance (f k) n = f (k + n) := by
      intro n
      induction n with
      | zero => intro k; rfl
      | succ n ih =>
        intro k
        rw [mAdvance_succ, ← (hf k).2, ih (k + 1), show k + 1 + n = k + (n + 1) by omega]
    have e := key N 0
    rw [hf0, Nat.zero_add] at e
    rw [e] at hN
    exact (hf N).1 R hN
  · intro h
    exact inf_of_step (Q := fun M => ¬ Terminates M)
      (fun M hM => ⟨mStep M, ⟨not_done_of_not_term hM, rfl⟩, fun ht => hM (terminates_of_step ht)⟩) h

/-- **Progress.** A related configuration with no symbolic step is finished. -/
theorem instR_progress {φ : Tree → Tree → Tree × Nat} {c : SCfg} {M : Machine} (hr : InstR φ c M)
    (hno : ∀ c', ¬ SStep φ c c') : ∃ σ v, c = .sm σ (.done v) := by
  cases c with
  | pend σ m => exact absurd .wait (hno _)
  | sm σ m =>
    by_cases hA : Answers σ φ (smStep m).calls
    · cases ho : (smStep m).out with
      | live m' =>
        by_cases hd : ∃ v, m = .done v
        · obtain ⟨v, rfl⟩ := hd
          exact ⟨σ, v, rfl⟩
        · exact absurd (.live (fun v e => hd ⟨v, e⟩) ho hA) (hno _)
      | need s m' =>
        have hneed := smStep_need m
        rw [ho] at hneed
        obtain ⟨alts, ht⟩ := Code.alts_some (k := freshK m') hneed.2
        obtain ⟨alt, ha, σ', hb⟩ := split_cover_alts hr.1 ht (φ := φ)
        exact absurd (.split ho hA ht ha hb) (hno _)
      | stuck w m' => exact absurd ⟨hA, w, m', ho⟩ (hr.2.1 _ (.refl _))
    · exact absurd (.call hA) (hno _)

/-- **Termination and results agree.** For a related pair, the concrete side
finishes with `R` exactly when the symbolic run under the filling reaches
`Done v`, under a branch filling `σ'`, with `inst σ' v = R`. -/
theorem instR_result {φ : Tree → Tree → Tree × Nat} (hT : Truthful φ) {c : SCfg} {M : Machine}
    (hr : InstR φ c M) (R : Tree) :
    (∃ N, mSettle (mAdvance M N) = .done R) ↔
      ∃ σ' v, Star (SStep φ) c (.sm σ' (.done v)) ∧ inst σ' φ v = R := by
  have hB := instR_wfBisim hT
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨M', h1, h2⟩ := reach_of_settle N M hN
    obtain ⟨c', r1, hr1⟩ := hB.reach_bwd h1 hr
    have hstop : ∀ M'', ¬ CStep M' M'' := fun M'' h => h.1 R (cobs_some h2)
    obtain ⟨c'', r2, hr2, hno⟩ := hB.stop_fwd hr1 hstop
    obtain ⟨σ', v, rfl⟩ := instR_progress hr2 hno
    have e : some (inst σ' φ v) = cobs M' := hB.obs hr2
    rw [h2, Option.some.injEq] at e
    exact ⟨σ', v, r1.trans r2, e⟩
  · rintro ⟨σ', v, hs, rfl⟩
    obtain ⟨M', h1, h2⟩ := hB.reach_fwd hs hr
    have e : cobs M' = some (inst σ' φ v) := (hB.obs h2).symm
    obtain ⟨n, rfl⟩ := cstep_reach h1
    exact ⟨n, cobs_some e⟩

/-- **Divergence agrees.** For a related pair, the concrete side never finishes
exactly when the symbolic run under the filling has an infinite path, a
pending call included. -/
theorem instR_diverge {φ : Tree → Tree → Tree × Nat} (hT : Truthful φ) {c : SCfg} {M : Machine}
    (hr : InstR φ c M) : ¬ Terminates M ↔ InfPath (SStep φ) c := by
  rw [← cinf_iff]
  exact ((instR_wfBisim hT).inf_iff hr).symm

/-- **A pending call is divergence.** If the symbolic run under the filling
reaches a pending configuration, the concrete side never finishes. -/
theorem instR_pend {φ : Tree → Tree → Tree × Nat} (hT : Truthful φ) {c : SCfg} {M : Machine}
    (hr : InstR φ c M) {σ : Code → Nat → Tree} {m : SMachine} (h : Star (SStep φ) c (.pend σ m)) :
    ¬ Terminates M := by
  obtain ⟨M', h1, h2⟩ := (instR_wfBisim hT).reach_fwd h hr
  obtain ⟨n, rfl⟩ := cstep_reach h1
  rintro ⟨N, R, hN⟩
  exact h2.1 ⟨N, R, by rw [← mAdvance_add]; exact settle_done_mono hN (by omega)⟩

/-- A step becomes pending only on a call that disp's evaluator does not finish. -/
theorem sStep_pend {φ : Tree → Tree → Tree × Nat} (hT : Truthful φ) {σ σ' : Code → Nat → Tree}
    {m m' : SMachine} (h : SStep φ (.sm σ m) (.pend σ' m')) :
    σ' = σ ∧ m' = m ∧ ∃ c ∈ (smStep m).calls, ∀ r j, ¬ EvalDisp (c.F σ φ) (c.X σ φ) r j := by
  cases h with
  | call hA =>
    refine ⟨rfl, rfl, Classical.byContradiction fun hn => hA fun c hc => ?_⟩
    by_cases he : ∃ r j, EvalDisp (c.F σ φ) (c.X σ φ) r j
    · obtain ⟨r, j, hE⟩ := he
      rw [hT _ _ _ _ hE]
      exact hE
    · exact absurd ⟨c, hc, fun r j hE => he ⟨r, j, hE⟩⟩ hn

/-! ## A pending call, concretely -/

/-- A filling that gives the function symbol `(Tree → Tree, 0)` the diverging
`omegaT` (a member of every arrow code into `Tree`), and every other symbol its
code's default. -/
def fillOmega (c : Code) (n : Nat) : Tree := if c = .arr .tree .tree ∧ n = 0 then omegaT else c.dflt

theorem typed_fillOmega : Typed fillOmega := by
  intro c n
  unfold fillOmega
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    intro _ _ _ _ _
    trivial
  · exact Code.mem_dflt c

/-- The function symbol applied to `omegaT`. -/
def callOmega : SMachine := .run (.sym (.arr .tree .tree) 0) (.known omegaT) []

theorem smStep_callOmega : smStep callOmega =
    ⟨.live (.ret (.app (.sym (.arr .tree .tree) 0) (.known omegaT)) []), 0,
      [⟨.sym (.arr .tree .tree) 0, .known omegaT, false⟩]⟩ := by decide

theorem callOmega_unanswered (φ : Tree → Tree → Tree × Nat) :
    ¬ Answers fillOmega φ (smStep callOmega).calls := by
  rw [smStep_callOmega]
  intro h
  have := h _ (List.mem_singleton_self _)
  simp only [SCall.F, SCall.X, inst, fillOmega, and_self, ite_true] at this
  exact omegaT_div _ this.evalD

/-- **A pending call, concretely.** Under `fillOmega`, the symbolic step from
`callOmega` takes the call whole; the call is not answered, so the run under the
filling goes pending and stays there, the pair is related (the run is never
stuck), and the instance diverges. -/
theorem callOmega_pend {φ : Tree → Tree → Tree × Nat} (hT : Truthful φ) :
    InstR φ (.sm fillOmega callOmega) (instM fillOmega φ callOmega) ∧
    SStep φ (.sm fillOmega callOmega) (.pend fillOmega callOmega) ∧
    ¬ Terminates (instM fillOmega φ callOmega) := by
  have hnA := callOmega_unanswered φ
  let P : SCfg → Prop := fun c => c = .sm fillOmega callOmega ∨ c = .pend fillOmega callOmega
  have hcl : ∀ c c', P c → SStep φ c c' → P c' := by
    rintro c c' (rfl | rfl) hs
    · cases hs with
      | live _ _ hA => exact absurd hA hnA
      | split _ hA => exact absurd hA hnA
      | call => exact .inr rfl
    · cases hs with
      | wait => exact .inr rfl
  have hreach : ∀ c c', Star (SStep φ) c c' → P c → P c' := by
    intro c c' h
    induction h with
    | refl => exact id
    | step h1 _ ih => exact fun hc => ih (hcl _ _ hc h1)
  have hsafe : NeverStuck φ (.sm fillOmega callOmega) := by
    intro c' hr hst
    rcases hreach _ _ hr (.inl rfl) with rfl | rfl
    · exact hnA hst.1
    · exact hst
  have hR := instR_inst typed_fillOmega hsafe (φ := φ)
  exact ⟨hR, .call hnA, instR_pend hT hR (.step (.call hnA) (.refl _))⟩

end SymM
end Tree
end TreeCalculus

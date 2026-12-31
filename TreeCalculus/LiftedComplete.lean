/-
# The lifted check is complete relative to bounds

`LiftedCheck`'s checks of the model Nat eliminator are sound: `checkNatElimFree`
(the base, and the partial obligation proved with no call) and `checkNatElim`
(the base, the partial obligation, and the K run). Here they are shown complete
relative to bounds, in the style of `SymProgress`: if the base is a member of
`B 0`, the motive finishes on every natural within `N` steps
(`MotiveWithin B N`), the step satisfies the total step judgement `StepOK B s`
with every run of the step on a natural `k` and a member of `B k` finishing
within `N` steps (`StepWithin B s N`), and a decided structural check passes
(`partialLax`), then with fuel above `5 N + 4` and depth above `24 N + 24`
`checkNatElimFree` accepts (`checkNatElimFree_complete`); with the K run's
structural check too (`kLax`), fuel above `10 N + 42` and depth above
`48 N + 206`, `checkNatElim` accepts (`checkNatElim_complete`). The bound `N` is
uniform: one bound for every natural and every member. That is necessary: an
accepted call-free check gives the bounds with `N = depth · fuel`
(`checkNatElimFree_within`), so a step whose runs are not uniformly bounded is
rejected at every fuel and depth (`uniform_needed`).

**The structural check** (`laxTree`, `partialLax`, `kLax`) is the check itself
with every branch out of fuel or depth counted as passing and the judge's
verdict replaced by a syntactic test of where the judge is exact: forming and
both phases make no call and are never `Stuck`, a formed type or codomain
without a shape is a symbol with a split table, and every finished pair of
phase 2 is in `judgeDecides` (a known pair; `Tree`; a known type with a plain
value; an `Eq a b` whose sides `teqV` decides, with a plain value; a split
symbol). It is decided at the same fuel and depth. It does not ask the judge to
accept; that comes from the semantics.

**The argument.** `Inv P Bd m inp` says that at every typed filling the
instance of the search state `m` finishes within `Bd` steps with a result
related by `P` to the input's instance. With fuel above `m.weight + 5 Bd` no
run is out of fuel (`inv_live`, by `smRun_fuel`); a branch keeps the invariant
with `Bd` less the run's dispatches, for any fresh names (`inv_branch`, by
`split_back_alts`'s filling and `branch_carry`), and the measure
`pot m + 24 Bd` drops by at least one (`smRun_pot`), so depth above it leaves no
branch out of depth; and at a finished branch `P` holds of the value at every
typed filling (`inv_done`). This is `SymProgress`'s fuel and depth argument,
with the names `formTys` and `formSearch` use and with a property carried to
the leaves (`formTys_complete`, `formSearch_complete`, `smSearch_complete`).
The semantic hypotheses then reach the judge. A base and `StepOK` make every
`B k` inhabited (`inhabited_all`), so the hypothesis `ihOf` chooses covers
exactly the members of `B k` (every tree at `Tree`; `refl` at `Eq a b`, where
`a = b`), and a formed type or codomain that is a split symbol is impossible:
at some typed filling it is `False` (`not_splitSym`, `splitSym_empty`). At a
phase-2 leaf the pair is a member pair at every typed filling (by `StepWithin`
for the partial part, by the K clause, `kClause_of_partial`, for the K run),
and where the judge decides it accepts (`codV_complete`, `piV2_complete`). The
base check is complete for fuel above `B 0`'s count (`runDisp_of_lt`).

* `runDisp_of_lt`                   the counting evaluator finds a run of `k` steps with any fuel
                                    above `k`
* `Inv`, `inv_live`, `inv_done`, `inv_branch`   **the instances of a search state**: no fuel
                                    leaf, the property at a finished leaf, and a branch keeps it
                                    with a smaller measure
* `laxTree`, `collect_all`, `combine_true`, **`formTys_complete`**, **`smSearch_complete`**,
  **`formSearch_complete`**         **the three searches are complete relative to fuel and
                                    depth**, given their structural check
* `plainV`, `codDecides`, `judgeDecides`, `splits_mem_leaf`, `splits_mem_nonleaf`, `sym_fill`,
  `splitSym_leaf`, `plainV_nonleaf`, `tyMem_fork`, `plainV_refl`, **`codV_complete`**,
  **`piV2_complete`**               **where the judge decides, it is complete**
* `MotiveWithin`, `StepWithin`, `StepWithin.stepOK`, **`inhabited_all`**, `not_splitSym`
                                    the hypotheses; with a base and `StepOK` every `B k` is
                                    inhabited
* `judgeLax`, `phase1Q`, `stepLax`, `formQ`, `partialLax`, `weight_root`, `weight_judge`
                                    the structural check of the partial obligation
* **`partialCheck_complete`**, `baseCheck_complete`, **`checkNatElimFree_complete`**
                                    **the check without the K run is complete relative to
                                    bounds**: fuel above `5 N + 4`, depth above `24 N + 24`
* `kc_le`, `kSel_cost`, `kVal_cost`, `bSucc_cost`, `kFam_cost`, `kBody_cost`,
  `stepPartial_of_stepOK`, `splitSym_empty`, `kQ`, `kLax`, **`kRun_complete`**,
  **`checkNatElim_complete`**       **with the K run**: the K clause's family within
                                    `2 N + 8` steps, its body within `N + 5`; fuel above
                                    `10 N + 42`, depth above `48 N + 206`
* `sDispatchR_steps`, `smStep_steps`, `smRun_steps_le`, `steps_of_run`, `formTys_le`,
  `smSearch_total_le`, `formSearch_total_le`, `uncurryT_inv_count`, **`partialCheck_within`**,
  **`checkNatElimFree_within`**     **the converse**: an accepted call-free check gives the
                                    base and the bounds with `N = depth · fuel`
* `eqSelf_cost`, `eqSelf_within`, `eqSelf_mem`, `eqSelf_steps`, **`eqSelf_complete`**,
  **`eqSelf_complete_K`**           **the theorems apply**: `Π n. Eq n n` with `refl` and with
                                    `{_, ih} => ih`, `N = 4`; the structural checks are decided
* `lax_can_fail`                    the structural check is not trivially true: a motive that
                                    calls the normalizer fails it
* `emptyEqFalse_cost`, **`base_needed`**, `posFam_cost`, **`base_needed_K`**   **the base is
                                    needed**: without it every other hypothesis holds and the
                                    check rejects (and with the K run, rejects at every fuel
                                    and depth)
* `zeroTreeFam_within`, **`termination_needed`**   **the step's termination is needed**: a
                                    step with the lifted reading, rejected at every fuel and depth
* `wrongArm`, **`membership_needed`**   the step's membership is needed
* `slowArm`, `slowArm_eval`, `natLen_natT`, `isNat_natT`, **`uniform_needed`**   **the uniform
                                    bound is needed**: a step with `StepOK` whose runs grow with
                                    the natural, rejected at every fuel and depth

Not proved here. The structural checks `partialLax` and `kLax` are hypotheses,
decided at the given fuel and depth; they are not derived from the semantic
ones, and no example shows one of them needed while the others hold. I expect
them to follow: the only calls here are the normalizer clause's (parity on a
symbol), whose cost on a symbol's instances is unbounded; without calls the
states hold only natural and `Tree` symbols, no neutral and no `nk` value,
so nothing is `Stuck` and a value without a shape is a split symbol; and on such values
`teqV` should decide every equality that holds at every filling. None of the
three is proved. The hypothesis `StepWithin` is `StepOK` with a uniform bound;
`StepOK` alone, or the lifted reading, is not enough (`termination_needed`,
`uniform_needed`). The constants `5 N + 4`, `24 N + 24`, `10 N + 42`,
`48 N + 206` are what this argument gives; they are not tight, and no lower
bound is proved. The converse (`checkNatElimFree_within`) is for the call-free
check: for `checkNatElim`, whose partial part may make calls, acceptance is not
shown to give `StepWithin`. A member of a proved search's formed codomain at
every filling where phase 1 finishes, when the proof makes calls
(`formSearch_inhabited` in the note's plan), is not proved: it needs the
phase-2 search's finished value to be the pair built from its frame, a frame
lemma for the symbolic machine that is not here. Everything is about this
repository's model eliminator `natElimT` and its motives in the small universe
`False`, `Tree`, `Eq a b`; not disp's compiled `Nat.elim`, and not disp's
checker.
-/
import TreeCalculus.LiftedCheck
import TreeCalculus.SymProgress
import TreeCalculus.LaterClock

namespace TreeCalculus
namespace Tree
namespace LiftedComplete
open SymM Expr FormWalk FormWalk2 FormWalk3 LaterStep LiftedCheck

/-! ## The counting evaluator, with fuel from the count -/

theorem runDisp_kLit {w z r : Tree} {k : Nat} (h : EvalDisp (.fork .leaf w) z r k) :
    ∀ n, 0 < n → runDisp n (.fork .leaf w) z = some (r, k) := by
  cases h
  intro n hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rfl

theorem runDisp_sub {x z xz : Tree} {n1 : Nat} (h : EvalDisp x z xz n1)
    (ih : ∀ n, n1 < n → runDisp n x z = some (xz, n1)) :
    ∀ n, kc x n1 < n → runDisp n x z = some (xz, n1) := by
  intro n hn
  rcases isKLit_cases x with hx | ⟨w, rfl⟩
  · simp only [kc, hx] at hn
    exact ih n (by simpa using hn)
  · exact runDisp_kLit h n (by omega)

/-- **Fuel above the count suffices**: a disp run of `k` steps is found by the
counting evaluator with any fuel above `k` (the recursion of `runDisp` is at
most one deeper than the count, also where a written constant function is
charged nothing). -/
theorem runDisp_of_lt {a b r : Tree} {k : Nat} (h : EvalDisp a b r k) :
    ∀ n, k < n → runDisp n a b = some (r, k) := by
  induction h with
  | leaf z => intro n hn; obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; rfl
  | stem u z => intro n hn; obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; rfl
  | k y z => intro n hn; obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; rfl
  | @sk x y z w n1 h1 ih =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have e1 := runDisp_sub h1 ih n' (by omega)
    simp [runDisp, e1, isK]
  | @s x y z xz yz r n1 n2 n3 h1 hne h2 _ ih1 ih2 ih3 =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have e1 := runDisp_sub h1 ih1 n' (by omega)
    have e2 := runDisp_sub h2 ih2 n' (by omega)
    have e3 := ih3 n' (by omega)
    have hk : isK xz = none := isK_none.mpr hne
    simp [runDisp, e1, e2, e3, hk]
  | tleaf w x y => intro n hn; obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; rfl
  | @tstem w x y u r n1 _ ih =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [runDisp, ih n' (by omega)]
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [runDisp, ih1 n' (by omega), ih2 n' (by omega)]

/-! ## Instances of a search state -/

/-- **The instances of a search state**: at every typed filling, the instance
of `m` (with disp's answers) finishes within `Bd` steps, with a result `R`
related to the instance of the tracked input by `P`. -/
def Inv (P : Tree → Tree → Prop) (Bd : Nat) (m : SMachine) (inp : Val) : Prop :=
  ∀ σ, SymM.Typed σ → ∃ R, mSettle (mAdvance (instM σ dispAns m) Bd) = .done R ∧
    P (inst σ dispAns inp) R

/-- With fuel above the weight plus `5 Bd`, a run is never out of fuel. -/
theorem inv_live {P : Tree → Tree → Prop} {Bd fuel : Nat} {m : SMachine} {inp : Val}
    (hI : Inv P Bd m inp) (hw : m.weight + 5 * Bd < fuel) {m' : SMachine} {k : Nat}
    {cs : List SymM.SCall} (e : smRun fuel m = ⟨.live m', k, cs⟩) : ∃ v, m' = .done v := by
  obtain ⟨R, hR, -⟩ := hI _ typed_dflt
  obtain ⟨-, -, h⟩ := smRun_fuel dispAns_truthful hR hw
  rw [e] at h
  exact h m' rfl

/-- A finished run's value is, at every typed filling, the instance's result. -/
theorem inv_done {P : Tree → Tree → Prop} {Bd fuel : Nat} {m : SMachine} {inp : Val}
    (hI : Inv P Bd m inp) (hw : m.weight + 5 * Bd < fuel) {v : Val} {k : Nat}
    {cs : List SymM.SCall} (e : smRun fuel m = ⟨.live (.done v), k, cs⟩) :
    ∀ σ, SymM.Typed σ → P (inst σ dispAns inp) (inst σ dispAns v) := by
  intro σ hσ
  obtain ⟨R, hR, hP⟩ := hI σ hσ
  obtain ⟨hA, -, -⟩ := smRun_fuel dispAns_truthful hR hw
  rw [e] at hA
  obtain ⟨h1, -⟩ := smRun_done_iff e hA
  obtain ⟨-, rfl⟩ := (h1 _ _).1 hR
  exact hP

/-- **A branch keeps the invariant**, with any fresh name for the split: its
instances are instances of the original (`split_back_alts`'s filling), with
`k` fewer steps left; the fuel still suffices, and the measure
`pot + 24 Bd` drops. -/
theorem inv_branch {P : Tree → Tree → Prop} {Bd fuel : Nat} {m : SMachine} {inp : Val}
    (hI : Inv P Bd m inp) (hw : m.weight + 5 * Bd < fuel) {s : SymId} {m' : SMachine} {k : Nat}
    {cs : List SymM.SCall} (e : smRun fuel m = ⟨.need s m', k, cs⟩) {j : Nat} {alts : List Val}
    (ht : s.1.alts j = some alts) {alt : Val} (ha : alt ∈ alts) :
    Inv P (Bd - k) (substM s alt m') (substV s alt inp) ∧
      (substM s alt m').weight + 5 * (Bd - k) < fuel ∧
      pot (substM s alt m') + 24 * (Bd - k) < pot m + 24 * Bd := by
  obtain ⟨R0, h0, -⟩ := hI _ typed_dflt
  obtain ⟨_, hle0, _⟩ := smRun_fuel dispAns_truthful h0 hw
  have hW := (smRun_weight fuel m).1
  have hp := (smRun_pot fuel m).2 s m' alt (by rw [e]) (altOK_of_mem ht ha)
  rw [e] at hle0 hW hp
  simp only [Outcome.machine] at hW hle0 hp
  refine ⟨fun σ' hσ' => ?_, by rw [substM_weight]; omega, by omega⟩
  have hσ : SymM.Typed (upd σ' s (inst σ' dispAns alt)) := typed_upd hσ' (alts_sound ht ha hσ')
  obtain ⟨R, hR, hP⟩ := hI _ hσ
  refine ⟨R, branch_carry hR hw e (instM_subst s alt m'), ?_⟩
  rw [inst_subst]
  exact hP

/-! ## The structural check: no failure but fuel or depth -/

/-- **A search tree with no failure other than fuel or depth**, decided: run
from `m`, splitting at `Need` with the names `fr` gives, as the three searches
do; every run makes no call and is never `Stuck`, every `Need` has
alternatives, and every finished branch passes `Q` (on its value and input).
A branch out of fuel or depth passes. -/
def laxTree (fuel : Nat) (fr : SMachine → Val → Nat) (Q : Val → Val → Bool) :
    Nat → SMachine → Val → Bool
  | 0, _, _ => true
  | d + 1, m, inp =>
    match smRun fuel m with
    | ⟨.live (.done T), _, calls⟩ => calls.isEmpty && Q T inp
    | ⟨.need s m', _, calls⟩ =>
      calls.isEmpty &&
        match s.1.alts (fr m' inp) with
        | some alts => alts.all fun alt => laxTree fuel fr Q d (substM s alt m') (substV s alt inp)
        | none => false
    | ⟨.stuck _ _, _, _⟩ => false
    | ⟨.live _, _, _⟩ => true

theorem collect_all {α : Type} {R : α → Prop} : ∀ {os : List (Option (List α))},
    (∀ o ∈ os, ∃ l, o = some l ∧ ∀ a ∈ l, R a) → ∃ L, FormWalk3.collect os = some L ∧ ∀ a ∈ L, R a
  | [], _ => ⟨[], rfl, by simp⟩
  | o :: os, h => by
    obtain ⟨l, rfl, hl⟩ := h o (List.mem_cons_self ..)
    obtain ⟨L, e, hL⟩ := collect_all (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    exact ⟨l ++ L, by simp [FormWalk3.collect, e], fun a ha => (List.mem_append.1 ha).elim (hl a) (hL a)⟩

/-- **Forming is complete relative to fuel and depth.** If every typed
instance of `m` finishes within `Bd` steps (related to the input by `P`), the
fuel is above `m.weight + 5 Bd`, the depth above `pot m + 24 Bd`, and the
search tree has no failure but fuel or depth (`laxTree`, with `formTys`'s
names), then forming succeeds, and every formed branch `(T, h)` passes `Q` and
is related by `P` at every typed filling. -/
theorem formTys_complete {fuel : Nat} {P : Tree → Tree → Prop} {Q : Val → Val → Bool} :
    ∀ (d : Nat) (m : SMachine) (inp : Val) (Bd : Nat), Inv P Bd m inp → m.weight + 5 * Bd < fuel →
    pot m + 24 * Bd < d → laxTree fuel freshFor Q d m inp = true →
    ∃ L, formTys fuel d m inp = some L ∧ ∀ p ∈ L, Q p.1 p.2 = true ∧
      ∀ σ, SymM.Typed σ → P (inst σ dispAns p.2) (inst σ dispAns p.1)
  | 0, _, _, _, _, _, hd, _ => absurd hd (Nat.not_lt_zero _)
  | d + 1, m, inp, Bd, hI, hw, hd, hl => by
    simp only [laxTree] at hl
    simp only [formTys]
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at hl
    cases o with
    | live m' =>
      obtain ⟨v, rfl⟩ := inv_live hI hw e
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hl
      obtain ⟨rfl, hq⟩ := hl
      refine ⟨[(v, inp)], by simp, ?_⟩
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨hq, inv_done hI hw e⟩
    | need s m' =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hl
      obtain ⟨rfl, hl⟩ := hl
      simp only [List.isEmpty_nil, ↓reduceIte]
      split at hl
      · rename_i alts ht
        -- `split` may already have rewritten the goal with `ht` (it does in the
        -- standalone file, not in the module build), so this rewrite may be a no-op.
        try rw [ht]
        simp only [List.all_eq_true] at hl
        refine collect_all fun o ho => ?_
        obtain ⟨alt, ha, rfl⟩ := List.mem_map.1 ho
        obtain ⟨hI', hw', hp'⟩ := inv_branch hI hw e ht ha
        obtain ⟨L, eL, hL⟩ := formTys_complete d _ _ _ hI' hw' (by omega) (hl alt ha)
        exact ⟨L, eL, hL⟩
      · cases hl
    | stuck w m' => simp at hl

theorem combine_true : ∀ {vs : List Verdict}, (∀ v ∈ vs, v = .proved true) → combine vs = .proved true
  | [], _ => rfl
  | v :: vs, h => by
    have e := combine_true fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [h v (List.mem_cons_self ..)]
    simp [combine, e]

/-- **The proved search is complete relative to fuel and depth**, call-free:
under the same instance, fuel and depth hypotheses, if the search tree (with
`smSearch`'s names) has no failure but fuel or depth, and the check accepts
every finished value that passes `Q` and is related by `P` at every typed
filling, the search proves the claim with no call. -/
theorem smSearch_complete {chk : Val → Bool} {fuel : Nat} {f : Tree} {c : Code}
    {P : Tree → Tree → Prop} {Q : Val → Val → Bool}
    (hchk : ∀ v inp, Q v inp = true →
      (∀ σ, SymM.Typed σ → P (inst σ dispAns inp) (inst σ dispAns v)) → chk v = true) :
    ∀ (d : Nat) (m : SMachine) (inp : Val) (Bd : Nat), Inv P Bd m inp → m.weight + 5 * Bd < fuel →
    pot m + 24 * Bd < d → laxTree fuel (fun m _ => freshK m) Q d m inp = true →
    smSearch chk fuel f c d m inp = .proved true
  | 0, _, _, _, _, _, hd, _ => absurd hd (Nat.not_lt_zero _)
  | d + 1, m, inp, Bd, hI, hw, hd, hl => by
    simp only [laxTree] at hl
    simp only [smSearch]
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at hl
    cases o with
    | live m' =>
      obtain ⟨v, rfl⟩ := inv_live hI hw e
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hl
      obtain ⟨rfl, hq⟩ := hl
      simp [onDone, hchk v inp hq (inv_done hI hw e)]
    | need s m' =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hl
      obtain ⟨rfl, hl⟩ := hl
      split at hl
      · rename_i alts ht
        simp only [ht]
        simp only [List.all_eq_true] at hl
        rw [combine_true]
        · rfl
        intro v hv
        obtain ⟨alt, ha, rfl⟩ := List.mem_map.1 hv
        obtain ⟨hI', hw', hp'⟩ := inv_branch hI hw e ht ha
        exact smSearch_complete hchk d _ _ _ hI' hw' (by omega) (hl alt ha)
      · cases hl
    | stuck w m' => simp at hl

/-- **The two-phase former's phase 1 is complete relative to fuel and depth**,
call-free: under the same hypotheses, if every finished branch that passes `Q`
and is related by `P` at every typed filling has a formed codomain with a
shape on which phase 2 proves the claim with no call, the search proves it
with no call. (A codomain with no shape is never split here: `hQ` has to
exclude it.) -/
theorem formSearch_complete {fuel d2 : Nat} {A : Code} {B c : Tree}
    {P : Tree → Tree → Prop} {Q : Val → Val → Bool}
    (hQ : ∀ T inp, Q T inp = true →
      (∀ σ, SymM.Typed σ → P (inst σ dispAns inp) (inst σ dispAns T)) →
      (view T).isSome = true ∧ judgeBody fuel d2 A B c T inp = .proved true) :
    ∀ (d : Nat) (m : SMachine) (inp : Val) (Bd : Nat), Inv P Bd m inp → m.weight + 5 * Bd < fuel →
    pot m + 24 * Bd < d → laxTree fuel freshFor Q d m inp = true →
    formSearch fuel d2 A B c d m inp = .proved true
  | 0, _, _, _, _, _, hd, _ => absurd hd (Nat.not_lt_zero _)
  | d + 1, m, inp, Bd, hI, hw, hd, hl => by
    simp only [laxTree] at hl
    simp only [formSearch]
    rcases e : smRun fuel m with ⟨o, k, cs⟩
    rw [e] at hl
    cases o with
    | live m' =>
      obtain ⟨v, rfl⟩ := inv_live hI hw e
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hl
      obtain ⟨rfl, hq⟩ := hl
      obtain ⟨hv, hj⟩ := hQ v inp hq (inv_done hI hw e)
      obtain ⟨sh, esh⟩ := Option.isSome_iff_exists.1 hv
      simp [esh, hj, andFree]
    | need s m' =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hl
      obtain ⟨rfl, hl⟩ := hl
      split at hl
      · rename_i alts ht
        simp only [ht]
        simp only [List.all_eq_true] at hl
        rw [combine_true]
        · rfl
        intro v hv
        obtain ⟨alt, ha, rfl⟩ := List.mem_map.1 hv
        obtain ⟨hI', hw', hp'⟩ := inv_branch hI hw e ht ha
        exact formSearch_complete hQ d _ _ _ hI' hw' (by omega) (hl alt ha)
      · cases hl
    | stuck w m' => simp at hl

/-! ## Where the judge decides -/

/-- A value the judge can read exactly where `refl` is asked: known, with a
shape (so never `△` at any filling), or a symbol of a code with a split table
(which has `△` and a member other than `△`). Not a neutral, an `nk` value, or
a symbol of an arrow or a quotient. -/
def plainV : Val → Bool
  | .known _ => true
  | .hstem _ => true
  | .hfork _ _ => true
  | .sym c _ => c.splits
  | _ => false

/-- The formed codomains and values on which `codV` is exact (`codV_complete`):
a known type (at a known `Eq a b`, a plain value); `Tree` written `△ u`; an
`Eq a b` whose sides `teqV` decides, with a plain value; and a symbol with a
split table (some filling makes it `False`). -/
def codDecides : Val → Val → Bool
  | .known (.fork _ _), v => plainV v
  | .known _, _ => true
  | .hstem _, _ => true
  | .hfork a b, v => teqV a b != .undecided && plainV v
  | .sym c _, _ => c.splits
  | _, _ => false

/-- **The pairs on which the phase-2 judge `piV2` is exact**: a known pair, or
a half-known pair `△ T v` with `codDecides T v`. -/
def judgeDecides : Val → Bool
  | .known _ => true
  | .hfork T v => codDecides T v
  | _ => false

theorem splits_mem_leaf {c : Code} (hc : c.splits = true) : c.Mem .leaf := by
  cases c with
  | nat => exact IsNat.zero
  | bool => exact .inl rfl
  | tree => trivial
  | arr _ _ | quot _ _ => simp [Code.splits] at hc

theorem splits_mem_nonleaf {c : Code} (hc : c.splits = true) : ∃ t, c.Mem t ∧ t ≠ .leaf := by
  cases c with
  | nat => exact ⟨.fork .leaf .leaf, IsNat.succ IsNat.zero, by simp⟩
  | bool => exact ⟨.stem .leaf, .inr rfl, by simp⟩
  | tree => exact ⟨.stem .leaf, trivial, by simp⟩
  | arr _ _ | quot _ _ => simp [Code.splits] at hc

/-- A symbol can be filled by any member of its code, at a typed filling. -/
theorem sym_fill {c : Code} (n : Nat) {t : Tree} (ht : c.Mem t) :
    ∃ σ, SymM.Typed σ ∧ ∀ φ, inst σ φ (.sym c n) = t :=
  ⟨upd (fun c _ => c.dflt) (c, n) t, typed_upd typed_dflt ht, fun φ => by simp [inst, upd]⟩

/-- A symbol with a split table is `△` (`False`, read as a type) at some typed
filling. -/
theorem splitSym_leaf {T : Val} (h : isSplitSym T = true) :
    ∃ σ, SymM.Typed σ ∧ ∀ φ, inst σ φ T = .leaf := by
  cases T with
  | sym c n => exact sym_fill n (splits_mem_leaf (by simpa [isSplitSym] using h))
  | _ => simp [isSplitSym] at h

/-- A plain value that is not known is not `△` at some typed filling. -/
theorem plainV_nonleaf {v : Val} (hp : plainV v = true) (hk : ∀ t, v ≠ .known t) :
    ∃ σ, SymM.Typed σ ∧ inst σ dispAns v ≠ .leaf := by
  cases v with
  | known t => exact absurd rfl (hk t)
  | hstem a => exact ⟨_, typed_dflt, by simp [inst]⟩
  | hfork a b => exact ⟨_, typed_dflt, by simp [inst]⟩
  | sym c n =>
    obtain ⟨t, ht, hne⟩ := splits_mem_nonleaf (by simpa [plainV] using hp)
    obtain ⟨σ, hσ, e⟩ := sym_fill n ht
    exact ⟨σ, hσ, by rw [e]; exact hne⟩
  | app _ _ | nk _ => simp [plainV] at hp

theorem tyMem_fork {a b w : Tree} : TyMem (.fork a b) w ↔ a = b ∧ w = .leaf := by
  simp [TyMem, tyMemB]

/-- `refl` at every typed filling: a plain value that is `△` at every typed
filling is the known `△`. -/
theorem plainV_refl {v : Val} (hp : plainV v = true)
    (h : ∀ σ, SymM.Typed σ → inst σ dispAns v = .leaf) : v = .known .leaf := by
  by_cases hk : ∃ t, v = .known t
  · obtain ⟨t, rfl⟩ := hk
    have := h _ typed_dflt
    simp only [inst] at this
    rw [this]
  · obtain ⟨σ, hσ, hne⟩ := plainV_nonleaf hp (fun t e => hk ⟨t, e⟩)
    exact absurd (h σ hσ) hne

/-- **Where the judge decides, it is complete**: if a formed codomain and a
value are in `codDecides`, and at every typed filling the value's instance is a
member of the codomain's, `codV` accepts. -/
theorem codV_complete {T v : Val} (hd : codDecides T v = true)
    (hm : ∀ σ, SymM.Typed σ → TyMem (inst σ dispAns T) (inst σ dispAns v)) : codV T v = true := by
  cases T with
  | known T0 =>
    cases T0 with
    | leaf => exact absurd (hm _ typed_dflt) (by simp [inst, TyMem, tyMemB])
    | stem u => cases v <;> rfl
    | fork a b =>
      have hp : plainV v = true := by simpa [codDecides] using hd
      have hl : ∀ σ, SymM.Typed σ → inst σ dispAns v = .leaf := fun σ hσ =>
        (tyMem_fork.1 (hm σ hσ)).2
      have hv := plainV_refl hp hl
      subst hv
      exact hm _ typed_dflt
  | hstem _ => rfl
  | hfork a b =>
    simp only [codDecides, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
    have hl : ∀ σ, SymM.Typed σ → inst σ dispAns v = .leaf := fun σ hσ =>
      (tyMem_fork.1 (by simpa [inst] using hm σ hσ)).2
    have hv := plainV_refl hd.2 hl
    subst hv
    have hab := (tyMem_fork.1 (by simpa [inst] using hm _ typed_dflt)).1
    cases e : teqV a b with
    | eq => simp [codV, e, ground]
    | ne => exact absurd hab ((teqV_sound typed_dflt a b).2 e)
    | undecided => exact absurd e hd.1
  | sym c n =>
    obtain ⟨σ, hσ, e⟩ := splitSym_leaf (T := .sym c n) (by simpa [codDecides, isSplitSym] using hd)
    have := hm σ hσ
    rw [e] at this
    simp [TyMem, tyMemB] at this
  | app _ _ | nk _ => simp [codDecides] at hd

/-- **Where the judge decides, `piV2` is complete**: a finished pair in
`judgeDecides` that is a member pair (`PiP`) at every typed filling is
accepted. -/
theorem piV2_complete {P : Val} (hd : judgeDecides P = true)
    (h : ∀ σ, SymM.Typed σ → PiP (inst σ dispAns P)) : piV2 P = true := by
  cases P with
  | known t =>
    obtain ⟨T, v, e, hm⟩ := h _ typed_dflt
    simp only [inst] at e
    subst e
    exact hm
  | hfork T v =>
    refine codV_complete (by simpa [judgeDecides] using hd) fun σ hσ => ?_
    obtain ⟨T', v', e, hm⟩ := h σ hσ
    simp only [inst, Tree.fork.injEq] at e
    rw [e.1, e.2]
    exact hm
  | _ => simp [judgeDecides] at hd

/-! ## The hypotheses on the motive and the step -/

/-- The motive finishes on every natural within `N` steps. -/
def MotiveWithin (B : Tree) (N : Nat) : Prop :=
  ∀ n, IsNat n → ∃ T K, EvalDisp B n T K ∧ K ≤ N

/-- **The step judged totally, within `N` steps**: `StepOK B s` with a uniform
bound. On every natural `k` and every member `ih` of `B k`, `s k` finishes at
`g` in `a` steps, `g ih` at `r` in `b` steps, `a + b + 1 ≤ N` (the count of the
uncurried run `uncurryT s` on `△ k ih`), and `r` is a member of `B (succ k)`. -/
def StepWithin (B s : Tree) (N : Nat) : Prop :=
  ∀ k, IsNat k → ∀ ih, FormsMem B k ih →
    ∃ g r a b, EvalDisp s k g a ∧ EvalDisp g ih r b ∧ a + b + 1 ≤ N ∧ FormsMem B (succT k) r

theorem StepWithin.stepOK {B s : Tree} {N : Nat} (h : StepWithin B s N) : StepOK B s := by
  intro k hk ih hih
  obtain ⟨g, r, a, b, h1, h2, -, h3⟩ := h k hk ih hih
  exact ⟨g, r, a, b, h1, h2, h3⟩

/-- **With a base and the total step judgement, every `B k` is inhabited.** -/
theorem inhabited_all {B z s : Tree} (hz : FormsMem B .leaf z) (hs : StepOK B s) :
    ∀ k, IsNat k → ∃ v, FormsMem B k v := by
  intro k hk
  induction hk with
  | zero => exact ⟨z, hz⟩
  | succ hk' ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨g, r, a, b, -, -, hr⟩ := hs _ hk' v hv
    exact ⟨r, hr⟩

/-- An inhabited type is never a symbol with a split table: at some typed
filling such a symbol is `False`. -/
theorem not_splitSym {B : Tree} {T : Val} (hs : isSplitSym T = true)
    (hinh : ∀ k, IsNat k → ∃ v, FormsMem B k v)
    (hP : ∀ σ, SymM.Typed σ → ∃ n, IsNat n ∧ ∃ j, EvalDisp B n (inst σ dispAns T) j) :
    False := by
  obtain ⟨σ, hσ, e⟩ := splitSym_leaf hs
  obtain ⟨n, hk, j, hj⟩ := hP σ hσ
  obtain ⟨v, hv⟩ := hinh _ hk
  rw [e] at hj
  have := (formsMem_det hj).1 hv
  simp [TyMem, tyMemB] at this

/-! ## The structural check of the partial obligation -/

/-- Phase 2's structural check on a formed codomain `T` and input `inp`: the
search tree of the step's run (as `judgeBody` searches it) has no call, no
`Stuck`, and every finished pair is one the judge decides (`judgeDecides`). -/
def judgeLax (fuel d : Nat) (s : Tree) (T inp : Val) : Bool :=
  laxTree fuel (fun m _ => freshK m) (fun v _ => judgeDecides v) d
    (.run (.known (LiftedCheck.uncurryT s)) inp [.res (.hstem T)]) inp

/-- What phase 1 asks of a finished branch: a formed codomain with a shape
passes phase 2's structural check; one without a shape is a symbol with a
split table (impossible under the hypotheses, `not_splitSym`). -/
def phase1Q (fuel d : Nat) (s : Tree) (T inp : Val) : Bool :=
  if (view T).isSome then judgeLax fuel d s T inp else isSplitSym T

/-- The structural check of one branch's step obligation: phase 1 forms
`B (succ h)` from the input `△ h ih`. -/
def stepLax (fuel d : Nat) (B s : Tree) (h ih : Val) : Bool :=
  laxTree fuel freshFor (phase1Q fuel d s) d (.run (.known B) (mkFork (.known .leaf) h) []) (.hfork h ih)

/-- What forming asks of a formed branch `(T, h)`: a formed type with a shape
passes the step's structural check (where it has a hypothesis); one without a
shape is a symbol with a split table (impossible under the hypotheses). -/
def formQ (fuel d : Nat) (B s : Tree) (T h : Val) : Bool :=
  if (view T).isSome then
    match ihOf T h with
    | some ih => stepLax fuel d B s h ih
    | none => true
  else isSplitSym T

/-- **The structural check of the call-free partial check**, decided:
`partialCheck fuel d true B s` with every leaf out of fuel or depth counted as
passing and the judge's verdict replaced by `judgeDecides`. Forming `B` on a
natural symbol, phase 1 and phase 2 make no call and are never `Stuck`; every
formed type and codomain has a shape or is a symbol with a split table; and
every finished pair of phase 2 is one the judge decides. It does not ask the
judge to accept. -/
def partialLax (fuel d : Nat) (B s : Tree) : Bool :=
  laxTree fuel freshFor (formQ fuel d B s) d (.run (.known B) (.sym .nat 0) []) (.sym .nat 0)

theorem weight_root (B : Tree) (x : Val) : (SMachine.run (.known B) x []).weight = 2 := rfl

theorem weight_judge (c : Tree) (x T : Val) :
    (SMachine.run (.known c) x [.res (.hstem T)]).weight = 4 := rfl

/-- **The call-free partial check is complete relative to bounds.** Let
`z ∈ B 0`, let `B` finish on every natural within `N` steps (`MotiveWithin`),
and let the step satisfy `StepOK` with every run of `s k` on a natural `k` and
a member of `B k` finishing within `N` steps (`StepWithin`). If the fuel is
above `5 N + 4`, the depth above `24 N + 24`, and the structural check passes
(`partialLax`: no call, no `Stuck`, every formed type or codomain without a
shape a split symbol, every finished pair of phase 2 one the judge decides),
then `partialCheck fuel depth true B s` accepts. -/
theorem partialCheck_complete {fuel depth N : Nat} {B z s : Tree}
    (hz : FormsMem B .leaf z) (hB : MotiveWithin B N) (hS : StepWithin B s N)
    (hw : 5 * N + 4 < fuel) (hd : 24 * N + 24 < depth) (hl : partialLax fuel depth B s = true) :
    partialCheck fuel depth true B s = true := by
  have inh := inhabited_all hz hS.stepOK
  -- forming `B` on a natural symbol
  have hI0 : Inv (fun k R => IsNat k ∧ ∃ j, EvalDisp B k R j) N
      (.run (.known B) (.sym .nat 0) []) (.sym .nat 0) := by
    intro σ hσ
    obtain ⟨T, K, hE, hK⟩ := hB _ (hσ .nat 0)
    refine ⟨T, ?_, hσ .nat 0, K, hE⟩
    rw [instM_claimRoot]
    exact settle_done_mono ((evalDisp_iff_reach.1 hE).1.trans (mSettle_done T)) hK
  have hp0 := pot_claim B .nat
  obtain ⟨L, eL, hL⟩ := formTys_complete depth _ _ N hI0 (by rw [weight_root]; omega) (by omega) hl
  unfold partialCheck formK
  rw [eL]
  simp only [List.all_eq_true]
  rintro ⟨T, h⟩ hp
  obtain ⟨hq, hP⟩ := hL _ hp
  simp only at hq hP
  rcases hv : view T with _ | sh
  · simp only [formQ, hv, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hq
    exact absurd (not_splitSym hq inh fun σ hσ => ⟨_, hP σ hσ⟩) id
  simp only [formQ, hv, Option.isSome_some, ↓reduceIte] at hq
  -- the hypothesis chosen from the formed type covers the members of `B k`
  cases eih : ihOf T h with
  | none => simp [stepVerdict, eih]
  | some ih =>
    simp only [eih] at hq
    have hmem : ∀ σ, SymM.Typed σ → FormsMem B (inst σ dispAns h) (inst σ dispAns ih) := by
      intro σ hσ
      obtain ⟨hk, j, hj⟩ := hP σ hσ
      refine ⟨_, j, hj, ?_⟩
      cases sh with
      | leaf => simp [ihOf, hv] at eih
      | stem a => rw [view_stem hv]; rfl
      | fork a b =>
        simp only [ihOf, hv, Option.some.injEq] at eih
        subst eih
        obtain ⟨v, hv'⟩ := inh _ hk
        have := (formsMem_det hj).1 hv'
        rw [view_fork hv] at this ⊢
        obtain ⟨e, -⟩ := tyMem_fork.1 this
        simp [inst, TyMem, tyMemB, e]
    -- phase 1: `B (succ h)` from the input `△ h ih`
    have hI1 : Inv (fun x R => ∃ k i, x = .fork k i ∧ IsNat k ∧ FormsMem B k i ∧
        ∃ j, EvalDisp B (succT k) R j) N (.run (.known B) (mkFork (.known .leaf) h) []) (.hfork h ih) := by
      intro σ hσ
      have hk := (hP σ hσ).1
      obtain ⟨T2, K, hE, hK⟩ := hB _ (IsNat.succ hk)
      refine ⟨T2, ?_, _, _, rfl, hk, hmem σ hσ, K, hE⟩
      rw [instM_succ]
      exact settle_done_mono ((evalDisp_iff_reach.1 hE).1.trans (mSettle_done T2)) hK
    have hp1 := pot_le (.run (.known B) (mkFork (.known .leaf) h) [])
    rw [weight_root] at hp1
    simp only [stepVerdict, eih, Option.map_some]
    rw [formSearch_complete (P := fun x R => ∃ k i, x = .fork k i ∧ IsNat k ∧ FormsMem B k i ∧
        ∃ j, EvalDisp B (succT k) R j) (Q := phase1Q fuel depth s) ?_ depth _ _ N hI1
      (by rw [weight_root]; omega) (by omega) hq]
    · rfl
    intro T' inp hq' hP1
    rcases hv' : view T' with _ | sh'
    · simp only [phase1Q, hv', Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hq'
      refine absurd (not_splitSym hq' inh fun σ hσ => ?_) id
      obtain ⟨k, i, -, hk, -, j, hj⟩ := hP1 σ hσ
      exact ⟨_, IsNat.succ hk, j, hj⟩
    simp only [phase1Q, hv', Option.isSome_some, ↓reduceIte] at hq'
    refine ⟨rfl, ?_⟩
    -- phase 2: the step's run, judged against the formed codomain
    have hI2 : Inv (fun _ R => PiP R) N (.run (.known (LiftedCheck.uncurryT s)) inp [.res (.hstem T')]) inp := by
      intro σ hσ
      obtain ⟨k, i, ei, hk, hi, j, hj⟩ := hP1 σ hσ
      obtain ⟨g, r, a, b, hg, hr, hab, hm⟩ := hS k hk i hi
      have hT : TyMem (inst σ dispAns T') r := (formsMem_det hj).1 hm
      refine ⟨.fork (inst σ dispAns T') r, ?_, _, _, rfl, hT⟩
      have e2 : instM σ dispAns (.run (.known (LiftedCheck.uncurryT s)) inp [.res (.hstem T')]) =
          Machine.run (LiftedCheck.uncurryT s) (.fork k i) [MFrame.res (.stem (inst σ dispAns T'))] := by
        simp [instM, instSt, instF, inst, ei]
      rw [e2]
      exact settle_done_mono (judge_reach (LiftedCheck.uncurryT_eval hg hr)) hab
    have hp2 := pot_le (.run (.known (LiftedCheck.uncurryT s)) inp [.res (.hstem T')])
    rw [weight_judge] at hp2
    exact smSearch_complete (P := fun _ R => PiP R) (Q := fun v _ => judgeDecides v)
      (fun v _ hq2 hv2 => piV2_complete hq2 hv2) depth _ _ N hI2 (by rw [weight_judge]; omega)
      (by omega) hq'

/-- **The base check is complete**: with `z ∈ B 0` and `B 0` finishing within
`K` steps, any fuel above `K` accepts. -/
theorem baseCheck_complete {fuel K : Nat} {B z T : Tree} (hE : EvalDisp B .leaf T K) (hK : K < fuel)
    (hz : FormsMem B .leaf z) : baseCheck fuel B z = true := by
  unfold baseCheck
  rw [runDisp_of_lt hE fuel hK]
  exact (formsMem_det hE).1 hz

/-- **The model eliminator without the K run is complete relative to bounds.**
Let `z ∈ B 0`, let `B` finish on every natural within `N` steps
(`MotiveWithin`), and let the step satisfy `StepOK` with every run of `s k` on
a member of `B k` finishing within `N` steps (`StepWithin`). If the fuel is
above `5 N + 4`, the depth above `24 N + 24`, and the decided structural check
passes (`partialLax`), then `checkNatElimFree fuel depth B z s` accepts. -/
theorem checkNatElimFree_complete {fuel depth N : Nat} {B z s : Tree}
    (hz : FormsMem B .leaf z) (hB : MotiveWithin B N) (hS : StepWithin B s N)
    (hw : 5 * N + 4 < fuel) (hd : 24 * N + 24 < depth) (hl : partialLax fuel depth B s = true) :
    checkNatElimFree fuel depth B z s = true := by
  obtain ⟨T, K, hE, hK⟩ := hB _ IsNat.zero
  simp only [checkNatElimFree, Bool.and_eq_true]
  exact ⟨baseCheck_complete hE (by omega) hz, partialCheck_complete hz hB hS hw hd hl⟩

/-! ## With the K run -/

theorem kc_le (x : Tree) (n : Nat) : kc x n ≤ n := by
  unfold kc; split <;> omega

theorem kSel_cost (B g : Tree) : ∃ q n, EvalDisp (kSel B) g q n ∧ n ≤ 5 := by
  unfold kSel
  cases g with
  | leaf => exact ⟨_, 1, .tleaf _ _ _, by omega⟩
  | stem u => exact ⟨_, 2, .tstem (.k _ _), by omega⟩
  | fork a w =>
    cases a with
    | leaf => exact ⟨_, 3, .tfork (by unfold kSelE; exact .tleaf _ _ _) (.k _ _), by omega⟩
    | stem u => exact ⟨_, 4, .tfork (by unfold kSelE; exact .tstem (.k _ _)) (.k _ _), by omega⟩
    | fork u1 u2 =>
      exact ⟨_, 5, .tfork (by unfold kSelE; exact .tfork (.k _ _) (.k _ _)) (.k _ _), by omega⟩

theorem kVal_cost (g : Tree) : ∃ v n, EvalDisp kVal g v n ∧ n ≤ 5 := by
  unfold kVal
  cases g with
  | leaf => exact ⟨_, 1, .tleaf _ _ _, by omega⟩
  | stem u => exact ⟨_, 2, .tstem (.k _ _), by omega⟩
  | fork a w =>
    cases a with
    | leaf => exact ⟨_, 3, .tfork (by unfold kValE; exact .tleaf _ _ _) (dispI_eval w), by omega⟩
    | stem u => exact ⟨_, 4, .tfork (by unfold kValE; exact .tstem (.k _ _)) (.k _ _), by omega⟩
    | fork u1 u2 =>
      exact ⟨_, 5, .tfork (by unfold kValE; exact .tfork (.k _ _) (.k _ _)) (.k _ _), by omega⟩

theorem bSucc_cost {B k T : Tree} {c : Nat} (h : EvalDisp B (succT k) T c) :
    ∃ m, EvalDisp (bSucc B) k T m ∧ m ≤ c + 1 := by
  rcases isKLit_cases B with hB | ⟨T', rfl⟩
  · have hne : ∀ w, B ≠ .fork .leaf w := fun w e => by subst e; simp [isKLit] at hB
    exact ⟨_, .s (.k _ _) hne (.stem _ _) h, by simp [kc, isKLit]⟩
  · obtain ⟨rfl, -⟩ := k_inv h
    exact ⟨_, .sk (.k _ _), by simp [kc, isKLit]⟩

/-- The K clause's family on a natural, within `a + c + 9` steps, where `s k`
takes `a` steps and `B (succ k)` takes `c`. -/
theorem kFam_cost {B s k g T : Tree} {a c : Nat} (hs : EvalDisp s k g a)
    (hB : EvalDisp B (succT k) T c) : ∃ R n, EvalDisp (kFam B s) k R n ∧ n ≤ a + c + 9 := by
  obtain ⟨q, n3, h3, hn3⟩ := kSel_cost B g
  have h1 : EvalDisp (kFamX B s) k q (kc (LiftedCheck.kT (kSel B)) 1 + kc s a + n3 + 1) :=
    .s (.k _ _) (kSel_ne B) hs h3
  have hka := kc_le s a
  have hk1 : kc (LiftedCheck.kT (kSel B)) 1 = 0 := by simp [kc, isKLit]
  rcases kSel_inv h3 with ⟨w, -, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨m, hm, hmc⟩ := bSucc_cost hB
    refine ⟨T, _, .s h1 (bSucc_ne B) (dispI_eval k) hm, ?_⟩
    have := kc_le (kFamX B s) (kc (LiftedCheck.kT (kSel B)) 1 + kc s a + n3 + 1)
    have := kc_le dispI 1
    omega
  · refine ⟨treeTy, _, .sk h1, ?_⟩
    have := kc_le (kFamX B s) (kc (LiftedCheck.kT (kSel B)) 1 + kc s a + n3 + 1)
    omega

/-- The K clause's body on a natural, within `a + 6` steps. -/
theorem kBody_cost {s k g : Tree} {a : Nat} (hs : EvalDisp s k g a) :
    ∃ v n, EvalDisp (kBody s) k v n ∧ n ≤ a + 6 := by
  obtain ⟨v, n3, h3, hn3⟩ := kVal_cost g
  refine ⟨v, _, .s (.k _ _) kVal_ne hs h3, ?_⟩
  have := kc_le s a
  have hk1 : kc (LiftedCheck.kT kVal) 1 = 0 := by simp [kc, isKLit]
  rw [hk1]
  omega

theorem stepPartial_of_stepOK {B s : Tree} (h : StepOK B s) : StepPartial B s := by
  intro k hk ih hih g r a b hg hr
  obtain ⟨g', r', a', b', hg', hr', hm⟩ := h k hk ih hih
  obtain ⟨rfl, -⟩ := hg.det hg'
  obtain ⟨rfl, -⟩ := hr.det hr'
  exact hm

/-- A symbol with a split table is not inhabited at every typed filling. -/
theorem splitSym_empty {T : Val} (hs : isSplitSym T = true)
    (h : ∀ σ, SymM.Typed σ → ∃ v, TyMem (inst σ dispAns T) v) : False := by
  obtain ⟨σ, hσ, e⟩ := splitSym_leaf hs
  obtain ⟨v, hv⟩ := h σ hσ
  rw [e] at hv
  simp [TyMem, tyMemB] at hv

/-- The structural check of the K run: phase 1 forms the K clause's family on
a natural symbol; a formed codomain with a shape passes phase 2's structural
check (no call, no `Stuck`, every finished pair one the judge decides); one
without a shape is a symbol with a split table. -/
def kQ (fuel d : Nat) (s : Tree) (T inp : Val) : Bool :=
  if (view T).isSome then
    laxTree fuel (fun m _ => freshK m) (fun v _ => judgeDecides v) d
      (.run (.known (kBody s)) inp [.res (.hstem T)]) inp
  else isSplitSym T

/-- **The structural check of the K run**, decided: `kRun fuel d B s` with every
leaf out of fuel or depth counted as passing, and the judge's acceptance
replaced by `judgeDecides`. -/
def kLax (fuel d : Nat) (B s : Tree) : Bool :=
  laxTree fuel freshFor (kQ fuel d s) d (.run (.known (kFam B s)) (.sym .nat 0) []) (.sym .nat 0)

/-- **The K run is complete relative to bounds.** Under the hypotheses of
`partialCheck_complete` (a base, `MotiveWithin B N`, `StepWithin B s N`), with
fuel above `10 N + 42`, depth above `48 N + 206`, and the K run's structural
check (`kLax`), the K run proves the K clause with no call. -/
theorem kRun_complete {fuel depth N : Nat} {B z s : Tree}
    (hz : FormsMem B .leaf z) (hB : MotiveWithin B N) (hS : StepWithin B s N)
    (hw : 10 * N + 42 < fuel) (hd : 48 * N + 206 < depth) (hl : kLax fuel depth B s = true) :
    kRun fuel depth B s = .proved true := by
  have hok := hS.stepOK
  have inh := inhabited_all hz hok
  have hK : KClause B s := kClause_of_partial (stepPartial_of_stepOK hok) inh
  -- `s k` finishes within `N - 1` steps on every natural
  have hsk : ∀ k, IsNat k → ∃ g a, EvalDisp s k g a ∧ a + 1 ≤ N := by
    intro k hk
    obtain ⟨v, hv⟩ := inh k hk
    obtain ⟨g, r, a, b, hg, -, hab, -⟩ := hS k hk v hv
    exact ⟨g, a, hg, by omega⟩
  -- the family's values are inhabited
  have hfam : ∀ k R j, IsNat k → EvalDisp (kFam B s) k R j → ∃ v, TyMem R v := by
    intro k R j hk hR
    obtain ⟨g, a, hg, hc⟩ := kFam_inv hR
    rcases hc with ⟨w, -, m, hm⟩ | ⟨-, rfl⟩
    · obtain ⟨v, hv⟩ := inh _ (IsNat.succ hk)
      exact ⟨v, (formsMem_det hm).1 hv⟩
    · exact ⟨.leaf, rfl⟩
  have hI0 : Inv (fun k R => IsNat k ∧ ∃ j, EvalDisp (kFam B s) k R j) (2 * N + 8)
      (.run (.known (kFam B s)) (.sym .nat 0) []) (.sym .nat 0) := by
    intro σ hσ
    have hk : IsNat (σ .nat 0) := hσ .nat 0
    obtain ⟨g, a, hg, ha⟩ := hsk _ hk
    obtain ⟨T, c, hT, hc⟩ := hB _ (IsNat.succ hk)
    obtain ⟨R, n, hR, hn⟩ := kFam_cost hg hT
    refine ⟨R, ?_, hk, n, hR⟩
    rw [instM_claimRoot]
    exact settle_done_mono ((evalDisp_iff_reach.1 hR).1.trans (mSettle_done R)) (by omega)
  have hp0 := pot_claim (kFam B s) .nat
  unfold kRun twoPi
  refine formSearch_complete (P := fun k R => IsNat k ∧ ∃ j, EvalDisp (kFam B s) k R j)
    (Q := kQ fuel depth s) ?_ depth _ _ _ hI0 (by rw [weight_root]; omega) (by omega) hl
  intro T' inp hq hP
  rcases hv' : view T' with _ | sh'
  · simp only [kQ, hv', Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hq
    refine absurd (splitSym_empty hq fun σ hσ => ?_) id
    obtain ⟨hk, j, hj⟩ := hP σ hσ
    exact hfam _ _ _ hk hj
  simp only [kQ, hv', Option.isSome_some, ↓reduceIte] at hq
  refine ⟨rfl, ?_⟩
  have hI2 : Inv (fun _ R => PiP R) (N + 5) (.run (.known (kBody s)) inp [.res (.hstem T')]) inp := by
    intro σ hσ
    obtain ⟨hk, j, hj⟩ := hP σ hσ
    obtain ⟨g, a, hg, ha⟩ := hsk _ hk
    obtain ⟨v, n, hv, hn⟩ := kBody_cost hg
    refine ⟨.fork (inst σ dispAns T') v, ?_, _, _, rfl, ?_⟩
    · have e2 : instM σ dispAns (.run (.known (kBody s)) inp [.res (.hstem T')]) =
          Machine.run (kBody s) (inst σ dispAns inp) [MFrame.res (.stem (inst σ dispAns T'))] := by
        simp [instM, instSt, instF, inst]
      rw [e2]
      exact settle_done_mono (judge_reach hv) (by omega)
    · obtain ⟨g1, a1, hg1, hc1⟩ := kFam_inv hj
      obtain ⟨g2, a2, hg2, hc2⟩ := kBody_inv hv
      obtain ⟨rfl, -⟩ := hg1.det hg
      obtain ⟨rfl, -⟩ := hg2.det hg
      rcases hc1 with ⟨w, ew, m, hm⟩ | ⟨hnk, e1⟩
      · subst ew
        rcases hc2 with ⟨w', e, ev⟩ | ⟨hnk', -⟩
        · simp only [Tree.fork.injEq, true_and] at e
          subst e ev
          exact (formsMem_det hm).1 (hK _ hk _ _ hg1)
        · simp [isKLit] at hnk'
      · rw [e1]
        rfl
  have hp2 := pot_le (.run (.known (kBody s)) inp [.res (.hstem T')])
  rw [weight_judge] at hp2
  exact smSearch_complete (P := fun _ R => PiP R) (Q := fun v _ => judgeDecides v)
    (fun v _ hq2 hv2 => piV2_complete hq2 hv2) depth _ _ _ hI2 (by rw [weight_judge]; omega)
    (by omega) hq

/-- **The model eliminator with the K run is complete relative to bounds.**
Let `z ∈ B 0`, `MotiveWithin B N` and `StepWithin B s N`. If the fuel is above
`10 N + 42`, the depth above `48 N + 206`, and both structural checks pass
(`partialLax` and `kLax`), then `checkNatElim fuel depth B z s` accepts. -/
theorem checkNatElim_complete {fuel depth N : Nat} {B z s : Tree}
    (hz : FormsMem B .leaf z) (hB : MotiveWithin B N) (hS : StepWithin B s N)
    (hw : 10 * N + 42 < fuel) (hd : 48 * N + 206 < depth)
    (hl : partialLax fuel depth B s = true) (hk : kLax fuel depth B s = true) :
    checkNatElim fuel depth B z s = true := by
  obtain ⟨T, K, hE, hK⟩ := hB _ IsNat.zero
  simp only [checkNatElim, checkStepLifted, Bool.and_eq_true]
  refine ⟨baseCheck_complete hE (by omega) hz,
    partialCheck_mono (partialCheck_complete hz hB hS (by omega) (by omega) hl), ?_⟩
  rw [kRun_complete hz hB hS hw hd hk]
  rfl

/-! ## The converse: acceptance gives the bounds, uniformly -/

theorem sDispatchR_steps (f x : Val) (st : List SFrame) : (sDispatchR f x st).steps ≤ 1 := by
  unfold sDispatchR
  repeat' split
  all_goals simp

theorem smStep_steps (m : SMachine) : (smStep m).steps ≤ 1 := by
  unfold smStep
  split
  · simp only [sDispatch]
    split
    · simp
    · exact sDispatchR_steps _ _ _
  · simp

/-- A run with `n` units of fuel counts at most `n` dispatches. -/
theorem smRun_steps_le : ∀ (n : Nat) (m : SMachine), (smRun n m).steps ≤ n
  | 0, m => by simp [smRun]
  | n + 1, m => by
    by_cases hd : ∃ v, m = .done v
    · obtain ⟨v, rfl⟩ := hd
      simp [smRun]
    · have hm : ∀ v, m ≠ .done v := fun v e => hd ⟨v, e⟩
      have h1 := smStep_steps m
      rcases e : smStep m with ⟨o, d, cs⟩
      rw [e] at h1
      simp only at h1
      cases o with
      | live m1 =>
        rw [smRun_succ_live hm e]
        have := smRun_steps_le n m1
        simp only
        omega
      | need s m1 =>
        rw [smRun_succ_stop hm e (by simp)]
        simp only
        omega
      | stuck w m1 =>
        rw [smRun_succ_stop hm e (by simp)]
        simp only
        omega

theorem steps_of_run {fuel : Nat} {m : SMachine} {o : Outcome} {k : Nat} {cs : List SymM.SCall}
    (e : smRun fuel m = ⟨o, k, cs⟩) : k ≤ fuel := by
  have := smRun_steps_le fuel m
  rw [e] at this
  exact this

/-- **Forming, with the count**: as `formTys_sound`, and the instance finishes
within `d · fuel` steps (each level is one call-free run of at most `fuel`
dispatches). -/
theorem formTys_le {fuel : Nat} : ∀ (d : Nat) (m : SMachine) (inp : Val) (L : List (Val × Val)),
    formTys fuel d m inp = some L → inp.nbs = [] →
    ∀ σ φ, SymM.Typed σ → Answered σ φ m →
    ∃ T h σ', (T, h) ∈ L ∧ SymM.Typed σ' ∧ inst σ' φ h = inst σ φ inp ∧
      mSettle (mAdvance (instM σ φ m) (d * fuel)) = .done (inst σ' φ T)
  | 0, _, _, _, h => by simp [formTys] at h
  | d + 1, m, inp, L, h => by
    intro hinp σ φ hσ hAm
    have hsim := smRun_sim fuel m
    have hcov := smRun_cover fuel m
    simp only [formTys] at h
    split at h
    · rename_i T0 k calls e
      have hk := steps_of_run e
      rw [e] at hsim hcov
      split at h
      · rename_i hc
        have hc0 : calls = [] := by simpa using hc
        subst hc0
        simp only [Option.some.injEq] at h
        subst h
        have hR := (hsim σ φ).1 (answers_nil σ φ)
        refine ⟨T0, inp, σ, List.mem_singleton_self _, hσ, rfl, settle_done_mono hR.1 ?_⟩
        rw [charges_nil, Nat.add_one_mul]
        dsimp only
        omega
      · cases h
    · rename_i s m' k calls e
      have hk := steps_of_run e
      rw [e] at hsim hcov
      split at h
      · rename_i hc
        have hc0 : calls = [] := by simpa using hc
        subst hc0
        split at h
        · rename_i alts ht
          have hR := (hsim σ φ).1 (answers_nil σ φ)
          have hAm' : Answered σ φ m' := answered_cover hcov hAm (answers_nil σ φ)
          obtain ⟨alt, ha, σ', hσ', hA', hm', hi', hn'⟩ := branch_inst hσ ht hAm' hinp
          obtain ⟨l, hl, hlL⟩ := collect_mem h _ (List.mem_map_of_mem ha)
          obtain ⟨T, hh, σ'', hmem, hσ'', hi'', hN⟩ := formTys_le d _ _ l hl hn' σ' φ hσ' hA'
          refine ⟨T, hh, σ'', hlL _ hmem, hσ'', by rw [hi'', hi'], ?_⟩
          rw [hm'] at hN
          refine settle_done_mono (b := (d + 1) * fuel) (a := k + charges σ φ [] + d * fuel) ?_ ?_
          · rw [mAdvance_add, mAdvance_congr hR.1]
            exact hN
          · rw [charges_nil, Nat.add_one_mul]
            omega
        · cases h
      · cases h
    · cases h

/-- **The proved search, call-free, with the count**: as `smSearch_total`, and
the instance finishes within `d · fuel` steps. -/
theorem smSearch_total_le {chk : Val → Bool} {P : Tree → Prop} {fuel : Nat} {f : Tree} {c : Code}
    (hP : Stable chk P) : ∀ (d : Nat) (m : SMachine) (inp : Val),
    smSearch chk fuel f c d m inp = .proved true → ∀ σ φ, SymM.Typed σ → Answered σ φ m →
    ∃ R, mSettle (mAdvance (instM σ φ m) (d * fuel)) = .done R ∧ P R
  | 0, _, _, h => by simp [smSearch] at h
  | d + 1, m, inp, h => by
    intro σ φ hσ hAm
    have hsim := smRun_sim fuel m
    have hcov := smRun_cover fuel m
    simp only [smSearch] at h
    split at h
    · rename_i v k calls e
      have hk := steps_of_run e
      rw [e] at hsim hcov
      obtain ⟨hv, hcalls⟩ := onDone_proved h
      have hc := hcalls rfl
      subst hc
      have hR := (hsim σ φ).1 (answers_nil σ φ)
      refine ⟨_, settle_done_mono hR.1 ?_,
        hP v hv σ φ hσ (answered_done (answered_cover hcov hAm (answers_nil σ φ)))⟩
      rw [charges_nil, Nat.add_one_mul]
      dsimp only
      omega
    · rename_i s m' k calls e
      have hk := steps_of_run e
      rw [e] at hsim hcov
      split at h
      · rename_i alts ht
        obtain ⟨b', hc, hb'⟩ := andFree_proved h
        obtain ⟨hcalls, hb''⟩ := hb' rfl
        have hc0 : calls = [] := by simpa using hcalls
        subst hc0
        subst hb''
        have hR := (hsim σ φ).1 (answers_nil σ φ)
        obtain ⟨alt, ha, σ', hb⟩ := split_cover_alts hσ ht (φ := φ)
        obtain ⟨b'', hbr, hb3⟩ := combine_proved hc _ (List.mem_map_of_mem ha)
        have := hb3 rfl
        subst this
        have hAm' : Answered σ φ m' := answered_cover hcov hAm (answers_nil σ φ)
        obtain ⟨R, hN, hPR⟩ := smSearch_total_le hP d _ _ hbr σ' φ hb.1
          (answered_subst (fresh_freshK m') hb (alts_nbs ht ha) hAm')
        rw [split_inst (fresh_freshK m') hb] at hN
        refine ⟨R, settle_done_mono (b := (d + 1) * fuel) (a := k + charges σ φ [] + d * fuel) ?_ ?_, hPR⟩
        · rw [mAdvance_add, mAdvance_congr hR.1]
          exact hN
        · rw [charges_nil, Nat.add_one_mul]
          omega
      · simp at h
    · simp at h
    · simp at h

/-- **The two-phase search, call-free, with phase 2's count**: as
`formSearch_total`, and the body's run on the input's instance counts at most
`d2 · fuel` steps. -/
theorem formSearch_total_le {fuel d2 : Nat} {A : Code} {B c : Tree} :
    ∀ (d : Nat) (m : SMachine) (inp : Val),
    formSearch fuel d2 A B c d m inp = .proved true → inp.nbs = [] →
    ∀ σ φ, SymM.Typed σ → Answered σ φ m →
    ∃ N T, mSettle (mAdvance (instM σ φ m) N) = .done T ∧
      ∃ v k, EvalDisp c (inst σ φ inp) v k ∧ k ≤ d2 * fuel ∧ TyMem T v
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
        obtain ⟨R, hN2, T', v', e', hm⟩ :=
          smSearch_total_le piV2_stable d2 _ _ hj σ φ hσ (answered_judge hinp hA0)
        have hN2' : mSettle (mAdvance (Machine.run c (inst σ φ inp) [.res (.stem (inst σ φ T0))])
            (d2 * fuel)) = .done R := by
          simpa [instM, instSt, instF, inst] using hN2
        obtain ⟨v, kv, hv, hkv, e2⟩ := reach_back _ c _ _ R hN2'
        have e3 := mAdvance_congr (m := mDeliver v [.res (.stem (inst σ φ T0))])
          (m' := .done (.fork (inst σ φ T0) v)) rfl (d2 * fuel - kv)
        rw [e3, mAdvance_done] at e2
        simp only [mSettle_done, Machine.done.injEq] at e2
        subst e2
        simp only [Tree.fork.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact ⟨v, kv, hv, hkv, hm⟩
      · split at h
        · split at h
          · rename_i alts ht
            obtain ⟨b', hcomb, hb⟩ := andFree_proved h
            obtain ⟨_, rfl⟩ := hb rfl
            obtain ⟨alt, ha, σ', hσ', hA', hm', hi', hn'⟩ := branch_inst hσ ht hA0 hinp
            obtain ⟨b'', hbr, hb3⟩ := combine_proved hcomb _ (List.mem_map_of_mem ha)
            obtain rfl := hb3 rfl
            obtain ⟨N', T', hN', v, kv, hv, hkv, hm⟩ := formSearch_total_le d _ _ hbr hn' σ' φ hσ' hA'
            rw [hm'] at hN'
            simp only [instM, mAdvance_done, mSettle_done, Machine.done.injEq] at hN'
            subst hN'
            rw [hi'] at hv
            exact ⟨v, kv, hv, hkv, hm⟩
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
        obtain ⟨N, T, hN, v, kv, hv, hkv, hm⟩ := formSearch_total_le d _ _ hbr hn' σ' φ hσ' hA'
        rw [hm'] at hN
        rw [hi'] at hv
        refine ⟨k + charges σ φ [] + N, T, ?_, v, kv, hv, hkv, hm⟩
        rw [mAdvance_add, mAdvance_congr hR.1]
        exact hN
      · simp at h
    · simp at h
    · simp at h

theorem uncurryT_inv_count {s k ih r : Tree} {n : Nat}
    (h : EvalDisp (LiftedCheck.uncurryT s) (.fork k ih) r n) :
    ∃ g a b, EvalDisp s k g a ∧ EvalDisp g ih r b ∧ n = a + b + 1 := by
  cases h with
  | tfork h1 h2 => exact ⟨_, _, _, h1, h2, rfl⟩

/-- **An accepted call-free partial check gives the bounds, uniformly**: `B`
finishes on every natural within `depth · fuel` steps, and the step satisfies
`StepWithin B s (depth · fuel)`. So the uniform bound of `partialCheck_complete`
is necessary: a step whose runs on the members are not uniformly bounded is
rejected at every fuel and depth. -/
theorem partialCheck_within {fuel depth : Nat} {B s : Tree}
    (h : partialCheck fuel depth true B s = true) :
    MotiveWithin B (depth * fuel) ∧ StepWithin B s (depth * fuel) := by
  unfold partialCheck at h
  split at h
  · rename_i L hF
    refine ⟨fun n hn => ?_, fun k hk ih hih => ?_⟩
    · obtain ⟨T, hv, σ', -, -, -, hN⟩ := formTys_le depth _ _ L hF rfl
        (FormWalk3.hypFill .nat 0 n) dispAns (typed_hypFill hn) (answered_hyp _ _ B .nat 0)
      rw [instM_hyp] at hN
      obtain ⟨r, j, hE, hj, e⟩ := reach_back _ B n [] _ hN
      simp only [mDeliver, mAdvance_done, mSettle_done, Machine.done.injEq] at e
      subst e
      exact ⟨_, j, hE, hj⟩
    · obtain ⟨T0, j0, hB0, hm0⟩ := hih
      obtain ⟨T, hv, σ', hmem, hσ', hi, j, hj⟩ := formTys_hyp hF k hk
      rw [(hB0.det hj).1] at hm0
      obtain ⟨ihV, he, hnb, σ'', hσ'', hh, hih⟩ := ihOf_cover hσ' T hv hm0
      have hb := List.all_eq_true.1 h _ hmem
      simp only [stepVerdict, he, Option.map_some] at hb
      obtain ⟨b', hfs, hfree⟩ := provedB_proved hb
      obtain rfl := hfree rfl
      have hvn : hv.nbs = [] := formTys_inp_nbs depth _ _ L hF rfl _ hmem
      obtain ⟨N, T2, hN, v, kv, hv', hkv, hm⟩ :=
        formSearch_total_le depth _ _ hfs (by simp [Val.nbs, hvn, hnb]) σ'' dispAns hσ''
          (answered_succ B hvn)
      rw [instM_succ, hh, hi] at hN
      obtain ⟨jB, hB2⟩ := eval_of_start hN
      have hv'' : EvalDisp (LiftedCheck.uncurryT s) (.fork k ih) v kv := by
        have := hv'
        simp only [inst, hh, hi, hih] at this
        exact this
      obtain ⟨g, a, b, hg, hr, rfl⟩ := uncurryT_inv_count hv''
      exact ⟨g, v, a, b, hg, hr, hkv, T2, jB, hB2, hm⟩
  · cases h

/-- **The converse of `checkNatElimFree_complete`**: an accepted eliminator has
a base, and its motive and step satisfy the bounds with `N = depth · fuel`. -/
theorem checkNatElimFree_within {fuel depth : Nat} {B z s : Tree}
    (h : checkNatElimFree fuel depth B z s = true) :
    FormsMem B .leaf z ∧ MotiveWithin B (depth * fuel) ∧ StepWithin B s (depth * fuel) := by
  simp only [checkNatElimFree, Bool.and_eq_true] at h
  exact ⟨baseCheck_sound h.1, partialCheck_within h.2⟩

/-! ## Examples: the hypotheses hold, and the check accepts -/

/-- `Π n. Eq n n`, the family `{n} => Eq n n`, runs in four steps. -/
theorem eqSelf_cost (n : Tree) : EvalDisp eqSelf n (.fork n n) 4 :=
  .s (.s (.k .leaf n) (fun w => by simp) (dispI_eval n) (.leaf n)) (fun w => by simp)
    (dispI_eval n) (.stem n n)

theorem eqSelf_within : MotiveWithin eqSelf 4 := fun n _ => ⟨_, 4, eqSelf_cost n, Nat.le_refl _⟩

theorem eqSelf_mem {k v : Tree} : FormsMem eqSelf k v ↔ v = .leaf := by
  rw [formsMem_det (eqSelf_cost k)]
  simp [TyMem, tyMemB]

/-- `{_, _} => refl` and `{_, ih} => ih` for `Π n. Eq n n`: within three steps. -/
theorem eqSelf_steps : StepWithin eqSelf reflArm 4 ∧ StepWithin eqSelf idArm 4 := by
  refine ⟨fun k _ ih _ => ⟨_, _, 1, 1, .k _ _, .k _ _, by omega, eqSelf_mem.2 rfl⟩,
    fun k _ ih hih => ⟨_, _, 1, 1, .k _ _, idS_disp ih, by omega, ?_⟩⟩
  rw [eqSelf_mem.1 hih]
  exact eqSelf_mem.2 rfl

/-- **The theorem applies, and is not vacuous**: for `Π n. Eq n n` with base
`refl`, the hypotheses hold with `N = 4`, the structural check passes at fuel
`25` and depth `121` (above `5 N + 4` and `24 N + 24`), and both steps are
accepted, by `checkNatElimFree_complete`. -/
theorem eqSelf_complete :
    partialLax 25 121 eqSelf reflArm = true ∧ partialLax 25 121 eqSelf idArm = true ∧
      checkNatElimFree 25 121 eqSelf reflT reflArm = true ∧
      checkNatElimFree 25 121 eqSelf reflT idArm = true := by
  have hl : partialLax 25 121 eqSelf reflArm = true ∧ partialLax 25 121 eqSelf idArm = true := by
    decide
  have hz : FormsMem eqSelf .leaf reflT := eqSelf_mem.2 rfl
  exact ⟨hl.1, hl.2, checkNatElimFree_complete hz eqSelf_within eqSelf_steps.1 (by omega) (by omega) hl.1,
    checkNatElimFree_complete hz eqSelf_within eqSelf_steps.2 (by omega) (by omega) hl.2⟩

/-- **With the K run**: for `Π n. Eq n n` with base `refl`, both structural
checks pass at fuel `83` and depth `399` (above `10 N + 42` and `48 N + 206`
for `N = 4`), and both steps are accepted by `checkNatElim`, by
`checkNatElim_complete`. -/
theorem eqSelf_complete_K :
    checkNatElim 83 399 eqSelf reflT reflArm = true ∧ checkNatElim 83 399 eqSelf reflT idArm = true := by
  have hl : partialLax 83 399 eqSelf reflArm = true ∧ kLax 83 399 eqSelf reflArm = true ∧
      partialLax 83 399 eqSelf idArm = true ∧ kLax 83 399 eqSelf idArm = true := by
    decide
  have hz : FormsMem eqSelf .leaf reflT := eqSelf_mem.2 rfl
  exact ⟨checkNatElim_complete hz eqSelf_within eqSelf_steps.1 (by omega) (by omega) hl.1 hl.2.1,
    checkNatElim_complete hz eqSelf_within eqSelf_steps.2 (by omega) (by omega) hl.2.2.1 hl.2.2.2⟩

/-! ## Each kept hypothesis is needed -/

theorem emptyEqFalse_cost {n : Tree} (hn : IsNat n) :
    ∃ T K, EvalDisp emptyEqFalse n T K ∧ K ≤ 3 ∧ ∀ v, ¬ TyMem T v := by
  cases hn with
  | zero => exact ⟨_, 1, .tleaf _ _ _, by omega, by simp [TyMem, tyMemB, eqTy]⟩
  | succ _ => exact ⟨_, 3, .tfork (.k _ _) (.k _ _), by omega, by simp [TyMem, tyMemB, falseTy]⟩

/-- **The base is needed.** For `emptyEqFalse` (`Eq zero falseT` at `0`,
`False` above) and `idArm`, the motive runs within `3` steps, `StepWithin`
holds with `N = 3` (vacuously: every `B k` is empty), and the structural check
passes at fuel `20` and depth `97` (above `5 N + 4` and `24 N + 24`). But
`B 0` has no member, and the call-free partial check rejects there: the step is
run on `refl` at the empty `Eq` and `I refl = refl` is not in `B 1 = False`. -/
theorem base_needed :
    MotiveWithin emptyEqFalse 3 ∧ StepWithin emptyEqFalse idArm 3 ∧
      (∀ z, ¬ FormsMem emptyEqFalse .leaf z) ∧
      partialLax 20 97 emptyEqFalse idArm = true ∧ partialCheck 20 97 true emptyEqFalse idArm = false := by
  have hempty : ∀ n, IsNat n → ∀ v, ¬ FormsMem emptyEqFalse n v := by
    intro n hn v hv
    obtain ⟨T, K, hE, -, hT⟩ := emptyEqFalse_cost hn
    exact hT v ((formsMem_det hE).1 hv)
  have hc : partialLax 20 97 emptyEqFalse idArm = true ∧ partialCheck 20 97 true emptyEqFalse idArm = false := by
    decide
  refine ⟨fun n hn => ?_, fun k hk ih hih => absurd hih (hempty k hk ih),
    fun z => hempty _ IsNat.zero z, hc.1, hc.2⟩
  obtain ⟨T, K, hE, hK, -⟩ := emptyEqFalse_cost hn
  exact ⟨T, K, hE, hK⟩

theorem zeroTreeFam_within : MotiveWithin zeroTreeFam 3 := by
  intro n hn
  cases hn with
  | zero => exact ⟨_, 1, .tleaf _ _ _, by omega⟩
  | succ _ => exact ⟨_, 3, .tfork (.k _ _) (.k _ _), by omega⟩

/-- **The step's termination is needed, and the lifted reading is not enough.**
For `zeroTreeFam` (`Tree` at `0`, `False` above) with base `△` and `missArm`
(`fix idS` at `0`, `I` above): the motive runs within `3` steps, the step
satisfies `StepLifted`, and the structural check passes at fuel `20` and depth
`97` (the run at `0` is out of fuel there, which the structural check allows).
But no `StepWithin` bound exists, and `checkNatElimFree` rejects at every fuel
and depth: an acceptance would prove `StepOK` (`partialCheck_free_stepOK`), and
`missArm 0 △ = fix idS △` never finishes. -/
theorem termination_needed :
    FormsMem zeroTreeFam .leaf .leaf ∧ MotiveWithin zeroTreeFam 3 ∧ StepLifted zeroTreeFam missArm ∧
      partialLax 20 97 zeroTreeFam missArm = true ∧ (∀ N, ¬ StepWithin zeroTreeFam missArm N) ∧
      ∀ fuel depth, checkNatElimFree fuel depth zeroTreeFam .leaf missArm = false := by
  have hz : FormsMem zeroTreeFam .leaf .leaf := ⟨treeTy, 1, .tleaf _ _ _, rfl⟩
  have hnot : ¬ StepOK zeroTreeFam missArm := by
    intro h
    obtain ⟨g, r, a, b, hg, hr, -⟩ := h _ IsNat.zero _ hz
    obtain ⟨rfl, -⟩ := hg.det (.tleaf _ _ _ : EvalDisp missArm .leaf (fixOf idS) 1)
    exact fixOf_idS_diverges _ _ _ hr
  have hl : partialLax 20 97 zeroTreeFam missArm = true := by decide
  refine ⟨hz, zeroTreeFam_within, miss_examples.1, hl, fun N h => hnot h.stepOK, fun fuel depth => ?_⟩
  cases e : checkNatElimFree fuel depth zeroTreeFam .leaf missArm with
  | false => rfl
  | true =>
    simp only [checkNatElimFree, Bool.and_eq_true] at e
    exact absurd (partialCheck_free_stepOK e.2) hnot

theorem posFam_cost {n : Tree} (hn : IsNat n) :
    ∃ T K, EvalDisp posFam n T K ∧ K ≤ 3 ∧ (n = .leaf → T = falseTy) ∧ (n ≠ .leaf → T = eqTy .leaf .leaf) := by
  cases hn with
  | zero => exact ⟨_, 1, .tleaf _ _ _, by omega, fun _ => rfl, fun h => absurd rfl h⟩
  | succ _ => exact ⟨_, 3, .tfork (.k _ _) (.k _ _), by omega, (fun h => by simp at h), fun _ => rfl⟩

/-- **With the K run, the base is needed even for the step check.** For
`posFam` (`False` at `0`, `Eq zero zero` above) and `posArm`, the motive runs
within `3` steps, `StepWithin` holds with `N = 5`, and both structural checks
pass at fuel `93` and depth `447` (above `10 N + 42` and `48 N + 206`). But
`B 0` is empty and `checkStepLifted` rejects at every fuel and depth
(`pos_stepOK_rejected`: the K run is refuted at `zero`). -/
theorem base_needed_K :
    MotiveWithin posFam 3 ∧ StepWithin posFam posArm 5 ∧ (∀ z, ¬ FormsMem posFam .leaf z) ∧
      partialLax 93 447 posFam posArm = true ∧ kLax 93 447 posFam posArm = true ∧
      ∀ fuel depth, checkStepLifted fuel depth posFam posArm = false := by
  have hl : partialLax 93 447 posFam posArm = true ∧ kLax 93 447 posFam posArm = true := by decide
  refine ⟨fun n hn => ?_, fun k hk ih hih => ?_, posFam_zero_empty, hl.1, hl.2, pos_stepOK_rejected.2⟩
  · obtain ⟨T, K, hE, hK, -⟩ := posFam_cost hn
    exact ⟨T, K, hE, hK⟩
  · cases hk with
    | zero => exact absurd hih (posFam_zero_empty ih)
    | @succ k' hk' =>
      obtain ⟨T, K, hE, -, -, hT⟩ := posFam_cost (IsNat.succ hk')
      have hih' := (formsMem_det hE).1 hih
      rw [hT (by simp)] at hih'
      have e : ih = .leaf := by simpa [TyMem, tyMemB, eqTy] using hih'
      subst e
      obtain ⟨T2, K2, hE2, -, -, hT2⟩ := posFam_cost (IsNat.succ (IsNat.succ hk'))
      refine ⟨dispI, .leaf, 3, 1, .tfork (.k _ _) (.k _ _), dispI_eval _, by omega, T2, K2, hE2, ?_⟩
      rw [hT2 (by simp)]
      rfl

/-- `natElimT △ idArm`: on every natural it answers `△`, after a count that
grows with the natural (`LaterClock.natElim_count_ge`). As a step, its value
`△` applied to `ih` is `△ ih`. -/
def slowArm : Tree := natElimT .leaf idArm

theorem slowArm_eval {n : Tree} (hn : IsNat n) : ∃ j, EvalDisp slowArm n .leaf j := by
  have hz : FormsMem (LiftedCheck.kT (eqTy .leaf .leaf)) .leaf .leaf := ⟨_, 1, .k _ _, rfl⟩
  have hs : StepOK (LiftedCheck.kT (eqTy .leaf .leaf)) idArm := by
    intro k _ ih hih
    have e : ih = .leaf := by
      have := (formsMem_det (.k _ _ : EvalDisp (LiftedCheck.kT (eqTy .leaf .leaf)) k _ 1)).1 hih
      simpa [TyMem, tyMemB, eqTy] using this
    subst e
    exact ⟨_, _, 1, 1, .k _ _, idS_disp _, ⟨_, 1, .k _ _, rfl⟩⟩
  obtain ⟨r, j, hE, hm⟩ := natElim_total hz hs n hn
  have e : r = .leaf := by
    have := (formsMem_det (.k _ _ : EvalDisp (LiftedCheck.kT (eqTy .leaf .leaf)) n _ 1)).1 hm
    simpa [TyMem, tyMemB, eqTy] using this
  subst e
  exact ⟨j, hE⟩

theorem natLen_natT : ∀ n, LaterClock.natLen (LaterClock.natT n) = n
  | 0 => rfl
  | n + 1 => by simp [LaterClock.natT, LaterClock.natLen, natLen_natT n]

theorem isNat_natT : ∀ n, IsNat (LaterClock.natT n)
  | 0 => IsNat.zero
  | n + 1 => IsNat.succ (isNat_natT n)

/-- **The uniform bound is needed.** For the constant motive `Tree`, base `△`,
and `slowArm`, the motive runs in one step and the step satisfies `StepOK`
(its runs all finish), but on `n` its run costs at least `19 n + 17`, so no
`StepWithin` bound exists, and `checkNatElimFree` rejects at every fuel and
depth (`checkNatElimFree_within`). -/
theorem uniform_needed :
    FormsMem (LiftedCheck.kT treeTy) .leaf .leaf ∧ MotiveWithin (LiftedCheck.kT treeTy) 1 ∧
      StepOK (LiftedCheck.kT treeTy) slowArm ∧ (∀ N, ¬ StepWithin (LiftedCheck.kT treeTy) slowArm N) ∧
      ∀ fuel depth, checkNatElimFree fuel depth (LiftedCheck.kT treeTy) .leaf slowArm = false := by
  have hnot : ∀ N, ¬ StepWithin (LiftedCheck.kT treeTy) slowArm N := by
    intro N h
    obtain ⟨g, r, a, b, hg, -, hab, -⟩ :=
      h (LaterClock.natT N) (isNat_natT N) .leaf ⟨treeTy, 1, .k _ _, rfl⟩
    have hge := LaterClock.natElim_count_ge (z := .leaf) (s := idArm)
      (fun k g a _ h w e => by
        obtain ⟨rfl, -⟩ := k_inv h
        exact idS_ne_K w e) _ _ _ hg (isNat_natT N)
    rw [natLen_natT] at hge
    omega
  refine ⟨⟨treeTy, 1, .k _ _, rfl⟩, fun n _ => ⟨treeTy, 1, .k _ _, by omega⟩, ?_, hnot,
    fun fuel depth => ?_⟩
  · intro k hk ih _
    obtain ⟨j, hj⟩ := slowArm_eval hk
    exact ⟨_, _, j, 0, hj, .leaf ih, ⟨treeTy, 1, .k _ _, rfl⟩⟩
  · cases e : checkNatElimFree fuel depth (LiftedCheck.kT treeTy) .leaf slowArm with
    | false => rfl
    | true => exact absurd (checkNatElimFree_within e).2.2 (hnot _)

/-- **The structural check is not trivially true.** With the motive `parity`
(a declared normalizer), forming on a natural symbol calls it (the normalizer
clause), and the structural check fails. -/
theorem lax_can_fail : partialLax 20 97 SymM.parityT idArm = false := by decide

/-- `{_, _} => △ △`, which answers `false`, not `refl`. -/
def wrongArm : Tree := LiftedCheck.kT (LiftedCheck.kT (.stem .leaf))

/-- **The step's membership is needed.** For `Π n. Eq n n` with base `refl`
and `wrongArm`, the motive runs within `4` steps, every run of the step
finishes within `3` steps, and the structural check passes at fuel `25` and
depth `121`. But the value `△ △` is not `refl`, so `StepOK` fails and the check
rejects at every fuel and depth (`partialCheck_free_stepOK`). -/
theorem membership_needed :
    partialLax 25 121 eqSelf wrongArm = true ∧ ¬ StepOK eqSelf wrongArm ∧
      ∀ fuel depth, checkNatElimFree fuel depth eqSelf reflT wrongArm = false := by
  have hnot : ¬ StepOK eqSelf wrongArm := by
    intro h
    obtain ⟨g, r, a, b, hg, hr, hm⟩ := h _ IsNat.zero _ (eqSelf_mem.2 rfl)
    obtain ⟨rfl, -⟩ := hg.det (.k _ _ : EvalDisp wrongArm .leaf (LiftedCheck.kT (.stem .leaf)) 1)
    obtain ⟨rfl, -⟩ := hr.det (.k _ _)
    exact absurd (eqSelf_mem.1 hm) (by simp)
  have hl : partialLax 25 121 eqSelf wrongArm = true := by decide
  refine ⟨hl, hnot, fun fuel depth => ?_⟩
  cases e : checkNatElimFree fuel depth eqSelf reflT wrongArm with
  | false => rfl
  | true =>
    simp only [checkNatElimFree, Bool.and_eq_true] at e
    exact absurd (partialCheck_free_stepOK e.2) hnot

end LiftedComplete
end Tree
end TreeCalculus

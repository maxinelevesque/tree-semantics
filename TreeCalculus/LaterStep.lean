/-
# Later, step by step: readings of the eliminator's step under disp's K-discard

`FormWalk2.natElim_partial_unsound` shows that judging the model Nat
eliminator's step arm at `Π k. B k → B (succ k)` as partial correctness
(`StepPartial`) is unsound under disp's K-discard: with the motive `B` that is
`Tree` at `0` and `False` above, `B k` is empty for `k ≥ 1`, so the obligation
is vacuous there, and the eliminator on `2` answers `△` because `divArm 1` is
the constant function `△ △ △` and the S step never runs the recursive call on
`1`, which never finishes. This module asks whether a guarded (step-indexed)
reading of the step closes that hole when the index is disp's own count.

**Reading (a): the hypothesis is later a value.** At stage `n`, `ih` is a
member of `▷ (B k)` (`SType.later`: anything at stage `0`, a member of `B k`
above), and every run of the step that finishes within `n` counted steps lands
in `B (succ k)` (`StepLaterVal`). For a step that does any work (every run
costs at least one step, as for any fork), this is exactly partial correctness
(`stepLaterVal_iff_partial`): at stage `0` no run fits, and above `0` the later
hypothesis is the plain one. So `divArm` passes it and the hole stays open
(`later_value_hole`). **Reading (a′)**, the same without a budget on the step's
run, is a uniform partial-correctness analogue of the plain index shift: one
condition at every stage, with the shift true of every tree at stage `0`. It
is not an entailment of `GPred`: `GEnt` asks the realizer to give an output,
under the strict evaluator `Eval`, on every admitted input, and (a′) asks
nothing of runs that do not finish, so it accepts a step that never finishes
(`stepLaterUni_diverging`). It closes the hole only by dropping the
hypothesis: at stage `0` the step must send every tree into `B (succ k)`
(`stepLaterUni_iff_blind`). It rejects
`divArm` (`divArm_not_uni`), and it rejects `{_, ih} => ih` for `Eq n n`,
whose eliminator is a member (`idArm_examples`).

**Reading (b): the hypothesis is a computation that may not have finished.**
Lifted: the hypothesis is a member of `B k` or a computation that has not
finished, and the step applied to it as disp's S step applies it (an
unfinished hypothesis is never waited for when the step's value on `k` is a
written constant function `△ △ w`, which answers `w`) lands in `B (succ k)`
(`StepLifted`). It is partial correctness plus a K clause, `w ∈ B (succ k)`
wherever `s k` is `△ △ w` (`stepLifted_iff`); the K clause follows from partial
correctness when every `B k` is inhabited (`kClause_of_partial`), so the two
readings can differ only through an empty `B k`, where the partial one is
vacuous; and the K clause is necessary for the eliminator to be sound (`kClause_of_sound`). Guarded, at
disp's count: `EP P n f x` holds when every run of `f x` that finishes within
`n` counted steps lands in `P`, so a computation that has not finished within
`n` steps is in every `P` at stage `n`; the step is judged by asking that the S
node `S s f`, which is how the eliminator runs it, take every `f` with
`f k ∈ EP (B k) n` to `EP (B (succ k)) n` (`StepComp`). This is the lifted
reading (`stepComp_iff_lifted`). It rejects `divArm` (`divArm_not_lifted`), and
the eliminator is sound under it for every motive (`natElim_comp_sound`),
proved by `slob_disp`, the Löb rule in disp's units: the step judgement is
non-expansive at each stage, and the unfolding of the fixed point pays for the
later.

So the guard alone does not close the hole; reading the hypothesis as a
computation does, with or without the guard; the guard is what lets the
soundness proof be a Löb induction on disp's count.

**What the K-discard does to step-indexing.** It skips a computation that never
finishes, at a cost of one step (`kdiscard_skip`). Every run of the strict
eager evaluator is a disp run at no greater count (`evalC_disp_le`), so a stage
of disp's expression relation is a stage of the eager one (`epc_of_ep`), and
not conversely (`ep_not_of_epc`). Under the eager evaluator the partial step
judgement is sound (`natElim_partial_sound_eager`), and the counterexample
eliminator never finishes on `2` there, where disp's answers
(`divArm_eager_disp`): the hole is the K-discard's. The C fast-path breaks a
second principle: a run can cost no more than a part of it whose answer it
uses (`fastPath`), so judging the step with a strict later (the recursive call
in `B k` only on runs of fewer than `n` steps, `StepCompLater`) is stronger
than the lifted reading (`stepCompLater_strict`); the non-strict judgement with
the fixed point paying is the one that matches. And the S step is not
extensional in its first branch (`s_not_extensional`): two first branches whose
values answer `w` on every argument give an S step that answers and one that
never finishes, according as the value is written as a constant function. A
step-indexed relation for disp's S step must therefore classify functions by
how they treat an unfinished argument, which is what the lifted reading does
(`LApp`).

* `StepLaterVal`, **`stepLaterVal_iff_partial`**, **`later_value_hole`**   reading (a): for a
                                    working step it is partial correctness, and the hole stays
* `StepLaterUni`, `StepBlind`, **`stepLaterUni_iff_blind`**, `divArm_not_uni`,
  `stepLaterUni_diverging`          reading (a′): the step is judged on every tree, partially
                                    (it is not a `GEnt`)
* `LiftMem`, `LApp`, `StepLifted`, `KClause`, **`stepLifted_iff`**   reading (b), lifted:
                                    partial correctness plus the K clause
* `kClause_of_partial`, **`kClause_of_sound`**   the K clause is implied where `B k` is
                                    inhabited, and necessary for soundness
* **`divArm_not_lifted`**           reading (b) rejects the counterexample
* `EP`, `StepComp`, **`stepComp_iff_lifted`**   reading (b), guarded at disp's count: the same
* **`natElim_comp_sound`**, `natElim_lifted_sound`   **the model Nat eliminator is sound
                                    under reading (b), for every motive**, by `slob_disp`
* `idArm`, `eqSelf_mem`, **`idArm_examples`**   a sound arm that reading (b) accepts and (a′)
                                    rejects
* `kdiscard_skip`, `evalC_disp_le`, `EPC`, `epc_of_ep`, `ep_not_of_epc`   the K-discard only
                                    shortens; disp's stages are eager stages, not conversely
* **`natElim_partial_sound_eager`**, **`divArm_eager_disp`**   without the K-discard the
                                    partial judgement is sound; the counterexample diverges
                                    eagerly and answers under disp
* `StepCompLater`, `stepComp_of_later`, `fastPath`, **`stepCompLater_strict`**   the C
                                    fast-path and a strict later
* `constS`, **`s_not_extensional`**   the S step reads how its first branch's value is
                                    written

Not proved here. Everything is about this repository's model Nat eliminator
`natElimT` (a fixed point of a step written here, with the arms built in) and
its motives as programs into the small universe `False`, `Tree`, `Eq a b`; not
disp's compiled `Nat.elim`, and not disp's checker, which judges a step arm by
one symbolic run on hypotheses `k` and `ih` (see `FormWalk2`'s header); that
run is not shown here to agree with any of the readings. Reading (b) is a
`Prop`, not decided; no checker for it is given, and whether a symbolic run
with an opaque `ih` decides it is open. Soundness is partial correctness only
(`PiHolds`); the total judgement `StepOK` of `FormWalk2` is untouched. The
readings are compared on this eliminator's shape, `S s self k`; other
eliminators (`Bool`, which has no recursive call; inductive types with several
recursive arguments) are not treated. The strict-later separation
(`stepCompLater_strict`) uses a degenerate motive, `False` everywhere; on the
eliminator itself the recursive call is the fixed point, which is never a
written constant function, so the fast path does not reach it, but no theorem
here says that the strict reading accepts every arm the lifted one does when
`B` is inhabited. `EPC` uses `EvalC`'s count, every rule one step, which is not
an eager count in disp's units; only the inequality is used.
-/
import TreeCalculus.FormWalk2

namespace TreeCalculus
namespace Tree
namespace LaterStep
open SymM Expr FormWalk FormWalk2

/-! ## Preliminaries -/

/-- A fork costs disp at least one step on any argument. -/
theorem fork_pos {u v z r : Tree} {n : Nat} (h : EvalDisp (.fork u v) z r n) : 1 ≤ n := by
  cases h <;> omega

/-- A written constant function answers its body. -/
theorem k_inv {w z r : Tree} {n : Nat} (h : EvalDisp (.fork .leaf w) z r n) : r = w ∧ n = 1 := by
  cases h; exact ⟨rfl, rfl⟩

/-- The C fast-path charges nothing for a written constant function, which
costs one step: so a branch's own cost is at most its charge plus one. -/
theorem le_kc_succ {f x r : Tree} {n : Nat} (h : EvalDisp f x r n) : n ≤ kc f n + 1 := by
  unfold kc
  split
  · rename_i hk
    cases f with
    | leaf => simp [isKLit] at hk
    | stem _ => simp [isKLit] at hk
    | fork a b =>
      cases a with
      | leaf => obtain ⟨_, rfl⟩ := k_inv h; omega
      | stem _ => simp [isKLit] at hk
      | fork _ _ => simp [isKLit] at hk
  · omega

/-- The successor of `k`, disp's `△ △ k`. -/
abbrev succT (k : Tree) : Tree := .fork .leaf k

/-- From `FormsMem` to the type formed, by determinism. -/
theorem formsMem_det {B n T v : Tree} {k : Nat} (hB : EvalDisp B n T k) :
    FormsMem B n v ↔ TyMem T v := by
  constructor
  · rintro ⟨T', k', h', hm⟩
    rw [(hB.det h').1]; exact hm
  · intro hm; exact ⟨T, k, hB, hm⟩

/-- `PiHolds` for naturals, read through `FormsMem`. -/
theorem piHolds_of_forms {B E : Tree} (h : ∀ n r, IsNat n → EvalD E n r → FormsMem B n r) :
    PiHolds .nat B E := by
  intro n hn T v k₁ k₂ hB hE
  exact (formsMem_det hB).mp (h n v hn hE.evalD)

/-! ## Reading (a): later, the hypothesis is a value of `B k` -/

/-- **The guarded value reading, in disp's units.** At every stage `n`, the
hypothesis `ih` is a member of `▷ (B k)` (`SType.later` of the index-free
predicate: anything at stage `0`, a member of `B k` above), and the step's run
`s k ih` that finishes within `n` counted steps lands in `B (k + 1)`. -/
def StepLaterVal (B s : Tree) : Prop :=
  ∀ n k, IsNat k → ∀ ih, (SType.ofPred (FormsMem B k)).later.P n ih →
    ∀ g r a b, EvalDisp s k g a → EvalDisp g ih r b → a + b ≤ n → FormsMem B (succT k) r

/-- **For a step that does any work, the guarded value reading is partial
correctness.** At stage `0` no run of the step fits, and above `0` the later
hypothesis is the plain one. -/
theorem stepLaterVal_iff_partial {B s : Tree} (hs : ∀ k g a, EvalDisp s k g a → 1 ≤ a) :
    StepLaterVal B s ↔ StepPartial B s := by
  constructor
  · intro h k hk ih hih g r a b hg hr
    exact h (a + b) k hk ih (fun _ _ => hih) g r a b hg hr (Nat.le_refl _)
  · intro h n k hk ih hih g r a b hg hr hn
    have := hs k g a hg
    exact h k hk ih (hih 0 (by omega)) g r a b hg hr

/-- **Reading (a) leaves the hole open.** `divArm` passes the guarded value
reading for the motive `{n} => if (tree_eq n zero) { Tree } else { False }`,
the base is a member of `B 0`, and the eliminator answers outside `B 2`. -/
theorem later_value_hole :
    FormsMem zeroTreeFam .leaf .leaf ∧ StepLaterVal zeroTreeFam divArm ∧
      ¬ PiHolds .nat zeroTreeFam (natElimT .leaf divArm) := by
  obtain ⟨h0, hp, hn⟩ := natElim_partial_unsound
  refine ⟨h0, (stepLaterVal_iff_partial ?_).mpr hp, hn⟩
  intro k g a h
  exact fork_pos (u := .fork (fixOf idS) .leaf) h

/-! ## Reading (a′): the value reading, uniform in the stage -/

/-- **The guarded value reading, uniform in the stage**, as partial
correctness: at every stage `n`, every run of the step on a member of
`▷ (B k)` that finishes lands in `B (k + 1)`, with no budget on the run. This
is a partial-correctness analogue of the plain shift, not an entailment of
`GPred`, which would also ask the step to finish (under `Eval`) on every
admitted input. -/
def StepLaterUni (B s : Tree) : Prop :=
  ∀ n k, IsNat k → ∀ ih, (SType.ofPred (FormsMem B k)).later.P n ih →
    ∀ g r a b, EvalDisp s k g a → EvalDisp g ih r b → FormsMem B (succT k) r

/-- The step judged without its hypothesis: on every tree `ih`. -/
def StepBlind (B s : Tree) : Prop :=
  ∀ k, IsNat k → ∀ ih g r a b, EvalDisp s k g a → EvalDisp g ih r b → FormsMem B (succT k) r

/-- **The uniform reading drops the hypothesis.** At stage `0`, `▷ (B k)` holds
of every tree, so the step must be correct on every tree. -/
theorem stepLaterUni_iff_blind {B s : Tree} : StepLaterUni B s ↔ StepBlind B s := by
  constructor
  · intro h k hk ih g r a b hg hr
    exact h 0 k hk ih (fun _ hm => absurd hm (Nat.not_lt_zero _)) g r a b hg hr
  · intro h n k hk ih _ g r a b hg hr
    exact h k hk ih g r a b hg hr

/-! ## Reading (b): the hypothesis is a computation that may not have finished -/

/-- A hypothesis that may not have finished: `none` stands for a computation
that has not finished, which is a member of every type; `some v` for a finished
one, a member of `B k`. -/
def LiftMem (B k : Tree) : Option Tree → Prop
  | none => True
  | some v => FormsMem B k v

/-- How disp applies `g` to a hypothesis that may not have finished, as its S
step does with `S s self k`: a finished hypothesis is applied; an unfinished one
is never waited for when `g` is written as a constant function `△ △ w`, which
answers `w`. Otherwise the application does not finish. -/
def LApp (g : Tree) : Option Tree → Tree → Prop
  | none, r => g = .fork .leaf r
  | some v, r => ∃ b, EvalDisp g v r b

/-- **The lifted reading** of `Π k. B k → B (succ k)`: the hypothesis is a
member of `B k` or a computation that has not finished, and every answer the
step gives is a member of `B (succ k)`. -/
def StepLifted (B s : Tree) : Prop :=
  ∀ k, IsNat k → ∀ ih, LiftMem B k ih → ∀ g a r, EvalDisp s k g a → LApp g ih r →
    FormsMem B (succT k) r

/-- The K clause: where the step on `k` is a written constant function `△ △ w`,
`w` is a member of `B (succ k)`, with no hypothesis. -/
def KClause (B s : Tree) : Prop :=
  ∀ k, IsNat k → ∀ w a, EvalDisp s k (.fork .leaf w) a → FormsMem B (succT k) w

/-- **The lifted reading is partial correctness plus the K clause.** -/
theorem stepLifted_iff {B s : Tree} : StepLifted B s ↔ StepPartial B s ∧ KClause B s := by
  constructor
  · intro h
    refine ⟨fun k hk ih hih g r a b hg hr => h k hk (some ih) hih g a r hg ⟨b, hr⟩,
      fun k hk w a hg => h k hk none trivial _ a w hg rfl⟩
  · rintro ⟨hp, hK⟩ k hk ih hih g a r hg hr
    cases ih with
    | none =>
      have e : g = .fork .leaf r := hr
      subst e
      exact hK k hk r a hg
    | some v =>
      obtain ⟨b, hb⟩ := hr
      exact hp k hk v hih g r a b hg hb

/-- **When every `B k` is inhabited, the K clause follows from partial
correctness**: a written constant function answers its body on any member. So
the lifted and the partial readings can differ only through an empty `B k`,
where the partial reading is vacuous. -/
theorem kClause_of_partial {B s : Tree} (hp : StepPartial B s)
    (hinh : ∀ k, IsNat k → ∃ v, FormsMem B k v) : KClause B s := by
  intro k hk w a hg
  obtain ⟨v, hv⟩ := hinh k hk
  exact hp k hk v hv _ w a 1 hg (.k _ _)

/-- **The K clause is necessary.** If the model eliminator with the arms `z`
and `s` is a member of `Π n. B n` (partially), and `B` forms a type at every
natural, the step satisfies the K clause: where `s k` is `△ △ w`, the
eliminator on `succ k` answers `w` (`natElim_succK`). -/
theorem kClause_of_sound {B z s : Tree} (hB : ∀ n, IsNat n → ∃ T k, EvalDisp B n T k)
    (h : PiHolds .nat B (natElimT z s)) : KClause B s := by
  intro k hk w a hg
  obtain ⟨n, hn⟩ := natElim_succK (z := z) hg
  obtain ⟨T, kT, hT⟩ := hB (succT k) (.succ hk)
  exact ⟨T, kT, hT, h (succT k) (.succ hk) T w kT n hT hn⟩

/-- `divArm` on `1` is `△ △ △`, a written constant function. -/
theorem divArm_one : EvalDisp divArm oneD (.fork .leaf .leaf) 3 := .tfork (.k _ _) (.k _ _)

/-- `B 2` is `False` for the counterexample's motive. -/
theorem zeroTreeFam_two : EvalDisp zeroTreeFam twoD falseTy 3 := .tfork (.k _ _) (.k _ _)

/-- **Reading (b) rejects `divArm`**: the K clause fails at `k = 1`. -/
theorem divArm_not_lifted : ¬ StepLifted zeroTreeFam divArm := by
  intro h
  have := (stepLifted_iff.mp h).2 oneD (.succ .zero) .leaf 3 divArm_one
  exact absurd ((formsMem_det zeroTreeFam_two).mp this) (by decide)

/-! ## Reading (b), guarded: an expression relation in disp's count -/

/-- **The computation `f x` is in `P` at stage `n`**: every run of it that
disp's evaluator finishes within `n` counted steps lands in `P`. A computation
that does not finish within `n` steps, or at all, is in `P` at stage `n`. -/
def EP (P : Tree → Prop) (n : Nat) (f x : Tree) : Prop :=
  ∀ r j, EvalDisp f x r j → j ≤ n → P r

theorem EP.mono {P : Tree → Prop} {m n : Nat} {f x : Tree} (h : m ≤ n) (hn : EP P n f x) :
    EP P m f x :=
  fun r j hr hj => hn r j hr (by omega)

/-- **The step judged on computations, at disp's count.** For every stage `n`
and every `f` whose call `f k` is in `B k` at stage `n` (which holds of an `f`
that never finishes on `k`), the S node `S s f`, which is how the eliminator
runs the step on `k` and the recursive call `f k`, is in `B (succ k)` on `k` at
stage `n`. -/
def StepComp (B s : Tree) : Prop :=
  ∀ n k, IsNat k → ∀ f, EP (FormsMem B k) n f k → EP (FormsMem B (succT k)) n (.fork (.stem s) f) k

/-- **The guarded computation reading is the lifted reading.** -/
theorem stepComp_iff_lifted {B s : Tree} : StepComp B s ↔ StepLifted B s := by
  constructor
  · intro h
    have hK : KClause B s := by
      intro k hk w a hg
      have hrun : EvalDisp (.fork (.stem s) (fixOf idS)) k w (kc s a + 1) := .sk hg
      exact h _ k hk (fixOf idS) (fun r j hr _ => absurd hr (fixOf_idS_diverges j k r))
        w _ hrun (Nat.le_refl _)
    refine stepLifted_iff.mpr ⟨?_, hK⟩
    intro k hk ih hih g r a b hg hr
    by_cases hgK : ∃ w, g = .fork .leaf w
    · obtain ⟨w, rfl⟩ := hgK
      obtain ⟨rfl, -⟩ := k_inv hr
      exact hK k hk r a hg
    · have hne : ∀ w, g ≠ .fork .leaf w := fun w e => hgK ⟨w, e⟩
      have hrun : EvalDisp (.fork (.stem s) (.fork .leaf ih)) k r
          (kc s a + kc (.fork .leaf ih) 1 + b + 1) := .s hg hne (.k _ _) hr
      refine h _ k hk (.fork .leaf ih) ?_ r _ hrun (Nat.le_refl _)
      intro r' j hr' _
      obtain ⟨rfl, -⟩ := k_inv hr'
      exact hih
  · intro h n k hk f hf r j hr hj
    obtain ⟨hp, hK⟩ := stepLifted_iff.mp h
    cases hr with
    | sk h1 => exact hK k hk r _ h1
    | @s _ _ _ g ih _ n1 n2 n3 h1 _ h2 h3 =>
      have := le_kc_succ h2
      exact hp k hk ih (hf ih n2 h2 (by omega)) g r n1 n3 h1 h3

/-- **The eliminator is sound under the computation reading, by the Löb rule
in disp's units.** With the base a member of `B 0` and the step judged on
computations, the model Nat eliminator is a member of `Π n. B n`. The proof is
`slob_disp`: the step judgement makes one unfolding of the eliminator map a
function correct up to a budget to one correct up to the same budget, and the
unfolding of the fixed point pays for the later. -/
theorem natElim_comp_sound {B z s : Tree} (hz : FormsMem B .leaf z) (hs : StepComp B s) :
    PiHolds .nat B (natElimT z s) := by
  let A := SType.ofPred IsNat
  let C : Tree → SType := fun a => SType.ofPred (FormsMem B a)
  have hall : ∀ n, (A.piD C).P n (natElimT z s) := by
    refine slob_disp (f := natElimStep z s) (fun n X hX => ⟨_, natElimStep_eval z s X, ?_⟩)
    intro j hj a ha r m hev hmj
    have hev' : EvalDisp (.fork (.fork z (.fork .leaf z)) (.fork .leaf (.fork (.stem s) X))) a r m :=
      hev
    show FormsMem B a r
    have ha' : IsNat a := ha
    cases ha' with
    | zero =>
      cases hev'
      exact hz
    | @succ k hk =>
      cases hev' with
      | @tfork _ _ _ _ _ yu _ n1 n2 h1 h2 =>
        obtain ⟨rfl, -⟩ := k_inv h1
        refine hs n2 k hk X ?_ r n2 h2 (Nat.le_refl _)
        intro r' j' hr' hj'
        exact hX n2 (by omega) k hk r' j' hr' hj'
  have := (piD_ofPred_iff (C := IsNat) (D := fun a r => FormsMem B a r)).mp hall
  exact piHolds_of_forms fun n r hn hr => this n r hn hr

/-- **And under the lifted reading.** -/
theorem natElim_lifted_sound {B z s : Tree} (hz : FormsMem B .leaf z) (hs : StepLifted B s) :
    PiHolds .nat B (natElimT z s) :=
  natElim_comp_sound hz (stepComp_iff_lifted.mpr hs)

/-! ## Examples: a sound arm the uniform reading rejects -/

/-- `{_, ih} => ih`, as `△ △ I`, with `I = idS`. -/
def idArm : Tree := .fork .leaf idS

theorem eqSelf_eval (n : Tree) : ∃ k, EvalDisp eqSelf n (.fork n n) k :=
  (FormWalk.pairT_eval (dispI_eval n).evalD (dispI_eval n).evalD).disp

/-- The members of `Eq n n` are `refl = △` alone. -/
theorem eqSelf_mem {n v : Tree} : FormsMem eqSelf n v ↔ v = .leaf := by
  obtain ⟨k, hk⟩ := eqSelf_eval n
  rw [formsMem_det hk]
  simp [TyMem, tyMemB]

theorem idS_ne_K (w : Tree) : idS ≠ .fork .leaf w := by
  simp [idS]

/-- **`{_, ih} => ih` passes the lifted reading for `Eq n n`, and the eliminator
it builds is a member of `Π n. Eq n n`; the uniform value reading rejects it**,
because at stage `0` it must send every tree into `Eq (succ k) (succ k)`. -/
theorem idArm_examples :
    StepLifted eqSelf idArm ∧ PiHolds .nat eqSelf (natElimT reflT idArm) ∧
      ¬ StepLaterUni eqSelf idArm := by
  have hl : StepLifted eqSelf idArm := by
    refine stepLifted_iff.mpr ⟨?_, ?_⟩
    · intro k _ ih hih g r a b hg hr
      obtain ⟨rfl, -⟩ := k_inv hg
      obtain ⟨rfl, -⟩ := hr.det (idS_disp ih)
      exact eqSelf_mem.mpr (eqSelf_mem.mp hih)
    · intro k _ w a hg
      obtain ⟨e, -⟩ := k_inv hg
      exact absurd e.symm (idS_ne_K w)
  refine ⟨hl, natElim_lifted_sound (eqSelf_mem.mpr rfl) hl, ?_⟩
  intro h
  have := stepLaterUni_iff_blind.mp h .leaf .zero (.stem .leaf) idS (.stem .leaf) 1 _
    (.k _ _) (idS_disp _)
  exact absurd (eqSelf_mem.mp this) (by simp)

/-- **Reading (a′) is only partial**: a step that never finishes passes it,
for every motive, even `{_} => False`, where no step can produce a member. An
entailment of `GPred` would have to produce an output. -/
theorem stepLaterUni_diverging (B : Tree) : StepLaterUni B (fixOf idS) :=
  fun _ _ _ _ _ _ _ a _ hg _ => absurd hg (fixOf_idS_diverges a _ _)

/-- **The uniform reading rejects `divArm` too**: on `1` it answers `△`
whatever the hypothesis, and `B 2` is `False`. -/
theorem divArm_not_uni : ¬ StepLaterUni zeroTreeFam divArm := by
  intro h
  have := stepLaterUni_iff_blind.mp h oneD (.succ .zero) .leaf _ .leaf 3 1 divArm_one (.k _ _)
  exact absurd ((formsMem_det zeroTreeFam_two).mp this) (by decide)

/-! ## What the K-discard does to step-indexing -/

/-- **The K-discard skips a computation that never finishes.** `S (K (K w)) Y`
on any `z` answers `w` in one counted step, with `Y = fix idS`, which never
finishes; the strict eager evaluator `Eval`, which has no K-discard, never
answers. -/
theorem kdiscard_skip (w z : Tree) :
    EvalDisp (.fork (.stem (.fork .leaf (.fork .leaf w))) (fixOf idS)) z w 1 ∧
      ∀ r, ¬ Eval (.fork (.stem (.fork .leaf (.fork .leaf w))) (fixOf idS)) z r := by
  refine ⟨.sk (.k _ _), fun r h => ?_⟩
  cases h with
  | s _ h2 _ =>
    obtain ⟨m, hm⟩ := h2.evalD.disp
    exact fixOf_idS_diverges m _ _ hm

/-- **Every eager run is a disp run, at no greater count**: the K-discard only
shortens. Counts are `EvalC`'s (every rule one step) and disp's. -/
theorem evalC_disp_le {a b r : Tree} {m : Nat} (h : EvalC a b r m) :
    ∃ m', EvalDisp a b r m' ∧ m' ≤ m := by
  induction h with
  | leaf z => exact ⟨0, .leaf z, by omega⟩
  | stem u z => exact ⟨0, .stem u z, by omega⟩
  | k y z => exact ⟨1, .k y z, Nat.le_refl _⟩
  | @s x y z xz yz r n1 n2 n3 _ _ _ ih1 ih2 ih3 =>
    obtain ⟨m1, h1, l1⟩ := ih1
    obtain ⟨m2, h2, l2⟩ := ih2
    obtain ⟨m3, h3, l3⟩ := ih3
    have := kc_le x m1
    have := kc_le y m2
    by_cases hK : ∃ w, xz = .fork .leaf w
    · obtain ⟨w, rfl⟩ := hK
      obtain ⟨rfl, -⟩ := k_inv h3
      exact ⟨_, .sk h1, by omega⟩
    · exact ⟨_, .s h1 (fun w e => hK ⟨w, e⟩) h2 h3, by omega⟩
  | tleaf w x y => exact ⟨1, .tleaf w x y, Nat.le_refl _⟩
  | tstem _ ih =>
    obtain ⟨m, h, l⟩ := ih
    exact ⟨_, .tstem h, by omega⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨m1, h1, l1⟩ := ih1
    obtain ⟨m2, h2, l2⟩ := ih2
    exact ⟨_, .tfork h1 h2, by omega⟩

/-- The expression relation of the strict eager evaluator, at its count. -/
def EPC (P : Tree → Prop) (n : Nat) (f x : Tree) : Prop :=
  ∀ r j, EvalC f x r j → j ≤ n → P r

/-- **A stage of disp's relation is a stage of the eager one**: what is proved
of disp's evaluator at stage `n` holds of the eager evaluator at stage `n`. -/
theorem epc_of_ep {P : Tree → Prop} {n : Nat} {f x : Tree} (h : EP P n f x) : EPC P n f x := by
  intro r j hr hj
  obtain ⟨m, hm, l⟩ := evalC_disp_le hr
  exact h r m hm (by omega)

/-- **Under the strict eager evaluator, the partial step judgement is sound**
for the model Nat eliminator: every answer it gives on a natural `n` is a
member of `B n`. The eager evaluator always runs the recursive call, so a
hypothesis is a value whenever the step is applied. -/
theorem natElim_partial_sound_eager {B z s : Tree} (hz : FormsMem B .leaf z)
    (hs : StepPartial B s) : ∀ n, IsNat n → ∀ r, Eval (natElimT z s) n r → FormsMem B n r := by
  intro n hn
  induction hn with
  | zero =>
    intro r h
    obtain ⟨m, hm⟩ := h.cost
    obtain ⟨fx, m', hfx, hfx', _⟩ := fixT_unfold (f := natElimStep z s) hm
    have e := hfx.evalD.det (natElimStep_eval z s _)
    subst e
    have h' : Eval (.fork (.fork z (.fork .leaf z)) (.fork .leaf (.fork (.stem s) (natElimT z s))))
        .leaf r := hfx'.eval
    cases h'
    exact hz
  | @succ k hk ih =>
    intro r h
    obtain ⟨m, hm⟩ := h.cost
    obtain ⟨fx, m', hfx, hfx', _⟩ := fixT_unfold (f := natElimStep z s) hm
    have e := hfx.evalD.det (natElimStep_eval z s _)
    subst e
    have h' : Eval (.fork (.fork z (.fork .leaf z)) (.fork .leaf (.fork (.stem s) (natElimT z s))))
        (.fork .leaf k) r := hfx'.eval
    cases h' with
    | tfork h1 h2 =>
      cases h1
      cases h2 with
      | s h3 h4 h5 =>
        obtain ⟨a, ha⟩ := h3.evalD.disp
        obtain ⟨b, hb⟩ := h5.evalD.disp
        exact hs k hk _ (ih _ h4) _ r a b ha hb

/-- **The hole is the K-discard's.** On `2`, the eliminator with the base `△`
and the step `divArm` never finishes under the strict eager evaluator, and
answers `△` under disp's. -/
theorem divArm_eager_disp :
    (∀ r, ¬ Eval (natElimT .leaf divArm) twoD r) ∧ ∃ n, EvalDisp (natElimT .leaf divArm) twoD .leaf n := by
  refine ⟨fun r h => ?_, natElim_succK divArm_one⟩
  obtain ⟨h0, hp, -⟩ := natElim_partial_unsound
  have := natElim_partial_sound_eager h0 hp twoD (.succ (.succ .zero)) r h
  exact absurd ((formsMem_det zeroTreeFam_two).mp this) (by simp [TyMem, tyMemB, falseTy])

/-- **And a stage of the eager relation need not be a stage of disp's**: that
run is in `False` at every stage of the eager relation, and not at every stage
of disp's. -/
theorem ep_not_of_epc :
    (∀ n, EPC (fun _ => False) n (natElimT .leaf divArm) twoD) ∧
      ¬ ∀ n, EP (fun _ => False) n (natElimT .leaf divArm) twoD := by
  refine ⟨fun n r j hr _ => divArm_eager_disp.1 r hr.eval, fun h => ?_⟩
  obtain ⟨n, hn⟩ := divArm_eager_disp.2
  exact h n _ n hn (Nat.le_refl _)

/-- **The step judged on computations, with a strict later**: the recursive
call need only be in `B k` at every stage below `n`, that is on its runs of
fewer than `n` counted steps. -/
def StepCompLater (B s : Tree) : Prop :=
  ∀ n k, IsNat k → ∀ f, (∀ m, m < n → EP (FormsMem B k) m f k) →
    EP (FormsMem B (succT k)) n (.fork (.stem s) f) k

theorem stepComp_of_later {B s : Tree} (h : StepCompLater B s) : StepComp B s :=
  fun n k hk f hf => h n k hk f (fun _ hm => hf.mono (Nat.le_of_lt hm))

/-- **The C fast-path: a run costs no more than a part of it.** `S (K △) (K v)`
on `z` costs one counted step, and so does its part `K v` on `z`, whose answer
it uses: the S step charges nothing for a written constant function. -/
theorem fastPath (v z : Tree) :
    EvalDisp (.fork (.stem (.fork .leaf .leaf)) (.fork .leaf v)) z (.stem v) 1 ∧
      EvalDisp (.fork .leaf v) z v 1 :=
  ⟨.s (n1 := 1) (n2 := 1) (n3 := 0) (.k _ _) (fun _ e => by cases e) (.k _ _) (.leaf _), .k _ _⟩

/-- The motive `{_} => False`. -/
def falseFam : Tree := .fork .leaf falseTy

/-- The step `{_} => △`, whose value on `ih` is `△ ih`. -/
def leafArm : Tree := .fork .leaf .leaf

theorem falseFam_not_mem (n v : Tree) : ¬ FormsMem falseFam n v := by
  show ¬ FormsMem (.fork .leaf falseTy) n v
  rw [formsMem_det (.k _ _ : EvalDisp falseFam n falseTy 1)]
  simp [TyMem, tyMemB, falseTy]

/-- **With a strict later, the fast path makes the computation reading
stronger than the lifted one.** For the motive `{_} => False` and the step
`{_} => △`, the lifted reading holds (vacuously: no hypothesis is a member, and
the step is never a constant function), but the strict reading fails at stage
`1` with the recursive call `K v`: the call costs one step, so it is unconstrained
below stage `1`, and the S node uses its answer within stage `1`. -/
theorem stepCompLater_strict : StepLifted falseFam leafArm ∧ ¬ StepCompLater falseFam leafArm := by
  refine ⟨stepLifted_iff.mpr ⟨fun k _ ih hih => absurd hih (falseFam_not_mem _ _), ?_⟩, ?_⟩
  · intro k _ w a hg
    obtain ⟨e, -⟩ := k_inv hg
    cases e
  · intro h
    have hpre : ∀ m, m < 1 → EP (FormsMem falseFam .leaf) m (.fork .leaf .leaf) .leaf := by
      intro m hm r j hr hj
      obtain ⟨-, rfl⟩ := k_inv hr
      omega
    exact falseFam_not_mem _ _
      (h 1 .leaf .zero _ hpre _ 1 (fastPath .leaf .leaf).1 (Nat.le_refl _))

/-- `S (K (K w)) △`: a function that answers `w` on every argument in one
counted step, not written as a constant function. -/
def constS (w : Tree) : Tree := .fork (.stem (.fork .leaf (.fork .leaf w))) .leaf

theorem constS_eval (w v : Tree) : EvalDisp (constS w) v w 1 := .sk (n := 1) (.k _ _)

theorem constS_not_K (w : Tree) : ∀ u, constS w ≠ .fork .leaf u := by
  intro u h; cases h

/-- **disp's S step is not extensional in its first branch.** `K (K w)` and
`K (S (K (K w)) △)` give, on every argument, functions that answer `w` on every
argument in one step (`K w` and `constS w`). With the second branch `fix idS`,
which never finishes, the S step with the first answers `w`, and with the
second never finishes: the S step reads whether its first branch's value is
written as a constant function, not only what it computes. -/
theorem s_not_extensional (w z : Tree) :
    (∀ v, EvalDisp (.fork .leaf w) v w 1 ∧ EvalDisp (constS w) v w 1) ∧
      EvalDisp (.fork (.stem (.fork .leaf (.fork .leaf w))) (fixOf idS)) z w 1 ∧
      ∀ r n, ¬ EvalDisp (.fork (.stem (.fork .leaf (constS w))) (fixOf idS)) z r n := by
  refine ⟨fun v => ⟨.k _ _, constS_eval w v⟩, (kdiscard_skip w z).1, fun r n h => ?_⟩
  cases h with
  | sk h1 =>
    obtain ⟨e, -⟩ := k_inv h1
    exact constS_not_K w _ e.symm
  | s _ _ h2 _ => exact fixOf_idS_diverges _ _ _ h2

end LaterStep
end Tree
end TreeCalculus

/-
# A sound bounded check of the lifted reading of the eliminator's step

`LaterStep` reads the step arm of the model Nat eliminator `natElimT z s` at
`Π k. B k → B (succ k)` with the hypothesis a computation that may not have
finished (`StepLifted`), shows it is partial correctness plus the K clause
(`stepLifted_iff`; the K clause: wherever `s k`, `k` a natural, evaluates to a
written constant function `△ △ w`, `w` is a member of `B (succ k)`), and that
under it the eliminator is sound for every motive (`natElim_lifted_sound`).
That reading is a `Prop`, and it is not decided here. Here the symbolic
machine runs a sound bounded check of it, in two parts, with a fuel per run and
a depth of splits: acceptance implies the lifted reading, with no side
condition (`checkStepLifted_sound`), and with a base checked by running the
motive on `zero`, an accepted eliminator is a member of `Π n. B n`
(`checkNatElim_sound`). Rejection is not a disproof: it can mean the fuel or
the depth ran out, or that an obligation is one the check cannot establish
(`miss_examples`, `emptyEq_examples`, `kRun_blocks`); only a refutation of the
K part is a disproof (`kRun_refuted_unsound`).

**The partial obligation** (`partialCheck`). The motive `B` is formed on a
natural symbol `k` as `FormWalk3` forms a type (`formTys`: no call, fuel per
run, a depth of splits), giving branches `(T, h)`: `h` is the branch's `k`, `T`
the type `B h` formed there. On each branch the hypothesis is chosen from the
formed type (`ihOf`): none when `T` is `False` (`△`, no member; nothing is run),
`refl = △` when `T` is `Eq a b` (its only possible member; an empty `Eq a b`
is not skipped, so the step is run on `refl` there too, a test that is not
needed and can pass or reject, `emptyEq_examples`), and a fresh `Tree` symbol otherwise (it stands for every tree). Then
`FormWalk2`'s two-phase former (`formSearch`) forms `B (succ h)` in phase 1 and
in phase 2 runs the step on the pair `△ h ih` (`uncurryT s`, which runs `s h`
and applies its value to `ih`), judged against the formed type by `piV2`.
Sound (`partialCheck_sound`): if it accepts, `B` forms a type at every natural
(`formK_total`) and `StepPartial B s` holds.

**The K clause** (`kRun`). It is a `Π` claim over `Nat` checked by
`FormWalk2.twoPi`: the family `kFam B s` forms `B (succ k)` where `s k` is
written `△ △ w` and `Tree` elsewhere, and the body `kBody s` answers `w` there
and `△` elsewhere. Both read the value of `s k` through a triage (`kSel`,
`kVal`) that the machine runs like any program, so a value without a shape is
split by its table (a natural symbol into `zero | succ n'`, `split_example`)
or is stuck; the machine's own K-discard test and K split are not what reads
it (no function symbol arises in this check). Sound (`kRun_sound`) for a motive
that forms a type at every natural, which the partial check supplies. A
refutation is a ground failure of the K clause (`kRun_refuted`): it rejects the
step under the lifted reading and makes the eliminator unsound with every base
(`kRun_refuted_unsound`, by `natElim_succK`).

**When the K clause adds nothing.** A partial check accepted with no call
proves the total judgement `StepOK B s` (`partialCheck_free_stepOK`), so with a
member of `B 0` every `B k` is inhabited and the K clause holds, semantically,
by the partial obligation (`partialCheck_free_kClause`, by
`kClause_of_partial`). So under those two hypotheses the K run cannot be
refuted (`kRun_refuted_unsound` would contradict the K clause), and a K
refutation that rejects a step the partial check accepts needs an empty `B 0`
or a partial proof that makes a call (here only the normalizer clause's). But
the K run is still bounded: it can be `Open` there and block acceptance
(`kRun_blocks`). The check `checkNatElimFree` (base, and the partial check with
no call) skips the K run and is sound by that argument
(`checkNatElimFree_sound`, which gives totality too).

* `kT`, `uncurryT`, `kVal`, `kSel`, `bSucc`, `kFam`, `kBody`, with `_eval`/`_K`
  and `_inv` lemmas                 the programs the check runs, and their runs
* `ihOf`, `ihOf_cover`              the hypothesis chosen from a formed type covers every
                                    member of the type
* `collect_mem'`, `formTys_inp_nbs`, `formK`, **`formK_total`**   forming on a natural symbol
                                    makes the motive total on the naturals
* `noRefute`, `stepVerdict`, `provedB`, `partialVerdicts`, `partialCheck`,
  **`partialCheck_sound`**          the partial obligation, checked, and sound
* `kRun`, **`kRun_sound`**, **`kRun_refuted`**, **`kRun_refuted_unsound`**   the K clause,
                                    checked; sound, and a refutation is a ground failure
* `checkStepLifted`, **`checkStepLifted_sound`**   **the check, sound for `StepLifted`, with no
                                    side condition**
* `baseCheck`, `checkNatElim`, **`checkNatElim_sound`**   **an accepted eliminator is a member
                                    of `Π n. B n`** (partial correctness)
* `partialCheck_mono`, **`partialCheck_free_stepOK`**, **`partialCheck_free_kClause`**   a
                                    call-free partial check proves `StepOK`; with a member of
                                    `B 0` the K clause follows semantically (the bounded K run may
                                    still be Open) and the eliminator is total
* `reflArm`, `eqSelf_examples`, `eqSelf_holds`   `{_, ih} => ih` and `{_, _} => refl` accepted
                                    for `Π n. Eq n n`
* `divArm_examples`                 the counterexample rejected: the K check `Open` on the pair
                                    `△ False △`, the partial check out of fuel at `0`
* `posFam`, `posArm`, `posFam_zero_empty`, **`pos_examples`**   **the K check alone rejects**: the
                                    partial check passes call-free, the K check refutes at
                                    `zero`; `B 0` is empty
* `missArm`, `fixOf_idS_notK`, **`miss_examples`**   a sound arm the check misses: the partial
                                    obligation holds at `0` only because the run never finishes
* `split_example`                   a natural symbol split at the K test
* `checkNatElimFree`, **`checkNatElimFree_sound`**, **`kRun_blocks`**   the K run can be `Open`
                                    where the K clause holds; a check that skips it, sound
* `emptyEqAtZero`, `emptyEqFalse`, **`emptyEq_examples`**   an empty `Eq` is not skipped: the
                                    run on `refl` can pass, and can reject a step that satisfies
                                    the lifted reading
* **`pos_stepOK_rejected`**         a step with `StepOK` rejected at every fuel and depth (`B 0`
                                    is empty, and the lifted reading fails)

Not proved here. The check is not a decision procedure: there is no
completeness theorem, for any class of steps, saying it accepts at some fuel
and depth a step that satisfies the lifted reading. `StepOK` alone is not
enough even for short runs (`pos_stepOK_rejected`: `B 0` is empty); a
completeness conjecture would need a member of `B 0` (or the lifted reading
itself), termination bounds, and formed types `codV` decides, and an empty
`Eq` can still reject (`emptyEq_examples`). The examples are computed at fixed
fuels and depths, and `miss_examples` at fuel `20` and depth `2` only (that it
fails at every fuel is not proved). What the check cannot accept: an
obligation that holds only because a run never finishes (a symbolic run proves
nothing of it, so the partial obligation at a `k` where `s k ih` diverges, and
any `k` where `s k` itself diverges, leave the check `Open`); a motive whose
forming on a natural symbol makes a call, is stuck, or runs out of fuel or
depth; a judge verdict that `codV` leaves undecided (an `Eq a b` with `teqV`
undecided, a formed type with no shape at phase 2). An empty formed `Eq a b`
is not skipped: the step is run on `refl` there, which can pass or reject
(`emptyEq_examples`). The K check refutes only on a ground input: on
`divArm` it is `Open`, not refuted. The partial verdicts never refute
(`noRefute`), and only proofs are used. The redundancy of the K clause is proved
for call-free partial proofs only, and it is semantic: `checkNatElim` still runs
the K run and can be blocked by it (`kRun_blocks`). Everything is about this repository's model
eliminator `natElimT` and motives as programs into the small universe `False`,
`Tree`, `Eq a b` (`TyMem`); not disp's compiled `Nat.elim`, and not disp's
checker, whose one symbolic run on `k` and `ih` is not shown to agree with this
check. The hypothesis is chosen from the formed type by this model's rule
(`ihOf`), not by disp's walker. `Bool` and other inductive types are not
treated. Soundness is partial correctness (`PiHolds`, `StepLifted`); totality
of the eliminator is proved only through `partialCheck_free_kClause`.
-/
import TreeCalculus.FormWalk3
import TreeCalculus.LaterStep

namespace TreeCalculus
namespace Tree
namespace LiftedCheck
open SymM Expr FormWalk FormWalk2 FormWalk3 LaterStep

/-! ## Programs the check runs -/

/-- A constant function written out, `△ △ t`. -/
abbrev kT (t : Tree) : Tree := .fork .leaf t

/-- The step on a pair: `{p} => s (fst p) (snd p)`, the triage `△ (△ △ △) s`,
which on `△ k ih` runs `s k` and applies its value to `ih`. -/
def uncurryT (s : Tree) : Tree := .fork (.fork .leaf .leaf) s

theorem uncurryT_eval {s k ih g r : Tree} {a b : Nat} (hg : EvalDisp s k g a)
    (hr : EvalDisp g ih r b) : EvalDisp (uncurryT s) (.fork k ih) r (a + b + 1) :=
  .tfork hg hr

theorem uncurryT_inv {s k ih r : Tree} {n : Nat} (h : EvalDisp (uncurryT s) (.fork k ih) r n) :
    ∃ g a b, EvalDisp s k g a ∧ EvalDisp g ih r b := by
  cases h with
  | tfork h1 h2 => exact ⟨_, _, _, h1, h2⟩

/-- The fork branch of `kVal`: on a head child `△` the identity, else `K △`. -/
def kValE : Tree := .fork (.fork dispI (kT (kT .leaf))) (kT (kT (kT .leaf)))

/-- **The K reader**: `△ △ w ↦ w`, and every tree not written `△ △ w` to `△`. -/
def kVal : Tree := .fork (.fork .leaf (kT .leaf)) kValE

theorem kVal_K (w : Tree) : EvalDisp kVal (kT w) w 3 := .tfork (.tleaf _ _ _) (dispI_eval w)

theorem kVal_inv {g v : Tree} {n : Nat} (h : EvalDisp kVal g v n) :
    (∃ w, g = kT w ∧ v = w) ∨ (isKLit g = false ∧ v = .leaf) := by
  unfold kVal at h
  cases g with
  | leaf => cases h; exact .inr ⟨rfl, rfl⟩
  | stem u =>
    cases h with
    | tstem h1 => exact .inr ⟨rfl, (k_inv h1).1⟩
  | fork a w =>
    cases h with
    | tfork h1 h2 =>
      unfold kValE at h1
      cases a with
      | leaf =>
        cases h1
        exact .inl ⟨w, rfl, (h2.det (dispI_eval w)).1⟩
      | stem u =>
        cases h1 with
        | tstem h3 =>
          obtain ⟨rfl, -⟩ := k_inv h3
          exact .inr ⟨rfl, (k_inv h2).1⟩
      | fork u1 u2 =>
        cases h1 with
        | tfork h3 h4 =>
          obtain ⟨rfl, -⟩ := k_inv h3
          obtain ⟨rfl, -⟩ := k_inv h4
          exact .inr ⟨rfl, (k_inv h2).1⟩

/-- `{k} => B (succ k)`: `S (K B) (△ △)`. -/
def bSucc (B : Tree) : Tree := .fork (.stem (kT B)) (.stem .leaf)

theorem bSucc_eval {B k T : Tree} {n : Nat} (h : EvalDisp B (succT k) T n) :
    ∃ m, EvalDisp (bSucc B) k T m := by
  rcases isKLit_cases B with hB | ⟨T', rfl⟩
  · have hne : ∀ w, B ≠ .fork .leaf w := fun w e => by subst e; simp [isKLit] at hB
    exact ⟨_, .s (.k _ _) hne (.stem _ _) h⟩
  · obtain ⟨rfl, -⟩ := k_inv h
    exact ⟨_, .sk (.k _ _)⟩

theorem bSucc_inv {B k T : Tree} {n : Nat} (h : EvalDisp (bSucc B) k T n) :
    ∃ m, EvalDisp B (succT k) T m := by
  cases h with
  | sk h1 =>
    obtain ⟨rfl, -⟩ := k_inv h1
    exact ⟨_, .k _ _⟩
  | s h1 _ h2 h3 =>
    obtain ⟨rfl, -⟩ := k_inv h1
    cases h2
    exact ⟨_, h3⟩

/-- The fork branch of `kSel B`. -/
def kSelE (B : Tree) : Tree :=
  .fork (.fork (kT (bSucc B)) (kT (kT (kT treeTy)))) (kT (kT (kT (kT treeTy))))

/-- **The K selector**: `△ △ w ↦ bSucc B`, and every tree not written `△ △ w`
to `K Tree`. -/
def kSel (B : Tree) : Tree := .fork (.fork (kT treeTy) (kT (kT treeTy))) (kSelE B)

theorem kSel_K (B w : Tree) : EvalDisp (kSel B) (kT w) (bSucc B) 3 := .tfork (.tleaf _ _ _) (.k _ _)

theorem kSel_inv {B g q : Tree} {n : Nat} (h : EvalDisp (kSel B) g q n) :
    (∃ w, g = kT w ∧ q = bSucc B) ∨ (isKLit g = false ∧ q = kT treeTy) := by
  unfold kSel at h
  cases g with
  | leaf => cases h; exact .inr ⟨rfl, rfl⟩
  | stem u =>
    cases h with
    | tstem h1 => exact .inr ⟨rfl, (k_inv h1).1⟩
  | fork a w =>
    cases h with
    | tfork h1 h2 =>
      unfold kSelE at h1
      cases a with
      | leaf =>
        cases h1
        exact .inl ⟨w, rfl, (k_inv h2).1⟩
      | stem u =>
        cases h1 with
        | tstem h3 =>
          obtain ⟨rfl, -⟩ := k_inv h3
          exact .inr ⟨rfl, (k_inv h2).1⟩
      | fork u1 u2 =>
        cases h1 with
        | tfork h3 h4 =>
          obtain ⟨rfl, -⟩ := k_inv h3
          obtain ⟨rfl, -⟩ := k_inv h4
          exact .inr ⟨rfl, (k_inv h2).1⟩

theorem kSel_ne (B w : Tree) : kSel B ≠ .fork .leaf w := by simp [kSel]
theorem kVal_ne (w : Tree) : kVal ≠ .fork .leaf w := by simp [kVal]
theorem bSucc_ne (B w : Tree) : bSucc B ≠ .fork .leaf w := by simp [bSucc]

/-- `{k} => kSel B (s k)`: `S (K (kSel B)) s`. -/
def kFamX (B s : Tree) : Tree := .fork (.stem (kT (kSel B))) s

/-- **The K clause's family**: `{k} => kSel B (s k) k`, as `S (S (K (kSel B)) s) I`:
where `s k` finishes, `B (succ k)` if its value is written `△ △ w` and `Tree`
if not (`kFam_K`, `kFam_inv`). -/
def kFam (B s : Tree) : Tree := .fork (.stem (kFamX B s)) dispI

/-- **The K clause's body**: `{k} => kVal (s k)`, as `S (K kVal) s`: where
`s k` finishes, `w` if its value is written `△ △ w` and `△` if not (`kBody_K`,
`kBody_inv`). -/
def kBody (s : Tree) : Tree := .fork (.stem (kT kVal)) s

theorem kFamX_inv {B s k q : Tree} {n : Nat} (h : EvalDisp (kFamX B s) k q n) :
    ∃ g a, EvalDisp s k g a ∧ ((∃ w, g = kT w ∧ q = bSucc B) ∨ (isKLit g = false ∧ q = kT treeTy)) := by
  cases h with
  | sk h1 =>
    obtain ⟨e, -⟩ := k_inv h1
    exact absurd e.symm (kSel_ne B _)
  | s h1 _ h2 h3 =>
    obtain ⟨rfl, -⟩ := k_inv h1
    exact ⟨_, _, h2, kSel_inv h3⟩

theorem kFam_K {B s k w T : Tree} {a b : Nat} (hs : EvalDisp s k (kT w) a)
    (hB : EvalDisp B (succT k) T b) : ∃ n, EvalDisp (kFam B s) k T n := by
  have hx : EvalDisp (kFamX B s) k (bSucc B) _ := .s (.k _ _) (kSel_ne B) hs (kSel_K B w)
  obtain ⟨m, hm⟩ := bSucc_eval hB
  exact ⟨_, .s hx (bSucc_ne B) (dispI_eval k) hm⟩

theorem kFam_inv {B s k T : Tree} {n : Nat} (h : EvalDisp (kFam B s) k T n) :
    ∃ g a, EvalDisp s k g a ∧
      ((∃ w, g = kT w ∧ ∃ m, EvalDisp B (succT k) T m) ∨ (isKLit g = false ∧ T = treeTy)) := by
  cases h with
  | sk h1 =>
    obtain ⟨g, a, hg, hc⟩ := kFamX_inv h1
    rcases hc with ⟨w, -, e⟩ | ⟨hk, e⟩
    · exact absurd e (by simp [bSucc])
    · simp only [Tree.fork.injEq, true_and] at e
      exact ⟨g, a, hg, .inr ⟨hk, e⟩⟩
  | s h1 hne h2 h3 =>
    obtain ⟨g, a, hg, hc⟩ := kFamX_inv h1
    obtain ⟨rfl, -⟩ := h2.det (dispI_eval k)
    rcases hc with ⟨w, rfl, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, a, hg, .inl ⟨w, rfl, bSucc_inv h3⟩⟩
    · exact absurd rfl (hne treeTy)

theorem kBody_K {s k w : Tree} {a : Nat} (hs : EvalDisp s k (kT w) a) :
    ∃ n, EvalDisp (kBody s) k w n :=
  ⟨_, .s (.k _ _) kVal_ne hs (kVal_K w)⟩

theorem kBody_inv {s k v : Tree} {n : Nat} (h : EvalDisp (kBody s) k v n) :
    ∃ g a, EvalDisp s k g a ∧ ((∃ w, g = kT w ∧ v = w) ∨ (isKLit g = false ∧ v = .leaf)) := by
  cases h with
  | sk h1 =>
    obtain ⟨e, -⟩ := k_inv h1
    exact absurd e.symm (kVal_ne _)
  | s h1 _ h2 h3 =>
    obtain ⟨rfl, -⟩ := k_inv h1
    exact ⟨_, _, h2, kVal_inv h3⟩

/-! ## The partial obligation, checked -/

/-- **The hypothesis for a formed type.** On a branch where `B k` was formed as
`T`: none when `T` is `False` (`△`, no member); `refl = △` when `T` is
`Eq a b`, whose only possible member is `△`; otherwise (`Tree`, or a formed
type with no shape) a fresh `Tree` symbol, which stands for every tree. -/
def ihOf (T h : Val) : Option Val :=
  match view T with
  | some .leaf => none
  | some (.fork _ _) => some (.known .leaf)
  | _ => some (.sym .tree (freshK (.done h)))

theorem ihOf_cover {σ φ} (hσ : SymM.Typed σ) (T h : Val) {v : Tree}
    (hm : TyMem (inst σ φ T) v) :
    ∃ ih, ihOf T h = some ih ∧ ih.nbs = [] ∧ ∃ σ', SymM.Typed σ' ∧
      inst σ' φ h = inst σ φ h ∧ inst σ' φ ih = v := by
  have hfr : inst (upd σ (.tree, freshK (.done h)) v) φ h = inst σ φ h :=
    inst_congr h fun s hs => upd_other fun e => by
      have := fresh_freshK (.done h) s hs
      rw [show s.2 = freshK (.done h) from congrArg Prod.snd e] at this
      exact Nat.lt_irrefl _ this
  have hsym : ∀ ih, ih = Val.sym .tree (freshK (.done h)) → ∃ σ', SymM.Typed σ' ∧
      inst σ' φ h = inst σ φ h ∧ inst σ' φ ih = v := by
    rintro _ rfl
    exact ⟨_, typed_upd hσ (s := (.tree, freshK (.done h))) (t := v) trivial, hfr, by simp [inst, upd]⟩
  rcases hv : view T with _ | sh
  · exact ⟨_, by simp [ihOf, hv], rfl, hsym _ rfl⟩
  · cases sh with
    | leaf => rw [view_leaf hv] at hm; simp [TyMem, tyMemB] at hm
    | stem a => exact ⟨_, by simp [ihOf, hv], rfl, hsym _ rfl⟩
    | fork a b =>
      rw [view_fork hv] at hm
      simp only [TyMem, tyMemB, Bool.and_eq_true, beq_iff_eq] at hm
      exact ⟨.known .leaf, by simp [ihOf, hv], rfl, σ, hσ, rfl, by simp [inst, hm.2]⟩

/-- The domain handed to `formSearch` in phase 2. Its only use there is the
ground re-run behind a refutation (`onDone`), which would re-run `pairT B c` on
the pair `△ k ih` as if it were the claim's input, not what phase 2 judged; an
arrow code's membership test (`Code.memB`) accepts nothing, so phase 2 never
refutes. -/
def noRefute : Code := .arr .tree .tree

/-- Phase 2 on one formed branch `(T, h)` of `B k`: with the hypothesis
`ihOf T h`, form `B (succ h)` and judge `s h ih` against it (`formSearch`, the
body `uncurryT s` on the pair `△ h ih`). `none` when `T` is `False`. Only a
proof is used; the verdict is never a refutation (`noRefute`). -/
def stepVerdict (fuel d : Nat) (B s : Tree) (p : Val × Val) : Option Verdict :=
  (ihOf p.1 p.2).map fun ih =>
    formSearch fuel d noRefute B (uncurryT s) d (.run (.known B) (mkFork (.known .leaf) p.2) [])
      (.hfork p.2 ih)

/-- Proved, and call-free if `free`. -/
def provedB (free : Bool) : Verdict → Bool
  | .proved b => !free || b
  | _ => false

theorem provedB_proved {free : Bool} {v : Verdict} (h : provedB free v = true) :
    ∃ b, v = .proved b ∧ (free = true → b = true) := by
  cases v with
  | proved b =>
    refine ⟨b, rfl, fun hf => ?_⟩
    subst hf
    simpa [provedB] using h
  | _ => simp [provedB] at h

/-- The formed branches of `B` on a natural symbol `k`. -/
def formK (fuel d : Nat) (B : Tree) : Option (List (Val × Val)) :=
  formTys fuel d (.run (.known B) (.sym .nat 0) []) (.sym .nat 0)

/-- The verdicts of the partial obligation, one per formed branch of `B k`. -/
def partialVerdicts (fuel d : Nat) (B s : Tree) : Option (List (Option Verdict)) :=
  (formK fuel d B).map (·.map (stepVerdict fuel d B s))

/-- **The partial obligation, checked**: `B` is formed on a natural symbol `k`
(no call; fuel per run, depth of splits), and on every formed branch where
`B k` is not `False` the step on `k` and the branch's hypothesis is proved to
land in `B (succ k)` (call-free when `free`). -/
def partialCheck (fuel d : Nat) (free : Bool) (B s : Tree) : Bool :=
  match formK fuel d B with
  | some L => L.all fun p =>
      match stepVerdict fuel d B s p with
      | none => true
      | some v => provedB free v
  | none => false

/-- What `collect` collects comes from one of its lists. -/
theorem collect_mem' {α : Type} : ∀ {os : List (Option (List α))} {L : List α},
    FormWalk3.collect os = some L → ∀ a ∈ L, ∃ o ∈ os, ∃ l, o = some l ∧ a ∈ l
  | [], L, h, a, ha => by
    simp only [FormWalk3.collect, Option.some.injEq] at h
    subst h
    simp at ha
  | o :: os, L, h, a, ha => by
    simp only [FormWalk3.collect] at h
    rcases e1 : o with _ | l <;> rcases e2 : FormWalk3.collect os with _ | l' <;> simp [e1, e2] at h
    subst h
    rcases List.mem_append.1 ha with ha | ha
    · exact ⟨some l, List.mem_cons_self .., l, rfl, ha⟩
    · obtain ⟨o', ho', l2, e, hl⟩ := collect_mem' e2 a ha
      exact ⟨o', List.mem_cons_of_mem _ ho', l2, e, hl⟩

/-- **A formed branch's input has no neutral** when the input forming started
from has none. -/
theorem formTys_inp_nbs {fuel : Nat} : ∀ (d : Nat) (m : SMachine) (inp : Val) (L : List (Val × Val)),
    formTys fuel d m inp = some L → inp.nbs = [] → ∀ p ∈ L, p.2.nbs = []
  | 0, _, _, _, h => by simp [formTys] at h
  | d + 1, m, inp, L, h => by
    intro hinp p hp
    simp only [formTys] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp only [List.mem_singleton] at hp
        subst hp
        exact hinp
      · cases h
    · split at h
      · split at h
        · rename_i s m' k calls e he _ alts ht
          obtain ⟨o, ho, l, e', hl⟩ := collect_mem' h p hp
          obtain ⟨alt, ha, rfl⟩ := List.mem_map.1 ho
          refine formTys_inp_nbs d _ _ l e' ?_ p hl
          cases e2 : (substV s alt inp).nbs with
          | nil => rfl
          | cons q _ =>
            obtain ⟨q', hq', _⟩ := nbs_substV (alts_nbs ht ha) inp q (by rw [e2]; exact List.mem_cons_self ..)
            rw [hinp] at hq'
            cases hq'
        · cases h
      · cases h
    · cases h

/-- **Forming `B` on a natural symbol makes `B` total on the naturals.** -/
theorem formK_total {fuel d : Nat} {B : Tree} {L : List (Val × Val)} (hF : formK fuel d B = some L) :
    ∀ n, IsNat n → ∃ T j, EvalDisp B n T j := by
  intro n hn
  obtain ⟨T, h, σ', -, -, -, j, hj⟩ := formTys_hyp hF n hn
  exact ⟨_, j, hj⟩

/-- The phase-2 state on a branch: `B` on `succ h`. -/
theorem instM_succ {σ φ} (B : Tree) (h : Val) :
    instM σ φ (.run (.known B) (mkFork (.known .leaf) h) []) = mStart B (succT (inst σ φ h)) := by
  simp [instM, inst, inst_mkFork, instSt, mStart]

theorem answered_succ {σ φ} (B : Tree) {h : Val} (hh : h.nbs = []) :
    Answered σ φ (.run (.known B) (mkFork (.known .leaf) h) []) := by
  intro p hp
  simp [SMachine.nbs, SMachine.vals, stVals, Val.nbs, nbs_mkFork, hh] at hp

/-- **The partial check is sound**: if it accepts, `B` forms a type at every
natural, and the step satisfies the partial obligation `StepPartial B s`. -/
theorem partialCheck_sound {fuel d : Nat} {free : Bool} {B s : Tree}
    (h : partialCheck fuel d free B s = true) :
    (∀ n, IsNat n → ∃ T j, EvalDisp B n T j) ∧ StepPartial B s := by
  unfold partialCheck at h
  split at h
  · rename_i L hF
    have tot := formK_total hF
    refine ⟨tot, ?_⟩
    intro k hk ih hih g r a b hg hr
    obtain ⟨T0, j0, hB0, hm0⟩ := hih
    obtain ⟨T, hv, σ', hmem, hσ', hi, j, hj⟩ := formTys_hyp hF k hk
    rw [(hB0.det hj).1] at hm0
    obtain ⟨ihV, he, hnb, σ'', hσ'', hh, hih⟩ := ihOf_cover hσ' T hv hm0
    have hb := List.all_eq_true.1 h _ hmem
    simp only [stepVerdict, he, Option.map_some] at hb
    obtain ⟨b', hfs, -⟩ := provedB_proved hb
    obtain ⟨T2, j2, hB2⟩ := tot _ (.succ hk)
    have hvn : hv.nbs = [] := formTys_inp_nbs d _ _ L hF rfl _ hmem
    refine ⟨T2, j2, hB2, formSearch_proved d _ _ b' hfs (by simp [Val.nbs, hvn, hnb]) σ'' dispAns
      hσ'' dispAns_truthful (answered_succ B hvn) j2 T2 ?_ r (a + b + 1) ?_⟩
    · rw [instM_succ, hh, hi]
      exact (evalDisp_iff_reach.1 hB2).1
    · show EvalDisp _ (.fork (inst σ'' dispAns hv) (inst σ'' dispAns ihV)) r _
      rw [hh, hi, hih]
      exact uncurryT_eval hg hr
  · cases h

/-! ## The K clause, checked -/

/-- **The K clause, as a `Π` claim the two-phase former checks**:
`Π k. kFam B s k` inhabited by `kBody s`. Where `s k` is written `△ △ w`, the
family is `B (succ k)` and the body `w`; elsewhere `Tree` and `△`. -/
def kRun (fuel d : Nat) (B s : Tree) : Verdict := twoPi fuel d d .nat (kFam B s) (kBody s)

/-- **The K check is sound**, for a motive that forms a type at every natural. -/
theorem kRun_sound {fuel d : Nat} {B s : Tree} {b : Bool} (h : kRun fuel d B s = .proved b)
    (hB : ∀ n, IsNat n → ∃ T j, EvalDisp B n T j) : KClause B s := by
  have hP := twoPi_sound h
  intro k hk w a hs
  obtain ⟨T, j, hT⟩ := hB _ (.succ hk)
  obtain ⟨n1, h1⟩ := kFam_K hs hT
  obtain ⟨n2, h2⟩ := kBody_K hs
  exact ⟨T, j, hT, hP k hk T w n1 n2 h1 h2⟩

/-- **A refutation of the K check is a ground failure of the K clause**: a
natural `t` where `s t` is written `△ △ w`, `B (succ t)` forms a type `T`, and
`w` is not a member of `T`. -/
theorem kRun_refuted {fuel d : Nat} {B s t : Tree} (h : kRun fuel d B s = .refuted t) :
    IsNat t ∧ ∃ w a T m, EvalDisp s t (kT w) a ∧ EvalDisp B (succT t) T m ∧ ¬ TyMem T w := by
  obtain ⟨ht, T, v, k₁, k₂, hF, hBd, hT⟩ := twoPi_refuted h
  refine ⟨ht, ?_⟩
  obtain ⟨g, a, hg, hc⟩ := kFam_inv hF
  obtain ⟨g', a', hg', hc'⟩ := kBody_inv hBd
  obtain ⟨rfl, -⟩ := hg.det hg'
  rcases hc with ⟨w, rfl, m, hm⟩ | ⟨hk, rfl⟩
  · rcases hc' with ⟨w', e, rfl⟩ | ⟨hk', -⟩
    · cases e
      exact ⟨_, a, T, m, hg, hm, hT⟩
    · simp [isKLit] at hk'
  · exact absurd rfl hT

/-- **So a refutation rejects the step under the lifted reading, and the
eliminator with any base is not a member of `Π n. B n`**: on `succ t` it answers
`w` (the K-discard, `natElim_succK`), outside `B (succ t)`. -/
theorem kRun_refuted_unsound {fuel d : Nat} {B s t : Tree} (h : kRun fuel d B s = .refuted t) :
    ¬ StepLifted B s ∧ ∀ z, ¬ PiHolds .nat B (natElimT z s) := by
  obtain ⟨ht, w, a, T, m, hs, hB, hT⟩ := kRun_refuted h
  refine ⟨fun hl => hT ((formsMem_det hB).mp ((stepLifted_iff.mp hl).2 t ht w a hs)), fun z => ?_⟩
  obtain ⟨n, hn⟩ := natElim_succK (z := z) hs
  exact not_piHolds (IsNat.succ ht) hB hn hT

/-! ## The check, and the eliminator -/

/-- **The bounded check of the lifted reading**: the partial obligation
(`partialCheck`, proofs with calls allowed) and the K clause (`kRun` proved).
Sound (`checkStepLifted_sound`); `false` is not a disproof. -/
def checkStepLifted (fuel depth : Nat) (B s : Tree) : Bool :=
  partialCheck fuel depth false B s && isProved (kRun fuel depth B s)

/-- **The check is sound for the lifted reading**, with no side condition: an
accepted step satisfies `StepLifted B s`. -/
theorem checkStepLifted_sound {fuel depth : Nat} {B s : Tree}
    (h : checkStepLifted fuel depth B s = true) : StepLifted B s := by
  simp only [checkStepLifted, Bool.and_eq_true] at h
  obtain ⟨tot, hp⟩ := partialCheck_sound h.1
  have hK : ∃ b, kRun fuel depth B s = .proved b := by
    revert h; cases kRun fuel depth B s <;> simp [isProved]
  obtain ⟨b, hb⟩ := hK
  exact stepLifted_iff.mpr ⟨hp, kRun_sound hb tot⟩

/-- The base checked by running the motive on `zero`. -/
def baseCheck (fuel : Nat) (B z : Tree) : Bool :=
  match runDisp fuel B .leaf with
  | some (T, _) => tyMemB T z
  | none => false

theorem baseCheck_sound {fuel : Nat} {B z : Tree} (h : baseCheck fuel B z = true) :
    FormsMem B .leaf z := by
  unfold baseCheck at h
  split at h
  · rename_i T k e
    exact ⟨T, k, runDisp_sound _ _ _ _ _ e, h⟩
  · cases h

/-- **The model Nat eliminator, checked**: the base and the step. -/
def checkNatElim (fuel depth : Nat) (B z s : Tree) : Bool :=
  baseCheck fuel B z && checkStepLifted fuel depth B s

/-- **An accepted eliminator is a member of `Π n. B n`** (partial correctness,
`PiHolds`), by `natElim_lifted_sound`. -/
theorem checkNatElim_sound {fuel depth : Nat} {B z s : Tree}
    (h : checkNatElim fuel depth B z s = true) : PiHolds .nat B (natElimT z s) := by
  simp only [checkNatElim, Bool.and_eq_true] at h
  exact natElim_lifted_sound (baseCheck_sound h.1) (checkStepLifted_sound h.2)

/-! ## Where the K clause follows from the partial check -/

theorem provedB_mono {v : Verdict} (h : provedB true v = true) : provedB false v = true := by
  cases v <;> simp_all [provedB]

theorem partialCheck_mono {fuel d : Nat} {B s : Tree} (h : partialCheck fuel d true B s = true) :
    partialCheck fuel d false B s = true := by
  unfold partialCheck at h ⊢
  split at h
  · simp only [List.all_eq_true] at h ⊢
    intro p hp
    have := h p hp
    cases e : stepVerdict fuel d B s p with
    | none => rfl
    | some v =>
      simp only [e] at this ⊢
      exact provedB_mono this
  · cases h

/-- **A call-free partial check proves the total step judgement** `StepOK B s`
(`FormWalk2`): on every natural `k` and member `ih` of `B k`, `s k ih`
finishes, in `B (succ k)`. -/
theorem partialCheck_free_stepOK {fuel d : Nat} {B s : Tree}
    (h : partialCheck fuel d true B s = true) : StepOK B s := by
  unfold partialCheck at h
  split at h
  · rename_i L hF
    intro k hk ih hih
    obtain ⟨T0, j0, hB0, hm0⟩ := hih
    obtain ⟨T, hv, σ', hmem, hσ', hi, j, hj⟩ := formTys_hyp hF k hk
    rw [(hB0.det hj).1] at hm0
    obtain ⟨ihV, he, hnb, σ'', hσ'', hh, hih⟩ := ihOf_cover hσ' T hv hm0
    have hb := List.all_eq_true.1 h _ hmem
    simp only [stepVerdict, he, Option.map_some] at hb
    obtain ⟨b', hfs, hfree⟩ := provedB_proved hb
    obtain rfl := hfree rfl
    have hvn : hv.nbs = [] := formTys_inp_nbs d _ _ L hF rfl _ hmem
    obtain ⟨N, T2, hN, v, kv, hv', hm⟩ :=
      formSearch_total d _ _ hfs (by simp [Val.nbs, hvn, hnb]) σ'' dispAns hσ'' (answered_succ B hvn)
    rw [instM_succ, hh, hi] at hN
    obtain ⟨jB, hB2⟩ := eval_of_start hN
    have hv'' : EvalDisp (uncurryT s) (.fork k ih) v kv := by
      have := hv'
      simp only [inst, hh, hi, hih] at this
      exact this
    obtain ⟨g, a, b, hg, hr⟩ := uncurryT_inv hv''
    exact ⟨g, v, a, b, hg, hr, T2, jB, hB2, hm⟩
  · cases h

/-- **With a member of `B 0`, a call-free partial check implies the K clause**
(semantically; the bounded K run may still be Open, `kRun_blocks`): every `B k`
is inhabited (by `StepOK`), so the K clause follows from the partial obligation (`kClause_of_partial`), and the eliminator is total
and lands in `B n` (`natElim_total`). -/
theorem partialCheck_free_kClause {fuel d : Nat} {B z s : Tree}
    (h : partialCheck fuel d true B s = true) (hz : FormsMem B .leaf z) :
    KClause B s ∧ ∀ n, IsNat n → ∃ r k, EvalDisp (natElimT z s) n r k ∧ FormsMem B n r := by
  have hok := partialCheck_free_stepOK h
  have hinh : ∀ k, IsNat k → ∃ v, FormsMem B k v := by
    intro k hk
    induction hk with
    | zero => exact ⟨z, hz⟩
    | succ _ ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨g, r, a, b, -, -, hr⟩ := hok _ ‹_› v hv
      exact ⟨r, hr⟩
  exact ⟨kClause_of_partial (partialCheck_sound (partialCheck_mono h)).2 hinh, natElim_total hz hok⟩

/-! ## Examples -/

/-- `{_, _} => refl`, the step `K (K refl)`: its value on every `k` is written
as a constant function. -/
def reflArm : Tree := kT (kT reflT)

/-- **Sound arms for `Π n. Eq n n`, accepted.** `{_, ih} => ih` (`idArm`, whose
value on `k` is `I`, not a constant function: the K clause is vacuous) and
`{_, _} => refl` (`reflArm`, whose value is `K refl`: the K clause asks
`refl ∈ Eq (succ k) (succ k)`, which the K check proves). Both pass the
call-free partial check too, and with the base `refl` the eliminators are
members of `Π n. Eq n n`. -/
theorem eqSelf_examples :
    checkStepLifted 20 2 eqSelf idArm = true ∧ checkStepLifted 20 2 eqSelf reflArm = true ∧
      partialCheck 20 2 true eqSelf idArm = true ∧ partialCheck 20 2 true eqSelf reflArm = true ∧
      checkNatElim 20 2 eqSelf reflT idArm = true ∧ checkNatElim 20 2 eqSelf reflT reflArm = true := by
  decide

theorem eqSelf_holds :
    PiHolds .nat eqSelf (natElimT reflT idArm) ∧ PiHolds .nat eqSelf (natElimT reflT reflArm) :=
  ⟨checkNatElim_sound eqSelf_examples.2.2.2.2.1, checkNatElim_sound eqSelf_examples.2.2.2.2.2⟩

/-- **The counterexample is rejected.** For `zeroTreeFam` and `divArm`, the K
check is `Open`, rejecting the pair `△ False △` (`△ △ △`: on `succ n'`,
`divArm` answers `K △` and `B (succ (succ n'))` is `False`); it is not refuted,
since the input `succ n'` is not ground. The partial check is `Open` too, out
of fuel at `k = 0`, where `divArm 0 ih` never finishes, although the partial
obligation holds there (`natElim_partial_unsound`); at `succ n'`, `B k` is
`False` and nothing is run. -/
theorem divArm_examples :
    checkStepLifted 20 2 zeroTreeFam divArm = false ∧
      partialVerdicts 20 2 zeroTreeFam divArm = some [some (.open_ .fuel), none] ∧
      kRun 20 2 zeroTreeFam divArm = .open_ (.rejected (.known (.fork .leaf .leaf))) := by
  decide

/-- `{n} => if (tree_eq n zero) { False } else { Eq zero zero }`, on naturals. -/
def posFam : Tree := .fork (.fork falseTy (kT (eqTy .leaf .leaf))) (kT (kT (eqTy .leaf .leaf)))

/-- `{k} => if (tree_eq k zero) { {_} => △ △ } else { {ih} => ih }`, as the
triage `△ (△ (K (△ △)) △) (K (K I))`: on `0` the constant function
`△ △ (△ △)`, above `I`. -/
def posArm : Tree := .fork (.fork (kT (.stem .leaf)) .leaf) (kT (kT dispI))

theorem posFam_zero_empty (v : Tree) : ¬ FormsMem posFam .leaf v := by
  have e : EvalDisp posFam .leaf falseTy 1 := .tleaf _ _ _
  rw [formsMem_det e]
  simp [TyMem, tyMemB, falseTy]

/-- **The K check is what rejects.** For `posFam` and `posArm`, the partial
check passes, call-free (`B 0` is `False`, so nothing is run at `0`; above,
`I` sends `refl` to `refl`), and the K check is refuted at `zero`: `posArm 0`
is `△ △ (△ △)`, and `△ △ = false` is not a member of `B 1 = Eq zero zero`. So
the step satisfies the partial obligation and not the lifted reading, and no
base gives a sound eliminator. `B 0` is empty: for a call-free partial check
with a member of `B 0` the K clause holds (`partialCheck_free_kClause`), so the
K run cannot be refuted there, and an example where a K refutation alone
rejects needs an empty `B 0` (or a partial check whose proof makes a call). -/
theorem pos_examples :
    partialCheck 20 2 true posFam posArm = true ∧ kRun 20 2 posFam posArm = .refuted .leaf ∧
      checkStepLifted 20 2 posFam posArm = false ∧
      StepPartial posFam posArm ∧ ¬ StepLifted posFam posArm ∧
      (∀ z, ¬ PiHolds .nat posFam (natElimT z posArm)) ∧ ∀ v, ¬ FormsMem posFam .leaf v := by
  have h1 : partialCheck 20 2 true posFam posArm = true := by decide
  have h2 : kRun 20 2 posFam posArm = .refuted .leaf := by decide
  have h3 : checkStepLifted 20 2 posFam posArm = false := by decide
  exact ⟨h1, h2, h3, (partialCheck_sound h1).2, (kRun_refuted_unsound h2).1,
    (kRun_refuted_unsound h2).2, posFam_zero_empty⟩

/-- `{k} => if (tree_eq k zero) { fix idS } else { {ih} => ih }`, as the triage
`△ (△ (fix idS) △) (K (K I))`. -/
def missArm : Tree := .fork (.fork (fixOf idS) .leaf) (kT (kT dispI))

theorem fixOf_idS_notK : isKLit (fixOf idS) = false := by decide

/-- **A sound arm the check misses.** For `zeroTreeFam` (`Tree` at `0`,
`False` above), `missArm` satisfies the lifted reading: at `0` the step's value
`fix idS` is not a constant function and never finishes on any hypothesis, and
above, `B k` is `False` and the value `I` is not a constant function. The
eliminator with the base `△` is a member of `Π n. B n` (partial correctness).
At fuel `20` and depth `2` the K check proves the K clause, but the partial
check runs out of fuel at `k = 0`: a symbolic run proves nothing about a run
that never finishes. -/
theorem miss_examples :
    StepLifted zeroTreeFam missArm ∧ PiHolds .nat zeroTreeFam (natElimT .leaf missArm) ∧
      checkStepLifted 20 2 zeroTreeFam missArm = false ∧
      partialVerdicts 20 2 zeroTreeFam missArm = some [some (.open_ .fuel), none] ∧
      kRun 20 2 zeroTreeFam missArm = .proved true := by
  have hl : StepLifted zeroTreeFam missArm := by
    refine stepLifted_iff.mpr ⟨?_, ?_⟩
    · intro k hk ih hih g r a b hs hg
      cases hk with
      | zero =>
        obtain ⟨rfl, -⟩ := hs.det (.tleaf _ _ _ : EvalDisp missArm .leaf (fixOf idS) 1)
        exact absurd hg (fixOf_idS_diverges _ _ _)
      | @succ k' _ =>
        have : EvalDisp zeroTreeFam (.fork .leaf k') falseTy 3 := .tfork (.k _ _) (.k _ _)
        exact absurd ((formsMem_det this).mp hih) (by simp [TyMem, tyMemB, falseTy])
    · intro k hk w a hs
      cases hk with
      | zero =>
        obtain ⟨e, -⟩ := hs.det (.tleaf _ _ _ : EvalDisp missArm .leaf (fixOf idS) 1)
        have := congrArg isKLit e
        rw [fixOf_idS_notK] at this
        simp [isKLit] at this
      | @succ k' _ =>
        obtain ⟨e, -⟩ := hs.det (.tfork (.k _ _) (.k _ _) : EvalDisp missArm (.fork .leaf k') dispI 3)
        simp [dispI] at e
  have hc : checkStepLifted 20 2 zeroTreeFam missArm = false ∧
      partialVerdicts 20 2 zeroTreeFam missArm = some [some (.open_ .fuel), none] ∧
      kRun 20 2 zeroTreeFam missArm = .proved true := by decide
  exact ⟨hl, natElim_lifted_sound ⟨treeTy, 1, .tleaf _ _ _, rfl⟩ hl, hc⟩

/-- **A natural symbol split at the K test.** With the step `{k} => k`
(`dispI`), `s k` is the symbol `k`; the K selector's triage needs its shape and
the search splits it (`zero | succ n'`, and `succ n'` is written `△ △ n'`). At
depth `1` (no split) the K check is `Open`; at depth `2` it is proved for the
constant motive `Tree`. -/
theorem split_example :
    kRun 20 1 (kT treeTy) dispI = .open_ .depth ∧ kRun 20 2 (kT treeTy) dispI = .proved true := by
  decide

/-! ## The K run can block, and a check without it -/

/-- **The eliminator checked without the K run**: the base, and the partial
obligation proved with no call on every branch. -/
def checkNatElimFree (fuel depth : Nat) (B z s : Tree) : Bool :=
  baseCheck fuel B z && partialCheck fuel depth true B s

/-- **The check without the K run is sound**, by `partialCheck_free_kClause`:
an accepted step satisfies the lifted reading, and the eliminator is a member
of `Π n. B n` and total (on every natural it finishes, in `B n`). -/
theorem checkNatElimFree_sound {fuel depth : Nat} {B z s : Tree}
    (h : checkNatElimFree fuel depth B z s = true) :
    StepLifted B s ∧ PiHolds .nat B (natElimT z s) ∧
      ∀ n, IsNat n → ∃ r k, EvalDisp (natElimT z s) n r k ∧ FormsMem B n r := by
  simp only [checkNatElimFree, Bool.and_eq_true] at h
  have hz := baseCheck_sound h.1
  obtain ⟨hK, htot⟩ := partialCheck_free_kClause h.2 hz
  have hl : StepLifted B s := stepLifted_iff.mpr ⟨(partialCheck_sound (partialCheck_mono h.2)).2, hK⟩
  exact ⟨hl, natElim_lifted_sound hz hl, htot⟩

/-- **The K run can block acceptance where the K clause holds.** For the
constant motive `Tree` and `idArm`, at fuel `4` and depth `2`, the call-free
partial check and the base check pass, so the K clause holds
(`partialCheck_free_kClause`), but the K run is out of fuel: `checkNatElim`
rejects and `checkNatElimFree` accepts. Under those two checks the K run can
never be refuted (a refutation would contradict the K clause,
`kRun_refuted_unsound`), but it can be `Open`. -/
theorem kRun_blocks :
    partialCheck 4 2 true (kT treeTy) idArm = true ∧ baseCheck 4 (kT treeTy) .leaf = true ∧
      kRun 4 2 (kT treeTy) idArm = .open_ .fuel ∧ checkNatElim 4 2 (kT treeTy) .leaf idArm = false ∧
      checkNatElimFree 4 2 (kT treeTy) .leaf idArm = true := by
  decide

/-- `{n} => if (tree_eq n zero) { Eq zero falseT } else { Tree }`, on naturals:
`B 0` is the empty `Eq △ (△ △)` (`△ △` is `falseT`, not a natural). -/
def emptyEqAtZero : Tree := .fork (.fork (eqTy .leaf (.stem .leaf)) .leaf) (kT (kT treeTy))

/-- `{n} => if (tree_eq n zero) { Eq zero falseT } else { False }`, on naturals:
every `B k` is empty. -/
def emptyEqFalse : Tree := .fork (.fork (eqTy .leaf (.stem .leaf)) .leaf) (kT (kT falseTy))

/-- **An empty `Eq` is not skipped.** At a formed `Eq a b` the step is run on
`refl` whether or not `a = b`. That test is unnecessary when `Eq a b` is
empty: it can pass (`emptyEqAtZero` with `reflArm`, accepted, with `B 0`
empty), and it can reject a step the lifted reading accepts (`emptyEqFalse`
with `idArm`: every `B k` is empty and `idArm k = I` is never a constant
function, so `StepLifted` holds vacuously, but `I refl = refl` is not in
`B 1 = False`). -/
theorem emptyEq_examples :
    checkStepLifted 20 2 emptyEqAtZero reflArm = true ∧ (∀ v, ¬ FormsMem emptyEqAtZero .leaf v) ∧
      StepLifted emptyEqFalse idArm ∧ checkStepLifted 20 2 emptyEqFalse idArm = false := by
  have h0 : ∀ v, ¬ FormsMem emptyEqAtZero .leaf v := by
    intro v
    have e : EvalDisp emptyEqAtZero .leaf (eqTy .leaf (.stem .leaf)) 1 := .tleaf _ _ _
    rw [formsMem_det e]
    simp [TyMem, tyMemB, eqTy]
  have hl : StepLifted emptyEqFalse idArm := by
    refine stepLifted_iff.mpr ⟨?_, ?_⟩
    · intro k hk ih hih
      cases hk with
      | zero =>
        have e : EvalDisp emptyEqFalse .leaf (eqTy .leaf (.stem .leaf)) 1 := .tleaf _ _ _
        exact absurd ((formsMem_det e).mp hih) (by simp [TyMem, tyMemB, eqTy])
      | @succ k' _ =>
        have e : EvalDisp emptyEqFalse (.fork .leaf k') falseTy 3 := .tfork (.k _ _) (.k _ _)
        exact absurd ((formsMem_det e).mp hih) (by simp [TyMem, tyMemB, falseTy])
    · intro k _ w a hg
      obtain ⟨e, -⟩ := k_inv hg
      exact absurd e.symm (idS_ne_K w)
  have hc : checkStepLifted 20 2 emptyEqAtZero reflArm = true ∧
      checkStepLifted 20 2 emptyEqFalse idArm = false := by decide
  exact ⟨hc.1, h0, hl, hc.2⟩

/-- **`posFam` and `posArm` satisfy the total step judgement and are rejected
at every fuel and depth**: `StepOK` holds (from the call-free partial check),
the runs are short, and no bound helps, because the lifted reading fails
(`B 0` is empty). -/
theorem pos_stepOK_rejected :
    StepOK posFam posArm ∧ ∀ fuel depth, checkStepLifted fuel depth posFam posArm = false := by
  refine ⟨partialCheck_free_stepOK pos_examples.1, fun fuel depth => ?_⟩
  cases h : checkStepLifted fuel depth posFam posArm with
  | false => rfl
  | true => exact absurd (checkStepLifted_sound h) pos_examples.2.2.2.2.1

end LiftedCheck
end Tree
end TreeCalculus

/-
# Footprints: the count and the result read different things

`Footprint` records what a run reads of its unknowns, and proves that the reads
determine the count, and with the positions the result copies, the result.
Here, for closed functions applied to one unknown, are the examples that
separate the notions. A triage whose three cases all answer `△` (`zeroAll`)
has a result that no position determines more than the empty set does, and a
count (1, 2 or 3 steps) that every determining set must read the root for:
result noninterference holds for every pair of fillings, count
noninterference fails. Conversely a triage that answers `△ △` on `△` and its
argument otherwise (`tagT`) costs one step on every argument, while its result
on `△` copies nothing and still depends on the unknown. So the count footprint
and the result footprint are incomparable. The run's footprint determines the
count; it does not determine the result on its own (`footprint_not_result_det`:
at `△ △ △`, `tagT` reads only the root, and another fork gets another result),
only together with the positions at or below the result's holes, the subtrees
the result copies (`footprint_determines`).

The footprint is an exact agreement condition for reproducing the run, but not
a least, or even an inclusion-minimal, set of positions: reads can imply one
another (`footprint_not_minimal`: a stem at the right child of the root forces a
fork at the root), and a read can be unneeded for what the run computes: a
triage that answers its argument (`triId`) reads the root at every filling, and
disp's identity `idS` is the same function at the same count with an empty
footprint. Minimal determining sets need not be unique: for `porT` at `△`, the
root and the position below it on the left each determine the count, and their
intersection does not (an analogue, for counts, of a function without a least
determining input).

The K-discard: in `kSkip` it skips a branch that would read the unknown, so
disp's run is sealed while every strict run reads the root; in `kd` it is the
only read, of `△ h △`, a value the first branch built from the unknown without
reading it, and the count depends on that read.

* `one`, `hroot`, `hleft`, `fn`, `arg`, `runOn`, `runOn_transfer`   one unknown, positions in
                                    it, a closed function applied to it, the computed recorded
                                    run, and every filling it stands for
* `zeroAll`, `zeroAll_runs`, `zeroAll_eval`, `result_without_count`   **the separation**: the
                                    empty set determines the result at every filling; every set
                                    that determines the count at `△` contains the root
* `tagT`, `tagT_eval`, `count_without_result`   **the converse**: the empty set determines the
                                    count; it does not determine the result, which at `△` copies
                                    nothing
* `footprint_not_result_det`        **the footprint alone does not determine the result**:
                                    the copied positions are needed too
* `forkRight`, `footprint_not_minimal`   **the recorded positions are not minimal**: agreement
                                    at one read reproduces the run, the other read is implied
* `triId`, `footprint_intensional`   **the footprint belongs to the run**: two programs for the
                                    identity at one count, one with an empty footprint, one that
                                    reads the root
* `porT`, `no_least_count_footprint`   **no least count footprint**: two determining sets,
                                    one of them never read, whose intersection does not determine
* `kSkip`, `kSkip_footprint`        **the K-discard can seal a run**: disp reads nothing, the
                                    strict evaluator reads the root
* `headT`, `kd`, `kd_reads`         **the K-discard reads a computed value**: its read of
                                    `△ h △` is the whole footprint at `h = △`, and the count
                                    depends on it

Not proved here. The examples are closed functions of one unknown, and each
claim about every filling is reduced to one computed run per constructor by
`runOn_transfer`; the computed runs are checked by `rfl`. Nothing says how
often the separation occurs, or gives a static analysis that finds count
footprints: the semantic notions (`CountDet`, `ResultDet`) quantify over all
fillings. `no_least_count_footprint` relies on positions off a filling reading
as `△`; with positions that record their absence, the left position at `△`
still determines the count (it forces the root), so the conclusion holds there
too, but that variant is not formalized.
-/
import TreeCalculus.Footprint

namespace TreeCalculus
namespace Tree

open HTree

namespace Foot

/-! ## One unknown -/

/-- One unknown, filled by `h`. -/
def one (h : Tree) : Unit → Tree := fun _ => h

/-- The root of the unknown, and the position below it on the left. -/
def hroot : Pos Unit := ((), [])
def hleft : Pos Unit := ((), [false])
def hright : Pos Unit := ((), [true])

/-- A closed function, and the unknown as its argument. -/
abbrev fn (f : Tree) : HTree Unit := ofTree f
abbrev arg : HTree Unit := .hole ()

/-- The recorded run of `f` on the unknown, filled by `h`. -/
def runOn (f h : Tree) : Option (HTree (Pos Unit) × Nat × List (Read Unit)) :=
  runF (one h) 100 (emb (fn f)) (emb arg)

theorem fill_fn (σ : Unit → Tree) (f : Tree) : fill σ (fn f) = f := fill_ofTree σ f

theorem fill_arg (σ : Unit → Tree) : fill σ arg = σ () := rfl

theorem runOn_evalF {f h : Tree} {r : HTree (Pos Unit)} {n : Nat} {F : List (Read Unit)}
    (e : runOn f h = some (r, n, F)) : EvalF (one h) (emb (fn f)) (emb arg) r n F :=
  runF_sound _ _ _ _ _ _ _ e

/-- A computed run stands for every filling that agrees with its footprint. -/
theorem runOn_transfer {f h : Tree} {r : HTree (Pos Unit)} {n : Nat} {F : List (Read Unit)}
    (e : runOn f h = some (r, n, F)) {σ' : Unit → Tree} (hag : Agree σ' F) :
    EvalDisp f (σ' ()) (fill (look σ') r) n := by
  have := (count_noninterference (runOn_evalF e) hag).1
  rwa [fill_fn, fill_arg] at this

theorem agree_root {σ' : Unit → Tree} {c : Nat} (h : ctor (σ' ()) = c) :
    Agree σ' [(hroot, c)] := by
  intro i hi
  simp only [List.mem_singleton] at hi
  subst hi
  exact h

/-- Smaller sets of positions determine more. -/
theorem CountDet.mono {V : Type} {a b : HTree V} {σ : V → Tree} {P P' : Pos V → Prop}
    (h : CountDet a b σ P) (hP : ∀ q, P q → P' q) : CountDet a b σ P' :=
  fun σ' hag => h σ' fun q hq => hag q (hP q hq)

theorem inFp_root {c : Nat} {q : Pos Unit} : InFp [(hroot, c)] q → q = hroot := by
  rintro ⟨_, h⟩
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  exact h.1

theorem subAt_leaf : ∀ p : List Bool, subAt .leaf p = .leaf
  | [] => rfl
  | d :: p => by simp only [subAt, subAt_leaf p]; cases d <;> rfl

/-- Off the root, `△ △` looks like `△`. -/
theorem subAt_stem_leaf : ∀ p : List Bool, p ≠ [] → subAt (.stem .leaf) p = .leaf
  | [], h => absurd rfl h
  | [d], _ => by cases d <;> rfl
  | d :: e :: p, _ => by
    simp only [subAt] at *
    rw [show kid e (subAt (.stem .leaf) p) = subAt (.stem .leaf) (e :: p) from rfl,
      subAt_stem_leaf (e :: p) (by simp)]
    cases d <;> rfl

theorem agreeOn_off_root {P : Pos Unit → Prop} (hP : ¬ P hroot) :
    AgreeOn P (one .leaf) (one (.stem .leaf)) := by
  rintro ⟨u, p⟩ hq
  have hp : p ≠ [] := by rintro rfl; exact hP hq
  simp only [look, one, subAt_leaf, subAt_stem_leaf p hp]

/-! ## The separation: a result footprint that is empty, a count footprint that is not -/

def K1 (t : Tree) : Tree := .fork .leaf t

/-- Triage on the unknown, every case answering `△`: `△ (△ △ (K △)) (K (K △))`.
The cases cost 1, 2 and 3 steps. -/
def zeroAll : Tree := .fork (.fork .leaf (K1 .leaf)) (K1 (K1 .leaf))

/-- The recorded runs: each reads the root of the unknown, and only that. -/
theorem zeroAll_runs :
    runOn zeroAll .leaf = some (.leaf, 1, [(hroot, 0)]) ∧
    runOn zeroAll (.stem .leaf) = some (.leaf, 2, [(hroot, 1)]) ∧
    runOn zeroAll (.fork .leaf .leaf) = some (.leaf, 3, [(hroot, 2)]) := ⟨rfl, rfl, rfl⟩

/-- On every argument the answer is `△`, at a count that is the argument's
constructor plus one. -/
theorem zeroAll_eval (h : Tree) : EvalDisp zeroAll h .leaf (ctor h + 1) := by
  cases h with
  | leaf => exact runOn_transfer zeroAll_runs.1 (σ' := one .leaf) (agree_root rfl)
  | stem u => exact runOn_transfer zeroAll_runs.2.1 (σ' := one (.stem u)) (agree_root rfl)
  | fork u v => exact runOn_transfer zeroAll_runs.2.2 (σ' := one (.fork u v)) (agree_root rfl)

/-- **The separation.** For `zeroAll` at the unknown `△`: no position is needed
for the result (the empty set determines it, at every filling); the root is
needed for the count (every set of positions that determines the count
contains it); and the root alone, the run's footprint, determines it. So
result noninterference holds for every pair of fillings, and count
noninterference fails. -/
theorem result_without_count :
    (∀ σ, ResultDet (fn zeroAll) arg σ (fun _ => False)) ∧
    (∀ P, CountDet (fn zeroAll) arg (one .leaf) P → P hroot) ∧
    CountDet (fn zeroAll) arg (one .leaf) (· = hroot) := by
  refine ⟨fun σ σ' _ R R' m m' h1 h2 => ?_, fun P hP => ?_, ?_⟩
  · rw [fill_fn, fill_arg] at h1 h2
    rw [(h1.det (zeroAll_eval _)).1, (h2.det (zeroAll_eval _)).1]
  · apply Classical.byContradiction
    intro hn
    have h1 := zeroAll_eval .leaf
    have h2 := zeroAll_eval (.stem .leaf)
    have := hP (one (.stem .leaf)) (agreeOn_off_root hn) _ _ _ _
      (by rw [fill_fn, fill_arg]; exact h1) (by rw [fill_fn, fill_arg]; exact h2)
    simp [ctor] at this
  · exact (footprint_determines (runOn_evalF zeroAll_runs.1)).1.mono fun q hq => inFp_root hq

/-! ## The converse: a count footprint that is empty, a result footprint that is not -/

/-- `△ (△ (△ △) △) △`: triage answering `△ △` on `△`, and its argument itself
on a stem or a fork; one step in every case. -/
def tagT : Tree := .fork (.fork (.stem .leaf) .leaf) .leaf

theorem tagT_runs :
    runOn tagT .leaf = some (.stem .leaf, 1, [(hroot, 0)]) ∧
    runOn tagT (.stem .leaf) = some (.stem (.hole hleft), 1, [(hroot, 1)]) ∧
    runOn tagT (.fork .leaf .leaf) =
      some (.fork (.hole hleft) (.hole hright), 1, [(hroot, 2)]) := ⟨rfl, rfl, rfl⟩

theorem tagT_eval (h : Tree) : ∃ R, EvalDisp tagT h R 1 := by
  cases h with
  | leaf => exact ⟨_, runOn_transfer tagT_runs.1 (σ' := one .leaf) (agree_root rfl)⟩
  | stem u => exact ⟨_, runOn_transfer tagT_runs.2.1 (σ' := one (.stem u)) (agree_root rfl)⟩
  | fork u v =>
    exact ⟨_, runOn_transfer tagT_runs.2.2 (σ' := one (.fork u v)) (agree_root rfl)⟩

/-- **Count without result.** For `tagT` the empty set determines the count, at
every filling; at `△` the result copies nothing of the unknown (its recorded
result has no holes), and still the empty set does not determine it. So the
count footprint and the result footprint are incomparable: neither
noninterference implies the other. -/
theorem count_without_result :
    (∀ σ, CountDet (fn tagT) arg σ (fun _ => False)) ∧
    holes (.stem .leaf : HTree (Pos Unit)) = [] ∧
    ¬ ResultDet (fn tagT) arg (one .leaf) (fun _ => False) := by
  refine ⟨fun σ σ' _ R R' m m' h1 h2 => ?_, rfl, fun hR => ?_⟩
  · rw [fill_fn, fill_arg] at h1 h2
    obtain ⟨_, e1⟩ := tagT_eval (σ ())
    obtain ⟨_, e2⟩ := tagT_eval (σ' ())
    rw [(h1.det e1).2, (h2.det e2).2]
  · have h1 := runOn_transfer tagT_runs.1 (σ' := one .leaf) (agree_root rfl)
    have h2 := runOn_transfer tagT_runs.2.2 (σ' := one (.fork .leaf .leaf)) (agree_root rfl)
    have := hR (one (.fork .leaf .leaf)) (fun _ h => h.elim) _ _ _ _
      (by rw [fill_fn, fill_arg]; exact h1) (by rw [fill_fn, fill_arg]; exact h2)
    simp [fill, look, one, hleft, hright, subAt, kid] at this

/-! ## The footprint over-approximates: it belongs to the run, not to the function -/

/-- `△ (△ △ △) △`: triage that answers its argument, in one step. -/
def triId : Tree := .fork (.fork .leaf .leaf) .leaf

theorem triId_runs :
    runOn triId .leaf = some (.leaf, 1, [(hroot, 0)]) ∧
    runOn triId (.stem .leaf) = some (.stem (.hole hleft), 1, [(hroot, 1)]) ∧
    runOn triId (.fork .leaf .leaf) =
      some (.fork (.hole hleft) (.hole hright), 1, [(hroot, 2)]) := ⟨rfl, rfl, rfl⟩

/-- **The same function at the same count, with different footprints.** `triId`
and disp's identity `idS` answer every argument with itself in one step; the
run of `idS` is sealed, with an empty footprint at every filling, and the run
of `triId` reads the root of its argument at every filling. So a recorded read
need not be needed for the count or for the result. -/
theorem footprint_intensional :
    (∀ h, EvalDisp triId h h 1) ∧ (∀ h, EvalDisp idS h h 1) ∧
    (∀ h, EvalF (one h) (emb (fn idS)) (emb arg) (emb arg) 1 []) ∧
    (∀ h, ∃ r, EvalF (one h) (emb (fn triId)) (emb arg) r 1 [(hroot, ctor h)]) := by
  refine ⟨fun h => ?_, fun h => (sealed_footprint idS_sealed (one h)).2, fun h =>
    (sealed_footprint idS_sealed (one h)).1, fun h => ?_⟩
  · cases h with
    | leaf => exact runOn_transfer triId_runs.1 (σ' := one .leaf) (agree_root rfl)
    | stem u => exact runOn_transfer triId_runs.2.1 (σ' := one (.stem u)) (agree_root rfl)
    | fork u v =>
      exact runOn_transfer triId_runs.2.2 (σ' := one (.fork u v)) (agree_root rfl)
  · cases h with
    | leaf => exact ⟨_, (runOn_evalF triId_runs.1).transfer (agree_root rfl)⟩
    | stem u => exact ⟨_, (runOn_evalF triId_runs.2.1).transfer (agree_root rfl)⟩
    | fork u v => exact ⟨_, (runOn_evalF triId_runs.2.2).transfer (agree_root rfl)⟩

/-! ## No least count footprint -/

/-- `S T (K △)`, where `T` triages the unknown: on `△` it gives `triId`, on a
stem `△ u` it triages `u` (`△` gives `△`, a stem or a fork a constant
function), on a fork it gives a stem. The counts: 3, except on `△ u` with `u`
not `△`. -/
def porT : Tree :=
  .fork (.stem (.fork (.fork triId (.fork (.fork .leaf (K1 (K1 .leaf))) (K1 (K1 (K1 .leaf)))))
    (K1 .leaf))) (K1 .leaf)

theorem porT_runs :
    (∃ r, runOn porT .leaf = some (r, 3, [(hroot, 0)])) ∧
    (∃ r, runOn porT (.stem .leaf) = some (r, 3, [(hroot, 1), (hleft, 0)])) ∧
    (∃ r F, runOn porT (.stem (.stem .leaf)) = some (r, 4, F)) ∧
    (∃ r, runOn porT (.fork .leaf .leaf) = some (r, 3, [(hroot, 2)])) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, _, rfl⟩, ⟨_, rfl⟩⟩

/-- **There is no least set of positions that determines the count.** At the
unknown `△`, the root determines `porT`'s count (it is the run's footprint), and
so does the position below the root on the left, which the run never reads;
their intersection, the empty set, does not. -/
theorem no_least_count_footprint :
    CountDet (fn porT) arg (one .leaf) (· = hroot) ∧
    CountDet (fn porT) arg (one .leaf) (· = hleft) ∧
    ¬ CountDet (fn porT) arg (one .leaf) (fun q => q = hroot ∧ q = hleft) := by
  obtain ⟨⟨r0, e0⟩, ⟨r1, e1⟩, ⟨r2, F2, e2⟩, ⟨r3, e3⟩⟩ := porT_runs
  have h0 := runOn_transfer e0 (σ' := one .leaf) (agree_root rfl)
  refine ⟨(footprint_determines (runOn_evalF e0)).1.mono fun q hq => inFp_root hq, ?_, ?_⟩
  · intro σ' hag R R' m m' h1 h2
    rw [fill_fn, fill_arg] at h1 h2
    rw [(h1.det h0).2]
    have hl : ctor (kid false (σ' ())) = 0 := hag hleft rfl
    cases hs : σ' () with
    | leaf =>
      have := runOn_transfer e0 (σ' := σ') (agree_root (by rw [hs]; rfl))
      rw [hs] at h2 this
      exact ((h2.det this).2).symm
    | stem u =>
      rw [hs] at hl
      have hu : u = .leaf := ctor_eq_zero.mp hl
      subst hu
      have := runOn_transfer e1 (σ' := σ') (by
        intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · show ctor (σ' ()) = 1; rw [hs]; rfl
        · show ctor (kid false (σ' ())) = 0; rw [hs]; rfl)
      rw [hs] at h2 this
      exact ((h2.det this).2).symm
    | fork u v =>
      have := runOn_transfer e3 (σ' := σ') (agree_root (by rw [hs]; rfl))
      rw [hs] at h2 this
      exact ((h2.det this).2).symm
  · intro hC
    have h2' := runOn_transfer e2 (σ' := one (.stem (.stem .leaf))) (by
      have := (runOn_evalF e2).agree
      exact this)
    have := hC (one (.stem (.stem .leaf))) (fun q hq => by
        obtain ⟨rfl, h⟩ := hq; cases h) _ _ _ _
      (by rw [fill_fn, fill_arg]; exact h0) (by rw [fill_fn, fill_arg]; exact h2')
    cases this

/-! ## The K-discard -/

/-- `S (K (K △)) zeroAll`: the first branch answers a constant function, so the
K-discard answers `△` without running `zeroAll` on the unknown. -/
def kSkip : Tree := .fork (.stem (K1 (K1 .leaf))) zeroAll

/-- **The K-discard can make a run sealed.** disp's run of `kSkip` reads nothing,
at every filling; every run of the strict evaluator reads the root. -/
theorem kSkip_footprint :
    (∀ σ : Unit → Tree, EvalF σ (emb (fn kSkip)) (emb arg) .leaf 1 []) ∧
    (∀ (σ : Unit → Tree) r Fs, EvalFS σ (emb (fn kSkip)) (emb arg) r Fs →
      (hroot, ctor (σ ())) ∈ Fs) := by
  have e : runOn kSkip .leaf = some (.leaf, 1, []) := rfl
  refine ⟨fun σ => (runOn_evalF e).transfer (agree_nil σ), fun σ r Fs h => ?_⟩
  change EvalFS σ (.fork (.stem (.fork .leaf (.fork .leaf .leaf)))
    (.fork (.fork .leaf (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf)))) (.hole hroot) r Fs
    at h
  cases h with
  | s _ h2 _ =>
    cases h2 with
    | tri _ => simp only [List.mem_append, List.mem_cons]; exact .inl (.inr (.inl rfl))

/-- `S (S △ (K △)) (K △)`: the first branch builds `△ h △` from the unknown `h`,
reading nothing; the K-discard then asks whether `△ h △` is a constant function,
which reads the root of `h`. -/
def headT : Tree := .fork (.stem .leaf) (K1 .leaf)
def kd : Tree := .fork (.stem headT) (K1 .leaf)

/-- **The K-discard reads a computed value.** The first branch of `kd` builds
`△ h △` without reading `h`; the K-discard test on it reads the root of `h`;
at `h = △` that is the run's whole footprint, and the count depends on it: on
`△ △ △` the count is 3, not 2. -/
theorem kd_reads :
    runOn headT .leaf = some (.fork (.hole hroot) .leaf, 1, []) ∧
    kt (one .leaf) (.fork (.hole hroot) .leaf) = (some .leaf, [(hroot, 0)]) ∧
    runOn kd .leaf = some (.leaf, 2, [(hroot, 0)]) ∧
    runOn kd (.fork .leaf .leaf) = some (.hole hleft, 3, [(hroot, 2), (hroot, 2)]) ∧
    ¬ CountDet (fn kd) arg (one .leaf) (fun _ => False) := by
  have e0 : runOn kd .leaf = some (.leaf, 2, [(hroot, 0)]) := rfl
  have e2 : runOn kd (.fork .leaf .leaf) = some (.hole hleft, 3, [(hroot, 2), (hroot, 2)]) := rfl
  refine ⟨rfl, rfl, e0, e2, fun hC => ?_⟩
  have h0 := runOn_transfer e0 (σ' := one .leaf) (agree_root rfl)
  have h2 := runOn_transfer e2 (σ' := one (.fork .leaf .leaf)) (runOn_evalF e2).agree
  have := hC (one (.fork .leaf .leaf)) (fun _ h => h.elim) _ _ _ _
    (by rw [fill_fn, fill_arg]; exact h0) (by rw [fill_fn, fill_arg]; exact h2)
  cases this

/-! ## The footprint does not determine the result on its own -/

/-- **The footprint alone does not determine the result.** At `△ △ △`, `tagT`'s
footprint is the root; another fork, `△ (△ △) △`, agrees there and gets another
result. The copied positions are needed too (`footprint_determines`). -/
theorem footprint_not_result_det :
    ¬ ResultDet (fn tagT) arg (one (.fork .leaf .leaf)) (· = hroot) := by
  intro hR
  have h1 := runOn_transfer tagT_runs.2.2 (σ' := one (.fork .leaf .leaf)) (agree_root rfl)
  have h2 := runOn_transfer tagT_runs.2.2 (σ' := one (.fork (.stem .leaf) .leaf)) (agree_root rfl)
  have := hR (one (.fork (.stem .leaf) .leaf)) (fun q hq => by subst hq; rfl) _ _ _ _
    (by rw [fill_fn, fill_arg]; exact h1) (by rw [fill_fn, fill_arg]; exact h2)
  simp only [fill, Tree.fork.injEq] at this
  have e : Tree.leaf = .stem .leaf := this.1
  cases e

/-! ## The recorded positions are not minimal: reads imply one another -/

/-- `△ (△ △ △) (K zeroAll)`: on a fork `△ u w` it runs `zeroAll` on `w`. -/
def forkRight : Tree := .fork (.fork .leaf .leaf) (K1 zeroAll)

/-- **A read can be implied by another.** At `△ △ (△ △)` the footprint reads the
root (a fork) and its right child (a stem); agreement at the right child alone
already reproduces the recorded run, since a stem there forces a fork at the
root. So the recorded positions give an exact agreement condition for
reproducing the run, but not an inclusion-minimal set of positions. -/
theorem footprint_not_minimal :
    runOn forkRight (.fork .leaf (.stem .leaf)) = some (.leaf, 4, [(hroot, 2), (hright, 1)]) ∧
      ∀ σ' : Unit → Tree, ctor (look σ' hright) = 1 →
        EvalF σ' (emb (fn forkRight)) (emb arg) .leaf 4 [(hroot, 2), (hright, 1)] := by
  have e : runOn forkRight (.fork .leaf (.stem .leaf)) =
      some (.leaf, 4, [(hroot, 2), (hright, 1)]) := rfl
  refine ⟨e, fun σ' h => (runOn_evalF e).transfer ?_⟩
  have h2 : ctor (σ' ()) = 2 := by
    change ctor (kid true (σ' ())) = 1 at h
    cases e : σ' () with
    | leaf => rw [e] at h; cases h
    | stem _ => rw [e] at h; cases h
    | fork _ _ => rfl
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact h2
  · exact h

end Foot
end Tree
end TreeCalculus

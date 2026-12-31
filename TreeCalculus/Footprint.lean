/-
# Footprints: what a run reads of its unknowns

A sealed run (`EvalH`) refuses wherever it would have to look at a hole; the
splitting walker (`runS`) splits the hole there and runs every case. Here the
run is given a filling `σ` and reads it instead: where `EvalH` has no rule (a
hole applied, a hole at the head of an applied fork, a hole triaged on, the
K-discard test on a value with a hole at its head) it reads the constructor at
that position of the filling, unfolds the hole one level into fresh holes at
the positions below, and goes on. The list of reads, each a position (a hole
and a path into its filling) with the constructor found there, is the run's
footprint. Recording does not change the run: it is disp's evaluation with
disp's exact count (`EvalF.sound`), and every run of disp's evaluator on a
filling has a recorded run (`EvalF.complete`).

The footprint is what the run depends on. Another filling that has the same
constructors at the footprint's positions has the same recorded run, so the
same count, and the same result up to what the result copies (the trees at the
holes left in it); one that differs at some read has a different recorded run.
A sealed run is a recorded run with an empty footprint, and `EvalH.fill` is the
case of an empty footprint. Because disp's count is exact, there are two
statements: count noninterference (the reads determine the count) and result
noninterference (the reads and the copied positions determine the result).
`FootprintEx` shows that they are different, and that neither is implied by the
other.

The K-discard test reads a computed value: whether `x z` is a constant function
`△ △ w`, which can be the head of the unknown put there by `x`. That read is
never new: the test reads only what applying the value reads (`kt_reads_app`),
and every read disp makes is a read of the strict evaluator, which runs both
branches of every S step (`disp_reads_sub_strict`; as sets of reads, ignoring
order and repetition: disp may repeat a read, as the K-discard test and the
application that follows it read the same head). The branch the K-discard skips
contributes no reads; positions it would read can still be read elsewhere.

* `Pos`, `look`, `unf`, `Read`, `Agree`   positions in the unknowns, what a filling puts
                                    there, unfolding a position by its constructor, reads, and
                                    fillings that agree with a list of reads
* `kt`, `kt_some`, `kt_none`, `kt_isK`, `kt_transfer`   disp's K-discard test, reading what it
                                    needs; what it answers is what the filled value is
* `EvalF`                           disp's evaluation and count on trees with holes, recording
                                    its reads
* `EvalF.sound`, `EvalF.complete`   **a recorded run is a run of disp's evaluator, at the same
                                    count, and every run has a recorded run**
* `EvalF.agree`, `EvalF.transfer`, `EvalF.same_run_iff`, `free_theorem_iff`   **the footprint
                                    is exact for the run**: a filling has the same recorded run
                                    (result, count, footprint) if and only if it agrees with
                                    the footprint
* `EvalF.det`                       the recorded run is determined
* `sealed_iff_nil`, `sealed_footprint`   **a sealed run is a recorded run with an empty
                                    footprint**, under every filling; the sealed-evaluation
                                    theorem is the case of the empty footprint
* `count_noninterference`, `result_noninterference`   fillings that agree with the footprint
                                    run at the same count; with the copied positions too, to
                                    the same result
* `AgreeOn`, `CountDet`, `ResultDet`, `footprint_determines`   what a set of positions
                                    determines, semantically; the footprint determines the
                                    count, and with the positions at or below the result's
                                    holes, the result
* `runF`, `runF_sound`              the recording evaluator as a function, to compute footprints
* `kt_reads_app`                    **the K-discard test reads nothing that applying the tested
                                    value does not read**
* `EvalFS`, `EvalFS.sound`, `kt_strict`, `disp_reads_sub_strict`   the strict evaluator
                                    (`Eval`) recording its reads; **wherever it runs, disp's
                                    evaluator runs to the same result, and every read it
                                    makes is a read of the strict run** (as sets: disp may
                                    repeat a read)

Not proved here. The footprint is the reads of one run under one filling: a
dynamic footprint. The splitting walker's leaves (`runS`, `SLeaf`) play the
same part statically, and `same_branch_iff` is the analogue of
`EvalF.same_run_iff`; that a leaf's refinements are the footprint of the runs it
covers (for holes split by the raw signature of trees) is not proved. The
footprint is an exact agreement condition for reproducing the recorded run; it
is not a least, or even an inclusion-minimal, set of positions: one read can
imply another (`FootprintEx.footprint_not_minimal`), a read can be unneeded for
both count and result (`FootprintEx.footprint_intensional`), and the sets of
positions that determine the count need not have a least element
(`FootprintEx.no_least_count_footprint`). The footprint alone determines the
count, not the result (`FootprintEx.footprint_not_result_det`): the result
needs the copied positions too. The determination notions
(`CountDet`, `ResultDet`) are termination-insensitive; the recorded theorems
give termination as well. Positions off a filling read as `△` (`kid` of `△` is
`△`), the convention of `SplitParam.AgreeAt`. The strict evaluator has no count,
and the comparison is of reads, not of counts. Function hypotheses (`EvalN`,
`EvalA`) and call answers are not covered: a hole is filled by a tree, and the
run reads it.
-/
import TreeCalculus.SplitParam

namespace TreeCalculus
namespace Tree

open HTree

namespace Foot

variable {V : Type}

/-! ## Positions in the unknowns -/

/-- A position in the unknowns: a hole, and a path into what fills it, last
step first (`false` is the child of a stem or the left child of a fork, `true`
the right child of a fork). -/
abbrev Pos (V : Type) := V × List Bool

/-- A child (`△` where there is none). -/
def kid : Bool → Tree → Tree
  | false, .stem u => u
  | false, .fork u _ => u
  | true, .fork _ w => w
  | _, _ => .leaf

/-- The subtree at a path, last step first (`△` off the tree). -/
def subAt (t : Tree) : List Bool → Tree
  | [] => t
  | d :: p => kid d (subAt t p)

/-- What a filling puts at a position. -/
def look (σ : V → Tree) (q : Pos V) : Tree := subAt (σ q.1) q.2

/-- One step down from a position. -/
def down (d : Bool) (q : Pos V) : Pos V := (q.1, d :: q.2)

theorem look_down (σ : V → Tree) (q : Pos V) (d : Bool) :
    look σ (down d q) = kid d (look σ q) := rfl

theorem ctor_le (t : Tree) : ctor t ≤ 2 := by cases t <;> simp [ctor]

/-- A position unfolded one level, given its constructor: `△`, a stem of the
position below, or a fork of the two positions below. -/
def unfC (q : Pos V) : Nat → HTree (Pos V)
  | 0 => .leaf
  | 1 => .stem (.hole (down false q))
  | _ => .fork (.hole (down false q)) (.hole (down true q))

/-- A position unfolded by reading its constructor in `σ`. -/
def unf (σ : V → Tree) (q : Pos V) : HTree (Pos V) := unfC q (ctor (look σ q))

theorem fill_unf (σ : V → Tree) (q : Pos V) : fill (look σ) (unf σ q) = look σ q := by
  unfold unf
  cases h : look σ q <;> simp [unfC, ctor, fill, look_down, h, kid]

/-- A read: a position and the constructor found there (`0` for `△`, `1` for
a stem, `2` for a fork). -/
abbrev Read (V : Type) := Pos V × Nat

/-- A filling agrees with the reads `F`: it has the constructor each read found. -/
def Agree (σ : V → Tree) (F : List (Read V)) : Prop := ∀ i ∈ F, ctor (look σ i.1) = i.2

theorem agree_append {σ : V → Tree} {F G : List (Read V)} :
    Agree σ (F ++ G) ↔ Agree σ F ∧ Agree σ G := by
  simp only [Agree, List.mem_append]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem agree_cons {σ : V → Tree} {i : Read V} {F : List (Read V)} :
    Agree σ (i :: F) ↔ ctor (look σ i.1) = i.2 ∧ Agree σ F := by
  simp only [Agree, List.mem_cons]
  exact ⟨fun h => ⟨h i (.inl rfl), fun j hj => h j (.inr hj)⟩,
    fun h j hj => hj.elim (fun e => e ▸ h.1) (h.2 j)⟩

theorem agree_nil (σ : V → Tree) : Agree σ ([] : List (Read V)) := by simp [Agree]

/-! ## The K-discard test, with its reads -/

/-- disp's K-discard test on a value with holes, reading in `σ` what it needs:
is the value a constant function `△ △ w`, and if so, which `w`? A hole at the
head is read (its constructor), and a hole that is a fork has its left child
read too. -/
def kt (σ : V → Tree) : HTree (Pos V) → Option (HTree (Pos V)) × List (Read V)
  | .fork .leaf w => (some w, [])
  | .fork (.hole q) w => (if ctor (look σ q) = 0 then some w else none, [(q, ctor (look σ q))])
  | .hole q =>
    if ctor (look σ q) = 2 then
      (if ctor (look σ (down false q)) = 0 then some (.hole (down true q)) else none,
        [(q, 2), (down false q, ctor (look σ (down false q)))])
    else (none, [(q, ctor (look σ q))])
  | .leaf => (none, [])
  | .stem _ => (none, [])
  | .fork (.stem _) _ => (none, [])
  | .fork (.fork _ _) _ => (none, [])

theorem kt_agree (σ : V → Tree) (t : HTree (Pos V)) : Agree σ (kt σ t).2 := by
  match t with
  | .fork .leaf _ | .leaf | .stem _ | .fork (.stem _) _ | .fork (.fork _ _) _ =>
    simp [kt, Agree]
  | .fork (.hole q) _ => simp [kt, Agree]
  | .hole q =>
    by_cases h : ctor (look σ q) = 2
    · simp [kt, h, Agree]
    · simp [kt, h, Agree]

/-- The test depends only on the constructors it reads. -/
theorem kt_transfer {σ σ' : V → Tree} {t : HTree (Pos V)} (h : Agree σ' (kt σ t).2) :
    kt σ' t = kt σ t := by
  match t with
  | .fork .leaf _ | .leaf | .stem _ | .fork (.stem _) _ | .fork (.fork _ _) _ => rfl
  | .fork (.hole q) _ =>
    have e : ctor (look σ' q) = ctor (look σ q) := h (q, ctor (look σ q)) (by simp [kt])
    simp [kt, e]
  | .hole q =>
    by_cases hc : ctor (look σ q) = 2
    · have e : ctor (look σ' q) = ctor (look σ q) := by
        rw [hc]; exact h (q, 2) (by simp [kt, hc])
      have e' : ctor (look σ' (down false q)) = ctor (look σ (down false q)) :=
        h (down false q, ctor (look σ (down false q))) (by simp [kt, hc])
      simp [kt, e, e', hc]
    · have e : ctor (look σ' q) = ctor (look σ q) := h (q, ctor (look σ q)) (by simp [kt, hc])
      simp [kt, e, hc]

theorem ctor_eq_zero {t : Tree} : ctor t = 0 ↔ t = .leaf := by
  cases t <;> simp [ctor]

theorem ctor_eq_two {t : Tree} : ctor t = 2 ↔ ∃ u w, t = .fork u w := by
  cases t <;> simp [ctor]

/-- What the test answers is what the filled value is. -/
theorem kt_some {σ : V → Tree} {t w : HTree (Pos V)} (h : (kt σ t).1 = some w) :
    fill (look σ) t = .fork .leaf (fill (look σ) w) := by
  match t, h with
  | .fork .leaf _, h => simp [kt] at h; subst h; rfl
  | .fork (.hole q) _, h =>
    by_cases hc : ctor (look σ q) = 0
    · simp [kt, hc] at h; subst h
      simp [fill, ctor_eq_zero.mp hc]
    · simp [kt, hc] at h
  | .hole q, h =>
    by_cases hc : ctor (look σ q) = 2
    · by_cases hc' : ctor (look σ (down false q)) = 0
      · simp [kt, hc, hc'] at h; subst h
        obtain ⟨u, w, e⟩ := ctor_eq_two.mp hc
        rw [look_down, e] at hc'
        simp only [kid] at hc'
        simp [fill, look_down, e, kid, ctor_eq_zero.mp hc']
      · simp [kt, hc, hc'] at h
    · simp [kt, hc] at h

theorem kt_none {σ : V → Tree} {t : HTree (Pos V)} (h : (kt σ t).1 = none) :
    ∀ W, fill (look σ) t ≠ .fork .leaf W := by
  intro W e
  match t, h, e with
  | .leaf, _, e => simp [fill] at e
  | .stem _, _, e => simp [fill] at e
  | .fork (.stem _) _, _, e => simp [fill] at e
  | .fork (.fork _ _) _, _, e => simp [fill] at e
  | .fork .leaf _, h, _ => simp [kt] at h
  | .fork (.hole q) _, h, e =>
    simp only [fill, Tree.fork.injEq] at e
    have : ctor (look σ q) = 0 := by rw [e.1]; rfl
    simp [kt, this] at h
  | .hole q, h, e =>
    simp only [fill] at e
    have h2 : ctor (look σ q) = 2 := by rw [e]; rfl
    have h0 : ctor (look σ (down false q)) = 0 := by rw [look_down, e]; rfl
    simp [kt, h2, h0] at h

/-- Whether a function is written as a constant function, which disp's count
asks of the branches of an S step, is the test's answer. -/
theorem kt_isK (σ : V → Tree) (t : HTree (Pos V)) :
    isKLit (fill (look σ) t) = (kt σ t).1.isSome := by
  cases h : (kt σ t).1 with
  | some w => rw [kt_some h]; rfl
  | none =>
    have := kt_none h
    cases e : fill (look σ) t with
    | leaf => rfl
    | stem _ => rfl
    | fork l _ =>
      cases l with
      | leaf => exact absurd e (this _)
      | stem _ => rfl
      | fork _ _ => rfl

/-- disp's count for a branch, decided by the test. -/
def kcF (σ : V → Tree) (x : HTree (Pos V)) (n : Nat) : Nat := if (kt σ x).1.isSome then 0 else n

theorem kc_fill (σ : V → Tree) (x : HTree (Pos V)) (n : Nat) :
    kc (fill (look σ) x) n = kcF σ x n := by
  simp only [kc, kcF, kt_isK]

theorem kcF_transfer {σ σ' : V → Tree} {x : HTree (Pos V)} (h : Agree σ' (kt σ x).2) (n : Nat) :
    kcF σ' x n = kcF σ x n := by
  simp only [kcF, kt_transfer h]


/-! ## Evaluation that records its reads -/

/-- disp's evaluation with its step count on trees with holes, under a filling
`σ`, recording what it reads of the unknowns. It runs as `EvalH` does, except
that where `EvalH` has no rule it reads: a hole applied (`app`), a hole at the
head of an applied fork (`head`), a hole triaged on (`tri`) each read the
hole's constructor in `σ` and go on with the hole unfolded one level, its
children fresh holes at the positions below; the K-discard test, and disp's
test of whether a branch is written as a constant function, read what `kt`
reads. The last argument is the footprint: every read, in order, with
repetitions. -/
inductive EvalF (σ : V → Tree) :
    HTree (Pos V) → HTree (Pos V) → HTree (Pos V) → Nat → List (Read V) → Prop where
  | leaf (z) : EvalF σ .leaf z (.stem z) 0 []
  | stem (u z) : EvalF σ (.stem u) z (.fork u z) 0 []
  | k (y z) : EvalF σ (.fork .leaf y) z y 1 []
  | sk {x y z xz w n F} : EvalF σ x z xz n F → (kt σ xz).1 = some w →
      EvalF σ (.fork (.stem x) y) z w (kcF σ x n + 1) (F ++ (kt σ xz).2 ++ (kt σ x).2)
  | s {x y z xz yz r n1 n2 n3 F1 F2 F3} : EvalF σ x z xz n1 F1 → (kt σ xz).1 = none →
      EvalF σ y z yz n2 F2 → EvalF σ xz yz r n3 F3 →
      EvalF σ (.fork (.stem x) y) z r (kcF σ x n1 + kcF σ y n2 + n3 + 1)
        (F1 ++ (kt σ xz).2 ++ F2 ++ F3 ++ (kt σ x).2 ++ (kt σ y).2)
  | tleaf (w x y) : EvalF σ (.fork (.fork w x) y) .leaf w 1 []
  | tstem {w x y u r n F} : EvalF σ x u r n F →
      EvalF σ (.fork (.fork w x) y) (.stem u) r (n + 1) F
  | tfork {w x y u v yu r n1 n2 F1 F2} : EvalF σ y u yu n1 F1 → EvalF σ yu v r n2 F2 →
      EvalF σ (.fork (.fork w x) y) (.fork u v) r (n1 + n2 + 1) (F1 ++ F2)
  | app {q z r n F} : EvalF σ (unf σ q) z r n F →
      EvalF σ (.hole q) z r n ((q, ctor (look σ q)) :: F)
  | head {q y z r n F} : EvalF σ (.fork (unf σ q) y) z r n F →
      EvalF σ (.fork (.hole q) y) z r n ((q, ctor (look σ q)) :: F)
  | tri {w x y q r n F} : EvalF σ (.fork (.fork w x) y) (unf σ q) r n F →
      EvalF σ (.fork (.fork w x) y) (.hole q) r n ((q, ctor (look σ q)) :: F)

/-- **A recorded run is a run.** Filling the positions as `σ` does gives a run
of disp's evaluator, with the result filled the same way and the same count. -/
theorem EvalF.sound {σ : V → Tree} {a b r : HTree (Pos V)} {n : Nat} {F : List (Read V)}
    (h : EvalF σ a b r n F) :
    EvalDisp (fill (look σ) a) (fill (look σ) b) (fill (look σ) r) n := by
  induction h with
  | leaf z => exact .leaf _
  | stem u z => exact .stem _ _
  | k y z => exact .k _ _
  | @sk x y z xz w n F _ hk ih =>
    rw [kt_some hk] at ih
    have := EvalDisp.sk (y := fill (look σ) y) ih
    rwa [kc_fill] at this
  | s _ hk _ _ ih1 ih2 ih3 =>
    have := EvalDisp.s ih1 (kt_none hk) ih2 ih3
    rwa [kc_fill, kc_fill] at this
  | tleaf w x y => exact .tleaf _ _ _
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2
  | app _ ih => rwa [fill_unf] at ih
  | head _ ih => simp only [fill, fill_unf] at ih ⊢; exact ih
  | tri _ ih => simp only [fill, fill_unf] at ih ⊢; exact ih

/-- **A run reads what is there**: every read of the footprint agrees with `σ`. -/
theorem EvalF.agree {σ : V → Tree} {a b r : HTree (Pos V)} {n : Nat} {F : List (Read V)}
    (h : EvalF σ a b r n F) : Agree σ F := by
  induction h with
  | leaf | stem | k | tleaf => exact agree_nil σ
  | sk _ _ ih => exact agree_append.mpr ⟨agree_append.mpr ⟨ih, kt_agree σ _⟩, kt_agree σ _⟩
  | s _ _ _ _ ih1 ih2 ih3 =>
    exact agree_append.mpr ⟨agree_append.mpr ⟨agree_append.mpr ⟨agree_append.mpr
      ⟨agree_append.mpr ⟨ih1, kt_agree σ _⟩, ih2⟩, ih3⟩, kt_agree σ _⟩, kt_agree σ _⟩
  | tstem _ ih => exact ih
  | tfork _ _ ih1 ih2 => exact agree_append.mpr ⟨ih1, ih2⟩
  | app _ ih | head _ ih | tri _ ih => exact agree_cons.mpr ⟨rfl, ih⟩

theorem unf_transfer {σ σ' : V → Tree} {q : Pos V} (h : ctor (look σ' q) = ctor (look σ q)) :
    unf σ' q = unf σ q := by simp only [unf, h]

/-- **Footprint noninterference.** A filling that agrees with the footprint of
a run has the same recorded run: the same result with holes, the same count,
the same footprint. -/
theorem EvalF.transfer {σ σ' : V → Tree} {a b r : HTree (Pos V)} {n : Nat} {F : List (Read V)}
    (h : EvalF σ a b r n F) (hag : Agree σ' F) : EvalF σ' a b r n F := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | @sk x y z xz w n F _ hk ih =>
    obtain ⟨⟨h1, hk2⟩, hx⟩ := agree_append.mp (agree_append.mp hag |>.1) |> fun p =>
      (⟨⟨p.1, p.2⟩, (agree_append.mp hag).2⟩ :
        (Agree σ' F ∧ Agree σ' (kt σ xz).2) ∧ Agree σ' (kt σ x).2)
    have := EvalF.sk (y := y) (ih h1) (by rw [kt_transfer hk2]; exact hk)
    rwa [kt_transfer hk2, kcF_transfer hx, kt_transfer hx] at this
  | @s x y z xz yz r n1 n2 n3 F1 F2 F3 _ hk _ _ ih1 ih2 ih3 =>
    simp only [agree_append] at hag
    obtain ⟨⟨⟨⟨⟨a1, ak⟩, a2⟩, a3⟩, ax⟩, ay⟩ := hag
    have := EvalF.s (ih1 a1) (by rw [kt_transfer ak]; exact hk) (ih2 a2) (ih3 a3)
    rwa [kt_transfer ak, kcF_transfer ax, kcF_transfer ay, kt_transfer ax, kt_transfer ay] at this
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem (ih hag)
  | tfork _ _ ih1 ih2 =>
    obtain ⟨a1, a2⟩ := agree_append.mp hag
    exact .tfork (ih1 a1) (ih2 a2)
  | @app q z r n F _ ih =>
    obtain ⟨e, a⟩ := agree_cons.mp hag
    have := EvalF.app (σ := σ') (q := q) (by rw [unf_transfer e]; exact ih a)
    rwa [e] at this
  | @head q y z r n F _ ih =>
    obtain ⟨e, a⟩ := agree_cons.mp hag
    have := EvalF.head (σ := σ') (q := q) (by rw [unf_transfer e]; exact ih a)
    rwa [e] at this
  | @tri w x y q r n F _ ih =>
    obtain ⟨e, a⟩ := agree_cons.mp hag
    have := EvalF.tri (σ := σ') (q := q) (by rw [unf_transfer e]; exact ih a)
    rwa [e] at this

/-- **The footprint is exact for the run.** Given a recorded run under `σ`, a
filling `σ'` has the same recorded run if and only if it agrees with the
footprint. -/
theorem EvalF.same_run_iff {σ σ' : V → Tree} {a b r : HTree (Pos V)} {n : Nat}
    {F : List (Read V)} (h : EvalF σ a b r n F) : EvalF σ' a b r n F ↔ Agree σ' F :=
  ⟨fun h' => h'.agree, h.transfer⟩

/-- **The free theorem of a run holds for exactly the fillings that agree with
its footprint.** For a recorded run under `σ` and any class `G` of fillings,
every filling in `G` has the same recorded run (same result with holes, same
count, same reads) if and only if every filling in `G` agrees with the
footprint. -/
theorem free_theorem_iff {σ : V → Tree} {a b r : HTree (Pos V)} {n : Nat} {F : List (Read V)}
    (h : EvalF σ a b r n F) (G : (V → Tree) → Prop) :
    (∀ σ', G σ' → EvalF σ' a b r n F) ↔ (∀ σ', G σ' → Agree σ' F) :=
  ⟨fun hG σ' hσ' => (hG σ' hσ').agree, fun hG σ' hσ' => h.transfer (hG σ' hσ')⟩

/-- A recorded run is determined, with its count and footprint. -/
theorem EvalF.det {σ : V → Tree} {a b r r' : HTree (Pos V)} {n n' : Nat} {F F' : List (Read V)}
    (h : EvalF σ a b r n F) (h' : EvalF σ a b r' n' F') : r = r' ∧ n = n' ∧ F = F' := by
  induction h generalizing r' n' F' with
  | leaf z => cases h'; exact ⟨rfl, rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl, rfl⟩
  | sk _ hk ih =>
    cases h' with
    | sk h1 hk' =>
      obtain ⟨e1, e2, e3⟩ := ih h1
      subst e1 e2 e3
      rw [hk] at hk'; cases hk'
      exact ⟨rfl, rfl, rfl⟩
    | s h1 hk' _ _ =>
      obtain ⟨e1, _, _⟩ := ih h1
      subst e1; rw [hk] at hk'; cases hk'
  | s _ hk _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 hk' =>
      obtain ⟨e1, _, _⟩ := ih1 h1
      subst e1; rw [hk] at hk'; cases hk'
    | s h1 _ h2 h3 =>
      obtain ⟨e1, f1, g1⟩ := ih1 h1
      obtain ⟨e2, f2, g2⟩ := ih2 h2
      subst e1 e2 f1 f2 g1 g2
      obtain ⟨e3, f3, g3⟩ := ih3 h3
      subst e3 f3 g3
      exact ⟨rfl, rfl, rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 => obtain ⟨e, f, g⟩ := ih h1; subst e f g; exact ⟨rfl, rfl, rfl⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, f1, g1⟩ := ih1 h1
      subst e1 f1 g1
      obtain ⟨e2, f2, g2⟩ := ih2 h2
      subst e2 f2 g2
      exact ⟨rfl, rfl, rfl⟩
  | app _ ih =>
    cases h' with
    | app h1 => obtain ⟨e, f, g⟩ := ih h1; subst e f g; exact ⟨rfl, rfl, rfl⟩
  | head _ ih =>
    cases h' with
    | head h1 => obtain ⟨e, f, g⟩ := ih h1; subst e f g; exact ⟨rfl, rfl, rfl⟩
  | tri _ ih =>
    cases h' with
    | tri h1 => obtain ⟨e, f, g⟩ := ih h1; subst e f g; exact ⟨rfl, rfl, rfl⟩

/-! ## Every run has a footprint -/

/-- A function whose head needs no read: neither a hole nor a fork with a hole
at its head. -/
def Resolved : HTree (Pos V) → Prop
  | .hole _ => False
  | .fork (.hole _) _ => False
  | _ => True

theorem resolved_unfC (q : Pos V) (c : Nat) (y : HTree (Pos V)) : Resolved (.fork (unfC q c) y) := by
  unfold unfC; split <;> trivial

/-- Reading at most two positions resolves the head of a function. -/
theorem resolve_fun (σ : V → Tree) (a : HTree (Pos V)) :
    ∃ a' G, Resolved a' ∧ fill (look σ) a' = fill (look σ) a ∧
      ∀ {b r n F}, EvalF σ a' b r n F → EvalF σ a b r n (G ++ F) := by
  match a with
  | .hole q =>
    by_cases h0 : ctor (look σ q) = 0
    · refine ⟨.leaf, [(q, ctor (look σ q))], trivial, ?_, fun h => .app ?_⟩
      · show HTree.fill (look σ) .leaf = look σ q
        rw [ctor_eq_zero.mp h0]; rfl
      · simp only [unf, h0, unfC]; exact h
    · by_cases h1 : ctor (look σ q) = 1
      · refine ⟨.stem (.hole (down false q)), [(q, ctor (look σ q))], trivial, ?_,
          fun h => .app ?_⟩
        · show _ = look σ q
          rw [← fill_unf σ q]; simp only [unf, h1, unfC]
        · simp only [unf, h1, unfC]; exact h
      · have h2 : ctor (look σ q) = 2 := by have := ctor_le (look σ q); omega
        have hu : unf σ q = .fork (.hole (down false q)) (.hole (down true q)) := by
          simp only [unf, h2, unfC]
        refine ⟨.fork (unf σ (down false q)) (.hole (down true q)),
          [(q, ctor (look σ q)), (down false q, ctor (look σ (down false q)))],
          resolved_unfC _ _ _, ?_, fun h => .app ?_⟩
        · show _ = look σ q
          rw [← fill_unf σ q, hu]; simp only [fill, fill_unf]
        · rw [hu]; exact .head h
  | .fork (.hole q) y =>
    exact ⟨.fork (unf σ q) y, [(q, ctor (look σ q))], resolved_unfC _ _ _,
      by simp only [fill, fill_unf], fun h => .head h⟩
  | .leaf => refine ⟨_, [], ?_, rfl, fun h => h⟩; trivial
  | .stem _ => refine ⟨_, [], ?_, rfl, fun h => h⟩; trivial
  | .fork .leaf _ => refine ⟨_, [], ?_, rfl, fun h => h⟩; trivial
  | .fork (.stem _) _ => refine ⟨_, [], ?_, rfl, fun h => h⟩; trivial
  | .fork (.fork _ _) _ => refine ⟨_, [], ?_, rfl, fun h => h⟩; trivial

/-- Reading at most one position resolves the argument of a triage. -/
theorem resolve_arg (σ : V → Tree) (b : HTree (Pos V)) :
    ∃ b' G, (∀ q, b' ≠ .hole q) ∧ fill (look σ) b' = fill (look σ) b ∧
      ∀ {w x y r n F}, EvalF σ (.fork (.fork w x) y) b' r n F →
        EvalF σ (.fork (.fork w x) y) b r n (G ++ F) := by
  match b with
  | .hole q =>
    refine ⟨unf σ q, [(q, ctor (look σ q))], ?_, fill_unf σ q, fun h => .tri h⟩
    intro q' e; unfold unf unfC at e; split at e <;> cases e
  | .leaf => exact ⟨.leaf, [], (fun _ e => by cases e), rfl, fun h => h⟩
  | .stem u => exact ⟨.stem u, [], (fun _ e => by cases e), rfl, fun h => h⟩
  | .fork u v => exact ⟨.fork u v, [], (fun _ e => by cases e), rfl, fun h => h⟩

theorem kt_cases (σ : V → Tree) (t : HTree (Pos V)) :
    (∃ w, (kt σ t).1 = some w) ∨ (kt σ t).1 = none := by
  cases (kt σ t).1 <;> simp

/-- **Every run has a footprint.** If disp's evaluator runs on the filled
inputs, the recording evaluator runs on the inputs with holes, with a result
that fills to disp's and the same count. -/
theorem EvalF.complete (σ : V → Tree) :
    ∀ {A B R : Tree} {n : Nat}, EvalDisp A B R n → ∀ (a b : HTree (Pos V)),
      fill (look σ) a = A → fill (look σ) b = B →
      ∃ r F, EvalF σ a b r n F ∧ fill (look σ) r = R := by
  intro A B R n h
  induction h with
  | leaf z =>
    intro a b ha hb
    obtain ⟨a', G, hr, hf, hl⟩ := resolve_fun σ a
    rw [ha] at hf
    match a', hr, hf with
    | .leaf, _, _ => exact ⟨_, _, hl (.leaf b), by simp [fill, hb]⟩
  | stem u z =>
    intro a b ha hb
    obtain ⟨a', G, hr, hf, hl⟩ := resolve_fun σ a
    rw [ha] at hf
    match a', hr, hf with
    | .stem u', _, hf =>
      simp only [fill, Tree.stem.injEq] at hf
      exact ⟨_, _, hl (.stem u' b), by simp [fill, hb, hf]⟩
  | k y z =>
    intro a b ha hb
    obtain ⟨a', G, hr, hf, hl⟩ := resolve_fun σ a
    rw [ha] at hf
    match a', hr, hf with
    | .fork .leaf y', _, hf =>
      simp only [fill, Tree.fork.injEq] at hf
      exact ⟨_, _, hl (.k y' b), hf.2⟩
  | @sk X Y Z W n h1 ih =>
    intro a b ha hb
    obtain ⟨a', G, hr, hf, hl⟩ := resolve_fun σ a
    rw [ha] at hf
    match a', hr, hf with
    | .fork (.stem x) y, _, hf =>
      simp only [fill, Tree.fork.injEq, Tree.stem.injEq] at hf
      obtain ⟨xz, F1, e1, f1⟩ := ih x b hf.1 hb
      rcases kt_cases σ xz with ⟨w, hw⟩ | hw
      · have := kt_some hw
        rw [f1, Tree.fork.injEq] at this
        have e := EvalF.sk (y := y) e1 hw
        rw [← kc_fill, hf.1] at e
        exact ⟨w, _, hl e, this.2.symm⟩
      · exact absurd f1 (kt_none hw _)
  | @s X Y Z XZ YZ R n1 n2 n3 h1 hne h2 h3 ih1 ih2 ih3 =>
    intro a b ha hb
    obtain ⟨a', G, hr, hf, hl⟩ := resolve_fun σ a
    rw [ha] at hf
    match a', hr, hf with
    | .fork (.stem x) y, _, hf =>
      simp only [fill, Tree.fork.injEq, Tree.stem.injEq] at hf
      obtain ⟨xz, F1, e1, f1⟩ := ih1 x b hf.1 hb
      obtain ⟨yz, F2, e2, f2⟩ := ih2 y b hf.2 hb
      obtain ⟨r, F3, e3, f3⟩ := ih3 xz yz f1 f2
      rcases kt_cases σ xz with ⟨w, hw⟩ | hw
      · have := kt_some hw
        rw [f1] at this
        exact absurd this (hne _)
      · have := EvalF.s e1 hw e2 e3
        rw [← kc_fill, ← kc_fill, hf.1, hf.2] at this
        exact ⟨r, _, hl this, f3⟩
  | tleaf w x y =>
    intro a b ha hb
    obtain ⟨a', G, hr, hf, hl⟩ := resolve_fun σ a
    obtain ⟨b', G', hb', hbf, hbl⟩ := resolve_arg σ b
    rw [ha] at hf
    rw [hb] at hbf
    match a', hr, hf with
    | .fork (.fork w' x') y', _, hf =>
      match b', hb', hbf with
      | .leaf, _, _ =>
        simp only [fill, Tree.fork.injEq] at hf
        exact ⟨w', _, hl (hbl (.tleaf w' x' y')), hf.1.1⟩
      | .hole q, hb', _ => exact absurd rfl (hb' q)
  | @tstem w x y u r n _ ih =>
    intro a b ha hb
    obtain ⟨a', G, hr, hf, hl⟩ := resolve_fun σ a
    obtain ⟨b', G', hb', hbf, hbl⟩ := resolve_arg σ b
    rw [ha] at hf
    rw [hb] at hbf
    match a', hr, hf with
    | .fork (.fork w' x') y', _, hf =>
      match b', hb', hbf with
      | .stem u', _, hbf =>
        simp only [fill, Tree.fork.injEq, Tree.stem.injEq] at hf hbf
        obtain ⟨r', F, e, f⟩ := ih x' u' hf.1.2 hbf
        exact ⟨r', _, hl (hbl (.tstem (w := w') (y := y') e)), f⟩
      | .hole q, hb', _ => exact absurd rfl (hb' q)
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    intro a b ha hb
    obtain ⟨a', G, hr, hf, hl⟩ := resolve_fun σ a
    obtain ⟨b', G', hb', hbf, hbl⟩ := resolve_arg σ b
    rw [ha] at hf
    rw [hb] at hbf
    match a', hr, hf with
    | .fork (.fork w' x') y', _, hf =>
      match b', hb', hbf with
      | .fork u' v', _, hbf =>
        simp only [fill, Tree.fork.injEq] at hf hbf
        obtain ⟨yu', F1, e1, f1⟩ := ih1 y' u' hf.2 hbf.1
        obtain ⟨r', F2, e2, f2⟩ := ih2 yu' v' f1 hbf.2
        exact ⟨r', _, hl (hbl (.tfork (w := w') (x := x') e1 e2)), f2⟩
      | .hole q, hb', _ => exact absurd rfl (hb' q)

/-! ## A sealed run is a run with an empty footprint -/

theorem kt_fun_of_evalH (σ : V → Tree) {x z r : HTree (Pos V)} {n : Nat} (h : EvalH x z r n) :
    (kt σ x).2 = [] ∧ (kt σ x).1.isSome = isKH x := by
  cases h <;> simp [kt, isKH]

theorem kt_notK (σ : V → Tree) {t : HTree (Pos V)} (h : NotK t) : kt σ t = (none, []) := by
  match t, h with
  | .leaf, _ | .stem _, _ | .fork (.stem _) _, _ | .fork (.fork _ _) _, _ => rfl

theorem kt_nil_some {σ : V → Tree} {t w : HTree (Pos V)} (h0 : (kt σ t).2 = [])
    (h : (kt σ t).1 = some w) : t = .fork .leaf w := by
  match t, h0, h with
  | .fork .leaf _, _, h => simp [kt] at h; rw [h]
  | .fork (.hole q) _, h0, _ => simp [kt] at h0
  | .hole q, h0, _ => by_cases hc : ctor (look σ q) = 2 <;> simp [kt, hc] at h0
  | .leaf, _, h | .stem _, _, h | .fork (.stem _) _, _, h | .fork (.fork _ _) _, _, h =>
    simp [kt] at h

theorem kt_nil_none {σ : V → Tree} {t : HTree (Pos V)} (h0 : (kt σ t).2 = [])
    (h : (kt σ t).1 = none) : NotK t := by
  match t, h0, h with
  | .fork .leaf _, _, h => simp [kt] at h
  | .fork (.hole q) _, h0, _ => simp [kt] at h0
  | .hole q, h0, _ => by_cases hc : ctor (look σ q) = 2 <;> simp [kt, hc] at h0
  | .leaf, _, _ | .stem _, _, _ | .fork (.stem _) _, _, _ | .fork (.fork _ _) _, _, _ => rfl

theorem kt_nil_isK {σ : V → Tree} {t : HTree (Pos V)} (h0 : (kt σ t).2 = []) :
    (kt σ t).1.isSome = isKH t := by
  match t, h0 with
  | .fork (.hole q) _, h0 => simp [kt] at h0
  | .hole q, h0 => by_cases hc : ctor (look σ q) = 2 <;> simp [kt, hc] at h0
  | .fork .leaf _, _ | .leaf, _ | .stem _, _ | .fork (.stem _) _, _ | .fork (.fork _ _) _, _ =>
    simp [kt, isKH]

theorem kcF_eq_kcH {σ : V → Tree} {x : HTree (Pos V)} (h0 : (kt σ x).2 = []) (n : Nat) :
    kcF σ x n = kcH x n := by
  simp only [kcF, kcH, kt_nil_isK h0]

/-- A sealed run is a recorded run with an empty footprint, under every filling. -/
theorem evalF_of_evalH (σ : V → Tree) {a b r : HTree (Pos V)} {n : Nat} (h : EvalH a b r n) :
    EvalF σ a b r n [] := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | @sk x y z w n h1 ih =>
    have := EvalF.sk (y := y) ih (show (kt σ (.fork .leaf w)).1 = some w from rfl)
    have hx := kt_fun_of_evalH σ h1
    rwa [kcF_eq_kcH hx.1, hx.1] at this
  | @s x y z xz yz r n1 n2 n3 h1 hne h2 _ ih1 ih2 ih3 =>
    have := EvalF.s ih1 (by rw [kt_notK σ hne]) ih2 ih3
    have hx := kt_fun_of_evalH σ h1
    have hy := kt_fun_of_evalH σ h2
    rwa [kcF_eq_kcH hx.1, kcF_eq_kcH hy.1, hx.1, hy.1, kt_notK σ hne] at this
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem EvalF.evalH_aux {σ : V → Tree} {a b r : HTree (Pos V)} {n : Nat} {F : List (Read V)}
    (h : EvalF σ a b r n F) : F = [] → EvalH a b r n := by
  induction h with
  | leaf z => intro _; exact .leaf z
  | stem u z => intro _; exact .stem u z
  | k y z => intro _; exact .k y z
  | @sk x y z xz w n F h1 hk ih =>
    intro e
    simp only [List.append_eq_nil_iff] at e
    obtain ⟨⟨e1, ek⟩, ex⟩ := e
    have := EvalH.sk (y := y) (kt_nil_some ek hk ▸ ih e1)
    rwa [← kcF_eq_kcH ex] at this
  | s _ hk _ _ ih1 ih2 ih3 =>
    intro e
    simp only [List.append_eq_nil_iff] at e
    obtain ⟨⟨⟨⟨⟨e1, ek⟩, e2⟩, e3⟩, ex⟩, ey⟩ := e
    have := EvalH.s (ih1 e1) (kt_nil_none ek hk) (ih2 e2) (ih3 e3)
    rwa [← kcF_eq_kcH ex, ← kcF_eq_kcH ey] at this
  | tleaf w x y => intro _; exact .tleaf w x y
  | tstem _ ih => intro e; exact .tstem (ih e)
  | tfork _ _ ih1 ih2 =>
    intro e
    simp only [List.append_eq_nil_iff] at e
    exact .tfork (ih1 e.1) (ih2 e.2)
  | app | head | tri => intro e; cases e

/-- **Sealed means an empty footprint.** For every filling, a run on trees
with holes is sealed (`EvalH`) exactly when it is a recorded run that reads
nothing. -/
theorem sealed_iff_nil (σ : V → Tree) {a b r : HTree (Pos V)} {n : Nat} :
    EvalH a b r n ↔ EvalF σ a b r n [] :=
  ⟨evalF_of_evalH σ, fun h => h.evalH_aux rfl⟩

/-! ## Inputs with holes, and their positions -/

/-- Rename the holes. -/
def rn {W : Type} (f : V → W) : HTree V → HTree W := bind fun v => .hole (f v)

/-- The holes of the inputs as positions: each at the root of its filling. -/
def emb : HTree V → HTree (Pos V) := rn fun v => (v, [])

theorem fill_emb (σ : V → Tree) (t : HTree V) : fill (look σ) (emb t) = fill σ t := by
  simp only [emb, rn, fill_bind]; rfl

theorem notK_rn {W : Type} (f : V → W) {t : HTree V} (h : NotK t) : NotK (rn f t) := by
  match t, h with
  | .leaf, _ | .stem _, _ | .fork (.stem _) _, _ | .fork (.fork _ _) _, _ => rfl

theorem isKH_rn {W : Type} (f : V → W) (t : HTree V) : isKH (rn f t) = isKH t := by
  match t with
  | .leaf | .stem _ | .hole _ => rfl
  | .fork .leaf _ | .fork (.stem _) _ | .fork (.fork _ _) _ | .fork (.hole _) _ => rfl

/-- Sealed runs survive renaming the holes. -/
theorem kcH_rn {W : Type} (f : V → W) (x : HTree V) (n : Nat) : kcH (rn f x) n = kcH x n := by
  simp only [kcH, isKH_rn]

theorem evalH_rn {W : Type} (f : V → W) {a b r : HTree V} {n : Nat} (h : EvalH a b r n) :
    EvalH (rn f a) (rn f b) (rn f r) n := by
  induction h with
  | leaf z => exact .leaf _
  | stem u z => exact .stem _ _
  | k y z => exact .k _ _
  | @sk x y z w n _ ih =>
    have := EvalH.sk (y := rn f y) ih
    rw [kcH_rn] at this
    exact this
  | s _ hne _ _ ih1 ih2 ih3 =>
    have := EvalH.s ih1 (notK_rn f hne) ih2 ih3
    rw [kcH_rn, kcH_rn] at this
    exact this
  | tleaf w x y => exact .tleaf _ _ _
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **The sealed-evaluation theorem, as the case of an empty footprint.** A
sealed run on inputs with holes is, under every filling, a recorded run with
an empty footprint; every filling agrees with an empty footprint, so every
filling runs to the result filled, at the same count (`EvalH.fill`). -/
theorem sealed_footprint {a b r : HTree V} {n : Nat} (h : EvalH a b r n) (σ : V → Tree) :
    EvalF σ (emb a) (emb b) (emb r) n [] ∧
      EvalDisp (fill σ a) (fill σ b) (fill σ r) n := by
  have h' : EvalF σ (emb a) (emb b) (emb r) n [] := evalF_of_evalH σ (evalH_rn (fun v => (v, [])) h)
  refine ⟨h', ?_⟩
  have := h'.sound
  rwa [fill_emb, fill_emb, fill_emb] at this

/-! ## Noninterference for the count and for the result -/

/-- **Count noninterference.** If the recorded run on the inputs under `σ` has
footprint `F`, every filling `σ'` that agrees with `F` runs on the inputs at
the same count, to the same result with holes filled by `σ'`; and every run of
disp's evaluator on `σ'` has that count. -/
theorem count_noninterference {σ σ' : V → Tree} {a b : HTree V} {r : HTree (Pos V)} {n : Nat}
    {F : List (Read V)} (h : EvalF σ (emb a) (emb b) r n F) (hag : Agree σ' F) :
    EvalDisp (fill σ' a) (fill σ' b) (fill (look σ') r) n ∧
      ∀ R m, EvalDisp (fill σ' a) (fill σ' b) R m → m = n := by
  have h1 := (h.transfer hag).sound
  rw [fill_emb, fill_emb] at h1
  exact ⟨h1, fun R m h2 => (h2.det h1).2⟩

/-- **Result noninterference.** If moreover `σ'` puts the same trees as `σ` at
the positions the result copies (its holes), the result is the same. -/
theorem result_noninterference {σ σ' : V → Tree} {a b : HTree V} {r : HTree (Pos V)} {n : Nat}
    {F : List (Read V)} (h : EvalF σ (emb a) (emb b) r n F) (hag : Agree σ' F)
    (hc : ∀ q ∈ holes r, look σ' q = look σ q) :
    ∀ R m, EvalDisp (fill σ' a) (fill σ' b) R m → R = fill (look σ) r := by
  intro R m h2
  obtain ⟨h1, _⟩ := count_noninterference h hag
  rw [(h2.det h1).1]
  exact fill_congr hc

/-! ## Footprints as sets of positions, and what they determine -/

/-- Two fillings agree at the positions `P`: the same constructor at each. -/
def AgreeOn (P : Pos V → Prop) (σ σ' : V → Tree) : Prop :=
  ∀ q, P q → ctor (look σ' q) = ctor (look σ q)

/-- **The positions `P` determine the count** of the run on `a b` at `σ`:
every filling agreeing with `σ` at `P` that runs, runs at `σ`'s count
(termination-insensitive). -/
def CountDet (a b : HTree V) (σ : V → Tree) (P : Pos V → Prop) : Prop :=
  ∀ σ', AgreeOn P σ σ' → ∀ R R' m m', EvalDisp (fill σ a) (fill σ b) R m →
    EvalDisp (fill σ' a) (fill σ' b) R' m' → m = m'

/-- **The positions `P` determine the result** of the run on `a b` at `σ`. -/
def ResultDet (a b : HTree V) (σ : V → Tree) (P : Pos V → Prop) : Prop :=
  ∀ σ', AgreeOn P σ σ' → ∀ R R' m m', EvalDisp (fill σ a) (fill σ b) R m →
    EvalDisp (fill σ' a) (fill σ' b) R' m' → R = R'

/-- The positions a footprint reads. -/
def InFp (F : List (Read V)) (q : Pos V) : Prop := ∃ c, (q, c) ∈ F

/-- `q` is at or below `q0`. -/
def Below (q0 q : Pos V) : Prop := q.1 = q0.1 ∧ ∃ s, q.2 = s ++ q0.2

theorem agree_of_agreeOn {σ σ' : V → Tree} {F : List (Read V)} (hF : Agree σ F)
    (h : AgreeOn (InFp F) σ σ') : Agree σ' F := by
  intro i hi
  rw [h i.1 ⟨i.2, hi⟩]
  exact hF i hi

theorem subAt_append (t : Tree) (s p : List Bool) : subAt t (s ++ p) = subAt (subAt t p) s := by
  induction s with
  | nil => rfl
  | cons d s ih => simp only [List.cons_append, subAt, ih]

/-- Two trees with the same constructor at every path are equal. -/
theorem eq_of_ctor_subAt : ∀ {t t' : Tree}, (∀ s, ctor (subAt t s) = ctor (subAt t' s)) → t = t'
  | .leaf, t', h => by have := h []; cases t' <;> simp_all [subAt, ctor]
  | .stem u, t', h => by
    have h0 := h []
    cases t' with
    | stem u' =>
      congr 1
      exact eq_of_ctor_subAt fun s => by
        have := h (s ++ [false]); simpa [subAt_append, subAt, kid] using this
    | _ => simp_all [subAt, ctor]
  | .fork u w, t', h => by
    have h0 := h []
    cases t' with
    | fork u' w' =>
      congr 1
      · exact eq_of_ctor_subAt fun s => by
          have := h (s ++ [false]); simpa [subAt_append, subAt, kid] using this
      · exact eq_of_ctor_subAt fun s => by
          have := h (s ++ [true]); simpa [subAt_append, subAt, kid] using this
    | _ => simp_all [subAt, ctor]

/-- **What a recorded run's footprint determines.** The positions the run
reads determine the count; with the positions at or below the holes of the
result, which the result copies, they determine the result. -/
theorem footprint_determines {σ : V → Tree} {a b : HTree V} {r : HTree (Pos V)} {n : Nat}
    {F : List (Read V)} (h : EvalF σ (emb a) (emb b) r n F) :
    CountDet a b σ (InFp F) ∧
      ResultDet a b σ (fun q => InFp F q ∨ ∃ q0 ∈ holes r, Below q0 q) := by
  have h0 := h.sound
  rw [fill_emb, fill_emb] at h0
  constructor
  · intro σ' hag R R' m m' h1 h2
    obtain ⟨h3, _⟩ := count_noninterference h (agree_of_agreeOn h.agree hag)
    rw [(h1.det h0).2, (h2.det h3).2]
  · intro σ' hag R R' m m' h1 h2
    have hF : Agree σ' F := agree_of_agreeOn h.agree fun q hq => hag q (.inl hq)
    have := result_noninterference h hF (fun q0 hq0 => by
      apply eq_of_ctor_subAt
      intro s
      have := hag (q0.1, s ++ q0.2) (.inr ⟨q0, hq0, rfl, s, rfl⟩)
      simpa [look, subAt_append] using this) R' m' h2
    rw [this, (h1.det h0).1]

/-! ## The recording evaluator as a function -/

/-- The recording evaluator with fuel, for computing footprints. -/
def runF (σ : V → Tree) :
    Nat → HTree (Pos V) → HTree (Pos V) → Option (HTree (Pos V) × Nat × List (Read V))
  | 0, _, _ => none
  | _ + 1, .leaf, z => some (.stem z, 0, [])
  | _ + 1, .stem u, z => some (.fork u z, 0, [])
  | _ + 1, .fork .leaf y, _ => some (y, 1, [])
  | n + 1, .fork (.stem x) y, z =>
    (runF σ n x z).bind fun p1 =>
      match (kt σ p1.1).1 with
      | some w => some (w, kcF σ x p1.2.1 + 1, p1.2.2 ++ (kt σ p1.1).2 ++ (kt σ x).2)
      | none =>
        (runF σ n y z).bind fun p2 =>
          (runF σ n p1.1 p2.1).bind fun p3 =>
            some (p3.1, kcF σ x p1.2.1 + kcF σ y p2.2.1 + p3.2.1 + 1,
              p1.2.2 ++ (kt σ p1.1).2 ++ p2.2.2 ++ p3.2.2 ++ (kt σ x).2 ++ (kt σ y).2)
  | _ + 1, .fork (.fork w _) _, .leaf => some (w, 1, [])
  | n + 1, .fork (.fork _ x) _, .stem u =>
    (runF σ n x u).bind fun p => some (p.1, p.2.1 + 1, p.2.2)
  | n + 1, .fork (.fork _ _) y, .fork u v =>
    (runF σ n y u).bind fun p1 =>
      (runF σ n p1.1 v).bind fun p2 => some (p2.1, p1.2.1 + p2.2.1 + 1, p1.2.2 ++ p2.2.2)
  | n + 1, .fork (.fork w x) y, .hole q =>
    (runF σ n (.fork (.fork w x) y) (unf σ q)).bind fun p =>
      some (p.1, p.2.1, (q, ctor (look σ q)) :: p.2.2)
  | n + 1, .fork (.hole q) y, z =>
    (runF σ n (.fork (unf σ q) y) z).bind fun p =>
      some (p.1, p.2.1, (q, ctor (look σ q)) :: p.2.2)
  | n + 1, .hole q, z =>
    (runF σ n (unf σ q) z).bind fun p =>
      some (p.1, p.2.1, (q, ctor (look σ q)) :: p.2.2)

/-- **What the function computes is a recorded run.** -/
theorem runF_sound (σ : V → Tree) : ∀ (n : Nat) (a b r : HTree (Pos V)) (k : Nat)
    (F : List (Read V)), runF σ n a b = some (r, k, F) → EvalF σ a b r k F := by
  intro n
  induction n with
  | zero => intro a b r k F h; simp [runF] at h
  | succ n ih =>
    intro a b r k F h
    match a, b with
    | .leaf, z => simp [runF] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .leaf z
    | .stem u, z => simp [runF] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .stem u z
    | .fork .leaf y, z => simp [runF] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .k y z
    | .fork (.stem x) y, z =>
      simp only [runF, Option.bind_eq_some_iff] at h
      obtain ⟨⟨xz, n1, F1⟩, h1, h⟩ := h
      dsimp only at h
      split at h
      · rename_i w hw
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .sk (ih _ _ _ _ _ h1) hw
      · rename_i hw
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨⟨yz, n2, F2⟩, h2, ⟨r', n3, F3⟩, h3, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .s (ih _ _ _ _ _ h1) hw (ih _ _ _ _ _ h2) (ih _ _ _ _ _ h3)
    | .fork (.fork w x) y, .leaf =>
      simp [runF] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .tleaf w x y
    | .fork (.fork w x) y, .stem u =>
      simp only [runF, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r', k', F'⟩, h1, rfl, rfl, rfl⟩ := h
      exact .tstem (ih _ _ _ _ _ h1)
    | .fork (.fork w x) y, .fork u v =>
      simp only [runF, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨yu, n1, F1⟩, h1, ⟨r', n2, F2⟩, h2, rfl, rfl, rfl⟩ := h
      exact .tfork (ih _ _ _ _ _ h1) (ih _ _ _ _ _ h2)
    | .fork (.fork w x) y, .hole q =>
      simp only [runF, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r', k', F'⟩, h1, rfl, rfl, rfl⟩ := h
      exact .tri (ih _ _ _ _ _ h1)
    | .fork (.hole q) y, z =>
      simp only [runF, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r', k', F'⟩, h1, rfl, rfl, rfl⟩ := h
      exact .head (ih _ _ _ _ _ h1)
    | .hole q, z =>
      simp only [runF, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r', k', F'⟩, h1, rfl, rfl, rfl⟩ := h
      exact .app (ih _ _ _ _ _ h1)

/-! ## What the K-discard reads -/

/-- **The K-discard test reads nothing that applying the tested value does not
read.** Every read the test makes on `t` is a read of any recorded run of `t`
applied to an argument. -/
theorem kt_reads_app {σ : V → Tree} {t z r : HTree (Pos V)} {n : Nat} {F : List (Read V)}
    (h : EvalF σ t z r n F) : ∀ i ∈ (kt σ t).2, i ∈ F := by
  intro i hi
  match t, h, hi with
  | .fork .leaf _, _, hi | .leaf, _, hi | .stem _, _, hi | .fork (.stem _) _, _, hi
  | .fork (.fork _ _) _, _, hi => simp [kt] at hi
  | .fork (.hole q) _, h, hi =>
    simp only [kt, List.mem_singleton] at hi
    subst hi
    cases h; exact List.mem_cons_self ..
  | .hole q, h, hi =>
    by_cases hc : ctor (look σ q) = 2
    · simp only [kt, hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi
      have hu : unf σ q = .fork (.hole (down false q)) (.hole (down true q)) := by
        simp only [unf, hc, unfC]
      cases h with
      | app h1 =>
        rw [hu] at h1
        cases h1 with
        | head h2 =>
          rcases hi with rfl | rfl
          · rw [hc]; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · simp only [kt, hc, ↓reduceIte, List.mem_singleton] at hi
      subst hi
      cases h; exact List.mem_cons_self ..

/-- The strict evaluator (no K-discard: an S step always evaluates both
branches, `Eval`), recording its reads; no count. -/
inductive EvalFS (σ : V → Tree) :
    HTree (Pos V) → HTree (Pos V) → HTree (Pos V) → List (Read V) → Prop where
  | leaf (z) : EvalFS σ .leaf z (.stem z) []
  | stem (u z) : EvalFS σ (.stem u) z (.fork u z) []
  | k (y z) : EvalFS σ (.fork .leaf y) z y []
  | s {x y z xz yz r F1 F2 F3} : EvalFS σ x z xz F1 → EvalFS σ y z yz F2 → EvalFS σ xz yz r F3 →
      EvalFS σ (.fork (.stem x) y) z r (F1 ++ F2 ++ F3)
  | tleaf (w x y) : EvalFS σ (.fork (.fork w x) y) .leaf w []
  | tstem {w x y u r F} : EvalFS σ x u r F → EvalFS σ (.fork (.fork w x) y) (.stem u) r F
  | tfork {w x y u v yu r F1 F2} : EvalFS σ y u yu F1 → EvalFS σ yu v r F2 →
      EvalFS σ (.fork (.fork w x) y) (.fork u v) r (F1 ++ F2)
  | app {q z r F} : EvalFS σ (unf σ q) z r F →
      EvalFS σ (.hole q) z r ((q, ctor (look σ q)) :: F)
  | head {q y z r F} : EvalFS σ (.fork (unf σ q) y) z r F →
      EvalFS σ (.fork (.hole q) y) z r ((q, ctor (look σ q)) :: F)
  | tri {w x y q r F} : EvalFS σ (.fork (.fork w x) y) (unf σ q) r F →
      EvalFS σ (.fork (.fork w x) y) (.hole q) r ((q, ctor (look σ q)) :: F)

/-- A recorded strict run is a strict run. -/
theorem EvalFS.sound {σ : V → Tree} {a b r : HTree (Pos V)} {F : List (Read V)}
    (h : EvalFS σ a b r F) : Eval (fill (look σ) a) (fill (look σ) b) (fill (look σ) r) := by
  induction h with
  | leaf z => exact .leaf _
  | stem u z => exact .stem _ _
  | k y z => exact .k _ _
  | s _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf _ _ _
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2
  | app _ ih => rwa [fill_unf] at ih
  | head _ ih => simp only [fill, fill_unf] at ih ⊢; exact ih
  | tri _ ih => simp only [fill, fill_unf] at ih ⊢; exact ih

/-- The K-discard test reads nothing a strict application does not read, and
where it finds a constant function `△ △ w`, the strict application answers `w`. -/
theorem kt_strict {σ : V → Tree} {t z r : HTree (Pos V)} {F : List (Read V)}
    (h : EvalFS σ t z r F) :
    (∀ i ∈ (kt σ t).2, i ∈ F) ∧ ∀ w, (kt σ t).1 = some w → r = w := by
  match t, h with
  | .leaf, _ | .stem _, _ | .fork (.stem _) _, _ | .fork (.fork _ _) _, _ =>
    exact ⟨by simp [kt], by simp [kt]⟩
  | .fork .leaf _, h => cases h; exact ⟨by simp [kt], by simp [kt]⟩
  | .fork (.hole q) y, h =>
    cases h with
    | head h1 =>
      refine ⟨by simp [kt], fun w hw => ?_⟩
      by_cases hc : ctor (look σ q) = 0
      · simp only [kt, hc, ↓reduceIte, Option.some.injEq] at hw
        subst hw
        have hu : unf σ q = .leaf := by simp only [unf, hc, unfC]
        rw [hu] at h1; cases h1; rfl
      · simp [kt, hc] at hw
  | .hole q, h =>
    cases h with
    | app h1 =>
      by_cases hc : ctor (look σ q) = 2
      · have hu : unf σ q = .fork (.hole (down false q)) (.hole (down true q)) := by
          simp only [unf, hc, unfC]
        rw [hu] at h1
        cases h1 with
        | head h2 =>
          refine ⟨fun i hi => ?_, fun w hw => ?_⟩
          · simp only [kt, hc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl
            · rw [hc]; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · by_cases hc' : ctor (look σ (down false q)) = 0
            · simp only [kt, hc, hc', ↓reduceIte, Option.some.injEq] at hw
              subst hw
              have hu' : unf σ (down false q) = .leaf := by simp only [unf, hc', unfC]
              rw [hu'] at h2; cases h2; rfl
            · simp [kt, hc, hc'] at hw
      · refine ⟨fun i hi => ?_, fun w hw => ?_⟩
        · simp only [kt, hc, ↓reduceIte, List.mem_singleton] at hi
          subst hi; exact List.mem_cons_self ..
        · simp [kt, hc] at hw

/-- **The K-discard adds no new reads.** Wherever the strict evaluator runs,
disp's evaluator runs too, to the same result, and every read it makes the
strict evaluator makes as well. The inclusion is of sets of reads: disp may
make a read more than once, or in another order. -/
theorem disp_reads_sub_strict {σ : V → Tree} {a b r : HTree (Pos V)} {Fs : List (Read V)}
    (h : EvalFS σ a b r Fs) : ∃ n F, EvalF σ a b r n F ∧ ∀ i ∈ F, i ∈ Fs := by
  induction h with
  | leaf z => exact ⟨_, _, .leaf z, by simp⟩
  | stem u z => exact ⟨_, _, .stem u z, by simp⟩
  | k y z => exact ⟨_, _, .k y z, by simp⟩
  | @s x y z xz yz r F1 F2 F3 h1 h2 h3 ih1 ih2 ih3 =>
    obtain ⟨n1, G1, e1, s1⟩ := ih1
    obtain ⟨n2, G2, e2, s2⟩ := ih2
    obtain ⟨n3, G3, e3, s3⟩ := ih3
    obtain ⟨kx, _⟩ := kt_strict h1
    obtain ⟨ky, _⟩ := kt_strict h2
    obtain ⟨kxz, kw⟩ := kt_strict h3
    rcases kt_cases σ xz with ⟨w, hw⟩ | hw
    · obtain rfl := kw w hw
      refine ⟨_, _, .sk (y := y) e1 hw, fun i hi => ?_⟩
      simp only [List.mem_append] at hi ⊢
      rcases hi with (hi | hi) | hi
      · exact .inl (.inl (s1 i hi))
      · exact .inr (kxz i hi)
      · exact .inl (.inl (kx i hi))
    · refine ⟨_, _, .s e1 hw e2 e3, fun i hi => ?_⟩
      simp only [List.mem_append] at hi ⊢
      rcases hi with ((((hi | hi) | hi) | hi) | hi) | hi
      · exact .inl (.inl (s1 i hi))
      · exact .inr (kxz i hi)
      · exact .inl (.inr (s2 i hi))
      · exact .inr (s3 i hi)
      · exact .inl (.inl (kx i hi))
      · exact .inl (.inr (ky i hi))
  | tleaf w x y => exact ⟨_, _, .tleaf w x y, by simp⟩
  | tstem _ ih =>
    obtain ⟨n, G, e, s⟩ := ih
    exact ⟨_, _, .tstem e, s⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨n1, G1, e1, s1⟩ := ih1
    obtain ⟨n2, G2, e2, s2⟩ := ih2
    refine ⟨_, _, .tfork e1 e2, fun i hi => ?_⟩
    simp only [List.mem_append] at hi ⊢
    exact hi.elim (fun hi => .inl (s1 i hi)) (fun hi => .inr (s2 i hi))
  | app _ ih =>
    obtain ⟨n, G, e, s⟩ := ih
    refine ⟨_, _, .app e, fun i hi => ?_⟩
    simp only [List.mem_cons] at hi ⊢
    exact hi.elim .inl (fun hi => .inr (s i hi))
  | head _ ih =>
    obtain ⟨n, G, e, s⟩ := ih
    refine ⟨_, _, .head e, fun i hi => ?_⟩
    simp only [List.mem_cons] at hi ⊢
    exact hi.elim .inl (fun hi => .inr (s i hi))
  | tri _ ih =>
    obtain ⟨n, G, e, s⟩ := ih
    refine ⟨_, _, .tri e, fun i hi => ?_⟩
    simp only [List.mem_cons] at hi ⊢
    exact hi.elim .inl (fun hi => .inr (s i hi))

end Foot
end Tree
end TreeCalculus

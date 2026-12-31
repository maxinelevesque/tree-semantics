/-
# The two-way tree calculus: pieces that cannot be dropped

A fragment of the calculus of `RevCore` is universal if it computes every
computable partial injection `Tree ⇀ Tree`. To show that a piece is needed it is
enough to exhibit one such injection that the fragment without it cannot
compute. This module does that for `stem`, `unit` and `swap` in every fragment,
and for `loop` in the fragments without `eval`. Each necessity comes from an
invariant of every run, proved by induction on `Run`/`Iter`.

**Counting.** `tWeight l s f t` counts leaves, stems and forks of `t` with
weights `l`, `s`, `f`. `swap`, `assoc`, `assocInv` keep every such count,
`stem`/`stemInv` change only stems and `unit`/`unitInv` add or remove one leaf
and one fork. `eval` changes its input by what the evaluated program does, and
replacing the code of `P` by the code of `P.rev` contributes no change, since
the two codes have the same counts; so `eval` inherits the inequality of the
program it runs. So without `stem` no run raises the number of stems
(`nStems_le`), and without `unit` no run raises the number of leaves
(`nLeaves_le`; leaves are forks plus one, `nLeaves_eq_nForks_add_one`). Hence
`△ ↦ △△` needs `stem` and `△ ↦ (△, △)` needs `unit`
(`stem_necessary`, `unit_necessary`), and each atom alone does it.

**Loops.** Without `eval`, a loop-free program `P` raises the number of stems by
at most the number of `stem` atoms in it (`nStems_le_stemCount`): `tri` runs one
branch, `on` runs each part once, `seq` runs both. So no loop-free program
doubles numerals (`not_double_of_loopFree`), while `doubleP`, a loop over
`(T, (I, K))` that moves one stem out of `I` and two into `K` per round,
does it with every atom except `eval` (`run_doubleP`). With `eval` the bound
fails, because `eval` runs coded loops: `evalDouble` builds the code of
`doubleP` next to its input, evaluates it and deletes the code of the reversed
program, and has no `loop` in its own syntax (`evalDouble_loopFree`,
`run_evalDouble`). The fragments of RevCore are chosen by atoms, so `loop`
cannot be dropped from a language with `eval` here; whether a language
without any loops but with `eval` doubles numerals is open.

**Rearrangement.** Without `swap`, nothing at the bottom of the right spine ever
reaches a left part. `SpineRel x x'` says that `x` and `x'` agree except that
where the right spine of one ends in `△`, the other's may continue with a stem
(`SpineRel.leafStem`, `SpineRel.stemLeaf`). Every program of a swap-free
fragment, including `assoc`, `assocInv` and `eval`, maps related inputs to
related outputs (`run_spineRel`). Related forks have equal left parts, so
`(△, △) ↦ (△, △)` and `(△, △△) ↦ (△△, △)` cannot both hold
(`swap_necessary`).

* `tWeight`, `run_tWeight_le`     **without `stem` (or `s = 0`) and without `unit`
                                  (or `l + f = 0`), runs never raise the weight**
* `nLeaves_eq_nForks_add_one`     leaves are forks plus one
* `nStems_le`, `nLeaves_le`       **conservation: without `stem` stems never grow;
                                  without `unit` leaves never grow**
* `stem_necessary`, `unit_necessary`, `stem_sufficient`, `unit_sufficient`
                                  `△ ↦ △△` and `△ ↦ (△, △)`, impossible without the atom,
                                  done by the atom
* `stem_unit_necessary`           a fragment mapping `△` to both allows `stem` and `unit`
* `Prog.loopFree`, `Prog.stemCount`, `nStems_le_stemCount`   **without `eval`, loop-free
                                  programs add at most `stemCount P` stems**
* `doubleP`, `run_doubleP`        **a loop doubling numerals, `△ⁿ△ ↦ △²ⁿ△`, with every
                                  atom except `eval`**
* `not_double_of_loopFree`, `loop_necessary`   **without `eval`, doubling needs `loop`**
* `pushConst`, `popConst`, `evalDouble`, `run_evalDouble`, `evalDouble_loopFree`
                                  with `eval`, a loop-free program doubles numerals
* `SpineRel`, `SpineRel.of_tag`, `run_spineRel`   **without `swap`, related inputs give related outputs**
* `swap_necessary`, `swap_necessary_numerals`, `swap_sufficient`   **swap needs `swap`,
                                  even on numerals and with `assoc`, `assocInv`, `eval`**
* `necessary_summary`             the three atoms together

**Not proved here.** `RevUniversal` and `RevTape` compile reversible Turing
machines exactly; universality on trees follows only with the cited
completeness of such machines and an unformalised transport step. The
"necessary" results here are about single injections each fragment misses, not
about a characterisation of what remains computable. Whether `assoc` or
`assocInv` is needed: `SpineRel` is invariant under both, so a proof needs a
different invariant, and a construction would need `swap`, `tri` and `loop` to
re-associate. Whether `stemInv` and `unitInv` are needed when their partners are
present. Whether `tri` is needed: it is a constructor, and the
fragments of RevCore are chosen by atoms, so dropping it is a different
question about syntax; likewise `loop` can only be dropped syntactically
(`Prog.loopFree`), and `eval` restores it.
-/
import TreeCalculus.RevContract

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Weights of trees -/

/-- A weighted count of the nodes of a tree: `l` per leaf, `s` per stem, `f` per
fork. -/
def tWeight (l s f : Nat) : Tree → Nat
  | leaf => l
  | stem t => tWeight l s f t + s
  | fork a b => tWeight l s f a + tWeight l s f b + f

/-- Reversing a program does not change any weighted count of its code. -/
theorem tWeight_code_rev (l s f : Nat) (P : Prog) :
    tWeight l s f (code P.rev) = tWeight l s f (code P) := by
  induction P with
  | atom a => cases a <;> simp [Prog.rev, Atom.rev, code, atomCode, pairF, pairB, tag, tWeight] <;> omega
  | seq a b iha ihb => simp only [Prog.rev, code, tWeight, iha, ihb]; omega
  | tri a b c iha ihb ihc => simp only [Prog.rev, code, tWeight, iha, ihb, ihc]
  | on a b iha ihb => simp only [Prog.rev, code, tWeight, iha, ihb]
  | loop d a ih => cases d <;> simp [Prog.rev, code, tWeight, ih, boolCode, pairF, pairB] <;> omega

/-- The number of forks of a tree. -/
def nForks : Tree → Nat
  | leaf => 0
  | stem t => nForks t
  | fork a b => nForks a + nForks b + 1

theorem nLeaves_eq_tWeight (t : Tree) : nLeaves t = tWeight 1 0 0 t := by
  induction t <;> simp [nLeaves, tWeight, *]

theorem nStems_eq_tWeight (t : Tree) : nStems t = tWeight 0 1 0 t := by
  induction t <;> simp [nStems, tWeight, *]

/-- A tree has one more leaf than it has forks. -/
theorem nLeaves_eq_nForks_add_one (t : Tree) : nLeaves t = nForks t + 1 := by
  induction t <;> simp [nLeaves, nForks, *] <;> omega

theorem nStems_tag (n : Nat) : nStems (tag n) = n := by
  induction n <;> simp [tag, nStems, *]

/-! ## Conservation -/

mutual
/-- **Conservation.** If `stem` is not allowed (or stems weigh nothing) and `unit`
is not allowed (or leaves and forks weigh nothing), no run raises the weight. -/
theorem run_tWeight_le {ok : Atom → Bool} {l s f : Nat}
    (hs : ok .stem = false ∨ s = 0) (hu : ok .unit = false ∨ l + f = 0) :
    ∀ {P : Prog} {x y : Tree}, Run ok P x y → tWeight l s f y ≤ tWeight l s f x
  | _, _, _, .swap u v _ => by simp only [tWeight]; omega
  | _, _, _, .assoc u v w _ => by simp only [tWeight]; omega
  | _, _, _, .assocInv u v w _ => by simp only [tWeight]; omega
  | _, _, _, .stem x h => by
      simp only [tWeight]; rcases hs with hs | hs
      · rw [h] at hs; cases hs
      · omega
  | _, _, _, .stemInv x _ => by simp only [tWeight]; omega
  | _, _, _, .unit x h => by
      simp only [tWeight]; rcases hu with hu | hu
      · rw [h] at hu; cases hu
      · omega
  | _, _, _, .unitInv x _ => by simp only [tWeight]; omega
  | _, _, _, .eval _ hd _ hr => by
      have := run_tWeight_le hs hu hr
      simp only [tWeight, tWeight_code_rev, code_decode hd]; omega
  | _, _, _, .seq h₁ h₂ => Nat.le_trans (run_tWeight_le hs hu h₂) (run_tWeight_le hs hu h₁)
  | _, _, _, .triL h => run_tWeight_le hs hu h
  | _, _, _, .triS h => run_tWeight_le hs hu h
  | _, _, _, .triF h => run_tWeight_le hs hu h
  | _, _, _, .onL => Nat.le_refl _
  | _, _, _, .onS h => by have := run_tWeight_le hs hu h; simp only [tWeight]; omega
  | _, _, _, .onF h₁ h₂ => by
      have := run_tWeight_le hs hu h₁; have := run_tWeight_le hs hu h₂
      simp only [tWeight]; omega
  | _, _, _, .loop _ hi => iter_tWeight_le hs hu hi

theorem iter_tWeight_le {ok : Atom → Bool} {l s f : Nat}
    (hs : ok .stem = false ∨ s = 0) (hu : ok .unit = false ∨ l + f = 0) :
    ∀ {d : Bool} {a : Prog} {x z : Tree}, Iter ok d a x z → tWeight l s f z ≤ tWeight l s f x
  | _, _, _, _, .done h _ => run_tWeight_le hs hu h
  | _, _, _, _, .step h _ _ hi => Nat.le_trans (iter_tWeight_le hs hu hi) (run_tWeight_le hs hu h)
end

/-- **Without `stem`, no run raises the number of stems** (whatever else is
allowed, `eval` and `loop` included). -/
theorem nStems_le {ok : Atom → Bool} (h : ok .stem = false) {P : Prog} {x y : Tree}
    (hr : Run ok P x y) : nStems y ≤ nStems x := by
  simpa [nStems_eq_tWeight] using
    run_tWeight_le (l := 0) (s := 1) (f := 0) (.inl h) (.inr rfl) hr

/-- **Without `unit`, no run raises the number of leaves** (equivalently, of
forks). -/
theorem nLeaves_le {ok : Atom → Bool} (h : ok .unit = false) {P : Prog} {x y : Tree}
    (hr : Run ok P x y) : nLeaves y ≤ nLeaves x := by
  simpa [nLeaves_eq_tWeight] using
    run_tWeight_le (l := 1) (s := 0) (f := 0) (.inr rfl) (.inl h) hr

/-- Without `stem`, no program maps `△` to `△△`. -/
theorem stem_necessary {ok : Atom → Bool} (h : ok .stem = false) (P : Prog) :
    ¬ Run ok P leaf (stem leaf) := fun hr => by
  have := nStems_le h hr; simp [nStems] at this

/-- Without `unit`, no program maps `△` to `(△, △)`. -/
theorem unit_necessary {ok : Atom → Bool} (h : ok .unit = false) (P : Prog) :
    ¬ Run ok P leaf (fork leaf leaf) := fun hr => by
  have := nLeaves_le h hr; simp [nLeaves] at this

theorem stem_sufficient : Run (· == .stem) (.atom .stem) leaf (stem leaf) := .stem _ rfl

theorem unit_sufficient : Run (· == .unit) (.atom .unit) leaf (fork leaf leaf) := .unit _ rfl

/-- A fragment that maps `△` to `△△` and `△` to `(△, △)` allows `stem` and
`unit`. -/
theorem stem_unit_necessary {ok : Atom → Bool} (h₁ : ∃ P, Run ok P leaf (stem leaf))
    (h₂ : ∃ P, Run ok P leaf (fork leaf leaf)) : ok .stem = true ∧ ok .unit = true := by
  obtain ⟨P, hP⟩ := h₁; obtain ⟨Q, hQ⟩ := h₂
  refine ⟨?_, ?_⟩
  · cases h : ok .stem
    · exact absurd hP (stem_necessary h P)
    · rfl
  · cases h : ok .unit
    · exact absurd hQ (unit_necessary h Q)
    · rfl

/-! ## Loops, without `eval` -/

/-- `P` has no `loop`. -/
def Prog.loopFree : Prog → Bool
  | .atom _ => true
  | .seq a b => a.loopFree && b.loopFree
  | .tri a b c => a.loopFree && b.loopFree && c.loopFree
  | .on a b => a.loopFree && b.loopFree
  | .loop _ _ => false

/-- The number of `stem` atoms in `P`. -/
def Prog.stemCount : Prog → Nat
  | .atom .stem => 1
  | .atom _ => 0
  | .seq a b => a.stemCount + b.stemCount
  | .tri a b c => a.stemCount + b.stemCount + c.stemCount
  | .on a b => a.stemCount + b.stemCount
  | .loop _ a => a.stemCount

/-- **Without `eval`, a loop-free program adds at most `P.stemCount` stems.** -/
theorem nStems_le_stemCount {ok : Atom → Bool} (he : ok .eval = false) :
    ∀ {P : Prog} {x y : Tree}, P.loopFree = true → Run ok P x y →
      nStems y ≤ nStems x + P.stemCount
  | _, _, _, _, .swap u v _ => by simp only [nStems]; omega
  | _, _, _, _, .assoc u v w _ => by simp only [nStems]; omega
  | _, _, _, _, .assocInv u v w _ => by simp only [nStems]; omega
  | _, _, _, _, .stem x _ => by simp [nStems, Prog.stemCount]
  | _, _, _, _, .stemInv x _ => by simp only [nStems]; omega
  | _, _, _, _, .unit x _ => by simp [nStems]
  | _, _, _, _, .unitInv x _ => by simp [nStems]
  | _, _, _, _, .eval h _ _ _ => by rw [he] at h; cases h
  | _, _, _, hl, .seq h₁ h₂ => by
      simp only [Prog.loopFree, Bool.and_eq_true] at hl
      have := nStems_le_stemCount he hl.1 h₁; have := nStems_le_stemCount he hl.2 h₂
      simp only [Prog.stemCount]; omega
  | _, _, _, hl, .triL h => by
      simp only [Prog.loopFree, Bool.and_eq_true] at hl
      have := nStems_le_stemCount he hl.1.1 h; simp only [Prog.stemCount]; omega
  | _, _, _, hl, .triS h => by
      simp only [Prog.loopFree, Bool.and_eq_true] at hl
      have := nStems_le_stemCount he hl.1.2 h; simp only [Prog.stemCount]; omega
  | _, _, _, hl, .triF h => by
      simp only [Prog.loopFree, Bool.and_eq_true] at hl
      have := nStems_le_stemCount he hl.2 h; simp only [Prog.stemCount]; omega
  | _, _, _, _, .onL => by simp [nStems]
  | _, _, _, hl, .onS h => by
      simp only [Prog.loopFree, Bool.and_eq_true] at hl
      have := nStems_le_stemCount he hl.1 h; simp only [nStems, Prog.stemCount]; omega
  | _, _, _, hl, .onF h₁ h₂ => by
      simp only [Prog.loopFree, Bool.and_eq_true] at hl
      have := nStems_le_stemCount he hl.1 h₁; have := nStems_le_stemCount he hl.2 h₂
      simp only [nStems, Prog.stemCount]; omega
  | _, _, _, hl, .loop _ _ => by simp [Prog.loopFree] at hl

/-- **Without `eval`, no loop-free program doubles numerals.** -/
theorem not_double_of_loopFree {ok : Atom → Bool} (he : ok .eval = false) {P : Prog}
    (hl : P.loopFree = true) : ¬ ∀ n, Run ok P (tag n) (tag (2 * n)) := fun h => by
  have := nStems_le_stemCount he hl (h (P.stemCount + 1))
  simp only [nStems_tag] at this; omega

/-! ### A loop that doubles

The loop runs on states `(T, (I, K))`. Its body removes the tag `T` (`dblUntag`,
which knows `T` from `K`: `△` when `K = △`, `dblMid` when `K` is a stem), moves
one stem out of `I` and two into `K` (`dblWork`), and puts a new tag in front
(`dblRetag`: the end tag `△△` when `I = △`, `dblMid` otherwise). `doubleP` runs
the loop from `(△, (△ⁿ⁺¹△, △))`, which ends at `(△△, (△, △²ⁿ⁺²△))`. -/

/-- Every atom except `eval`. -/
def okNoEval : Atom → Bool
  | .eval => false
  | _ => true

/-- The tag of the intermediate states of the doubling loop. -/
def dblMid : Tree := fork leaf leaf

def dblDelL : Prog := .on idP (.seq (.atom .swap) (.atom .unitInv))
def dblDelM : Prog :=
  .on idP (.seq (.atom .swap) (.seq (.on (.atom .unitInv) idP) (.atom .unitInv)))
/-- `(T, (I, K)) ↦ (I, K)`, where `T = △` if `K = △`, and `T = dblMid` if `K` is a
stem. -/
def dblUntag : Prog :=
  .seq (.atom .swap) (.seq (.on (.atom .swap) idP) (.seq (.atom .assoc)
    (.seq (.tri dblDelL dblDelM dblDelM) (.atom .swap))))
/-- `(△ⁱ⁺¹△, △ᵏ△) ↦ (△ⁱ△, △ᵏ⁺²△)`. -/
def dblWork : Prog := .on (.atom .stemInv) (.seq (.atom .stem) (.atom .stem))
def dblAddE : Prog := .on idP (.on (.atom .stem) idP)
def dblAddM : Prog := .on idP (.on (.atom .unit) idP)
/-- `(I, K) ↦ (T, (I, K))`, where `T = △△` (the end tag) if `I = △` and
`T = dblMid` if `I` is a stem. -/
def dblRetag : Prog :=
  .seq (.on idP (.atom .unit)) (.seq (.tri dblAddE dblAddM dblAddM) (.seq (.atom .assocInv)
    (.seq (.on (.atom .swap) idP) (.atom .assoc))))
def dblBody : Prog := .seq dblUntag (.seq dblWork dblRetag)
/-- `△ⁿ△ ↦ (△, (△ⁿ⁺¹△, △))`. -/
def dblPre : Prog := .seq (.atom .stem) (.seq (.atom .unit) (.seq (.atom .swap) (.atom .unit)))
/-- `(△△, (△, △ⁿ⁺²△)) ↦ △ⁿ△`. -/
def dblPost : Prog :=
  .seq (.on (.atom .stemInv) idP) (.seq (.atom .unitInv) (.seq (.atom .unitInv)
    (.seq (.atom .stemInv) (.atom .stemInv))))
/-- Doubling numerals: `△ⁿ△ ↦ △²ⁿ△`. -/
def doubleP : Prog := .seq dblPre (.seq (.loop false dblBody) dblPost)

section double
variable {ok : Atom → Bool} (hok : ∀ a, okNoEval a = true → ok a = true)
include hok

private theorem idR (t : Tree) : Run ok idP t t := run_idP (hok _ rfl) (hok _ rfl) t

theorem run_dblUntag_start (I : Tree) :
    Run ok dblUntag (fork leaf (fork I leaf)) (fork I leaf) :=
  .seq (.swap _ _ (hok _ rfl)) <| .seq (.onF (.swap _ _ (hok _ rfl)) (idR hok _)) <|
    .seq (.assoc _ _ _ (hok _ rfl)) <|
    .seq (.triL (.onF (idR hok _) (.seq (.swap _ _ (hok _ rfl)) (.unitInv _ (hok _ rfl)))))
      (.swap _ _ (hok _ rfl))

theorem run_dblUntag_mid (I K : Tree) :
    Run ok dblUntag (fork dblMid (fork I (stem K))) (fork I (stem K)) :=
  .seq (.swap _ _ (hok _ rfl)) <| .seq (.onF (.swap _ _ (hok _ rfl)) (idR hok _)) <|
    .seq (.assoc _ _ _ (hok _ rfl)) <|
    .seq (.triS (.onF (idR hok _) (.seq (.swap _ _ (hok _ rfl))
      (.seq (.onF (.unitInv _ (hok _ rfl)) (idR hok _)) (.unitInv _ (hok _ rfl))))))
      (.swap _ _ (hok _ rfl))

theorem run_dblWork (i k : Nat) :
    Run ok dblWork (fork (tag (i + 1)) (tag k)) (fork (tag i) (tag (k + 2))) :=
  .onF (.stemInv _ (hok _ rfl)) (.seq (.stem _ (hok _ rfl)) (.stem _ (hok _ rfl)))

theorem run_dblRetag_zero (K : Tree) :
    Run ok dblRetag (fork leaf K) (fork (stem leaf) (fork leaf K)) :=
  .seq (.onF (idR hok _) (.unit _ (hok _ rfl))) <|
    .seq (.triL (.onF (idR hok _) (.onF (.stem _ (hok _ rfl)) (idR hok _)))) <|
    .seq (.assocInv _ _ _ (hok _ rfl)) <|
    .seq (.onF (.swap _ _ (hok _ rfl)) (idR hok _)) (.assoc _ _ _ (hok _ rfl))

theorem run_dblRetag_succ (I K : Tree) :
    Run ok dblRetag (fork (stem I) K) (fork dblMid (fork (stem I) K)) :=
  .seq (.onF (idR hok _) (.unit _ (hok _ rfl))) <|
    .seq (.triS (.onF (idR hok _) (.onF (.unit _ (hok _ rfl)) (idR hok _)))) <|
    .seq (.assocInv _ _ _ (hok _ rfl)) <|
    .seq (.onF (.swap _ _ (hok _ rfl)) (idR hok _)) (.assoc _ _ _ (hok _ rfl))

theorem iter_dbl_mid (i k : Nat) :
    Iter ok false dblBody (fork dblMid (fork (tag (i + 1)) (tag (k + 1))))
      (fork (stem leaf) (fork leaf (tag (k + 3 + 2 * i)))) := by
  induction i generalizing k with
  | zero =>
    exact .done (.seq (run_dblUntag_mid hok _ _) (.seq (run_dblWork hok 0 (k + 1))
      (run_dblRetag_zero hok _))) rfl
  | succ i ih =>
    have h := ih (k + 2)
    rw [show k + 2 + 3 + 2 * i = k + 3 + 2 * (i + 1) by omega] at h
    exact .step (.seq (run_dblUntag_mid hok _ _) (.seq (run_dblWork hok (i + 1) (k + 1))
      (run_dblRetag_succ hok _ _))) (by simp [Tagged, endTag, dblMid])
      (by simp [Tagged, startTag, dblMid]) h

theorem iter_dbl_start (n : Nat) :
    Iter ok false dblBody (fork leaf (fork (tag (n + 1)) leaf))
      (fork (stem leaf) (fork leaf (tag (2 * n + 2)))) := by
  have h1 := run_dblUntag_start hok (tag (n + 1))
  cases n with
  | zero =>
    exact .done (.seq h1 (.seq (run_dblWork hok 0 0) (run_dblRetag_zero hok _))) rfl
  | succ m =>
    have h := iter_dbl_mid hok m 1
    rw [show 1 + 3 + 2 * m = 2 * (m + 1) + 2 by omega] at h
    exact .step (.seq h1 (.seq (run_dblWork hok (m + 1) 0) (run_dblRetag_succ hok _ _)))
      (by simp [Tagged, endTag, dblMid]) (by simp [Tagged, startTag, dblMid]) h

/-- **`doubleP` doubles every numeral**, in every fragment that allows all atoms
except possibly `eval`. -/
theorem run_doubleP (n : Nat) : Run ok doubleP (tag n) (tag (2 * n)) := by
  refine .seq (.seq (.stem _ (hok _ rfl)) (.seq (.unit _ (hok _ rfl))
    (.seq (.swap _ _ (hok _ rfl)) (.unit _ (hok _ rfl)))))
    (.seq (.loop rfl (iter_dbl_start hok n)) ?_)
  exact .seq (.onF (.stemInv _ (hok _ rfl)) (idR hok _)) <| .seq (.unitInv _ (hok _ rfl)) <|
    .seq (.unitInv _ (hok _ rfl)) <| .seq (.stemInv _ (hok _ rfl)) (.stemInv _ (hok _ rfl))

end double

/-- **Without `eval`, `loop` is necessary**: the eval-free fragment doubles
numerals, and no loop-free program of any eval-free fragment does. -/
theorem loop_necessary :
    (∀ n, Run okNoEval doubleP (tag n) (tag (2 * n))) ∧
    ∀ ok : Atom → Bool, ok .eval = false → ∀ P : Prog, P.loopFree = true →
      ¬ ∀ n, Run ok P (tag n) (tag (2 * n)) :=
  ⟨run_doubleP (fun _ h => h), fun _ he _ hl => not_double_of_loopFree he hl⟩

/-! ### With `eval`, loops come back

`pushConst C` puts a constant tree in front of its input and `popConst C`
removes it; both are loop-free. `evalDouble` puts the code of `doubleP` in front
of a numeral, evaluates it, and removes the code of `doubleP.rev`. -/

/-- `x ↦ (C, x)`. -/
def pushConst : Tree → Prog
  | leaf => .atom .unit
  | stem c => .seq (pushConst c) (.on (.atom .stem) idP)
  | fork c d => .seq (pushConst d) (.seq (pushConst c) (.atom .assocInv))

/-- `(C, x) ↦ x`. -/
def popConst : Tree → Prog
  | leaf => .atom .unitInv
  | stem c => .seq (.on (.atom .stemInv) idP) (popConst c)
  | fork c d => .seq (.atom .assoc) (.seq (popConst c) (popConst d))

theorem pushConst_loopFree (C : Tree) : (pushConst C).loopFree = true := by
  induction C <;> simp [pushConst, idP, Prog.loopFree, *]

theorem popConst_loopFree (C : Tree) : (popConst C).loopFree = true := by
  induction C <;> simp [popConst, idP, Prog.loopFree, *]

theorem run_pushConst {ok : Atom → Bool} (hok : ∀ a, okNoEval a = true → ok a = true)
    (C x : Tree) : Run ok (pushConst C) x (fork C x) := by
  induction C generalizing x with
  | leaf => exact .unit _ (hok _ rfl)
  | stem c ih => exact .seq (ih x) (.onF (.stem _ (hok _ rfl)) (run_idP (hok _ rfl) (hok _ rfl) _))
  | fork c d ihc ihd => exact .seq (ihd x) (.seq (ihc _) (.assocInv _ _ _ (hok _ rfl)))

theorem run_popConst {ok : Atom → Bool} (hok : ∀ a, okNoEval a = true → ok a = true)
    (C x : Tree) : Run ok (popConst C) (fork C x) x := by
  induction C generalizing x with
  | leaf => exact .unitInv _ (hok _ rfl)
  | stem c ih =>
    exact .seq (.onF (.stemInv _ (hok _ rfl)) (run_idP (hok _ rfl) (hok _ rfl) _)) (ih x)
  | fork c d ihc ihd => exact .seq (.assoc _ _ _ (hok _ rfl)) (.seq (ihc _) (ihd x))

/-- Doubling without `loop`, through `eval`. -/
def evalDouble : Prog :=
  .seq (pushConst (code doubleP)) (.seq (.atom .eval) (popConst (code doubleP.rev)))

theorem evalDouble_loopFree : evalDouble.loopFree = true := by
  simp [evalDouble, Prog.loopFree, pushConst_loopFree, popConst_loopFree]

/-- **With `eval`, `loop` is not necessary**: the loop-free program `evalDouble`
doubles every numeral when all atoms are allowed. So `nStems_le_stemCount`
fails without its `eval` premise. -/
theorem run_evalDouble (n : Nat) : Run all evalDouble (tag n) (tag (2 * n)) :=
  .seq (run_pushConst (fun _ _ => rfl) _ _) <|
    .seq (.eval rfl (decode_code doubleP) rfl (run_doubleP (fun _ _ => rfl) n))
      (run_popConst (fun _ _ => rfl) _ _)

/-! ## Rearrangement: `swap` -/

/-- `SpineRel x x'`: `x` and `x'` agree except at the bottom of the right spine,
where one may end in `△` while the other continues with a stem. In particular
related forks have the same left part. -/
inductive SpineRel : Tree → Tree → Prop where
  | leaf : SpineRel leaf leaf
  | stem {a b : Tree} : SpineRel a b → SpineRel (stem a) (stem b)
  | fork (a : Tree) {b b' : Tree} : SpineRel b b' → SpineRel (fork a b) (fork a b')
  | leafStem (z : Tree) : SpineRel leaf (stem z)
  | stemLeaf (z : Tree) : SpineRel (stem z) leaf

theorem SpineRel.tagged {x x' : Tree} (h : SpineRel x x') (t : Tree) :
    Tagged t x ↔ Tagged t x' := by
  cases h <;> exact Iff.rfl

theorem SpineRel.of_tag (j j' : Nat) : SpineRel (tag j) (tag j') := by
  induction j generalizing j' with
  | zero => cases j' with
    | zero => exact .leaf
    | succ j' => exact .leafStem _
  | succ j ih => cases j' with
    | zero => exact .stemLeaf _
    | succ j' => exact .stem (ih j')

mutual
/-- **Without `swap`, related inputs give related outputs.** This holds with
every other atom, `assoc`, `assocInv` and `eval` included. -/
theorem run_spineRel {ok : Atom → Bool} (hs : ok .swap = false) :
    ∀ {P : Prog} {x y x' y' : Tree}, Run ok P x y → Run ok P x' y' →
      SpineRel x x' → SpineRel y y'
  | _, _, _, _, _, .swap _ _ h, _, _ => by rw [hs] at h; cases h
  | _, _, _, _, _, .assoc .., h', hR => by
      cases hR with | fork _ hR => cases h'; exact .fork _ (.fork _ hR)
  | _, _, _, _, _, .assocInv .., h', hR => by
      cases hR with
      | fork _ hR => cases hR with | fork _ hR => cases h'; exact .fork _ hR
  | _, _, _, _, _, .stem .., h', hR => by cases h'; exact .stem hR
  | _, _, _, _, _, .stemInv .., h', hR => by
      cases hR with
      | stem hR => cases h'; exact hR
      | stemLeaf => cases h'
  | _, _, _, _, _, .unit .., h', hR => by cases h'; exact .fork _ hR
  | _, _, _, _, _, .unitInv .., h', hR => by
      cases hR with | fork _ hR => cases h'; exact hR
  | _, _, _, _, _, .eval _ hd _ hr, h', hR => by
      cases hR with
      | fork _ hR =>
        cases h' with
        | eval _ hd' _ hr' =>
          rw [hd] at hd'; cases hd'; exact .fork _ (run_spineRel hs hr hr' hR)
  | _, _, _, _, _, .seq h₁ h₂, h', hR => by
      cases h' with
      | seq h₁' h₂' => exact run_spineRel hs h₂ h₂' (run_spineRel hs h₁ h₁' hR)
  | _, _, _, _, _, .triL h, h', hR => by
      cases hR with
      | fork _ hR => cases h' with | triL h' => exact run_spineRel hs h h' (.fork _ hR)
  | _, _, _, _, _, .triS h, h', hR => by
      cases hR with
      | fork _ hR => cases h' with | triS h' => exact run_spineRel hs h h' (.fork _ hR)
  | _, _, _, _, _, .triF h, h', hR => by
      cases hR with
      | fork _ hR => cases h' with | triF h' => exact run_spineRel hs h h' (.fork _ hR)
  | _, _, _, _, _, .onL, h', hR => by
      cases hR with
      | leaf => cases h'; exact .leaf
      | leafStem => cases h'; exact .leafStem _
  | _, _, _, _, _, .onS h, h', hR => by
      cases hR with
      | stem hR => cases h' with | onS h' => exact .stem (run_spineRel hs h h' hR)
      | stemLeaf => cases h'; exact .stemLeaf _
  | _, _, _, _, _, .onF h₁ h₂, h', hR => by
      cases hR with
      | fork _ hR =>
        cases h' with
        | onF h₁' h₂' => rw [Run.det h₁ h₁']; exact .fork _ (run_spineRel hs h₂ h₂' hR)
  | _, _, _, _, _, .loop _ hi, h', hR => by
      cases h' with | loop _ hi' => exact iter_spineRel hs hi hi' hR

theorem iter_spineRel {ok : Atom → Bool} (hs : ok .swap = false) :
    ∀ {d : Bool} {a : Prog} {x z x' z' : Tree}, Iter ok d a x z → Iter ok d a x' z' →
      SpineRel x x' → SpineRel z z'
  | _, _, _, _, _, _, .done h _, .done h' _, hR => run_spineRel hs h h' hR
  | _, _, _, _, _, _, .done h ht, .step h' hn _ _, hR =>
      absurd (((run_spineRel hs h h' hR).tagged _).mp ht) hn
  | _, _, _, _, _, _, .step h hn _ _, .done h' ht, hR =>
      absurd (((run_spineRel hs h h' hR).tagged _).mpr ht) hn
  | _, _, _, _, _, _, .step h _ _ hi, .step h' _ _ hi', hR =>
      iter_spineRel hs hi hi' (run_spineRel hs h h' hR)
end

/-- **Without `swap`, no program swaps the parts of a fork**, not even on the two
inputs `(△, △)` and `(△, △△)`. -/
theorem swap_necessary {ok : Atom → Bool} (hs : ok .swap = false) (P : Prog) :
    ¬ (Run ok P (fork leaf leaf) (fork leaf leaf) ∧
      Run ok P (fork leaf (stem leaf)) (fork (stem leaf) leaf)) := fun ⟨h, h'⟩ => by
  have := run_spineRel hs h h' (.fork _ (.leafStem _))
  cases this

/-- Without `swap`, no program swaps pairs of numerals. -/
theorem swap_necessary_numerals {ok : Atom → Bool} (hs : ok .swap = false) (P : Prog) :
    ¬ ∀ i j, Run ok P (fork (tag i) (tag j)) (fork (tag j) (tag i)) := fun h =>
  swap_necessary hs P ⟨h 0 0, h 0 1⟩

theorem swap_sufficient (u v : Tree) : Run (· == .swap) (.atom .swap) (fork u v) (fork v u) :=
  .swap _ _ rfl

/-- **Summary.** A fragment that maps `△ ↦ △△` and `△ ↦ (△, △)` and swaps the
parts of `(△, △)` and `(△, △△)` allows `stem`, `unit` and `swap`. Separately, an
eval-free language that doubles all numerals must admit programs containing
`loop` (`loop_necessary`). -/
theorem necessary_summary {ok : Atom → Bool} (h₁ : ∃ P, Run ok P leaf (stem leaf))
    (h₂ : ∃ P, Run ok P leaf (fork leaf leaf))
    (h₃ : ∃ P, Run ok P (fork leaf leaf) (fork leaf leaf) ∧
      Run ok P (fork leaf (stem leaf)) (fork (stem leaf) leaf)) :
    ok .stem = true ∧ ok .unit = true ∧ ok .swap = true := by
  obtain ⟨hs, hu⟩ := stem_unit_necessary h₁ h₂
  refine ⟨hs, hu, ?_⟩
  obtain ⟨P, hP⟩ := h₃
  cases h : ok .swap
  · exact absurd hP (swap_necessary h P)
  · rfl

end RevCore
end TreeCalculus

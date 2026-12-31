/-
# The two-way tree calculus: the inverse atoms and `assoc`

`RevNecessary` shows that `stem`, `unit` and `swap` cannot be dropped and leaves
two questions open: whether the inverse atoms `stemInv`, `unitInv` are needed
when their partners are present, and whether `assoc`, `assocInv` are needed at
all. Both are answered here, the second for fragments without `eval`.

**The inverse atoms.** `run_tWeight_le` read the other way round: without
`stemInv` (or if stems weigh nothing) and without `unitInv` (or if leaves and
forks weigh nothing), no run lowers a weighted count (`inv_run_tWeight_ge`).
`eval` is covered for the same reason as before: the code of `P.rev` has the same
counts as the code of `P`. So without `stemInv` no run lowers the number of
stems, and `△△ ↦ △` is impossible even with `stem` (`inv_stemInv_necessary`);
without `unitInv` no run lowers the number of leaves, and `(△, △) ↦ △` is
impossible even with `unit` (`inv_unitInv_necessary`). A fragment that grows and
shrinks trees allows all four atoms (`inv_summary`); a fragment closed under
inverses only has to grow them (`inv_summary_closed`).

**`assoc`.** With `swap`, each of `assoc`, `assocInv` is a program in the other
(`ascOfInv`, `ascInvOfAssoc`; these witnesses also use `stem` and `stemInv`
through `idP`, though `swap; assocInv; swap; assocInv; swap` needs neither), so
the question is about dropping both. Without
`assoc`, `assocInv` and `eval`, no program computes `((u, v), w) ↦ (u, (v, w))`
on all trees, loops included (`asc_necessary`). The invariant is `AscRel n`. A
*block* of level `n + 1` is a pair of forks `(a, b)`, `(a', b')` with `a ≠ a'`,
`b ≠ b'` and parts related at level `n`; at level `0` any two trees are related;
outside blocks the relation is a congruence and keeps its level. Every run of a
program `P` of such a fragment maps related inputs to related outputs at each
level `n ≥ P.ascOn + 2`, where `P.ascOn` counts the `on` nodes of `P`
(`asc_run_rel`). A program reaches below the root only through `on`, so it looks
at most `P.ascOn` levels into a block, and a loop runs its body in one place, so
it reaches no deeper. And the only atom that removes a fork, `unitInv`, needs a
leaf on its left; above level `0` a tree related to `△` is `△` (`AscRel.eq_small`),
so a block never loses its fork. Re-association breaks the invariant: the complete
binary trees of height `k + 2` with `△` and with `△△` at the bottom are related
at level `k + 2` (`asc_full_rel`), and their re-associations are not, since
they begin with the complete trees of height `k`, which are not related at level
`k + 1` (`asc_full_not`). Taking `k = P.ascOn` gives `asc_necessary_full`.

The invariant is not a statement that loops are weak without `assoc`. `ascDouble`
doubles every numeral in the fragment without `assoc`, `assocInv` and `eval`
(`asc_double_iff`), so the doubling half of `loop_necessary` needs no `assoc`.
What `asc_necessary` uses is the shape of the data: a fork whose two parts both
carry information that the program cannot see in full.

So an eval-free fragment that computes every computable partial injection on
trees, as `RevTape` argues the eval-free fragment does (granting the cited
completeness of reversible Turing machines and the transport step), must allow
`assoc` or `assocInv`: `assoc` is such an injection. The simulator's use of them
is not an artefact of the construction.

* `inv_run_tWeight_ge`            **without `stemInv` (or `s = 0`) and without `unitInv`
                                  (or `l + f = 0`), runs never lower the weight**
* `inv_nStems_ge`, `inv_nLeaves_ge`, `inv_nStems_eq`, `inv_nLeaves_eq`
                                  stems never shrink without `stemInv`, leaves never
                                  shrink without `unitInv`; with neither partner, the
                                  counts are invariant
* `inv_stemInv_necessary`, `inv_unitInv_necessary`   **`△△ ↦ △` needs `stemInv`,
                                  `(△, △) ↦ △` needs `unitInv`, even with `stem`, `unit`**
* `inv_summary`, `inv_summary_closed`   a fragment that grows and shrinks trees (or,
                                  if closed under inverses, grows them) allows all four
* `ascOfInv`, `ascInvOfAssoc`, `asc_ofInv_iff`, `asc_run_invOfAssoc`   with `swap`,
                                  either member of the pair gives the other
* `Prog.ascOn`, `AscRel`, `asc_run_rel`   **without `assoc`, `assocInv`, `eval`: related
                                  inputs give related outputs at levels `≥ P.ascOn + 2`**
* `ascFull`, `asc_full_rel`, `asc_full_not`   complete binary trees: related at their
                                  height and not above
* `asc_necessary_full`            **no such `P` re-associates both complete trees of
                                  height `P.ascOn + 2`**
* `asc_necessary`, `asc_necessary_summary`, `asc_necessary_ascOk`   **`assoc` on all trees
                                  needs `assoc` or `assocInv` in eval-free fragments**
* `ascLeafP`, `asc_run_leafP`     `((△, v), w) ↦ (△, (v, w))` needs neither
* `ascOk`, `ascDouble`, `asc_double_iff`   **loops without `assoc`: doubling numerals
                                  in the fragment of every atom except `assoc`,
                                  `assocInv`, `eval`**

**Not proved here.** Whether `assoc` is needed when `eval` is allowed. `eval`
runs a program read off the data, whose depth `P.ascOn` does not bound, so
`asc_run_rel` has no `eval` case; a program might build a deep program and run it.
Whether a fragment without `assoc` and `assocInv` re-associates numerals,
`((△ⁱ△, △ʲ△), △ᵏ△) ↦ (△ⁱ△, (△ʲ△, △ᵏ△))`: numerals contain no blocks, and a
program can read a numeral in full, so `AscRel` says nothing there. The case
`i = 0` is `ascLeafP`. Anything about which functions the assoc-free fragment
computes beyond `ascDouble`.
-/
import TreeCalculus.RevTape

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## The inverse atoms: conservation in the other direction -/

mutual
/-- **Conservation, downwards.** If `stemInv` is not allowed (or stems weigh
nothing) and `unitInv` is not allowed (or leaves and forks weigh nothing), no run
lowers the weight. -/
theorem inv_run_tWeight_ge {ok : Atom → Bool} {l s f : Nat}
    (hs : ok .stemInv = false ∨ s = 0) (hu : ok .unitInv = false ∨ l + f = 0) :
    ∀ {P : Prog} {x y : Tree}, Run ok P x y → tWeight l s f x ≤ tWeight l s f y
  | _, _, _, .swap u v _ => by simp only [tWeight]; omega
  | _, _, _, .assoc u v w _ => by simp only [tWeight]; omega
  | _, _, _, .assocInv u v w _ => by simp only [tWeight]; omega
  | _, _, _, .stem x _ => by simp only [tWeight]; omega
  | _, _, _, .stemInv x h => by
      simp only [tWeight]; rcases hs with hs | hs
      · rw [h] at hs; cases hs
      · omega
  | _, _, _, .unit x _ => by simp only [tWeight]; omega
  | _, _, _, .unitInv x h => by
      simp only [tWeight]; rcases hu with hu | hu
      · rw [h] at hu; cases hu
      · omega
  | _, _, _, .eval _ hd _ hr => by
      have := inv_run_tWeight_ge hs hu hr
      simp only [tWeight, tWeight_code_rev, code_decode hd]; omega
  | _, _, _, .seq h₁ h₂ =>
      Nat.le_trans (inv_run_tWeight_ge hs hu h₁) (inv_run_tWeight_ge hs hu h₂)
  | _, _, _, .triL h => inv_run_tWeight_ge hs hu h
  | _, _, _, .triS h => inv_run_tWeight_ge hs hu h
  | _, _, _, .triF h => inv_run_tWeight_ge hs hu h
  | _, _, _, .onL => Nat.le_refl _
  | _, _, _, .onS h => by have := inv_run_tWeight_ge hs hu h; simp only [tWeight]; omega
  | _, _, _, .onF h₁ h₂ => by
      have := inv_run_tWeight_ge hs hu h₁; have := inv_run_tWeight_ge hs hu h₂
      simp only [tWeight]; omega
  | _, _, _, .loop _ hi => inv_iter_tWeight_ge hs hu hi

theorem inv_iter_tWeight_ge {ok : Atom → Bool} {l s f : Nat}
    (hs : ok .stemInv = false ∨ s = 0) (hu : ok .unitInv = false ∨ l + f = 0) :
    ∀ {d : Bool} {a : Prog} {x z : Tree}, Iter ok d a x z → tWeight l s f x ≤ tWeight l s f z
  | _, _, _, _, .done h _ => inv_run_tWeight_ge hs hu h
  | _, _, _, _, .step h _ _ hi =>
      Nat.le_trans (inv_run_tWeight_ge hs hu h) (inv_iter_tWeight_ge hs hu hi)
end

/-- **Without `stemInv`, no run lowers the number of stems** (whatever else is
allowed, `stem`, `eval` and `loop` included). -/
theorem inv_nStems_ge {ok : Atom → Bool} (h : ok .stemInv = false) {P : Prog} {x y : Tree}
    (hr : Run ok P x y) : nStems x ≤ nStems y := by
  simpa [nStems_eq_tWeight] using
    inv_run_tWeight_ge (l := 0) (s := 1) (f := 0) (.inl h) (.inr rfl) hr

/-- **Without `unitInv`, no run lowers the number of leaves** (equivalently, of
forks). -/
theorem inv_nLeaves_ge {ok : Atom → Bool} (h : ok .unitInv = false) {P : Prog} {x y : Tree}
    (hr : Run ok P x y) : nLeaves x ≤ nLeaves y := by
  simpa [nLeaves_eq_tWeight] using
    inv_run_tWeight_ge (l := 1) (s := 0) (f := 0) (.inr rfl) (.inl h) hr

/-- Without `stem` and `stemInv`, every run keeps the number of stems. -/
theorem inv_nStems_eq {ok : Atom → Bool} (h₁ : ok .stem = false) (h₂ : ok .stemInv = false)
    {P : Prog} {x y : Tree} (hr : Run ok P x y) : nStems y = nStems x :=
  Nat.le_antisymm (nStems_le h₁ hr) (inv_nStems_ge h₂ hr)

/-- Without `unit` and `unitInv`, every run keeps the number of leaves. -/
theorem inv_nLeaves_eq {ok : Atom → Bool} (h₁ : ok .unit = false) (h₂ : ok .unitInv = false)
    {P : Prog} {x y : Tree} (hr : Run ok P x y) : nLeaves y = nLeaves x :=
  Nat.le_antisymm (nLeaves_le h₁ hr) (inv_nLeaves_ge h₂ hr)

/-- Without `stemInv`, no program maps `△△` to `△`, even with `stem`. -/
theorem inv_stemInv_necessary {ok : Atom → Bool} (h : ok .stemInv = false) (P : Prog) :
    ¬ Run ok P (stem leaf) leaf := fun hr => by
  have := inv_nStems_ge h hr; simp [nStems] at this

/-- Without `unitInv`, no program maps `(△, △)` to `△`, even with `unit`. -/
theorem inv_unitInv_necessary {ok : Atom → Bool} (h : ok .unitInv = false) (P : Prog) :
    ¬ Run ok P (fork leaf leaf) leaf := fun hr => by
  have := inv_nLeaves_ge h hr; simp [nLeaves] at this

theorem inv_stemInv_sufficient : Run (· == .stemInv) (.atom .stemInv) (stem leaf) leaf :=
  .stemInv _ rfl

theorem inv_unitInv_sufficient : Run (· == .unitInv) (.atom .unitInv) (fork leaf leaf) leaf :=
  .unitInv _ rfl

/-- **Summary.** A fragment that grows (`△ ↦ △△`, `△ ↦ (△, △)`) and shrinks
(`△△ ↦ △`, `(△, △) ↦ △`) trees allows all four of `stem`, `stemInv`, `unit`,
`unitInv`. -/
theorem inv_summary {ok : Atom → Bool}
    (h₁ : ∃ P, Run ok P leaf (stem leaf)) (h₂ : ∃ P, Run ok P leaf (fork leaf leaf))
    (h₃ : ∃ P, Run ok P (stem leaf) leaf) (h₄ : ∃ P, Run ok P (fork leaf leaf) leaf) :
    ok .stem = true ∧ ok .stemInv = true ∧ ok .unit = true ∧ ok .unitInv = true := by
  obtain ⟨hs, hu⟩ := stem_unit_necessary h₁ h₂
  obtain ⟨P, hP⟩ := h₃; obtain ⟨Q, hQ⟩ := h₄
  refine ⟨hs, ?_, hu, ?_⟩
  · cases h : ok .stemInv
    · exact absurd hP (inv_stemInv_necessary h P)
    · rfl
  · cases h : ok .unitInv
    · exact absurd hQ (inv_unitInv_necessary h Q)
    · rfl

/-- In a fragment closed under inverses, growing trees is enough: it then allows
all four atoms. -/
theorem inv_summary_closed {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a)
    (h₁ : ∃ P, Run ok P leaf (stem leaf)) (h₂ : ∃ P, Run ok P leaf (fork leaf leaf)) :
    ok .stem = true ∧ ok .stemInv = true ∧ ok .unit = true ∧ ok .unitInv = true := by
  obtain ⟨hs, hu⟩ := stem_unit_necessary h₁ h₂
  have e₁ := hok .stem; have e₂ := hok .unit
  simp only [Atom.rev] at e₁ e₂
  exact ⟨hs, e₁.trans hs, hu, e₂.trans hu⟩

/-! ## `assoc`: the invariant -/

/-- The number of `on` nodes of `P`, a bound on how deep below the root a run of
`P` can act when `P` has no `eval`. -/
def Prog.ascOn : Prog → Nat
  | .atom _ => 0
  | .seq a b => a.ascOn + b.ascOn
  | .tri a b c => a.ascOn + b.ascOn + c.ascOn
  | .on a b => a.ascOn + b.ascOn + 1
  | .loop _ a => a.ascOn

/-- `AscRel n x x'`: `x` and `x'` agree except inside *blocks*. A block of level
`n + 1` is a pair of forks `(a, b)`, `(a', b')` whose parts differ on both sides,
`a ≠ a'` and `b ≠ b'`, and are related at level `n`; at level `0` anything is
related. Outside blocks the relation is a congruence and keeps its level. -/
inductive AscRel : Nat → Tree → Tree → Prop where
  | refl (n : Nat) (x : Tree) : AscRel n x x
  | cstem {n : Nat} {a a' : Tree} : AscRel n a a' → AscRel n (stem a) (stem a')
  | cfork {n : Nat} {a a' b b' : Tree} : AscRel n a a' → AscRel n b b' →
      AscRel n (fork a b) (fork a' b')
  | blk {n : Nat} {a a' b b' : Tree} : AscRel n a a' → AscRel n b b' → a ≠ a' → b ≠ b' →
      AscRel (n + 1) (fork a b) (fork a' b')
  | any (x x' : Tree) : AscRel 0 x x'

/-- The top constructor of a tree. -/
def ascShape : Tree → Nat
  | leaf => 0
  | stem _ => 1
  | fork _ _ => 2

theorem AscRel.symm {n : Nat} {x x' : Tree} (h : AscRel n x x') : AscRel n x' x := by
  induction h with
  | refl => exact .refl _ _
  | cstem _ ih => exact .cstem ih
  | cfork _ _ ih₁ ih₂ => exact .cfork ih₁ ih₂
  | blk _ _ e₁ e₂ ih₁ ih₂ => exact .blk ih₁ ih₂ (Ne.symm e₁) (Ne.symm e₂)
  | any => exact .any _ _

/-- Lowering the level. -/
theorem AscRel.pred {k : Nat} {x x' : Tree} (h : AscRel k x x') : AscRel (k - 1) x x' := by
  induction h with
  | refl => exact .refl _ _
  | cstem _ ih => exact .cstem ih
  | cfork _ _ ih₁ ih₂ => exact .cfork ih₁ ih₂
  | @blk m _ _ _ _ _ _ e₁ e₂ ih₁ ih₂ =>
    cases m with
    | zero => exact .any _ _
    | succ m => exact .blk ih₁ ih₂ e₁ e₂
  | any => exact .any _ _

/-- Above level `0`, related trees have the same top constructor. -/
theorem AscRel.shape {n : Nat} {x x' : Tree} (h : AscRel n x x') (hn : 1 ≤ n) :
    ascShape x = ascShape x' := by
  cases h with
  | refl | cstem | cfork | blk => rfl
  | any => omega

/-- Above level `1`, related forks have left parts with the same top
constructor. -/
theorem AscRel.lshape {n : Nat} {l r l' r' : Tree} (h : AscRel n (Tree.fork l r) (Tree.fork l' r'))
    (hn : 2 ≤ n) : ascShape l = ascShape l' := by
  cases h with
  | refl => rfl
  | cfork h₁ _ => exact h₁.shape (by omega)
  | blk h₁ _ _ _ => exact h₁.shape (by omega)
  | any => omega

theorem AscRel.leaf_left {n : Nat} {y : Tree} (h : AscRel n leaf y) (hn : 1 ≤ n) : y = leaf := by
  cases h with
  | refl => rfl
  | any => omega

theorem AscRel.stem_inv {n : Nat} {a a' : Tree} (h : AscRel n (Tree.stem a) (Tree.stem a')) (hn : 1 ≤ n) :
    AscRel n a a' := by
  cases h with
  | refl => exact .refl _ _
  | cstem h => exact h
  | any => omega

/-- Above level `0`, a tree related to `△` or `△△` is equal to it. -/
theorem AscRel.eq_small {n : Nat} {x x' : Tree} (h : AscRel n x x') (hn : 1 ≤ n)
    (hx : x = leaf ∨ x = Tree.stem leaf) : x' = x := by
  rcases hx with rfl | rfl
  · exact h.leaf_left hn
  · have hs := h.shape hn
    cases x' with
    | leaf => simp [ascShape] at hs
    | fork => simp [ascShape] at hs
    | stem b => rw [(h.stem_inv hn).leaf_left hn]

theorem AscRel.tagged {n : Nat} {x x' : Tree} (h : AscRel n x x') (hn : 2 ≤ n) {t : Tree}
    (ht : t = leaf ∨ t = Tree.stem leaf) (hx : Tagged t x) : Tagged t x' := by
  cases h with
  | refl => exact hx
  | cstem => exact hx.elim
  | cfork h₁ _ =>
    simp only [Tagged] at hx ⊢; subst hx; exact h₁.eq_small (by omega) ht
  | blk h₁ _ _ _ =>
    simp only [Tagged] at hx ⊢; subst hx; exact h₁.eq_small (by omega) ht
  | any => omega

theorem AscRel.tagged_iff {n : Nat} {x x' : Tree} (h : AscRel n x x') (hn : 2 ≤ n)
    {t : Tree} (ht : t = leaf ∨ t = Tree.stem leaf) : Tagged t x ↔ Tagged t x' :=
  ⟨h.tagged hn ht, h.symm.tagged hn ht⟩

theorem asc_startTag (d : Bool) : startTag d = leaf ∨ startTag d = stem leaf := by
  cases d <;> simp [startTag]

theorem asc_endTag (d : Bool) : endTag d = leaf ∨ endTag d = stem leaf := by
  cases d <;> simp [endTag]

/-- Inversion at a pair of forks. -/
theorem AscRel.fork_inv {n : Nat} {a b a' b' : Tree} (h : AscRel n (Tree.fork a b) (Tree.fork a' b')) :
    (a = a' ∧ b = b') ∨ (AscRel n a a' ∧ AscRel n b b') ∨
      (∃ m, n = m + 1 ∧ AscRel m a a' ∧ AscRel m b b' ∧ a ≠ a' ∧ b ≠ b') ∨ n = 0 := by
  cases h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | cfork h₁ h₂ => exact .inr (.inl ⟨h₁, h₂⟩)
  | blk h₁ h₂ e₁ e₂ => exact .inr (.inr (.inl ⟨_, rfl, h₁, h₂, e₁, e₂⟩))
  | any => exact .inr (.inr (.inr rfl))

mutual
/-- **Without `assoc`, `assocInv` and `eval`, related inputs give related
outputs**, at every level `n ≥ P.ascOn + 2`. A run acts at most `P.ascOn` levels
below the root, and it never removes a fork both of whose parts differ: removing a
fork (`unitInv`) needs a leaf on one side, and a related tree is a leaf only where
both are. So the differences stay inside their blocks, and the blocks stay
blocks. -/
theorem asc_run_rel {ok : Atom → Bool} (hA : ok .assoc = false) (hA' : ok .assocInv = false)
    (hE : ok .eval = false) :
    ∀ {P : Prog} {x y x' y' : Tree} {n : Nat}, Run ok P x y → Run ok P x' y' →
      P.ascOn + 2 ≤ n → AscRel n x x' → AscRel n y y'
  | _, _, _, _, _, _, .swap _ _ _, h', _, hR => by
      cases h' with
      | swap =>
        cases hR with
        | refl => exact .refl _ _
        | cfork h₁ h₂ => exact .cfork h₂ h₁
        | blk h₁ h₂ e₁ e₂ => exact .blk h₂ h₁ e₂ e₁
        | any => exact .any _ _
  | _, _, _, _, _, _, .assoc _ _ _ h, _, _, _ => by rw [hA] at h; cases h
  | _, _, _, _, _, _, .assocInv _ _ _ h, _, _, _ => by rw [hA'] at h; cases h
  | _, _, _, _, _, _, .stem _ _, h', _, hR => by cases h'; exact .cstem hR
  | _, _, _, _, _, _, .stemInv _ _, h', hn, hR => by
      cases h'; exact hR.stem_inv (by omega)
  | _, _, _, _, _, _, .unit _ _, h', _, hR => by cases h'; exact .cfork (.refl _ _) hR
  | _, _, _, _, _, _, .unitInv _ _, h', _, hR => by
      cases h' with
      | unitInv =>
        cases hR with
        | refl => exact .refl _ _
        | cfork _ h => exact h
        | blk _ _ e _ => exact absurd rfl e
        | any => exact .any _ _
  | _, _, _, _, _, _, .eval h _ _ _, _, _, _ => by rw [hE] at h; cases h
  | _, _, _, _, _, _, .seq h₁ h₂, h', hn, hR => by
      cases h' with
      | seq h₁' h₂' =>
        simp only [Prog.ascOn] at hn
        exact asc_run_rel hA hA' hE h₂ h₂' (by omega)
          (asc_run_rel hA hA' hE h₁ h₁' (by omega) hR)
  | _, _, _, _, _, _, .triL h, h', hn, hR => by
      simp only [Prog.ascOn] at hn
      cases h' with
      | triL h' => exact asc_run_rel hA hA' hE h h' (by omega) hR
      | triS _ => have := hR.lshape (by omega); simp [ascShape] at this
      | triF _ => have := hR.lshape (by omega); simp [ascShape] at this
  | _, _, _, _, _, _, .triS h, h', hn, hR => by
      simp only [Prog.ascOn] at hn
      cases h' with
      | triL _ => have := hR.lshape (by omega); simp [ascShape] at this
      | triS h' => exact asc_run_rel hA hA' hE h h' (by omega) hR
      | triF _ => have := hR.lshape (by omega); simp [ascShape] at this
  | _, _, _, _, _, _, .triF h, h', hn, hR => by
      simp only [Prog.ascOn] at hn
      cases h' with
      | triL _ => have := hR.lshape (by omega); simp [ascShape] at this
      | triS _ => have := hR.lshape (by omega); simp [ascShape] at this
      | triF h' => exact asc_run_rel hA hA' hE h h' (by omega) hR
  | _, _, _, _, _, _, .onL, h', hn, hR => by
      cases h' with
      | onL => exact .refl _ _
      | onS _ => have := hR.shape (by omega); simp [ascShape] at this
      | onF _ _ => have := hR.shape (by omega); simp [ascShape] at this
  | _, _, _, _, _, _, .onS h, h', hn, hR => by
      simp only [Prog.ascOn] at hn
      cases h' with
      | onL => have := hR.shape (by omega); simp [ascShape] at this
      | onS h' => exact .cstem (asc_run_rel hA hA' hE h h' (by omega) (hR.stem_inv (by omega)))
      | onF _ _ => have := hR.shape (by omega); simp [ascShape] at this
  | _, _, _, _, _, _, .onF h₁ h₂, h', hn, hR => by
      simp only [Prog.ascOn] at hn
      cases h' with
      | onL => have := hR.shape (by omega); simp [ascShape] at this
      | onS _ => have := hR.shape (by omega); simp [ascShape] at this
      | onF h₁' h₂' =>
        cases hR with
        | refl => rw [Run.det h₁ h₁', Run.det h₂ h₂']; exact .refl _ _
        | cfork r₁ r₂ =>
          exact .cfork (asc_run_rel hA hA' hE h₁ h₁' (by omega) r₁)
            (asc_run_rel hA hA' hE h₂ h₂' (by omega) r₂)
        | blk r₁ r₂ e₁ e₂ =>
          exact .blk (asc_run_rel hA hA' hE h₁ h₁' (by omega) r₁)
            (asc_run_rel hA hA' hE h₂ h₂' (by omega) r₂)
            (fun e => e₁ (Run.inj h₁ (by rw [e]; exact h₁')))
            (fun e => e₂ (Run.inj h₂ (by rw [e]; exact h₂')))
        | any => omega
  | _, _, _, _, _, _, .loop _ hi, h', hn, hR => by
      cases h' with
      | loop _ hi' => exact asc_iter_rel hA hA' hE hi hi' hn hR

theorem asc_iter_rel {ok : Atom → Bool} (hA : ok .assoc = false) (hA' : ok .assocInv = false)
    (hE : ok .eval = false) :
    ∀ {d : Bool} {a : Prog} {x z x' z' : Tree} {n : Nat}, Iter ok d a x z → Iter ok d a x' z' →
      a.ascOn + 2 ≤ n → AscRel n x x' → AscRel n z z'
  | _, _, _, _, _, _, _, .done h _, .done h' _, hn, hR => asc_run_rel hA hA' hE h h' hn hR
  | _, _, _, _, _, _, _, .done h ht, .step h' hn' _ _, hn, hR =>
      absurd (((asc_run_rel hA hA' hE h h' hn hR).tagged_iff (by omega) (asc_endTag _)).mp ht) hn'
  | _, _, _, _, _, _, _, .step h hn' _ _, .done h' ht, hn, hR =>
      absurd (((asc_run_rel hA hA' hE h h' hn hR).tagged_iff (by omega) (asc_endTag _)).mpr ht) hn'
  | _, _, _, _, _, _, _, .step h _ _ hi, .step h' _ _ hi', hn, hR =>
      asc_iter_rel hA hA' hE hi hi' hn (asc_run_rel hA hA' hE h h' hn hR)
end

/-! ## `assoc` is necessary without `eval` -/

/-- The complete binary tree of height `n` with `t` at every leaf position. -/
def ascFull : Nat → Tree → Tree
  | 0, t => t
  | n + 1, t => fork (ascFull n t) (ascFull n t)

/-- `assoc` applied to `ascFull (k + 2) t = ((A, A), (A, A))`, where `A = ascFull k t`. -/
def ascOut (k : Nat) (t : Tree) : Tree :=
  fork (ascFull k t) (fork (ascFull k t) (fork (ascFull k t) (ascFull k t)))

theorem ascFull_inj {n : Nat} {s t : Tree} (h : ascFull n s = ascFull n t) : s = t := by
  induction n with
  | zero => exact h
  | succ n ih => simp only [ascFull, Tree.fork.injEq] at h; exact ih h.1

theorem ascFull_ne (n : Nat) : ascFull n leaf ≠ ascFull n (stem leaf) := fun h => by
  cases ascFull_inj h

/-- The two complete trees with `△` and with `△△` at the bottom are related at
their height. -/
theorem asc_full_rel (k : Nat) : AscRel k (ascFull k leaf) (ascFull k (stem leaf)) := by
  induction k with
  | zero => exact .any _ _
  | succ k ih => exact .blk ih ih (ascFull_ne k) (ascFull_ne k)

/-- ... and not one level higher. -/
theorem asc_full_not (k : Nat) : ¬ AscRel (k + 1) (ascFull k leaf) (ascFull k (stem leaf)) := by
  induction k with
  | zero => intro h; exact Tree.noConfusion (h.leaf_left (by omega))
  | succ k ih =>
    intro h
    simp only [ascFull] at h
    rcases AscRel.fork_inv h with ⟨e, _⟩ | ⟨h₁, _⟩ | ⟨m, hm, h₁, _⟩ | h0
    · exact ascFull_ne k e
    · have := h₁.pred; simp only [Nat.add_sub_cancel] at this; exact ih this
    · cases hm; exact ih h₁
    · omega

/-- **`assoc` is necessary without `eval`.** In a fragment without `assoc`,
`assocInv` and `eval`, no program `P` re-associates both complete binary trees of
height `P.ascOn + 2`, the one with `△` and the one with `△△` at the bottom. This
holds with loops. -/
theorem asc_necessary_full {ok : Atom → Bool} (hA : ok .assoc = false)
    (hA' : ok .assocInv = false) (hE : ok .eval = false) (P : Prog) :
    ¬ (Run ok P (ascFull (P.ascOn + 2) leaf) (ascOut P.ascOn leaf) ∧
      Run ok P (ascFull (P.ascOn + 2) (stem leaf)) (ascOut P.ascOn (stem leaf))) := by
  intro ⟨h, h'⟩
  have := asc_run_rel hA hA' hE h h' (Nat.le_refl _) (asc_full_rel _)
  simp only [ascOut] at this
  rcases AscRel.fork_inv this with ⟨e, _⟩ | ⟨h₁, _⟩ | ⟨m, hm, h₁, _⟩ | h0
  · exact ascFull_ne _ e
  · exact asc_full_not _ h₁.pred
  · cases hm; exact asc_full_not _ h₁
  · omega

/-- **Without `assoc`, `assocInv` and `eval`, no program computes `assoc`**,
`((u, v), w) ↦ (u, (v, w))`, on all trees. -/
theorem asc_necessary {ok : Atom → Bool} (hA : ok .assoc = false) (hA' : ok .assocInv = false)
    (hE : ok .eval = false) (P : Prog) :
    ¬ ∀ u v w, Run ok P (fork (fork u v) w) (fork u (fork v w)) := fun h =>
  asc_necessary_full hA hA' hE P ⟨h _ _ _, h _ _ _⟩

/-- An eval-free fragment that computes `assoc` on all trees allows `assoc` or
`assocInv`. -/
theorem asc_necessary_summary {ok : Atom → Bool} (hE : ok .eval = false)
    (h : ∃ P, ∀ u v w, Run ok P (fork (fork u v) w) (fork u (fork v w))) :
    ok .assoc = true ∨ ok .assocInv = true := by
  obtain ⟨P, hP⟩ := h
  cases hA : ok .assoc
  · cases hA' : ok .assocInv
    · exact absurd hP (asc_necessary hA hA' hE P)
    · exact .inr rfl
  · exact .inl rfl

/-! ## Either member of the pair is enough, given `swap` -/

/-- `assoc` from `assocInv` and `swap`. -/
def ascOfInv : Prog :=
  .seq (.atom .swap) (.seq (.on idP (.atom .swap)) (.seq (.atom .assocInv)
    (.seq (.atom .swap) (.on idP (.atom .swap)))))

/-- `assocInv` from `assoc` and `swap`. -/
def ascInvOfAssoc : Prog :=
  .seq (.on idP (.atom .swap)) (.seq (.atom .swap) (.seq (.atom .assoc)
    (.seq (.on idP (.atom .swap)) (.atom .swap))))

theorem asc_run_ofInv {ok : Atom → Bool} (h₁ : ok .swap = true) (h₂ : ok .assocInv = true)
    (h₃ : ok .stem = true) (h₄ : ok .stemInv = true) (u v w : Tree) :
    Run ok ascOfInv (fork (fork u v) w) (fork u (fork v w)) :=
  .seq (.swap _ _ h₁) <| .seq (.onF (run_idP h₃ h₄ _) (.swap _ _ h₁)) <|
    .seq (.assocInv _ _ _ h₂) <| .seq (.swap _ _ h₁) (.onF (run_idP h₃ h₄ _) (.swap _ _ h₁))

/-- `ascOfInv` computes `assoc` exactly on its domain. -/
theorem asc_ofInv_iff {ok : Atom → Bool} (h₁ : ok .swap = true) (h₂ : ok .assocInv = true)
    (h₃ : ok .stem = true) (h₄ : ok .stemInv = true) (u v w y : Tree) :
    Run ok ascOfInv (fork (fork u v) w) y ↔ y = fork u (fork v w) :=
  ⟨fun h => Run.det h (asc_run_ofInv h₁ h₂ h₃ h₄ u v w),
    fun h => h ▸ asc_run_ofInv h₁ h₂ h₃ h₄ u v w⟩

theorem asc_run_invOfAssoc {ok : Atom → Bool} (h₁ : ok .swap = true) (h₂ : ok .assoc = true)
    (h₃ : ok .stem = true) (h₄ : ok .stemInv = true) (u v w : Tree) :
    Run ok ascInvOfAssoc (fork u (fork v w)) (fork (fork u v) w) :=
  .seq (.onF (run_idP h₃ h₄ _) (.swap _ _ h₁)) <| .seq (.swap _ _ h₁) <|
    .seq (.assoc _ _ _ h₂) <| .seq (.onF (run_idP h₃ h₄ _) (.swap _ _ h₁)) (.swap _ _ h₁)

/-- When the first part is `△`, re-association needs neither `assoc` nor
`assocInv`: `((△, v), w) ↦ (v, w) ↦ (△, (v, w))`. -/
def ascLeafP : Prog := .seq (.on (.atom .unitInv) idP) (.atom .unit)

theorem asc_run_leafP {ok : Atom → Bool} (h₁ : ok .unit = true) (h₂ : ok .unitInv = true)
    (h₃ : ok .stem = true) (h₄ : ok .stemInv = true) (v w : Tree) :
    Run ok ascLeafP (fork (fork leaf v) w) (fork leaf (fork v w)) :=
  .seq (.onF (.unitInv _ h₂) (run_idP h₃ h₄ _)) (.unit _ h₁)

/-! ## Loops without `assoc`

The invariant does not say that loops are useless without `assoc`. `ascDouble`
doubles every numeral with two loops and no `assoc`, `assocInv` or `eval`. Each
loop runs on states `(T, D)`. The tag `T` is itself the counter: a comb
`Fₖ = (△, (△, …, △))` with `k` forks, or a stem on one. Which phase the loop is in
is read off the top constructors of `D` and `T`, so every change to `T` is made
without looking at `T`, and every change to `D` without looking at `D`. The first
loop takes `(△, △ᵃ△)` through `(Fₐ, △)` (one fork onto `T` per stem off `D`),
then `(△Fₐ, (△, (△, △)))`, and then removes one fork from `T` and puts two onto
`D` per round, stopping at the end tag `△F₀ = △△`. The second loop turns the
comb back into a numeral in the same way. -/

/-- Every atom except `assoc`, `assocInv` and `eval`. -/
def ascOk : Atom → Bool
  | .assoc | .assocInv | .eval => false
  | _ => true

/-- The comb with `n` forks above `x`: `(△, (△, …, (△, x)))`. -/
def ascComb : Nat → Tree → Tree
  | 0, x => x
  | n + 1, x => fork leaf (ascComb n x)

/-- On `(D, T)`: `T ↦ △T`. -/
def ascT1 : Prog := .on idP (.atom .stem)
/-- On `(D, T)`: `T ↦ (△, T)`. -/
def ascT2 : Prog := .on idP (.atom .unit)
/-- On `(D, △(△, X))`: `T ↦ △X`. -/
def ascT3 : Prog := .on idP (.seq (.atom .stemInv) (.seq (.atom .unitInv) (.atom .stem)))
/-- First loop, first half: change `T` according to the top constructor of `D`. -/
def ascA1 : Prog := .seq (.atom .swap) (.seq (.tri ascT1 ascT2 ascT3) (.atom .swap))
/-- First loop, second half: change `D` according to the top constructor of `T`. -/
def ascB1 : Prog :=
  .tri idP (.on idP (.seq (.atom .unit) (.atom .unit))) (.on idP (.atom .stemInv))
def ascBody1 : Prog := .seq ascA1 ascB1
def ascA2 : Prog := .seq (.atom .swap) (.seq (.tri ascT1 ascT3 ascT2) (.atom .swap))
def ascB2 : Prog := .tri idP (.on idP (.atom .stem)) (.on idP (.atom .unitInv))
def ascBody2 : Prog := .seq ascA2 ascB2
/-- Doubling numerals without `assoc`: `△ᵃ△ ↦ △²ᵃ△`. -/
def ascDouble : Prog :=
  .seq (.atom .unit) (.seq (.loop false ascBody1) (.seq (.on (.atom .stemInv) idP)
    (.seq (.loop false ascBody2) (.seq (.on (.atom .stemInv) idP) (.seq (.atom .unitInv)
    (.seq (.atom .stemInv) (.seq (.atom .stemInv) (.atom .stemInv))))))))

theorem ascDouble_allowed : ascDouble.allowed ascOk = true := by decide

private theorem asc_mid_fork (k : Nat) (D : Tree) :
    ¬ Tagged (endTag false) (fork (ascComb (k + 1) leaf) D) ∧
      ¬ Tagged (startTag false) (fork (ascComb (k + 1) leaf) D) := by
  simp [Tagged, endTag, startTag, ascComb]

private theorem asc_mid_stem (k : Nat) (D : Tree) :
    ¬ Tagged (endTag false) (fork (stem (ascComb (k + 1) leaf)) D) ∧
      ¬ Tagged (startTag false) (fork (stem (ascComb (k + 1) leaf)) D) := by
  simp [Tagged, endTag, startTag, ascComb]

section double
variable {ok : Atom → Bool} (hok : ∀ a, ascOk a = true → ok a = true)
include hok

private theorem ascId (t : Tree) : Run ok idP t t := run_idP (hok _ rfl) (hok _ rfl) t

theorem asc_A_leaf (P Q : Prog) (T : Tree) :
    Run ok (.seq (.atom .swap) (.seq (.tri ascT1 P Q) (.atom .swap))) (fork T leaf)
      (fork (stem T) leaf) :=
  .seq (.swap _ _ (hok _ rfl)) (.seq (.triL (.onF (ascId hok _) (.stem _ (hok _ rfl))))
    (.swap _ _ (hok _ rfl)))

theorem asc_A1_stem (T u : Tree) :
    Run ok ascA1 (fork T (stem u)) (fork (fork leaf T) (stem u)) :=
  .seq (.swap _ _ (hok _ rfl)) (.seq (.triS (.onF (ascId hok _) (.unit _ (hok _ rfl))))
    (.swap _ _ (hok _ rfl)))

theorem asc_A1_fork (X u v : Tree) :
    Run ok ascA1 (fork (stem (fork leaf X)) (fork u v)) (fork (stem X) (fork u v)) :=
  .seq (.swap _ _ (hok _ rfl)) (.seq (.triF (.onF (ascId hok _)
    (.seq (.stemInv _ (hok _ rfl)) (.seq (.unitInv _ (hok _ rfl)) (.stem _ (hok _ rfl))))))
    (.swap _ _ (hok _ rfl)))

theorem asc_A2_fork (T u v : Tree) :
    Run ok ascA2 (fork T (fork u v)) (fork (fork leaf T) (fork u v)) :=
  .seq (.swap _ _ (hok _ rfl)) (.seq (.triF (.onF (ascId hok _) (.unit _ (hok _ rfl))))
    (.swap _ _ (hok _ rfl)))

theorem asc_A2_stem (X u : Tree) :
    Run ok ascA2 (fork (stem (fork leaf X)) (stem u)) (fork (stem X) (stem u)) :=
  .seq (.swap _ _ (hok _ rfl)) (.seq (.triS (.onF (ascId hok _)
    (.seq (.stemInv _ (hok _ rfl)) (.seq (.unitInv _ (hok _ rfl)) (.stem _ (hok _ rfl))))))
    (.swap _ _ (hok _ rfl)))

theorem asc_B1_fork (a b D : Tree) :
    Run ok ascB1 (fork (fork a b) (stem D)) (fork (fork a b) D) :=
  .triF (.onF (ascId hok _) (.stemInv _ (hok _ rfl)))

theorem asc_B1_stem (T D : Tree) :
    Run ok ascB1 (fork (stem T) D) (fork (stem T) (fork leaf (fork leaf D))) :=
  .triS (.onF (ascId hok _) (.seq (.unit _ (hok _ rfl)) (.unit _ (hok _ rfl))))

theorem asc_B2_fork (a b D : Tree) :
    Run ok ascB2 (fork (fork a b) (fork leaf D)) (fork (fork a b) D) :=
  .triF (.onF (ascId hok _) (.unitInv _ (hok _ rfl)))

theorem asc_B2_stem (T D : Tree) :
    Run ok ascB2 (fork (stem T) D) (fork (stem T) (stem D)) :=
  .triS (.onF (ascId hok _) (.stem _ (hok _ rfl)))

theorem asc_iter1_p2 (k j : Nat) :
    Iter ok false ascBody1 (fork (stem (ascComb (k + 1) leaf)) (ascComb (j + 1) leaf))
      (fork (stem leaf) (ascComb (j + 1 + 2 * (k + 1)) leaf)) := by
  induction k generalizing j with
  | zero =>
    exact .done (.seq (asc_A1_fork hok _ _ _) (asc_B1_stem hok _ _)) rfl
  | succ k ih =>
    have h := ih (j + 2)
    rw [show j + 2 + 1 + 2 * (k + 1) = j + 1 + 2 * (k + 1 + 1) by omega] at h
    exact .step (.seq (asc_A1_fork hok _ _ _) (asc_B1_stem hok _ _))
      (asc_mid_stem k _).1 (asc_mid_stem k _).2 h

theorem asc_iter1_sw (k : Nat) :
    Iter ok false ascBody1 (fork (ascComb k leaf) leaf)
      (fork (stem leaf) (ascComb (2 * k + 2) leaf)) := by
  cases k with
  | zero => exact .done (.seq (asc_A_leaf hok _ _ _) (asc_B1_stem hok _ _)) rfl
  | succ k =>
    have h := asc_iter1_p2 hok k 1
    rw [show 1 + 1 + 2 * (k + 1) = 2 * (k + 1) + 2 by omega] at h
    exact .step (.seq (asc_A_leaf hok _ _ _) (asc_B1_stem hok _ _))
      (asc_mid_stem k _).1 (asc_mid_stem k _).2 h

theorem asc_iter1 (m k : Nat) :
    Iter ok false ascBody1 (fork (ascComb k leaf) (tag m))
      (fork (stem leaf) (ascComb (2 * (k + m) + 2) leaf)) := by
  induction m generalizing k with
  | zero => exact asc_iter1_sw hok k
  | succ m ih =>
    have h := ih (k + 1)
    rw [show k + 1 + m = k + (m + 1) by omega] at h
    exact .step (.seq (asc_A1_stem hok _ _) (asc_B1_fork hok _ _ _))
      (asc_mid_fork k _).1 (asc_mid_fork k _).2 h

theorem asc_iter2_p2 (k j : Nat) :
    Iter ok false ascBody2 (fork (stem (ascComb (k + 1) leaf)) (tag (j + 1)))
      (fork (stem leaf) (tag (j + 1 + (k + 1)))) := by
  induction k generalizing j with
  | zero => exact .done (.seq (asc_A2_stem hok _ _) (asc_B2_stem hok _ _)) rfl
  | succ k ih =>
    have h := ih (j + 1)
    rw [show j + 1 + 1 + (k + 1) = j + 1 + (k + 1 + 1) by omega] at h
    exact .step (.seq (asc_A2_stem hok _ _) (asc_B2_stem hok _ _))
      (asc_mid_stem k _).1 (asc_mid_stem k _).2 h

theorem asc_iter2_sw (k : Nat) :
    Iter ok false ascBody2 (fork (ascComb k leaf) leaf) (fork (stem leaf) (tag (k + 1))) := by
  cases k with
  | zero => exact .done (.seq (asc_A_leaf hok _ _ _) (asc_B2_stem hok _ _)) rfl
  | succ k =>
    have h := asc_iter2_p2 hok k 0
    rw [show 0 + 1 + (k + 1) = k + 1 + 1 by omega] at h
    exact .step (.seq (asc_A_leaf hok _ _ _) (asc_B2_stem hok _ _))
      (asc_mid_stem k _).1 (asc_mid_stem k _).2 h

theorem asc_iter2 (m k : Nat) :
    Iter ok false ascBody2 (fork (ascComb k leaf) (ascComb m leaf))
      (fork (stem leaf) (tag (k + m + 1))) := by
  induction m generalizing k with
  | zero => exact asc_iter2_sw hok k
  | succ m ih =>
    have h := ih (k + 1)
    rw [show k + 1 + m + 1 = k + (m + 1) + 1 by omega] at h
    exact .step (.seq (asc_A2_fork hok _ _ _) (asc_B2_fork hok _ _ _))
      (asc_mid_fork k _).1 (asc_mid_fork k _).2 h

/-- **`ascDouble` doubles every numeral**, in every fragment that allows `swap`,
`stem`, `stemInv`, `unit` and `unitInv`; it contains no `assoc`, `assocInv` or
`eval` (`ascDouble_allowed`). -/
theorem asc_run_double (a : Nat) : Run ok ascDouble (tag a) (tag (2 * a)) := by
  have h1 := asc_iter1 hok a 0
  have h2 := asc_iter2 hok (2 * a + 2) 0
  rw [show 2 * (0 + a) + 2 = 2 * a + 2 by omega] at h1
  rw [show 0 + (2 * a + 2) + 1 = 2 * a + 3 by omega] at h2
  refine .seq (.unit _ (hok _ rfl)) (.seq (.loop rfl h1) (.seq (.onF (.stemInv _ (hok _ rfl))
    (ascId hok _)) (.seq (.loop rfl h2) (.seq (.onF (.stemInv _ (hok _ rfl)) (ascId hok _))
    (.seq (.unitInv _ (hok _ rfl)) ?_)))))
  exact .seq (.stemInv _ (hok _ rfl)) (.seq (.stemInv _ (hok _ rfl)) (.stemInv _ (hok _ rfl)))

/-- `ascDouble` computes doubling exactly on numerals. -/
theorem asc_double_iff (a : Nat) (y : Tree) : Run ok ascDouble (tag a) y ↔ y = tag (2 * a) :=
  ⟨fun h => Run.det h (asc_run_double hok a), fun h => h ▸ asc_run_double hok a⟩

end double

/-- The assoc-free fragment `ascOk` doubles every numeral. -/
theorem asc_double_ascOk (a : Nat) : Run ascOk ascDouble (tag a) (tag (2 * a)) :=
  asc_run_double (fun _ h => h) a

/-- In the fragment `ascOk` (every atom except `assoc`, `assocInv`, `eval`), no
program computes `assoc`, although loops there do unbounded work
(`asc_double_ascOk`). -/
theorem asc_necessary_ascOk (P : Prog) :
    ¬ ∀ u v w, Run ascOk P (fork (fork u v) w) (fork u (fork v w)) :=
  asc_necessary rfl rfl rfl P

end RevCore
end TreeCalculus

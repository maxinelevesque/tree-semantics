/-
# One atom: without its inverse, and with fewer rules

`RevBasis` defines the seven eval-free atoms of `RevCore` from one atom `g` and
its inverse `g⁻¹`, and leaves three questions: can `g⁻¹` go (an atom that is its
own inverse, like the Fredkin and Toffoli gates), can the tag `T` go, and how
many pattern rules does such an atom need. This module answers the first
negatively, for exact definitions on all trees, gives a seven-rule atom with no
tag, and shows that the number of linear rules is odd and at least three.

**Totality and surjectivity propagate.** Call a relation total if every tree has
an image and surjective if every tree has a preimage.

* If `g` is not total, no program without `genInv` is total
  (`at2_not_total`): `seq` is total only if its first part is, `on` only if
  its first argument is (look at a stem), and `tri` and `loop` are undefined on
  `△`.
* If `g` is not surjective, no program without `genInv` is surjective
  (`at2_not_surj`): dually, `seq` is onto only if its second part is, `on` only
  if its first argument is, and `tri` and `loop` never output `△`.
* If `g` is a total bijection, every total program is surjective, `genInv`
  included (`at2_total_surj`). The step for `seq a b` uses that programs are
  partial functions (`oneRun_det`): every tree is an output of `a`, and the run of
  `seq a b` from its preimage continues with `b` from that very tree, so `b` is
  total.

`unit` (`x ↦ (△, x)`) and `stem` are total and not surjective (no output is
`△`), and `unitInv`, `stemInv` are surjective. Hence, for every partial
injection `g`:

* a program for `unit` (or any total, non-surjective program) needs `g` total
  and not surjective, or `g` surjective and not total (`at2_unit_needs`,
  `at2_totalNonSurj_needs`); the atom of `RevBasis` is of the first kind
  (`at2_basis_total`, `at2_basis_not_surj`);
* without `genInv`, `unit` needs `g` total and not surjective, and `unitInv`
  needs `g` surjective (`at2_unit_invFree_needs`, `at2_unitInv_invFree_needs`),
  so **no partial injection defines both `unit` and `unitInv` without its
  inverse** (`at2_no_invFree_unit_unitInv`; the same for `stem` and `stemInv`,
  `at2_no_invFree_stem_stemInv`), and no compiler of the eval-free calculus into
  programs without `genInv` is exact (`at2_no_invFree_compiler`);
* an involution is total exactly when it is surjective, so **no program over a
  partial involution, with or without `genInv`, is `unit`, or `stem`, or any
  total non-surjective map** (`at2_involution_no_unit`, `at2_involution_no_stem`,
  `at2_involution_totalNonSurj`); in particular no program over an involution has
  the runs of `tapeProg tapeGraftM`, the program of `RevTape` that replaces the
  leftmost leaf by `△△` (`at2_involution_no_graft`), so the exact universality of
  `basis_universal` fails for every involution
  (`at2_involution_no_compiler`);
* for the atom of `RevBasis`, `genInv` cannot be dropped: no program without
  `genInv` is `unitInv` (`at2_basis_needs_genInv`), since `basisStep` never
  outputs `△`.

These are statements about exact definitions on every tree, the notion used in
`RevBasis` and `RevTape`. They say nothing against an involution that
simulates the calculus on encoded data (for example on trees carrying a fixed
tag, where the encoded `unit` is no longer total); that question is open here.

**A seven-rule atom.** `g x = (△, φ x)`, where `φ` is the identity except that

* `φ (△, y) = (△, △y)`,
* `φ (△s, y) = (△y, s)`,
* `φ (((a, b), c), y) = (△, ((a, (b, c)), y))`

(`at2Step`, seven linear rules once the identity cases `△`, `△x`, `((△, z), y)`
and `((△s, c), y)` are listed). Its only constant is `△`. The left sides
partition the trees and the right sides are pairwise disjoint, so `g` is a
total injection (`at2Step_inj`); it never outputs `△`. The constructions:

* `unit` is the program of `RevBasis` (`at2Unit`): `on g id` turns the left
  part `l` of a fork into `g l = (△, φ l)`, and `g` just wraps (`x ↦ (△, x)`)
  `△`, stems, and forks whose left part is of the form `(△, z)`;
* `stem` is `x ↦ (△, x) ↦ (△, (△, △x)) ↦ (△, △x) ↦ △x`, the last step `g⁻¹`
  (`at2Stem`);
* `swap` is `(p, q) ↦ (△p, q) ↦ (△, (△q, p)) ↦ (△q, p) ↦ (q, p)`, with a
  `tri` that rejects leaves and stems (`at2Swap`);
* `assoc` moves `x` to `(x, △)`, lets `g` rotate `(((u, v), w), △)`, and
  unwraps (`at2Assoc`); the inverses are the reversed programs.

So `at2Compile` compiles every eval-free program exactly (`at2_compile_iff`),
and `at2_universal` is `basis_universal` for this atom.

**Counting rules.** `At2Pat` are patterns with numbered variables, and a rule
list `l → r` denotes the atom mapping `l σ` to `r σ` (`at2RuleG`). It is well
formed (`At2WF`) if no tree is matched by two left sides or by two right sides,
holes read as fresh (`At2Pat.mt`), and both sides of each rule have the same
variables; such an atom is a partial injection. `at2Rules` is the seven-rule
atom as such a list (`at2Rules_wf`, `at2Rules_G`).

* **Disjoint covers by patterns have odd size** (`at2_cover_odd`). Proved for
  covers of tuples of trees (`at2_rows_odd`): rules starting with a variable
  are split into three (leaf, stem, fork), which keeps the parity, and the
  rules are then sorted by their first constructor into three smaller covers.
* So **a well-formed rule list whose atom has a program for `unit` has an odd
  number of rules** (`at2_rules_odd`): by `at2_unit_needs` the atom is total or
  surjective, so its left or its right sides cover every tree exactly once.
* With one linear rule, that side is a single variable and every step shifts
  (leaves, stems) by the same vector, so `△ ↦ △△` and `unit` are not both
  programs (`at2_rules_ne_one`).
* Together (`at2_rule_bounds`): the least number of linear rules of a one-atom
  basis is three, five or seven.

* `OneProg.invFree`               the program does not use `genInv`
* `at2Total`, `at2Surj`           totality and surjectivity of a relation
* `at2_not_total`, `at2_not_surj` **a non-total (non-surjective) atom gives no total
                                  (surjective) program without `genInv`**
* `at2_total_surj`                **with a total bijection, total programs are surjective**
* `at2_totalNonSurj_needs`, `at2_unit_needs`   **a total, non-surjective program needs `g`
                                  total xor surjective**
* `at2_no_invFree_unit_unitInv`, `at2_no_invFree_stem_stemInv`, `at2_no_invFree_compiler`
                                  **no atom works without its inverse**
* `at2_involution_totalNonSurj`, `at2_involution_no_unit`, `at2_involution_no_stem`,
  `at2_involution_no_graft`, `at2_involution_no_compiler`   **no involution works**
* `at2_basis_total`, `at2_basis_not_surj`, `at2_basis_needs_genInv`   the atom of
                                  `RevBasis` is total and not onto, and needs `genInv`
* `at2Step`, `at2G`, `at2Step_inj`   **the seven-rule atom, a total injection**
* `at2_unit_iff`, `at2_stem_iff`, `at2_swap_iff`, `at2_assoc_iff`   the four atoms, exactly,
                                  and their inverses
* `at2Atom`, `at2_atom_iff`, `at2Compile`, `at2_compile_iff`, `at2_universal`, `at2_graft`
                                  **exact compilation and universality with seven rules**
* `at2_step_total_not_surj`, `at2_step_needs_genInv`   it is total, not onto, and needs
                                  `genInv`
* `At2Pat`, `at2RuleG`, `At2WF`   atoms given by rules
* `at2_rows_odd`, `at2_cover_odd` **disjoint covers by patterns have odd size**
* `at2_rules_odd`, `at2_rules_ne_one`, `at2_rules_count`   **a universal rule atom has an
                                  odd number of rules, at least three**
* `at2Rules`, `at2Rules_wf`, `at2Rules_G`, `at2_rule_bounds`   **the seven-rule atom as a
                                  rule list; the least number is 3, 5 or 7**

**Not proved here.** Whether three or five rules suffice. Bounded searches over
some five-rule families (left sides `△`, `△x`, `(△, y)`, `(△s, y)`,
`((u, v), w)`, with small right sides) found no program for `stem` or `swap`;
those searches were heuristic and are not part of this module. The rule count
is for linear patterns with fresh-hole disjointness; atoms with non-linear right
sides (copying, `x ↦ (x, x)`) escape the one-rule argument. Whether an involution
simulates the calculus on encoded data. Running time, as in `RevBasis`.
Universality on trees rests, as in `RevTape`, on the cited completeness of
reversible Turing machines and an unformalised transport step.
-/
import TreeCalculus.RevBasis

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Programs without the inverse -/

/-- The program does not use `genInv`. -/
def OneProg.invFree : OneProg → Bool
  | .gen => true
  | .genInv => false
  | .seq a b => a.invFree && b.invFree
  | .tri a b c => a.invFree && b.invFree && c.invFree
  | .on a b => a.invFree && b.invFree
  | .loop _ a => a.invFree

/-- Every tree has an image. -/
def at2Total (G : Tree → Tree → Prop) : Prop := ∀ x, ∃ y, G x y

/-- Every tree has a preimage. -/
def at2Surj (G : Tree → Tree → Prop) : Prop := ∀ y, ∃ x, G x y

section Generic
variable {G : Tree → Tree → Prop}

/-- A loop only outputs end-tagged trees. -/
theorem at2_iter_tagged {d : Bool} {a : OneProg} {x z : Tree} (h : OneIter G d a x z) :
    Tagged (endTag d) z := by
  induction h using OneIter.rec (motive_1 := fun _ _ _ _ => True) with
  | done _ ht _ => exact ht
  | step _ _ _ _ _ ih => exact ih
  | _ => trivial

theorem at2_tri_leaf {a b c : OneProg} {y : Tree} : ¬ OneRun G (.tri a b c) leaf y := by
  intro h; cases h

theorem at2_loop_leaf {d : Bool} {a : OneProg} {y : Tree} : ¬ OneRun G (.loop d a) leaf y := by
  intro h
  cases h with
  | loop ht _ => exact ht

theorem at2_tri_to_leaf {a b c : OneProg} {x : Tree} : ¬ OneRun G (.tri a b c) x leaf := by
  intro h; cases h

theorem at2_loop_to_leaf {d : Bool} {a : OneProg} {x : Tree} :
    ¬ OneRun G (.loop d a) x leaf := by
  intro h
  cases h with
  | loop _ hi => exact at2_iter_tagged hi

/-- **A non-total atom gives no total program** without `genInv` (or with it, if
`G⁻¹` is not total either). -/
theorem at2_not_total (hG : ¬ at2Total G) :
    ∀ P : OneProg, (P.invFree = true ∨ ¬ at2Surj G) → ¬ ∀ x, ∃ y, OneRun G P x y
  | .gen, _, h => hG fun x => by
      obtain ⟨y, hy⟩ := h x
      exact ⟨y, oneRun_gen_iff.1 hy⟩
  | .genInv, hP, h => by
      rcases hP with hP | hP
      · simp [OneProg.invFree] at hP
      · exact hP fun x => by
          obtain ⟨y, hy⟩ := h x
          exact ⟨y, oneRun_genInv_iff.1 hy⟩
  | .seq a b, hP, h => by
      refine at2_not_total hG a ?_ fun x => ?_
      · exact hP.imp (fun h => by simp only [OneProg.invFree, Bool.and_eq_true] at h; exact h.1) id
      · obtain ⟨z, hz⟩ := h x
        obtain ⟨y, hy, _⟩ := oneRun_seq_iff.1 hz
        exact ⟨y, hy⟩
  | .tri _ _ _, _, h => by
      obtain ⟨y, hy⟩ := h leaf
      exact at2_tri_leaf hy
  | .on a b, hP, h => by
      refine at2_not_total hG a ?_ fun x => ?_
      · exact hP.imp (fun h => by simp only [OneProg.invFree, Bool.and_eq_true] at h; exact h.1) id
      · obtain ⟨z, hz⟩ := h (stem x)
        obtain ⟨u, hu, _⟩ := oneRun_on_stem_iff.1 hz
        exact ⟨u, hu⟩
  | .loop _ _, _, h => by
      obtain ⟨y, hy⟩ := h leaf
      exact at2_loop_leaf hy

/-- **A non-surjective atom gives no surjective program** without `genInv` (or
with it, if `G⁻¹` is not surjective either, that is, `G` is not total). -/
theorem at2_not_surj (hG : ¬ at2Surj G) :
    ∀ P : OneProg, (P.invFree = true ∨ ¬ at2Total G) → ¬ ∀ y, ∃ x, OneRun G P x y
  | .gen, _, h => hG fun y => by
      obtain ⟨x, hx⟩ := h y
      exact ⟨x, oneRun_gen_iff.1 hx⟩
  | .genInv, hP, h => by
      rcases hP with hP | hP
      · simp [OneProg.invFree] at hP
      · exact hP fun y => by
          obtain ⟨x, hx⟩ := h y
          exact ⟨x, oneRun_genInv_iff.1 hx⟩
  | .seq a b, hP, h => by
      refine at2_not_surj hG b ?_ fun z => ?_
      · exact hP.imp (fun h => by simp only [OneProg.invFree, Bool.and_eq_true] at h; exact h.2) id
      · obtain ⟨x, hx⟩ := h z
        obtain ⟨y, _, hy⟩ := oneRun_seq_iff.1 hx
        exact ⟨y, hy⟩
  | .tri _ _ _, _, h => by
      obtain ⟨x, hx⟩ := h leaf
      exact at2_tri_to_leaf hx
  | .on a b, hP, h => by
      refine at2_not_surj hG a ?_ fun u' => ?_
      · exact hP.imp (fun h => by simp only [OneProg.invFree, Bool.and_eq_true] at h; exact h.1) id
      · obtain ⟨x, hx⟩ := h (stem u')
        cases hx with
        | onS hu => exact ⟨_, hu⟩
  | .loop _ _, _, h => by
      obtain ⟨x, hx⟩ := h leaf
      exact at2_loop_to_leaf hx

/-- **With a total bijection, every total program is surjective**, `genInv`
included. -/
theorem at2_total_surj (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') (hT : at2Total G) (hS : at2Surj G) :
    ∀ P : OneProg, (∀ x, ∃ y, OneRun G P x y) → ∀ y, ∃ x, OneRun G P x y
  | .gen, _, y => by
      obtain ⟨x, hx⟩ := hS y
      exact ⟨x, .gen hx⟩
  | .genInv, _, y => by
      obtain ⟨x, hx⟩ := hT y
      exact ⟨x, .genInv hx⟩
  | .seq a b, h, z => by
      have ha : ∀ x, ∃ y, OneRun G a x y := fun x => by
        obtain ⟨z, hz⟩ := h x
        obtain ⟨y, hy, _⟩ := oneRun_seq_iff.1 hz
        exact ⟨y, hy⟩
      have hsa := at2_total_surj hfun hinj hT hS a ha
      have hb : ∀ y, ∃ z, OneRun G b y z := fun y => by
        obtain ⟨x, hx⟩ := hsa y
        obtain ⟨z, hz⟩ := h x
        obtain ⟨y', hy', hz'⟩ := oneRun_seq_iff.1 hz
        rw [oneRun_det hfun hinj hx hy']
        exact ⟨z, hz'⟩
      obtain ⟨y, hy⟩ := at2_total_surj hfun hinj hT hS b hb z
      obtain ⟨x, hx⟩ := hsa y
      exact ⟨x, .seq hx hy⟩
  | .tri _ _ _, h, _ => by
      obtain ⟨y, hy⟩ := h leaf
      exact absurd hy at2_tri_leaf
  | .on a b, h, y => by
      have ha : ∀ x, ∃ y, OneRun G a x y := fun x => by
        obtain ⟨z, hz⟩ := h (stem x)
        obtain ⟨u, hu, _⟩ := oneRun_on_stem_iff.1 hz
        exact ⟨u, hu⟩
      have hb : ∀ x, ∃ y, OneRun G b x y := fun x => by
        obtain ⟨z, hz⟩ := h (fork leaf x)
        obtain ⟨_, v, _, hv, _⟩ := oneRun_on_fork_iff.1 hz
        exact ⟨v, hv⟩
      have hsa := at2_total_surj hfun hinj hT hS a ha
      have hsb := at2_total_surj hfun hinj hT hS b hb
      cases y with
      | leaf => exact ⟨leaf, .onL⟩
      | stem u' =>
        obtain ⟨u, hu⟩ := hsa u'
        exact ⟨stem u, .onS hu⟩
      | fork u' v' =>
        obtain ⟨u, hu⟩ := hsa u'
        obtain ⟨v, hv⟩ := hsb v'
        exact ⟨fork u v, .onF hu hv⟩
  | .loop _ _, h, _ => by
      obtain ⟨y, hy⟩ := h leaf
      exact absurd hy at2_loop_leaf

/-! ## What a total, non-surjective program needs -/

/-- **A total program that misses some tree needs an atom that is total or
surjective, but not both.** -/
theorem at2_totalNonSurj_needs (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') {P : OneProg}
    (htot : ∀ x, ∃ y, OneRun G P x y) (hmiss : ∃ y, ∀ x, ¬ OneRun G P x y) :
    (at2Total G ∧ ¬ at2Surj G) ∨ (at2Surj G ∧ ¬ at2Total G) := by
  by_cases hT : at2Total G <;> by_cases hS : at2Surj G
  · obtain ⟨y, hy⟩ := hmiss
    obtain ⟨x, hx⟩ := at2_total_surj hfun hinj hT hS P htot y
    exact absurd hx (hy x)
  · exact .inl ⟨hT, hS⟩
  · exact .inr ⟨hS, hT⟩
  · exact absurd htot (at2_not_total hT P (.inr hS))

/-- `unit` is total and misses `△`. -/
theorem at2_unit_totalNonSurj (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') {P : OneProg}
    (hP : ∀ x, OneRun G P x (fork leaf x)) :
    (∀ x, ∃ y, OneRun G P x y) ∧ (∃ y, ∀ x, ¬ OneRun G P x y) :=
  ⟨fun x => ⟨_, hP x⟩, ⟨leaf, fun x h => by cases oneRun_det hfun hinj h (hP x)⟩⟩

/-- `stem` is total and misses `△`. -/
theorem at2_stem_totalNonSurj (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') {P : OneProg}
    (hP : ∀ x, OneRun G P x (stem x)) :
    (∀ x, ∃ y, OneRun G P x y) ∧ (∃ y, ∀ x, ¬ OneRun G P x y) :=
  ⟨fun x => ⟨_, hP x⟩, ⟨leaf, fun x h => by cases oneRun_det hfun hinj h (hP x)⟩⟩

/-- **`unit` needs an atom that is total or surjective, but not both.** Only
the runs `x ↦ (△, x)` are assumed, not that they are the only ones. -/
theorem at2_unit_needs (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') {P : OneProg}
    (hP : ∀ x, OneRun G P x (fork leaf x)) :
    (at2Total G ∧ ¬ at2Surj G) ∨ (at2Surj G ∧ ¬ at2Total G) :=
  have h := at2_unit_totalNonSurj hfun hinj hP
  at2_totalNonSurj_needs hfun hinj h.1 h.2

/-- **Without `genInv`, `unit` needs a total atom that is not surjective.** -/
theorem at2_unit_invFree_needs (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') {P : OneProg} (hPf : P.invFree = true)
    (hP : ∀ x, OneRun G P x (fork leaf x)) : at2Total G ∧ ¬ at2Surj G := by
  have hT : at2Total G := by
    refine Classical.byContradiction fun hT => ?_
    exact at2_not_total hT P (.inl hPf) fun x => ⟨_, hP x⟩
  rcases at2_unit_needs hfun hinj hP with h | h
  · exact h
  · exact absurd hT h.2

/-- **Without `genInv`, `unitInv` needs a surjective atom.** Only the runs
`(△, y) ↦ y` are assumed. -/
theorem at2_unitInv_invFree_needs {Q : OneProg} (hQf : Q.invFree = true)
    (hQ : ∀ y, OneRun G Q (fork leaf y) y) : at2Surj G := by
  refine Classical.byContradiction fun hS => ?_
  exact at2_not_surj hS Q (.inl hQf) fun y => ⟨_, hQ y⟩

/-- **No atom defines `unit` and `unitInv` without its inverse.** `G` is any
partial injection. -/
theorem at2_no_invFree_unit_unitInv (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') :
    ¬ ∃ P Q : OneProg, P.invFree = true ∧ Q.invFree = true ∧
      (∀ x, OneRun G P x (fork leaf x)) ∧ (∀ y, OneRun G Q (fork leaf y) y) := by
  rintro ⟨P, Q, hPf, hQf, hP, hQ⟩
  exact (at2_unit_invFree_needs hfun hinj hPf hP).2 (at2_unitInv_invFree_needs hQf hQ)

/-- **No atom defines `stem` and `stemInv` without its inverse.** -/
theorem at2_no_invFree_stem_stemInv (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') :
    ¬ ∃ P Q : OneProg, P.invFree = true ∧ Q.invFree = true ∧
      (∀ x, OneRun G P x (stem x)) ∧ (∀ y, OneRun G Q (stem y) y) := by
  rintro ⟨P, Q, hPf, hQf, hP, hQ⟩
  have h := at2_stem_totalNonSurj hfun hinj hP
  have hT : at2Total G := by
    refine Classical.byContradiction fun hT => ?_
    exact at2_not_total hT P (.inl hPf) h.1
  have hS : at2Surj G := by
    refine Classical.byContradiction fun hS => ?_
    exact at2_not_surj hS Q (.inl hQf) fun y => ⟨_, hQ y⟩
  rcases at2_totalNonSurj_needs hfun hinj h.1 h.2 with h' | h'
  · exact h'.2 hS
  · exact h'.2 hT

/-- **No exact compiler without `genInv`.** For no partial injection `G` is there
a translation of the eval-free programs of `RevCore` into programs without
`genInv` that keeps their runs (already `unit` and `unitInv` fail). -/
theorem at2_no_invFree_compiler (hfun : ∀ x y y', G x y → G x y' → y = y')
    (hinj : ∀ x x' y, G x y → G x' y → x = x') :
    ¬ ∃ C : Prog → OneProg, (∀ P, (C P).invFree = true) ∧
      ∀ P : Prog, P.allowed okNoEval = true →
        ∀ x y, OneRun G (C P) x y ↔ Run okNoEval P x y := by
  rintro ⟨C, hf, hC⟩
  refine at2_no_invFree_unit_unitInv hfun hinj
    ⟨C (.atom .unit), C (.atom .unitInv), hf _, hf _, fun x => ?_, fun y => ?_⟩
  · exact (hC _ rfl _ _).2 (.unit x rfl)
  · exact (hC _ rfl _ _).2 (.unitInv y rfl)

/-! ## Involutions -/

section Involution

variable (hfun : ∀ x y y', G x y → G x y' → y = y') (hsym : ∀ x y, G x y → G y x)
include hfun hsym

theorem at2_inv_inj : ∀ x x' y, G x y → G x' y → x = x' :=
  fun _ _ _ h h' => hfun _ _ _ (hsym _ _ h) (hsym _ _ h')

omit hfun in
theorem at2_inv_total_iff : at2Total G ↔ at2Surj G :=
  ⟨fun h y => (h y).imp fun _ hx => hsym _ _ hx, fun h x => (h x).imp fun _ hx => hsym _ _ hx⟩

/-- **Over a partial involution, no program is total and misses a tree**, with
or without `genInv`. -/
theorem at2_involution_totalNonSurj {P : OneProg} (htot : ∀ x, ∃ y, OneRun G P x y) :
    ∀ y, ∃ x, OneRun G P x y := by
  intro y
  refine Classical.byContradiction fun hy => ?_
  have hmiss : ∃ y, ∀ x, ¬ OneRun G P x y := ⟨y, fun x hx => hy ⟨x, hx⟩⟩
  rcases at2_totalNonSurj_needs hfun (at2_inv_inj hfun hsym) htot hmiss with h | h
  · exact h.2 ((at2_inv_total_iff hsym).1 h.1)
  · exact h.2 ((at2_inv_total_iff hsym).2 h.1)

/-- **No program over a partial involution is `unit`.** -/
theorem at2_involution_no_unit (P : OneProg) : ¬ ∀ x, OneRun G P x (fork leaf x) := by
  intro hP
  have h := at2_unit_totalNonSurj hfun (at2_inv_inj hfun hsym) hP
  obtain ⟨y, hy⟩ := h.2
  obtain ⟨x, hx⟩ := at2_involution_totalNonSurj hfun hsym h.1 y
  exact hy x hx

/-- **No program over a partial involution is `stem`.** -/
theorem at2_involution_no_stem (P : OneProg) : ¬ ∀ x, OneRun G P x (stem x) := by
  intro hP
  have h := at2_stem_totalNonSurj hfun (at2_inv_inj hfun hsym) hP
  obtain ⟨y, hy⟩ := h.2
  obtain ⟨x, hx⟩ := at2_involution_totalNonSurj hfun hsym h.1 y
  exact hy x hx

/-- **No program over a partial involution replaces the leftmost leaf by
`△△`**, the map that `tapeProg tapeGraftM` computes (`tape_graft`). -/
theorem at2_involution_no_graft (P : OneProg) :
    ¬ ∀ t y, OneRun G P t y ↔ y = tapeGraft t := by
  intro hP
  obtain ⟨x, hx⟩ := at2_involution_totalNonSurj hfun hsym
    (fun t => ⟨_, (hP t _).2 rfl⟩) leaf
  have := (hP x leaf).1 hx
  cases x <;> simp [tapeGraft] at this

/-- **No exact compiler into an involution.** For no partial involution `G` is
there a translation of the eval-free programs of `RevCore` into one-atom
programs (`genInv` allowed, though it is `gen` again) that keeps their runs. -/
theorem at2_involution_no_compiler :
    ¬ ∃ C : Prog → OneProg, ∀ P : Prog, P.allowed okNoEval = true →
        ∀ x y, OneRun G (C P) x y ↔ Run okNoEval P x y := by
  rintro ⟨C, hC⟩
  refine at2_involution_no_graft hfun hsym (C (tapeProg tapeGraftM)) fun t y => ?_
  rw [hC _ (allowed_tapeProg _), tape_graft]

end Involution

end Generic

/-! ## The atom of `RevBasis` -/

/-- `basisStep` is total. -/
theorem at2_basis_total : at2Total basisG := fun x => ⟨basisStep x, rfl⟩

/-- `basisStep` never outputs `△`. -/
theorem at2_basis_not_surj : ¬ at2Surj basisG := by
  intro h
  obtain ⟨x, hx⟩ := h leaf
  change basisStep x = leaf at hx
  cases x with
  | leaf => cases hx
  | stem _ => cases hx
  | fork l y =>
    by_cases hl : l = basisT
    · subst hl; rw [basisStep_tag] at hx; cases hx
    · rw [basisStep_fork_ne hl] at hx; cases hx

/-- **The atom of `RevBasis` needs its inverse**: no program without `genInv`
maps every `(△, y)` to `y`. -/
theorem at2_basis_needs_genInv :
    ¬ ∃ Q : OneProg, Q.invFree = true ∧ ∀ y, OneRun basisG Q (fork leaf y) y :=
  fun ⟨_, hQf, hQ⟩ => at2_basis_not_surj (at2_unitInv_invFree_needs hQf hQ)

/-! ## A seven-rule atom

`basisStep` tests a tag three levels deep; spelled out as linear rules it takes
seventeen, by the hand count of `RevBasis`. The atom below has seven, mentions no constant other than `△`, and always outputs a fork
with `△` on the left: `g x = (△, φ x)`, where `φ` is the identity except on
three patterns. -/

/-- **The seven-rule atom.** Each clause is one linear rule; the left sides
are disjoint and cover every tree, and the right sides are pairwise disjoint
(`at2Step_inj`, `at2Rules_wf`). -/
def at2Step : Tree → Tree
  | leaf => fork leaf leaf
  | stem x => fork leaf (stem x)
  | fork leaf y => fork leaf (fork leaf (stem y))
  | fork (stem s) y => fork leaf (fork (stem y) s)
  | fork (fork leaf z) y => fork leaf (fork (fork leaf z) y)
  | fork (fork (stem s) c) y => fork leaf (fork (fork (stem s) c) y)
  | fork (fork (fork a b) c) y => fork leaf (fork leaf (fork (fork a (fork b c)) y))

/-- The graph of the seven-rule atom. -/
def at2G (x y : Tree) : Prop := at2Step x = y

/-- A left inverse of `at2Step`. -/
def at2StepInv : Tree → Tree
  | fork leaf (fork leaf (stem y)) => fork leaf y
  | fork leaf (fork (stem y) s) => fork (stem s) y
  | fork leaf (fork leaf (fork (fork a (fork b c)) y)) => fork (fork (fork a b) c) y
  | fork leaf x => x
  | x => x

theorem at2StepInv_step (x : Tree) : at2StepInv (at2Step x) = x := by
  match x with
  | leaf => rfl
  | stem _ => rfl
  | fork leaf _ => rfl
  | fork (stem _) _ => rfl
  | fork (fork leaf _) _ => rfl
  | fork (fork (stem _) _) _ => rfl
  | fork (fork (fork _ _) _) _ => rfl

/-- **The seven-rule atom is injective** (and total). -/
theorem at2Step_inj {x y : Tree} (h : at2Step x = at2Step y) : x = y := by
  rw [← at2StepInv_step x, h, at2StepInv_step]

@[simp] theorem at2Step_inj_iff {x y : Tree} : at2Step x = at2Step y ↔ x = y :=
  ⟨at2Step_inj, fun h => h ▸ rfl⟩

@[simp] theorem at2Step_leaf : at2Step leaf = fork leaf leaf := rfl
@[simp] theorem at2Step_stem (t : Tree) : at2Step (stem t) = fork leaf (stem t) := rfl
@[simp] theorem at2Step_forkLeaf (y : Tree) :
    at2Step (fork leaf y) = fork leaf (fork leaf (stem y)) := rfl
@[simp] theorem at2Step_forkStem (s y : Tree) :
    at2Step (fork (stem s) y) = fork leaf (fork (stem y) s) := rfl
@[simp] theorem at2Step_wrapped (z y : Tree) :
    at2Step (fork (fork leaf z) y) = fork leaf (fork (fork leaf z) y) := rfl
@[simp] theorem at2Step_forkForkStem (s c y : Tree) :
    at2Step (fork (fork (stem s) c) y) = fork leaf (fork (fork (stem s) c) y) := rfl
@[simp] theorem at2Step_rot (a b c y : Tree) :
    at2Step (fork (fork (fork a b) c) y) = fork leaf (fork leaf (fork (fork a (fork b c)) y)) :=
  rfl

/-- Every output is a fork with `△` on the left. -/
theorem at2Step_eq (x : Tree) : ∃ z, at2Step x = fork leaf z := by
  match x with
  | leaf => exact ⟨_, rfl⟩
  | stem _ => exact ⟨_, rfl⟩
  | fork leaf _ => exact ⟨_, rfl⟩
  | fork (stem _) _ => exact ⟨_, rfl⟩
  | fork (fork leaf _) _ => exact ⟨_, rfl⟩
  | fork (fork (stem _) _) _ => exact ⟨_, rfl⟩
  | fork (fork (fork _ _) _) _ => exact ⟨_, rfl⟩

/-- A fork whose left part is an output is wrapped. -/
@[simp] theorem at2Step_fork_step (l r : Tree) :
    at2Step (fork (at2Step l) r) = fork leaf (fork (at2Step l) r) := by
  obtain ⟨z, hz⟩ := at2Step_eq l
  rw [hz]; rfl

theorem at2_gen_iff {x y : Tree} : OneRun at2G .gen x y ↔ y = at2Step x := by
  rw [oneRun_gen_iff, at2G, eq_comm]

theorem at2_genInv_iff {x y : Tree} : OneRun at2G .genInv x y ↔ at2Step y = x := by
  rw [oneRun_genInv_iff, at2G]

/-- The identity, `g; g⁻¹`. -/
def at2Id : OneProg := .seq .gen .genInv

theorem at2_id_iff {x y : Tree} : OneRun at2G at2Id x y ↔ y = x := by
  simp [at2Id, oneRun_seq_iff, at2_gen_iff, at2_genInv_iff]

/-- `unit`, as in `RevBasis`: replace the left part by its image, wrap, and undo
the first step inside the wrapper. -/
def at2Unit : OneProg := .seq (.on .gen at2Id) (.seq .gen (.on at2Id (.on .genInv at2Id)))

/-- **`unit`, exactly.** -/
theorem at2_unit_iff {x y : Tree} : OneRun at2G at2Unit x y ↔ y = fork leaf x := by
  cases x with
  | leaf =>
    simp [at2Unit, oneRun_seq_iff, oneRun_on_leaf_iff, oneRun_on_fork_iff, at2_gen_iff,
      at2_id_iff]
  | stem t =>
    simp [at2Unit, oneRun_seq_iff, oneRun_on_stem_iff, oneRun_on_fork_iff, at2_gen_iff,
      at2_genInv_iff, at2_id_iff]
  | fork l r =>
    simp [at2Unit, oneRun_seq_iff, oneRun_on_fork_iff, at2_gen_iff, at2_genInv_iff, at2_id_iff]

theorem at2Unit_loopFree : at2Unit.loopFree = true := rfl

/-- **`unitInv`, exactly.** -/
theorem at2_unitInv_iff {x y : Tree} : OneRun at2G at2Unit.rev x y ↔ x = fork leaf y := by
  rw [oneRun_rev_iff at2Unit_loopFree, at2_unit_iff]

/-- `stem`: `x ↦ (△, x) ↦ (△, (△, △x)) ↦ (△, △x) ↦ △x`; the last step is `g⁻¹`
on a wrapped stem. -/
def at2Stem : OneProg := .seq at2Unit (.seq .gen (.seq at2Unit.rev .genInv))

/-- **`stem`, exactly.** -/
theorem at2_stem_iff {x y : Tree} : OneRun at2G at2Stem x y ↔ y = stem x := by
  simp only [at2Stem, oneRun_seq_iff, at2_unit_iff, at2_gen_iff, at2_unitInv_iff,
    at2_genInv_iff, exists_eq_left, at2Step_forkLeaf, Tree.fork.injEq, true_and,
    exists_eq_right']
  rw [← at2Step_stem, at2Step_inj_iff, eq_comm]

theorem at2Stem_loopFree : at2Stem.loopFree = true := rfl

/-- **`stemInv`, exactly.** -/
theorem at2_stemInv_iff {x y : Tree} : OneRun at2G at2Stem.rev x y ↔ x = stem y := by
  rw [oneRun_rev_iff at2Stem_loopFree, at2_stem_iff]

/-- `tri id id id`: the identity on forks, undefined elsewhere. -/
theorem at2_triId_iff {x y : Tree} :
    OneRun at2G (.tri at2Id at2Id at2Id) x y ↔ (∃ l r, x = fork l r) ∧ y = x := by
  constructor
  · intro h
    cases h with
    | triL h => exact ⟨⟨_, _, rfl⟩, at2_id_iff.1 h⟩
    | triS h => exact ⟨⟨_, _, rfl⟩, at2_id_iff.1 h⟩
    | triF h => exact ⟨⟨_, _, rfl⟩, at2_id_iff.1 h⟩
  · rintro ⟨⟨l, r, rfl⟩, rfl⟩
    cases l with
    | leaf => exact .triL (at2_id_iff.2 rfl)
    | stem _ => exact .triS (at2_id_iff.2 rfl)
    | fork _ _ => exact .triF (at2_id_iff.2 rfl)

/-- `swap`: `(p, q) ↦ (△p, q) ↦ (△, (△q, p)) ↦ (△q, p) ↦ (q, p)`; the `tri`
rejects leaves and stems. -/
def at2Swap : OneProg :=
  .seq (.on at2Stem at2Id) (.seq (.tri at2Id at2Id at2Id)
    (.seq .gen (.seq at2Unit.rev (.on at2Stem.rev at2Id))))

/-- **`swap`, exactly.** -/
theorem at2_swap_iff {x y : Tree} :
    OneRun at2G at2Swap x y ↔ ∃ u v, x = fork u v ∧ y = fork v u := by
  cases x with
  | leaf =>
    simp [at2Swap, oneRun_seq_iff, oneRun_on_leaf_iff, at2_triId_iff]
  | stem t =>
    simp [at2Swap, oneRun_seq_iff, oneRun_on_stem_iff, at2_triId_iff, at2_stem_iff]
  | fork p q =>
    simp [at2Swap, oneRun_seq_iff, oneRun_on_fork_iff, at2_stem_iff, at2_id_iff, at2_triId_iff,
      at2_gen_iff, at2_unitInv_iff, at2_stemInv_iff]
    exact ⟨fun h => ⟨p, q, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h3⟩ => by subst h1 h2; exact h3⟩

theorem at2Swap_loopFree : at2Swap.loopFree = true := rfl

theorem at2_swap_fork {u v y : Tree} : OneRun at2G at2Swap (fork u v) y ↔ y = fork v u := by
  rw [at2_swap_iff]
  exact ⟨fun ⟨_, _, h1, h2⟩ => by cases h1; exact h2, fun h => ⟨u, v, rfl, h⟩⟩

/-- `assoc`: `x ↦ (x, △)` by `unit` and `swap`; then `g` rotates
`(((u, v), w), △)` into `(△, (△, ((u, (v, w)), △)))`; unwrap twice and drop the
`△` on the right. -/
def at2Assoc : OneProg :=
  .seq at2Unit (.seq at2Swap (.seq .gen (.seq at2Unit.rev (.seq at2Unit.rev
    (.seq at2Swap at2Unit.rev)))))

/-- **`assoc`, exactly.** -/
theorem at2_assoc_iff {x y : Tree} :
    OneRun at2G at2Assoc x y ↔ ∃ u v w, x = fork (fork u v) w ∧ y = fork u (fork v w) := by
  match x with
  | fork (fork u v) w =>
    simp [at2Assoc, oneRun_seq_iff, at2_unit_iff, at2_swap_fork, at2_gen_iff, at2_unitInv_iff]
    exact ⟨fun h => ⟨u, v, w, ⟨⟨rfl, rfl⟩, rfl⟩, h⟩,
      fun ⟨_, _, _, ⟨⟨h1, h2⟩, h3⟩, h4⟩ => by subst h1 h2 h3; exact h4⟩
  | leaf =>
    simp [at2Assoc, oneRun_seq_iff, at2_unit_iff, at2_gen_iff, at2_unitInv_iff, at2_swap_iff]
  | stem _ =>
    simp [at2Assoc, oneRun_seq_iff, at2_unit_iff, at2_gen_iff, at2_unitInv_iff, at2_swap_iff]
  | fork leaf _ =>
    simp [at2Assoc, oneRun_seq_iff, at2_unit_iff, at2_gen_iff, at2_unitInv_iff, at2_swap_iff]
  | fork (stem _) _ =>
    simp [at2Assoc, oneRun_seq_iff, at2_unit_iff, at2_gen_iff, at2_unitInv_iff, at2_swap_iff]

theorem at2Assoc_loopFree : at2Assoc.loopFree = true := rfl

/-- **`assocInv`, exactly.** -/
theorem at2_assocInv_iff {x y : Tree} :
    OneRun at2G at2Assoc.rev x y ↔ ∃ u v w, x = fork u (fork v w) ∧ y = fork (fork u v) w := by
  rw [oneRun_rev_iff at2Assoc_loopFree, at2_assoc_iff]
  exact ⟨fun ⟨u, v, w, h1, h2⟩ => ⟨u, v, w, h2, h1⟩, fun ⟨u, v, w, h1, h2⟩ => ⟨u, v, w, h2, h1⟩⟩

/-! ### Compiling the eval-free calculus into the seven-rule atom -/

/-- The program for each atom of `RevCore`. `eval` is not translated. -/
def at2Atom : Atom → OneProg
  | .swap => at2Swap
  | .assoc => at2Assoc
  | .assocInv => at2Assoc.rev
  | .stem => at2Stem
  | .stemInv => at2Stem.rev
  | .unit => at2Unit
  | .unitInv => at2Unit.rev
  | .eval => .gen

/-- **Each of the seven non-eval atoms is a program over the seven-rule atom**,
exactly. -/
theorem at2_atom_iff {ok : Atom → Bool} [SimOk ok] (a : Atom) (ha : a ≠ .eval) (x y : Tree) :
    OneRun at2G (at2Atom a) x y ↔ Run ok (.atom a) x y := by
  have hok : ok a = true := SimOk.ok_of_ne a ha
  cases a with
  | swap =>
    rw [at2Atom, at2_swap_iff]
    exact ⟨fun ⟨u, v, h1, h2⟩ => h1 ▸ h2 ▸ .swap u v hok,
      fun h => by cases h; exact ⟨_, _, rfl, rfl⟩⟩
  | assoc =>
    rw [at2Atom, at2_assoc_iff]
    exact ⟨fun ⟨u, v, w, h1, h2⟩ => h1 ▸ h2 ▸ .assoc u v w hok,
      fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩⟩
  | assocInv =>
    rw [at2Atom, at2_assocInv_iff]
    exact ⟨fun ⟨u, v, w, h1, h2⟩ => h1 ▸ h2 ▸ .assocInv u v w hok,
      fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩⟩
  | stem =>
    rw [at2Atom, at2_stem_iff]
    exact ⟨fun h => h ▸ .stem x hok, fun h => by cases h; rfl⟩
  | stemInv =>
    rw [at2Atom, at2_stemInv_iff]
    exact ⟨fun h => h ▸ .stemInv y hok, fun h => by cases h; rfl⟩
  | unit =>
    rw [at2Atom, at2_unit_iff]
    exact ⟨fun h => h ▸ .unit x hok, fun h => by cases h; rfl⟩
  | unitInv =>
    rw [at2Atom, at2_unitInv_iff]
    exact ⟨fun h => h ▸ .unitInv y hok, fun h => by cases h; rfl⟩
  | eval => exact absurd rfl ha

/-- The compiler: atoms by `at2Atom`, constructors to constructors. -/
def at2Compile : Prog → OneProg
  | .atom a => at2Atom a
  | .seq a b => .seq (at2Compile a) (at2Compile b)
  | .tri a b c => .tri (at2Compile a) (at2Compile b) (at2Compile c)
  | .on a b => .on (at2Compile a) (at2Compile b)
  | .loop d a => .loop d (at2Compile a)

/-- **Exact compilation into the seven-rule atom.** Every eval-free program of
`RevCore` and its translation have the same runs. -/
theorem at2_compile_iff {ok : Atom → Bool} [SimOk ok] :
    ∀ (P : Prog), P.allowed okNoEval = true →
      ∀ x y, OneRun at2G (at2Compile P) x y ↔ Run ok P x y
  | .atom a, hP, x, y => by
      have ha : a ≠ .eval := by rintro rfl; simp [Prog.allowed, okNoEval] at hP
      exact at2_atom_iff a ha x y
  | .seq a b, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := at2_compile_iff (ok := ok) a hP.1
      have ihb := at2_compile_iff (ok := ok) b hP.2
      simp only [at2Compile, oneRun_seq_iff, iha, ihb, sim_seq_iff]
  | .tri a b c, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := at2_compile_iff (ok := ok) a hP.1.1
      have ihb := at2_compile_iff (ok := ok) b hP.1.2
      have ihc := at2_compile_iff (ok := ok) c hP.2
      constructor
      · intro h
        cases h with
        | triL h => exact .triL ((iha _ _).1 h)
        | triS h => exact .triS ((ihb _ _).1 h)
        | triF h => exact .triF ((ihc _ _).1 h)
      · intro h
        cases h with
        | triL h => exact .triL ((iha _ _).2 h)
        | triS h => exact .triS ((ihb _ _).2 h)
        | triF h => exact .triF ((ihc _ _).2 h)
  | .on a b, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := at2_compile_iff (ok := ok) a hP.1
      have ihb := at2_compile_iff (ok := ok) b hP.2
      constructor
      · intro h
        cases h with
        | onL => exact .onL
        | onS h => exact .onS ((iha _ _).1 h)
        | onF h h' => exact .onF ((iha _ _).1 h) ((ihb _ _).1 h')
      · intro h
        cases h with
        | onL => exact .onL
        | onS h => exact .onS ((iha _ _).2 h)
        | onF h h' => exact .onF ((iha _ _).2 h) ((ihb _ _).2 h')
  | .loop d a, hP, x, y => by
      have ih := at2_compile_iff (ok := ok) a hP
      constructor
      · intro h
        cases h with
        | loop ht hi => exact .loop ht ((oneIter_iff_iter ih).1 hi)
      · intro h
        cases h with
        | loop ht hi => exact .loop ht ((oneIter_iff_iter ih).2 hi)

/-- **Universality on trees with the seven-rule atom.** If a reversible Turing
machine in standard form computes `f` on codes of trees, the translation of
`tapeProg M` computes `f` on trees, exactly, with `g` and `g⁻¹` as its only
atoms. -/
theorem at2_universal (M : Rtm) (hM : M.WF) (f : Tree → Option Tree) (hf : M.Computes f)
    (t y : Tree) : OneRun at2G (at2Compile (tapeProg M)) t y ↔ f t = some y := by
  rw [at2_compile_iff (ok := okNoEval) _ (allowed_tapeProg M)]
  exact tape_universal (ok := okNoEval) M hM f hf t y

/-- Non-vacuity: the translation of `tapeProg tapeGraftM` replaces the leftmost
leaf by `△△`. -/
theorem at2_graft (t y : Tree) :
    OneRun at2G (at2Compile (tapeProg tapeGraftM)) t y ↔ y = tapeGraft t := by
  rw [at2_universal tapeGraftM tapeGraftM_wf _ tapeGraftM_computes, Option.some.injEq, eq_comm]

/-- The seven-rule atom is total and not surjective (it never outputs `△`), as
`at2_unit_needs` requires, and it needs `genInv` (`at2_unitInv_invFree_needs`). -/
theorem at2_step_total_not_surj : at2Total at2G ∧ ¬ at2Surj at2G := by
  refine ⟨fun x => ⟨at2Step x, rfl⟩, fun h => ?_⟩
  obtain ⟨x, hx⟩ := h leaf
  obtain ⟨z, hz⟩ := at2Step_eq x
  change at2Step x = leaf at hx
  rw [hz] at hx
  cases hx

theorem at2_step_needs_genInv :
    ¬ ∃ Q : OneProg, Q.invFree = true ∧ ∀ y, OneRun at2G Q (fork leaf y) y :=
  fun ⟨_, hQf, hQ⟩ => at2_step_total_not_surj.2 (at2_unitInv_invFree_needs hQf hQ)

/-! ## Counting rules

An atom given by rules `l → r` between patterns. For the count only the left
sides (or only the right sides) matter: if they are pairwise disjoint and
together match every tree, there are an odd number of them. The proof cuts
trees at their root: the rules whose left side starts with a variable are split
into three (leaf, stem, fork), which keeps the parity, and the rules are then
sorted by their top constructor into three smaller covers, of single trees, of
trees, and of pairs of trees; so the statement is proved for covers of tuples
of trees (`at2_rows_odd`). -/

/-- Patterns with numbered variables. -/
inductive At2Pat where
  | var (n : Nat)
  | leaf
  | stem (p : At2Pat)
  | fork (p q : At2Pat)
  deriving DecidableEq, Repr

namespace At2Pat

/-- The instance of a pattern under a substitution. -/
def inst (σ : Nat → Tree) : At2Pat → Tree
  | var n => σ n
  | leaf => Tree.leaf
  | stem p => Tree.stem (inst σ p)
  | fork p q => Tree.fork (inst σ p) (inst σ q)

/-- Matching, reading every variable as a fresh hole. Every instance is accepted
(`mt_inst`); for a linear pattern the trees accepted are exactly the instances
(the converse is not needed here). -/
def mt : At2Pat → Tree → Bool
  | var _, _ => true
  | leaf, .leaf => true
  | stem p, .stem t => mt p t
  | fork p q, .fork a b => mt p a && mt q b
  | _, _ => false

/-- The variables, in order, with repetitions. -/
def vars : At2Pat → List Nat
  | var n => [n]
  | leaf => []
  | stem p => vars p
  | fork p q => vars p ++ vars q

/-- The number of constructor nodes. -/
def size : At2Pat → Nat
  | var _ => 0
  | leaf => 1
  | stem p => size p + 1
  | fork p q => size p + size q + 1

theorem mt_inst (σ : Nat → Tree) : ∀ p : At2Pat, mt p (inst σ p) = true
  | var _ => rfl
  | leaf => rfl
  | stem p => mt_inst σ p
  | fork p q => by simp [mt, inst, mt_inst σ p, mt_inst σ q]

theorem inst_agree {σ τ : Nat → Tree} :
    ∀ p : At2Pat, inst σ p = inst τ p → ∀ n ∈ vars p, σ n = τ n
  | var _, h, n, hn => by simp only [vars, List.mem_singleton] at hn; subst hn; exact h
  | leaf, _, _, hn => by simp [vars] at hn
  | stem p, h, n, hn => by
      simp only [inst, Tree.stem.injEq] at h
      exact inst_agree p h n hn
  | fork p q, h, n, hn => by
      simp only [inst, Tree.fork.injEq] at h
      simp only [vars, List.mem_append] at hn
      exact hn.elim (inst_agree p h.1 n) (inst_agree q h.2 n)

theorem inst_congr {σ τ : Nat → Tree} :
    ∀ p : At2Pat, (∀ n ∈ vars p, σ n = τ n) → inst σ p = inst τ p
  | var _, h => h _ (by simp [vars])
  | leaf, _ => rfl
  | stem p, h => by simp only [inst]; rw [inst_congr p h]
  | fork p q, h => by
      simp only [inst]
      rw [inst_congr p fun n hn => h n (by simp [vars, hn]),
        inst_congr q fun n hn => h n (by simp [vars, hn])]

end At2Pat

/-! ### Covers of tuples have odd size -/

/-- A row of patterns matches a tuple of trees of the same length. -/
def at2RowMt : List At2Pat → List Tree → Bool
  | [], [] => true
  | p :: ps, t :: ts => p.mt t && at2RowMt ps ts
  | _, _ => false

/-- The rows used for tuples starting with `△`. -/
def at2SubL : List At2Pat → Option (List At2Pat)
  | .leaf :: r => some r
  | .var _ :: r => some r
  | _ => none

/-- The rows used for tuples starting with a stem. -/
def at2SubS : List At2Pat → Option (List At2Pat)
  | .stem p :: r => some (p :: r)
  | .var n :: r => some (.var n :: r)
  | _ => none

/-- The rows used for tuples starting with a fork. -/
def at2SubF : List At2Pat → Option (List At2Pat)
  | .fork p q :: r => some (p :: q :: r)
  | .var n :: r => some (.var n :: .var n :: r)
  | _ => none

/-- The row starts with a variable. -/
def at2VarHead : List At2Pat → Bool
  | .var _ :: _ => true
  | _ => false

/-- The weight of a row: its constructor nodes, plus one. -/
def at2W (ρ : List At2Pat) : Nat := (ρ.map At2Pat.size).sum + 1

/-- The weight of a list of rows. -/
def at2M (rows : List (List At2Pat)) : Nat := (rows.map at2W).sum

theorem at2_subL_mt (ρ : List At2Pat) (ts : List Tree) :
    at2RowMt ρ (Tree.leaf :: ts) = ((at2SubL ρ).map (at2RowMt · ts)).getD false := by
  match ρ with
  | [] => rfl
  | .var _ :: _ => simp [at2RowMt, at2SubL, At2Pat.mt]
  | .leaf :: _ => simp [at2RowMt, at2SubL, At2Pat.mt]
  | .stem _ :: _ => simp [at2RowMt, at2SubL, At2Pat.mt]
  | .fork _ _ :: _ => simp [at2RowMt, at2SubL, At2Pat.mt]

theorem at2_subS_mt (ρ : List At2Pat) (t : Tree) (ts : List Tree) :
    at2RowMt ρ (Tree.stem t :: ts) = ((at2SubS ρ).map (at2RowMt · (t :: ts))).getD false := by
  match ρ with
  | [] => rfl
  | .var _ :: _ => simp [at2RowMt, at2SubS, At2Pat.mt]
  | .leaf :: _ => simp [at2RowMt, at2SubS, At2Pat.mt]
  | .stem _ :: _ => simp [at2RowMt, at2SubS, At2Pat.mt]
  | .fork _ _ :: _ => simp [at2RowMt, at2SubS, At2Pat.mt]

theorem at2_subF_mt (ρ : List At2Pat) (a b : Tree) (ts : List Tree) :
    at2RowMt ρ (Tree.fork a b :: ts) =
      ((at2SubF ρ).map (at2RowMt · (a :: b :: ts))).getD false := by
  match ρ with
  | [] => rfl
  | .var _ :: _ => simp [at2RowMt, at2SubF, At2Pat.mt]
  | .leaf :: _ => simp [at2RowMt, at2SubF, At2Pat.mt]
  | .stem _ :: _ => simp [at2RowMt, at2SubF, At2Pat.mt]
  | .fork _ _ :: _ => simp [at2RowMt, at2SubF, At2Pat.mt, Bool.and_assoc]

theorem at2_count_subL (rows : List (List At2Pat)) (ts : List Tree) :
    rows.countP (at2RowMt · (Tree.leaf :: ts)) = (rows.filterMap at2SubL).countP (at2RowMt · ts) := by
  rw [List.countP_filterMap]
  congr 1
  funext ρ
  rw [at2_subL_mt]

theorem at2_count_subS (rows : List (List At2Pat)) (t : Tree) (ts : List Tree) :
    rows.countP (at2RowMt · (Tree.stem t :: ts)) =
      (rows.filterMap at2SubS).countP (at2RowMt · (t :: ts)) := by
  rw [List.countP_filterMap]
  congr 1
  funext ρ
  rw [at2_subS_mt]

theorem at2_count_subF (rows : List (List At2Pat)) (a b : Tree) (ts : List Tree) :
    rows.countP (at2RowMt · (Tree.fork a b :: ts)) =
      (rows.filterMap at2SubF).countP (at2RowMt · (a :: b :: ts)) := by
  rw [List.countP_filterMap]
  congr 1
  funext ρ
  rw [at2_subF_mt]

/-- Splitting the rows that start with a variable into three keeps the parity. -/
theorem at2_sub_length : ∀ (rows : List (List At2Pat)), (∀ ρ ∈ rows, ρ ≠ []) →
    (rows.filterMap at2SubL).length + (rows.filterMap at2SubS).length +
      (rows.filterMap at2SubF).length = rows.length + 2 * rows.countP at2VarHead
  | [], _ => rfl
  | ρ :: rows, h => by
      have ih := at2_sub_length rows fun ρ' hρ' => h ρ' (List.mem_cons_of_mem _ hρ')
      have hρ := h ρ (List.mem_cons_self ..)
      match ρ, hρ with
      | .var _ :: _, _ =>
        simp only [List.filterMap_cons, at2SubL, at2SubS, at2SubF, List.length_cons,
          List.countP_cons, at2VarHead]
        simp; omega
      | .leaf :: _, _ =>
        simp only [List.filterMap_cons, at2SubL, at2SubS, at2SubF, List.length_cons,
          List.countP_cons, at2VarHead]
        simp; omega
      | .stem _ :: _, _ =>
        simp only [List.filterMap_cons, at2SubL, at2SubS, at2SubF, List.length_cons,
          List.countP_cons, at2VarHead]
        simp; omega
      | .fork _ _ :: _, _ =>
        simp only [List.filterMap_cons, at2SubL, at2SubS, at2SubF, List.length_cons,
          List.countP_cons, at2VarHead]
        simp; omega

theorem at2_M_filterMap (f : List At2Pat → Option (List At2Pat)) :
    ∀ rows : List (List At2Pat),
      at2M (rows.filterMap f) = (rows.map fun ρ => ((f ρ).map at2W).getD 0).sum
  | [] => rfl
  | ρ :: rows => by
      have ih := at2_M_filterMap f rows
      unfold at2M at ih ⊢
      rw [List.filterMap_cons, List.map_cons, List.sum_cons]
      cases h : f ρ with
      | none => simpa using ih
      | some r => simp [ih]

theorem at2_sum_lt {g w : List At2Pat → Nat} :
    ∀ rows : List (List At2Pat), (∀ ρ ∈ rows, g ρ ≤ w ρ) → (∃ ρ ∈ rows, g ρ < w ρ) →
      (rows.map g).sum < (rows.map w).sum
  | [], _, ⟨_, h, _⟩ => by cases h
  | ρ :: rows, hle, ⟨ρ', hρ', hlt⟩ => by
      simp only [List.map_cons, List.sum_cons]
      have hle' : ∀ ρ ∈ rows, g ρ ≤ w ρ := fun ρ h => hle ρ (List.mem_cons_of_mem _ h)
      have hsum : (rows.map g).sum ≤ (rows.map w).sum := by
        clear hlt hρ' hle
        induction rows with
        | nil => exact Nat.le_refl _
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]
          have := hle' a (List.mem_cons_self ..)
          have := ih fun ρ h => hle' ρ (List.mem_cons_of_mem _ h)
          omega
      rcases List.mem_cons.1 hρ' with h | h
      · subst h; have := hle ρ' (List.mem_cons_self ..); omega
      · have := at2_sum_lt rows hle' ⟨ρ', h, hlt⟩
        have := hle ρ (List.mem_cons_self ..)
        omega

theorem at2_W_cons (p : At2Pat) (r : List At2Pat) : at2W (p :: r) = p.size + at2W r := by
  simp [at2W]; omega

theorem at2_M_sub {f : List At2Pat → Option (List At2Pat)}
    (hf : ∀ ρ, ((f ρ).map at2W).getD 0 ≤ at2W ρ)
    (hlt : ∀ ρ, at2VarHead ρ = false → ((f ρ).map at2W).getD 0 < at2W ρ)
    {rows : List (List At2Pat)} (h : ∃ ρ ∈ rows, at2VarHead ρ = false) :
    at2M (rows.filterMap f) < at2M rows := by
  rw [at2_M_filterMap]
  obtain ⟨ρ, hρ, hv⟩ := h
  exact at2_sum_lt rows (fun ρ _ => hf ρ) ⟨ρ, hρ, hlt ρ hv⟩

theorem at2_subL_le (ρ : List At2Pat) : ((at2SubL ρ).map at2W).getD 0 ≤ at2W ρ := by
  match ρ with
  | [] => simp [at2SubL]
  | .var _ :: _ => simp [at2SubL, at2_W_cons, At2Pat.size]
  | .leaf :: _ => simp [at2SubL, at2_W_cons, At2Pat.size]
  | .stem _ :: _ => simp [at2SubL]
  | .fork _ _ :: _ => simp [at2SubL]

theorem at2_subL_lt (ρ : List At2Pat) (h : at2VarHead ρ = false) :
    ((at2SubL ρ).map at2W).getD 0 < at2W ρ := by
  match ρ with
  | [] => simp [at2SubL, at2W]
  | .var _ :: _ => simp [at2VarHead] at h
  | .leaf :: _ => simp [at2SubL, at2_W_cons, At2Pat.size]
  | .stem _ :: _ => simp [at2SubL, at2W]
  | .fork _ _ :: _ => simp [at2SubL, at2W]

theorem at2_subS_le (ρ : List At2Pat) : ((at2SubS ρ).map at2W).getD 0 ≤ at2W ρ := by
  match ρ with
  | [] => simp [at2SubS]
  | .var _ :: _ => simp [at2SubS, at2_W_cons, At2Pat.size]
  | .leaf :: _ => simp [at2SubS]
  | .stem _ :: _ => simp [at2SubS, at2_W_cons, At2Pat.size]
  | .fork _ _ :: _ => simp [at2SubS]

theorem at2_subS_lt (ρ : List At2Pat) (h : at2VarHead ρ = false) :
    ((at2SubS ρ).map at2W).getD 0 < at2W ρ := by
  match ρ with
  | [] => simp [at2SubS, at2W]
  | .var _ :: _ => simp [at2VarHead] at h
  | .leaf :: _ => simp [at2SubS, at2W]
  | .stem _ :: _ => simp [at2SubS, at2_W_cons, At2Pat.size]
  | .fork _ _ :: _ => simp [at2SubS, at2W]

theorem at2_subF_le (ρ : List At2Pat) : ((at2SubF ρ).map at2W).getD 0 ≤ at2W ρ := by
  match ρ with
  | [] => simp [at2SubF]
  | .var _ :: _ => simp [at2SubF, at2_W_cons, At2Pat.size]
  | .leaf :: _ => simp [at2SubF]
  | .stem _ :: _ => simp [at2SubF]
  | .fork _ _ :: _ => simp [at2SubF, at2_W_cons, At2Pat.size]; omega

theorem at2_subF_lt (ρ : List At2Pat) (h : at2VarHead ρ = false) :
    ((at2SubF ρ).map at2W).getD 0 < at2W ρ := by
  match ρ with
  | [] => simp [at2SubF, at2W]
  | .var _ :: _ => simp [at2VarHead] at h
  | .leaf :: _ => simp [at2SubF, at2W]
  | .stem _ :: _ => simp [at2SubF, at2W]
  | .fork _ _ :: _ => simp [at2SubF, at2_W_cons, At2Pat.size]; omega

theorem at2_subL_len {n : Nat} {rows : List (List At2Pat)} (h : ∀ ρ ∈ rows, ρ.length = n + 1) :
    ∀ r ∈ rows.filterMap at2SubL, r.length = n := by
  intro r hr
  obtain ⟨ρ, hρ, he⟩ := List.mem_filterMap.1 hr
  have := h ρ hρ
  match ρ, he with
  | .leaf :: _, rfl => simpa using this
  | .var _ :: _, rfl => simpa using this

theorem at2_subS_len {n : Nat} {rows : List (List At2Pat)} (h : ∀ ρ ∈ rows, ρ.length = n + 1) :
    ∀ r ∈ rows.filterMap at2SubS, r.length = n + 1 := by
  intro r hr
  obtain ⟨ρ, hρ, he⟩ := List.mem_filterMap.1 hr
  have := h ρ hρ
  match ρ, he with
  | .stem _ :: _, rfl => simpa using this
  | .var _ :: _, rfl => simpa using this

theorem at2_subF_len {n : Nat} {rows : List (List At2Pat)} (h : ∀ ρ ∈ rows, ρ.length = n + 1) :
    ∀ r ∈ rows.filterMap at2SubF, r.length = n + 2 := by
  intro r hr
  obtain ⟨ρ, hρ, he⟩ := List.mem_filterMap.1 hr
  have := h ρ hρ
  match ρ, he with
  | .fork _ _ :: _, rfl => simp at this ⊢; omega
  | .var _ :: _, rfl => simp at this ⊢; omega

/-- **Disjoint covers of tuples have odd size.** If every tuple of `n` trees is
matched by exactly one of the rows, there are an odd number of rows. -/
theorem at2_rows_odd : ∀ (K n : Nat) (rows : List (List At2Pat)), 2 * at2M rows + n ≤ K →
    (∀ ρ ∈ rows, ρ.length = n) →
    (∀ ts : List Tree, ts.length = n → rows.countP (at2RowMt · ts) = 1) →
    rows.length % 2 = 1
  | K, 0, rows, _, hlen, hcov => by
      have h0 : ∀ ρ ∈ rows, ρ = [] := fun ρ hρ => List.eq_nil_of_length_eq_zero (hlen ρ hρ)
      have hc := hcov [] rfl
      rw [List.countP_eq_length.2 (fun ρ hρ => by rw [h0 ρ hρ]; rfl)] at hc
      rw [hc]
  | 0, n + 1, rows, hK, _, _ => by omega
  | K + 1, n + 1, rows, hK, hlen, hcov => by
      by_cases hall : ∀ ρ ∈ rows, at2VarHead ρ = true
      · -- every row starts with a variable: drop the first coordinate
        have htail : ∀ ρ ∈ rows, ∀ t ts, at2RowMt ρ (t :: ts) = at2RowMt ρ.tail ts := by
          intro ρ hρ t ts
          have := hall ρ hρ
          match ρ, this with
          | .var _ :: _, _ => simp [at2RowMt, At2Pat.mt]
        have hW : ∀ ρ ∈ rows, at2W ρ.tail = at2W ρ := by
          intro ρ hρ
          have := hall ρ hρ
          match ρ, this with
          | .var _ :: _, _ => simp [at2_W_cons, At2Pat.size]
        have hM : at2M (rows.map List.tail) = at2M rows := by
          simp only [at2M, List.map_map]
          congr 1
          exact List.map_congr_left fun ρ hρ => hW ρ hρ
        have := at2_rows_odd K n (rows.map List.tail) (by omega)
          (fun r hr => by
            obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hr
            have := hlen ρ hρ
            simp [this])
          (fun ts hts => by
            rw [List.countP_map]
            have := hcov (Tree.leaf :: ts) (by simp [hts])
            rw [← this]
            exact List.countP_congr fun ρ hρ => by simp [htail ρ hρ])
        simpa using this
      · have hex : ∃ ρ ∈ rows, at2VarHead ρ = false := by
          refine Classical.byContradiction fun hn => hall fun ρ hρ => ?_
          cases h : at2VarHead ρ
          · exact absurd ⟨ρ, hρ, h⟩ hn
          · rfl
        have hL := at2_M_sub at2_subL_le at2_subL_lt hex
        have hS := at2_M_sub at2_subS_le at2_subS_lt hex
        have hF := at2_M_sub at2_subF_le at2_subF_lt hex
        have oL := at2_rows_odd K n (rows.filterMap at2SubL) (by omega) (at2_subL_len hlen)
          (fun ts hts => by
            rw [← at2_count_subL]; exact hcov _ (by simp [hts]))
        have oS := at2_rows_odd K (n + 1) (rows.filterMap at2SubS) (by omega) (at2_subS_len hlen)
          (fun ts hts => by
            match ts, hts with
            | t :: ts, hts =>
              rw [← at2_count_subS]; exact hcov _ (by simpa using hts))
        have oF := at2_rows_odd K (n + 2) (rows.filterMap at2SubF) (by omega) (at2_subF_len hlen)
          (fun ts hts => by
            match ts, hts with
            | a :: b :: ts, hts =>
              rw [← at2_count_subF]; exact hcov _ (by simp at hts ⊢; omega))
        have hl := at2_sub_length rows fun ρ hρ hn => by
          have := hlen ρ hρ; rw [hn] at this; cases this
        omega

/-- **Disjoint covers by patterns have odd size.** If every tree is matched by
exactly one of the patterns, there are an odd number of them. -/
theorem at2_cover_odd (pats : List At2Pat) (h : ∀ x, pats.countP (·.mt x) = 1) :
    pats.length % 2 = 1 := by
  have := at2_rows_odd _ 1 (pats.map fun p => [p]) (Nat.le_refl _)
    (fun ρ hρ => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hρ; rfl)
    (fun ts hts => by
      match ts, hts with
      | [x], _ =>
        rw [List.countP_map]
        rw [← h x]
        exact List.countP_congr fun p _ => by simp [at2RowMt])
  simpa using this

/-! ### Atoms given by rules -/

/-- The atom of a list of rules `l → r`: it maps every instance `l σ` to `r σ`. -/
def at2RuleG (rules : List (At2Pat × At2Pat)) (x y : Tree) : Prop :=
  ∃ lr ∈ rules, ∃ σ : Nat → Tree, lr.1.inst σ = x ∧ lr.2.inst σ = y

/-- Well-formed rule lists: no tree is matched by two left sides, none by two
right sides, and the two sides of every rule have the same variables. -/
structure At2WF (rules : List (At2Pat × At2Pat)) : Prop where
  disjL : ∀ x, rules.countP (fun lr => lr.1.mt x) ≤ 1
  disjR : ∀ y, rules.countP (fun lr => lr.2.mt y) ≤ 1
  vars : ∀ lr ∈ rules, ∀ n, n ∈ lr.1.vars ↔ n ∈ lr.2.vars

theorem at2_countP_le_one {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.countP p ≤ 1 → ∀ {a b : α}, a ∈ l → b ∈ l → p a = true → p b = true → a = b
  | [], _, _, _, ha, _, _, _ => by cases ha
  | c :: l, h, a, b, ha, hb, hpa, hpb => by
      rw [List.countP_cons] at h
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · have := List.countP_pos_iff.2 ⟨b, hb', hpb⟩
        simp only [hpa, ↓reduceIte] at h; omega
      · have := List.countP_pos_iff.2 ⟨a, ha', hpa⟩
        simp only [hpb, ↓reduceIte] at h; omega
      · exact at2_countP_le_one (by split at h <;> omega) ha' hb' hpa hpb

theorem at2_rule_fun {rules : List (At2Pat × At2Pat)} (hw : At2WF rules) :
    ∀ x y y', at2RuleG rules x y → at2RuleG rules x y' → y = y' := by
  rintro x y y' ⟨lr, hlr, σ, h1, h2⟩ ⟨lr', hlr', σ', h1', h2'⟩
  have := at2_countP_le_one (hw.disjL x) hlr hlr' (h1 ▸ At2Pat.mt_inst σ _)
    (h1' ▸ At2Pat.mt_inst σ' _)
  subst this
  rw [← h2, ← h2']
  exact At2Pat.inst_congr _ fun n hn =>
    At2Pat.inst_agree _ (h1.trans h1'.symm) n ((hw.vars lr hlr n).2 hn)

theorem at2_rule_inj {rules : List (At2Pat × At2Pat)} (hw : At2WF rules) :
    ∀ x x' y, at2RuleG rules x y → at2RuleG rules x' y → x = x' := by
  rintro x x' y ⟨lr, hlr, σ, h1, h2⟩ ⟨lr', hlr', σ', h1', h2'⟩
  have := at2_countP_le_one (hw.disjR y) hlr hlr' (h2 ▸ At2Pat.mt_inst σ _)
    (h2' ▸ At2Pat.mt_inst σ' _)
  subst this
  rw [← h1, ← h1']
  exact At2Pat.inst_congr _ fun n hn =>
    At2Pat.inst_agree _ (h2.trans h2'.symm) n ((hw.vars lr hlr n).1 hn)

/-- If the atom is total, its left sides cover every tree exactly once. -/
theorem at2_rule_coverL {rules : List (At2Pat × At2Pat)} (hw : At2WF rules)
    (hT : at2Total (at2RuleG rules)) (x : Tree) : (rules.map Prod.fst).countP (·.mt x) = 1 := by
  rw [List.countP_map]
  obtain ⟨_, lr, hlr, σ, h1, _⟩ := hT x
  have hpos := (List.countP_pos_iff (p := fun lr : At2Pat × At2Pat => lr.1.mt x)).2
    ⟨lr, hlr, h1 ▸ At2Pat.mt_inst σ _⟩
  have := hw.disjL x
  exact Nat.le_antisymm this hpos

/-- If the atom is surjective, its right sides cover every tree exactly once. -/
theorem at2_rule_coverR {rules : List (At2Pat × At2Pat)} (hw : At2WF rules)
    (hS : at2Surj (at2RuleG rules)) (y : Tree) : (rules.map Prod.snd).countP (·.mt y) = 1 := by
  rw [List.countP_map]
  obtain ⟨_, lr, hlr, σ, _, h2⟩ := hS y
  have hpos := (List.countP_pos_iff (p := fun lr : At2Pat × At2Pat => lr.2.mt y)).2
    ⟨lr, hlr, h2 ▸ At2Pat.mt_inst σ _⟩
  have := hw.disjR y
  exact Nat.le_antisymm this hpos

/-- **An atom given by rules that defines `unit` has an odd number of rules**,
with or without `genInv`: by `at2_unit_needs` it is total or surjective, so its
left or its right sides cover every tree exactly once (`at2_cover_odd`). -/
theorem at2_rules_odd {rules : List (At2Pat × At2Pat)} (hw : At2WF rules) {P : OneProg}
    (hP : ∀ x, OneRun (at2RuleG rules) P x (fork leaf x)) : rules.length % 2 = 1 := by
  rcases at2_unit_needs (at2_rule_fun hw) (at2_rule_inj hw) hP with ⟨hT, _⟩ | ⟨hS, _⟩
  · simpa using at2_cover_odd _ (at2_rule_coverL hw hT)
  · simpa using at2_cover_odd _ (at2_rule_coverR hw hS)

/-! ### One rule is not enough -/

/-- Leaves of the constructor part of a pattern. -/
def At2Pat.nL : At2Pat → Nat
  | .var _ => 0
  | .leaf => 1
  | .stem p => p.nL
  | .fork p q => p.nL + q.nL

/-- Stems of the constructor part of a pattern. -/
def At2Pat.nS : At2Pat → Nat
  | .var _ => 0
  | .leaf => 0
  | .stem p => p.nS + 1
  | .fork p q => p.nS + q.nS

theorem At2Pat.nLeaves_inst (σ : Nat → Tree) : ∀ p : At2Pat,
    nLeaves (p.inst σ) = (p.vars.map fun n => nLeaves (σ n)).sum + p.nL
  | .var _ => by simp [inst, vars, nL]
  | .leaf => rfl
  | .stem p => by simp only [inst, vars, nL, nLeaves]; exact nLeaves_inst σ p
  | .fork p q => by
      simp only [inst, vars, nL, nLeaves, List.map_append, List.sum_append,
        nLeaves_inst σ p, nLeaves_inst σ q]
      omega

theorem At2Pat.nStems_inst (σ : Nat → Tree) : ∀ p : At2Pat,
    nStems (p.inst σ) = (p.vars.map fun n => nStems (σ n)).sum + p.nS
  | .var _ => by simp [inst, vars, nS]
  | .leaf => rfl
  | .stem p => by
      simp only [inst, vars, nS, nStems, nStems_inst σ p]
      omega
  | .fork p q => by
      simp only [inst, vars, nS, nStems, List.map_append, List.sum_append,
        nStems_inst σ p, nStems_inst σ q]
      omega

theorem at2_pat_cover_var {p : At2Pat} (h : ∀ x, p.mt x = true) : ∃ n, p = .var n := by
  cases p with
  | var n => exact ⟨n, rfl⟩
  | leaf => exact absurd (h (stem leaf)) (by simp [At2Pat.mt])
  | stem _ => exact absurd (h leaf) (by simp [At2Pat.mt])
  | fork _ _ => exact absurd (h leaf) (by simp [At2Pat.mt])

theorem at2_nodup_single {l : List Nat} {n : Nat} (hl : l.Nodup) (h : ∀ m, m ∈ l ↔ m = n) :
    l = [n] := by
  match l, hl with
  | [], _ => exact absurd ((h n).2 rfl) (by simp)
  | a :: t, hl =>
    have ha : a = n := (h a).1 (List.mem_cons_self ..)
    subst ha
    cases t with
    | nil => rfl
    | cons b t =>
      have hb : b = a := (h b).1 (by simp)
      subst hb
      exact absurd (List.mem_cons_self ..) (List.nodup_cons.1 hl).1

/-- In a rule `var n → r` with `r` linear on the variable `n`, the shift is that of
`r`'s constructors. -/
theorem at2_single_shift {l r : At2Pat} {n : Nat} (hl : l = .var n) (hr : r.vars = [n])
    (σ : Nat → Tree) :
    oneShiftL (l.inst σ) (r.inst σ) = r.nL ∧ oneShiftS (l.inst σ) (r.inst σ) = r.nS := by
  subst hl
  simp only [oneShiftL, oneShiftS, At2Pat.inst, At2Pat.nLeaves_inst, At2Pat.nStems_inst, hr,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **One linear rule is not enough.** An atom given by a single well-formed
linear rule that defines `unit` (the runs `x ↦ (△, x)`) does not also map `△` to
`△△`: by `at2_unit_needs` one side of the rule matches every tree, so it is a
variable, and then every step shifts (leaves, stems) by the same vector
(`one_constShift_not_both`). -/
theorem at2_rules_ne_one {rules : List (At2Pat × At2Pat)} (hw : At2WF rules)
    (hlin : ∀ lr ∈ rules, lr.1.vars.Nodup ∧ lr.2.vars.Nodup) {P : OneProg}
    (hP : ∀ x, OneRun (at2RuleG rules) P x (fork leaf x))
    (hQ : ∃ Q, OneRun (at2RuleG rules) Q leaf (stem leaf)) : rules.length ≠ 1 := by
  intro h1
  match rules, h1, hw, hlin, hP, hQ with
  | [(l, r)], _, hw, hlin, hP, hQ =>
    have hmem : (l, r) ∈ [(l, r)] := List.mem_singleton.2 rfl
    have hvars := hw.vars _ hmem
    have hl := (hlin _ hmem).1
    have hr := (hlin _ hmem).2
    suffices key : ∃ cL cS : Int, ∀ x y, at2RuleG [(l, r)] x y →
        oneShiftL x y = cL ∧ oneShiftS x y = cS by
      obtain ⟨cL, cS, hc⟩ := key
      exact one_constShift_not_both hc ⟨hQ, ⟨P, hP leaf⟩⟩
    rcases at2_unit_needs (at2_rule_fun hw) (at2_rule_inj hw) hP with ⟨hT, _⟩ | ⟨hS, _⟩
    · have hcov : ∀ x, l.mt x = true := fun x => by
        have := at2_rule_coverL hw hT x
        simpa using this
      obtain ⟨n, rfl⟩ := at2_pat_cover_var hcov
      have hrv : r.vars = [n] := at2_nodup_single hr fun m => by
        rw [← hvars m]; simp [At2Pat.vars]
      refine ⟨r.nL, r.nS, ?_⟩
      rintro x y ⟨lr, hlr, σ, h1, h2⟩
      rw [List.mem_singleton] at hlr
      subst hlr h1 h2
      exact at2_single_shift rfl hrv σ
    · have hcov : ∀ y, r.mt y = true := fun y => by
        have := at2_rule_coverR hw hS y
        simpa using this
      obtain ⟨n, rfl⟩ := at2_pat_cover_var hcov
      have hlv : l.vars = [n] := at2_nodup_single hl fun m => by
        rw [hvars m]; simp [At2Pat.vars]
      refine ⟨-(l.nL : Int), -(l.nS : Int), ?_⟩
      rintro x y ⟨lr, hlr, σ, h1, h2⟩
      rw [List.mem_singleton] at hlr
      subst hlr h1 h2
      have := at2_single_shift rfl hlv σ
      simp only [oneShiftL, oneShiftS] at this ⊢
      omega

/-- **A universal atom given by linear rules has an odd number of rules, at
least three.** Only `unit` and `△ ↦ △△` are used. -/
theorem at2_rules_count {rules : List (At2Pat × At2Pat)} (hw : At2WF rules)
    (hlin : ∀ lr ∈ rules, lr.1.vars.Nodup ∧ lr.2.vars.Nodup) {P : OneProg}
    (hP : ∀ x, OneRun (at2RuleG rules) P x (fork leaf x))
    (hQ : ∃ Q, OneRun (at2RuleG rules) Q leaf (stem leaf)) :
    rules.length % 2 = 1 ∧ 3 ≤ rules.length := by
  have h1 := at2_rules_odd hw hP
  have h2 := at2_rules_ne_one hw hlin hP hQ
  omega

/-! ### The seven-rule atom as a rule list -/

/-- Two patterns overlap (read with fresh holes). -/
def At2Pat.ov : At2Pat → At2Pat → Bool
  | .var _, _ => true
  | _, .var _ => true
  | .leaf, .leaf => true
  | .stem p, .stem q => ov p q
  | .fork p q, .fork p' q' => ov p p' && ov q q'
  | _, _ => false

theorem At2Pat.ov_of_mt :
    ∀ (p q : At2Pat) (x : Tree), p.mt x = true → q.mt x = true → p.ov q = true := by
  intro p
  induction p with
  | var _ => intro q _ _ _; cases q <;> rfl
  | leaf =>
    intro q x hp hq
    cases q with
    | var _ => rfl
    | leaf => rfl
    | stem _ => cases x <;> simp [mt] at hp hq
    | fork _ _ => cases x <;> simp [mt] at hp hq
  | stem p ih =>
    intro q x hp hq
    cases q with
    | var _ => rfl
    | leaf => cases x <;> simp [mt] at hp hq
    | stem q => cases x with
      | stem t => exact ih q t hp hq
      | leaf => simp [mt] at hp
      | fork _ _ => simp [mt] at hp
    | fork _ _ => cases x <;> simp [mt] at hp hq
  | fork p p' ih ih' =>
    intro q x hp hq
    cases q with
    | var _ => rfl
    | leaf => cases x <;> simp [mt] at hp hq
    | stem _ => cases x <;> simp [mt] at hp hq
    | fork q q' => cases x with
      | fork a b =>
        simp only [mt, Bool.and_eq_true] at hp hq
        simp [ov, ih q a hp.1 hq.1, ih' q' b hp.2 hq.2]
      | leaf => simp [mt] at hp
      | stem _ => simp [mt] at hp

/-- Pairwise non-overlapping patterns match every tree at most once. -/
theorem at2_countP_le_one_of_pairwise :
    ∀ {pats : List At2Pat}, pats.Pairwise (fun p q => p.ov q = false) →
      ∀ x, pats.countP (·.mt x) ≤ 1
  | [], _, _ => by simp
  | p :: ps, h, x => by
      rw [List.pairwise_cons] at h
      rw [List.countP_cons]
      by_cases hp : p.mt x = true
      · have : ps.countP (·.mt x) = 0 := List.countP_eq_zero.2 fun q hq hqx => by
          have := At2Pat.ov_of_mt p q x hp hqx
          rw [h.1 q hq] at this
          cases this
        simp [this, hp]
      · have := at2_countP_le_one_of_pairwise h.2 x
        simp [hp]; omega

/-- **The seven-rule atom as rules.** Variables are numbered left to right in
each left side. -/
def at2Rules : List (At2Pat × At2Pat) :=
  [ (.leaf, .fork .leaf .leaf),
    (.stem (.var 0), .fork .leaf (.stem (.var 0))),
    (.fork .leaf (.var 0), .fork .leaf (.fork .leaf (.stem (.var 0)))),
    (.fork (.stem (.var 0)) (.var 1), .fork .leaf (.fork (.stem (.var 1)) (.var 0))),
    (.fork (.fork .leaf (.var 0)) (.var 1), .fork .leaf (.fork (.fork .leaf (.var 0)) (.var 1))),
    (.fork (.fork (.stem (.var 0)) (.var 1)) (.var 2),
      .fork .leaf (.fork (.fork (.stem (.var 0)) (.var 1)) (.var 2))),
    (.fork (.fork (.fork (.var 0) (.var 1)) (.var 2)) (.var 3),
      .fork .leaf (.fork .leaf (.fork (.fork (.var 0) (.fork (.var 1) (.var 2))) (.var 3)))) ]

theorem at2Rules_length : at2Rules.length = 7 := rfl

theorem at2Rules_linear : ∀ lr ∈ at2Rules, lr.1.vars.Nodup ∧ lr.2.vars.Nodup := by decide

/-- **The rule list is well formed**: left sides pairwise disjoint, right sides
pairwise disjoint, same variables on both sides. -/
theorem at2Rules_wf : At2WF at2Rules where
  disjL x := by
    have := at2_countP_le_one_of_pairwise (pats := at2Rules.map Prod.fst) (by decide) x
    rwa [List.countP_map] at this
  disjR y := by
    have := at2_countP_le_one_of_pairwise (pats := at2Rules.map Prod.snd) (by decide) y
    rwa [List.countP_map] at this
  vars lr hlr n := by
    have hp : ∀ lr ∈ at2Rules, lr.1.vars.Perm lr.2.vars := by decide
    exact (hp lr hlr).mem_iff

/-- **The rule list denotes `at2Step`.** -/
theorem at2Rules_G (x y : Tree) : at2RuleG at2Rules x y ↔ at2G x y := by
  constructor
  · rintro ⟨lr, hlr, σ, rfl, rfl⟩
    simp only [at2Rules, List.mem_cons, List.mem_nil_iff, or_false] at hlr
    rcases hlr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rintro rfl
    have m : ∀ k (h : k < at2Rules.length), at2Rules[k] ∈ at2Rules := fun k h => List.getElem_mem h
    match x with
    | leaf => exact ⟨_, m 0 (by decide), fun _ => leaf, rfl, rfl⟩
    | stem t => exact ⟨_, m 1 (by decide), fun _ => t, rfl, rfl⟩
    | fork leaf y => exact ⟨_, m 2 (by decide), fun _ => y, rfl, rfl⟩
    | fork (stem s) y =>
      exact ⟨_, m 3 (by decide), fun n => if n = 0 then s else y, rfl, rfl⟩
    | fork (fork leaf z) y =>
      exact ⟨_, m 4 (by decide), fun n => if n = 0 then z else y, rfl, rfl⟩
    | fork (fork (stem s) c) y =>
      exact ⟨_, m 5 (by decide), fun n => if n = 0 then s else if n = 1 then c else y, rfl, rfl⟩
    | fork (fork (fork a b) c) y =>
      exact ⟨_, m 6 (by decide),
        fun n => if n = 0 then a else if n = 1 then b else if n = 2 then c else y, rfl, rfl⟩

theorem at2Rules_G_eq : at2RuleG at2Rules = at2G :=
  funext fun x => funext fun y => propext (at2Rules_G x y)

/-- **Seven rules, between three and seven.** The rule list `at2Rules` is well
formed and linear, has seven rules, and its atom compiles every eval-free
program of `RevCore` exactly; and every well-formed linear rule list whose atom
has programs for `unit` and for `△ ↦ △△` has an odd number of rules, at least
three. So the least number of linear rules of a one-atom basis in this sense is
three, five or seven. -/
theorem at2_rule_bounds :
    (At2WF at2Rules ∧ (∀ lr ∈ at2Rules, lr.1.vars.Nodup ∧ lr.2.vars.Nodup) ∧
      at2Rules.length = 7 ∧
      ∀ {ok : Atom → Bool} [SimOk ok] (P : Prog), P.allowed okNoEval = true →
        ∀ x y, OneRun (at2RuleG at2Rules) (at2Compile P) x y ↔ Run ok P x y) ∧
    (∀ rules : List (At2Pat × At2Pat), At2WF rules →
      (∀ lr ∈ rules, lr.1.vars.Nodup ∧ lr.2.vars.Nodup) →
      ∀ P : OneProg, (∀ x, OneRun (at2RuleG rules) P x (fork leaf x)) →
      (∃ Q, OneRun (at2RuleG rules) Q leaf (stem leaf)) →
      rules.length % 2 = 1 ∧ 3 ≤ rules.length) := by
  refine ⟨⟨at2Rules_wf, at2Rules_linear, rfl, fun P hP x y => ?_⟩,
    fun rules hw hlin P hP hQ => at2_rules_count hw hlin hP hQ⟩
  rw [at2Rules_G_eq]
  exact at2_compile_iff P hP x y

end RevCore
end TreeCalculus

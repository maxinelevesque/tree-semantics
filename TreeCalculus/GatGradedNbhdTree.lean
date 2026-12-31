/-
# Budget neighbourhoods computed by trees

The computational instance of `GatGradedNbhd`. Worlds are trees. A tree `p`
is a test: it accepts `w` when `p w` evaluates to `tt`. `p` is sound for a
set `X` when every tree it accepts (at any cost) is in `X`. The neighbourhoods
of `w` at budget `r` are the sets with a sound test that accepts `w` within
`r` steps:

  `X ∈ ν_r(w)  :⟺  ∃ p, (∃ m ≤ r, EvalC p w tt m) ∧ ∀ v, Eval p v tt → v ∈ X`   (`gnsNu`).

Cost is `EvalC`, which counts every rule application, the cost model of
`GatRefl` and `GatBudgetLogic` (not disp's count).

**The graded axioms hold, with explicit grades.** `ν` is monotone in the
budget and upward closed (`gnsNu_mono`, `gnsNu_up`), reflexive because a sound
test that accepts `w` puts `w` in `X` (`gnsNu_refl`), and has the whole space
from budget 1 on, by the test `K tt` (`gnsNu_top`); at budget 0 it has no
neighbourhood at all, since every run costs at least one step
(`gnsNu_zero`). Conjunction has the constant 7 (`gnsNu_conj`):

  `X ∈ ν_r(w) → Y ∈ ν_s(w) → X ∩ Y ∈ ν_{r+s+7}(w)`.

The constant comes from an actual tree. `gnsAndT p q` is `S (S (K sel) p) q`
with round 9's selector `sel = gnbSel isTT`: on `w` it runs `p w`, selects
`isTT` from the verdict `tt` (and `K ff` from anything else), runs `q w`, and
applies the selection to that answer. Its accepting runs are exactly
(`gnsAndT_run`, `gnsAndT_inv`):

  `EvalC (gnsAndT p q) w tt m ↔ ∃ m₁ m₂, EvalC p w tt m₁ ∧ EvalC q w tt m₂ ∧ m = m₁ + m₂ + 7`,

counted as 1 (outer `S`) + 1 (inner `S`) + 1 (`K`) + 2 (selector on `tt`) +
2 (`isTT` on `tt`). Shifting grades by 7 gives a budget frame for the monoid
`(ℕ, +, 0)` (`gnsNu_budget`), so the graded logic `GnsPf` of
`GatGradedNbhd` is sound for it (`gnsNu_sound`).

**The ungraded conjunction fails, as predicted.** At the world
`w₀ = △ tt leaf`, the sets `X = {△ tt b}` and `Y = {△ a leaf}` are both
neighbourhoods at budget 3 (tests `gnsPX`, `gnsPY`), and their intersection
is not (`gnsNu_not_max`): every tree that accepts `w₀` within 3 steps also
accepts `△ leaf leaf` or `△ tt tt` (`gnsW0_runs`, a case analysis of all runs
of cost at most 3 on `w₀`). So `□₃ p ∧ □₃ q → □₃ (p ∧ q)` fails at `w₀`
with `max 3 3 = 3`, while `□₁₃ (p ∧ q)` holds there. In the shifted frame,
`□₁₀ p ∧ □₁₀ q → □₁₀ (p ∧ q)` is not valid, hence not a theorem of the graded
logic (`gnsPf_not_C`): the logic is not the ungraded monotone logic with
grades decorating it. N fails only at grade 0 (there are no budget-0
neighbourhoods); it holds at every positive budget (`gnsNu_top` and
monotonicity).

**Relation to round 9.** `GatBudgetLogic`'s conjunction tree `gnbAndOf C`
works on worlds that are already pairs: it runs `C` on both components, with
constant 5. In the present frame it is a sound test, at pair worlds, for
`gnsPairSet C`, the pairs whose components `C` both accepts, together with
the stray tree `tt`: `gnbAndOf C` also accepts `tt` (in two steps, through
its triage's `stem` branch), which round 9's statements, all about pairs, do
not see (`gnsPair_sound`, `gnsPair_tt`). So `C` accepting `a` within `r` and
`b` within `s` gives `gnsPairSet C ∈ ν_{r+s+5}(△ a b)` (`gnsPair_nb`), and for
the checker tree this is `gnbProv2` read as a neighbourhood statement
(`gnsCheck_nb`): `gnbProv2 P k J₁ J₂` gives certificates `d₁`, `d₂` with
`gnsPairSet gxCheckT ∈ ν_k(△ ⌜d₁⌝ ⌜d₂⌝)`. The constants differ because the
problems differ: 5 sequences one test on two given parts, 7 sequences two
tests on one world.

* `gnsAccIn`, `gnsSoundFor`, **`gnsNu`**, `gnsCost_pos`
* `gnsNu_mono`, `gnsNu_up`, `gnsNu_refl`, **`gnsNu_top`** (grade 1), **`gnsNu_zero`**
* `gnsK`, `gnsS`, `gnsIsTT`, `gnsIsTT_tt`, `gnsIsTT_inv`, **`gnsAndT`**
* **`gnsAndT_run`**               **`EvalC p w tt m₁ → EvalC q w tt m₂ → EvalC (gnsAndT p q) w tt (m₁ + m₂ + 7)`**
* **`gnsAndT_inv`**               every accepting run is two accepting runs and 7 steps
* **`gnsNu_conj`**                **`gnsNu.ConjOff 7`**
* **`gnsNu_budget`**              **`(gnsShift gnsNu 7).Budget gnsNatGr 0`**, `gnsNu_shift_iff`, `gnsNu_sound`
* `gnsW0`, `gnsX`, `gnsY`, `gnsPX`, `gnsPY`, `gnsPX_sound`, `gnsPY_sound`, `gnsW0_runs`
* **`gnsNu_not_max`**             `X ∈ ν₃(w₀)`, `Y ∈ ν₃(w₀)`, `X ∩ Y ∉ ν₃(w₀)`, `X ∩ Y ∈ ν₁₃(w₀)`
* **`gnsPf_not_C`**               the ungraded C at grade 10 is not a theorem of `GnsPf gnsNatGr 0`
* `gnsPairSet`, `gnsPair_tt`, **`gnsPair_sound`**, **`gnsPair_nb`**, **`gnsCheck_nb`**, `gnsCheck_nb_of`

Not proved here. The constant 7 belongs to `gnsAndT` and to `EvalC`; no lower
bound is proved for other ways of combining two tests, and whether some tree
conjoins arbitrary tests with a smaller constant is open. The failure of the
ungraded C is shown at one world and budget 3, by exhausting the runs of cost
at most 3; the least budget of `X ∩ Y` at `w₀` (between 4 and 13) is not
computed, and no general statement "C fails at `max r s` for all `r`, `s`"
is claimed. Soundness quantifies over runs of any cost; a test that
diverges on some inputs is allowed. Only the axioms of `GatGradedNbhd` are
treated; graded 4 (`□_r φ → □_s □_r φ`) is not studied here
(`GatGradedNbhdCompAx` does).
-/
import TreeCalculus.GatGradedNbhd
import TreeCalculus.GatBudgetLogic

namespace TreeCalculus
namespace Gat

/-! ## The frame -/

/-- `p` accepts `w` within `k` steps. -/
def gnsAccIn (p : Tree) (k : Nat) (w : Tree) : Prop :=
  ∃ m, m ≤ k ∧ Tree.EvalC p w Tree.tt m

/-- `p` is sound for `X`: every tree `p` accepts, at any cost, is in `X`. -/
def gnsSoundFor (p : Tree) (X : Tree → Prop) : Prop :=
  ∀ v, Tree.Eval p v Tree.tt → X v

/-- **Budget neighbourhoods computed by trees**: `X ∈ ν_r(w)` iff some test
sound for `X` accepts `w` within `r` steps. -/
def gnsNu : GnsFrame Nat Tree :=
  ⟨fun r w X => ∃ p, gnsAccIn p r w ∧ gnsSoundFor p X⟩

/-- Every run costs at least one step. -/
theorem gnsCost_pos {a b r : Tree} {m : Nat} (h : Tree.EvalC a b r m) : 1 ≤ m := by
  cases h <;> omega

theorem gnsNu_mono : gnsNu.Mono gnsNatGr := by
  intro a b w X hab h
  obtain ⟨p, ⟨m, hm, hp⟩, hs⟩ := h
  exact ⟨p, ⟨m, Nat.le_trans hm hab, hp⟩, hs⟩

theorem gnsNu_up : gnsNu.Up := by
  intro g w X Y hXY h
  obtain ⟨p, hp, hs⟩ := h
  exact ⟨p, hp, fun v hv => hXY v (hs v hv)⟩

theorem gnsNu_refl : gnsNu.Refl := by
  intro g w X h
  obtain ⟨p, ⟨m, -, hp⟩, hs⟩ := h
  exact hs w hp.eval

/-- `K tt`: accepts everything, in one step. -/
def gnsKtt : Tree := .fork .leaf Tree.tt

/-- **N at budget 1**, by `K tt`. -/
theorem gnsNu_top : gnsNu.Top 1 := by
  intro w
  exact ⟨gnsKtt, ⟨1, Nat.le_refl 1, Tree.EvalC.k Tree.tt w⟩, fun _ _ => trivial⟩

/-- **No neighbourhoods at budget 0**: so N fails at grade 0, and every
`ν₀(w)` is empty. -/
theorem gnsNu_zero (w : Tree) (X : Tree → Prop) : ¬ gnsNu.nb 0 w X := by
  rintro ⟨p, ⟨m, hm, hp⟩, -⟩
  have := gnsCost_pos hp
  omega

/-! ## The conjunction tree -/

/-- `K x`. -/
def gnsK (x : Tree) : Tree := .fork .leaf x
/-- `S f g`: on `x`, `f x (g x)`. -/
def gnsS (f g : Tree) : Tree := .fork (.stem f) g

/-- **The `tt` test**: accepts exactly `tt`, in two steps. On `leaf` it
answers `ff`; on `stem u` it answers `leaf u = stem u`, which is `tt` iff
`u = leaf`; on a fork it answers `ff`. -/
def gnsIsTT : Tree := .fork (.fork .leaf .leaf) (gnsK (gnsK .leaf))

theorem gnsIsTT_tt : Tree.EvalC gnsIsTT Tree.tt Tree.tt 2 :=
  Tree.EvalC.tstem (Tree.EvalC.leaf .leaf)

theorem gnsIsTT_inv {b : Tree} {m : Nat} (h : Tree.EvalC gnsIsTT b Tree.tt m) :
    b = Tree.tt ∧ m = 2 := by
  simp only [gnsIsTT, gnsK, Tree.tt] at h ⊢
  cases h with
  | tstem hx => cases hx; exact ⟨rfl, rfl⟩
  | tfork h1 h2 => cases h1; cases h2

/-- **The conjunction of two tests**: `S (S (K sel) p) q` with
`sel = gnbSel gnsIsTT`. On `w`: `sel (p w)` is `gnsIsTT` if `p w = tt` and
`K ff` otherwise, and it is applied to `q w`. -/
def gnsAndT (p q : Tree) : Tree := gnsS (gnsS (gnsK (gnbSel gnsIsTT)) p) q

/-- **A run of the conjunction**: 7 steps more than the two runs. -/
theorem gnsAndT_run {p q w : Tree} {m1 m2 : Nat} (h1 : Tree.EvalC p w Tree.tt m1)
    (h2 : Tree.EvalC q w Tree.tt m2) : Tree.EvalC (gnsAndT p q) w Tree.tt (m1 + m2 + 7) := by
  have hf : Tree.EvalC (gnsS (gnsK (gnbSel gnsIsTT)) p) w gnsIsTT (1 + m1 + 2 + 1) :=
    Tree.EvalC.s (Tree.EvalC.k (gnbSel gnsIsTT) w) h1 (gnbSel_tt gnsIsTT)
  exact (Tree.EvalC.s hf h2 gnsIsTT_tt).cast (by omega)

/-- **Every accepting run of the conjunction is two accepting runs and 7
steps.** -/
theorem gnsAndT_inv {p q w : Tree} {m : Nat} (h : Tree.EvalC (gnsAndT p q) w Tree.tt m) :
    ∃ m1 m2, Tree.EvalC p w Tree.tt m1 ∧ Tree.EvalC q w Tree.tt m2 ∧ m = m1 + m2 + 7 := by
  unfold gnsAndT gnsS gnsK at h
  cases h with
  | s h1 h2 h3 =>
    cases h1 with
    | s hA hP hS =>
      cases hA
      unfold gnbSel at hS
      cases hS with
      | tleaf => exact absurd h3 gnbKff_not_tt
      | tstem hX =>
        cases hX with
        | tleaf =>
          obtain ⟨rfl, rfl⟩ := gnsIsTT_inv h3
          exact ⟨_, _, hP, h2, by omega⟩
        | tstem hK =>
          unfold gnbKKff at hK
          cases hK
          exact absurd h3 gnbKff_not_tt
        | tfork hK1 hK2 =>
          unfold gnbKKKff at hK1
          cases hK1
          unfold gnbKKff at hK2
          cases hK2
          exact absurd h3 gnbKff_not_tt
      | tfork hY1 hY2 =>
        unfold gnbKKKff at hY1
        cases hY1
        unfold gnbKKff at hY2
        cases hY2
        exact absurd h3 gnbKff_not_tt

/-- The conjunction is sound for the intersection. -/
theorem gnsAndT_sound {p q : Tree} {X Y : Tree → Prop} (hp : gnsSoundFor p X)
    (hq : gnsSoundFor q Y) : gnsSoundFor (gnsAndT p q) (fun v => X v ∧ Y v) := by
  intro v hv
  obtain ⟨n, hn⟩ := hv.cost
  obtain ⟨n1, n2, e1, e2, -⟩ := gnsAndT_inv hn
  exact ⟨hp v e1.eval, hq v e2.eval⟩

/-- **Graded conjunction with constant 7.** -/
theorem gnsNu_conj : gnsNu.ConjOff 7 := by
  intro r s w X Y hX hY
  obtain ⟨p, ⟨m1, hm1, h1⟩, hp⟩ := hX
  obtain ⟨q, ⟨m2, hm2, h2⟩, hq⟩ := hY
  exact ⟨gnsAndT p q, ⟨m1 + m2 + 7, by omega, gnsAndT_run h1 h2⟩, gnsAndT_sound hp hq⟩

/-- **The computed frame, shifted by 7, is a budget frame for `(ℕ, +, 0)`.** -/
theorem gnsNu_budget : (gnsShift gnsNu 7).Budget gnsNatGr 0 :=
  gnsShift_budget gnsNu_up gnsNu_refl gnsNu_conj

/-- From grade 8 on, the shifted frame at `g` is `ν` at `g - 7`. -/
theorem gnsNu_shift_iff {r : Nat} {w : Tree} {X : Tree → Prop} :
    (gnsShift gnsNu 7).nb (r + 8) w X ↔ gnsNu.nb (r + 1) w X := by
  rw [gnsShift_nb_iff (c := 7) (g := r + 8) gnsNu_up gnsNu_top (by omega)]
  constructor
  · rintro ⟨r', hr', h⟩
    exact gnsNu_mono (show r' ≤ r + 1 by omega) h
  · intro h
    exact ⟨r + 1, by omega, h⟩

/-- **The graded logic is sound for budgets computed by trees.** -/
theorem gnsNu_sound {φ : GnsFm Nat} (h : GnsPf gnsNatGr 0 φ) : gnsValid (gnsShift gnsNu 7) φ :=
  gnsPf_sound h gnsNu_budget

/-! ## The ungraded conjunction fails -/

/-- The world `△ tt leaf`. -/
def gnsW0 : Tree := .fork Tree.tt .leaf
/-- Pairs whose first component is `tt`. -/
def gnsX : Tree → Prop := fun v => ∃ b, v = .fork Tree.tt b
/-- Pairs whose second component is `leaf`. -/
def gnsY : Tree → Prop := fun v => ∃ a, v = .fork a .leaf

/-- Test for `gnsX`: a triage that answers `ff` on `leaf` and on stems, and
on `△ u v` answers `(stem leaf) u v = K u v = u`. -/
def gnsPX : Tree := .fork (.fork .leaf (gnsK .leaf)) (.stem .leaf)
/-- Test for `gnsY`: on `△ u v` it answers `(K leaf) u v = leaf v = stem v`. -/
def gnsPY : Tree := .fork (.fork .leaf (gnsK .leaf)) (gnsK .leaf)

theorem gnsPX_run : Tree.EvalC gnsPX gnsW0 Tree.tt 3 :=
  Tree.EvalC.tfork (Tree.EvalC.stem .leaf Tree.tt) (Tree.EvalC.k Tree.tt .leaf)

theorem gnsPY_run : Tree.EvalC gnsPY gnsW0 Tree.tt 3 :=
  Tree.EvalC.tfork (Tree.EvalC.k .leaf Tree.tt) (Tree.EvalC.leaf .leaf)

theorem gnsPX_sound : gnsSoundFor gnsPX gnsX := by
  intro v h
  simp only [gnsPX, gnsK, gnsX, Tree.tt] at h ⊢
  cases h with
  | tstem hx => cases hx
  | tfork h1 h2 => cases h1; cases h2; exact ⟨_, rfl⟩

theorem gnsPY_sound : gnsSoundFor gnsPY gnsY := by
  intro v h
  simp only [gnsPY, gnsK, gnsY, Tree.tt] at h ⊢
  cases h with
  | tstem hx => cases hx
  | tfork h1 h2 => cases h1; cases h2; exact ⟨_, rfl⟩

/-- **Every run of cost at most 3 accepting `w₀` also accepts `△ leaf leaf`
or `△ tt tt`.** Accepting a fork in three steps leaves room only for
`K tt` or a triage whose fork branch takes one step on `tt` and one on
`leaf`; each such branch either ignores the first component or ignores the
second. -/
theorem gnsW0_runs {p : Tree} {m : Nat} (hm : m ≤ 3) (h : Tree.EvalC p gnsW0 Tree.tt m) :
    Tree.Eval p (.fork .leaf .leaf) Tree.tt ∨
      Tree.Eval p (.fork Tree.tt Tree.tt) Tree.tt := by
  simp only [gnsW0, Tree.tt] at h ⊢
  cases h with
  | k => exact Or.inl (.k _ _)
  | s h1 h2 h3 =>
    have := gnsCost_pos h1
    have := gnsCost_pos h2
    have := gnsCost_pos h3
    omega
  | tfork h1 h2 =>
    have e2 := gnsCost_pos h2
    cases h1 with
    | leaf => cases h2
    | stem c =>
      cases h2 with
      | k => exact Or.inr (.tfork (.stem _ _) (.k _ _))
      | s ha hb hc =>
        have := gnsCost_pos ha
        have := gnsCost_pos hb
        have := gnsCost_pos hc
        omega
      | tleaf => exact Or.inl (.tfork (.stem _ _) (.tleaf _ _ _))
    | k c => exact Or.inl (.tfork (.k _ _) h2.eval)
    | s ha hb hc =>
      have := gnsCost_pos ha
      have := gnsCost_pos hb
      have := gnsCost_pos hc
      omega
    | tstem hx =>
      have := gnsCost_pos hx
      omega

/-- **C fails at `max r s`**: with `r = s = 3`, `X` and `Y` are
neighbourhoods of `w₀` and `X ∩ Y` is not; it is one at `3 + 3 + 7`. -/
theorem gnsNu_not_max :
    gnsNu.nb 3 gnsW0 gnsX ∧ gnsNu.nb 3 gnsW0 gnsY ∧
      ¬ gnsNu.nb (max 3 3) gnsW0 (fun v => gnsX v ∧ gnsY v) ∧
      gnsNu.nb (3 + 3 + 7) gnsW0 (fun v => gnsX v ∧ gnsY v) := by
  have hX : gnsNu.nb 3 gnsW0 gnsX := ⟨gnsPX, ⟨3, Nat.le_refl 3, gnsPX_run⟩, gnsPX_sound⟩
  have hY : gnsNu.nb 3 gnsW0 gnsY := ⟨gnsPY, ⟨3, Nat.le_refl 3, gnsPY_run⟩, gnsPY_sound⟩
  refine ⟨hX, hY, ?_, gnsNu_conj hX hY⟩
  rintro ⟨p, ⟨m, hm, hp⟩, hs⟩
  rcases gnsW0_runs (Nat.le_trans hm (Nat.max_le.2 ⟨Nat.le_refl 3, Nat.le_refl 3⟩)) hp with h | h
  · obtain ⟨⟨b, e⟩, -⟩ := hs _ h
    simp [Tree.tt] at e
  · obtain ⟨-, ⟨a, e⟩⟩ := hs _ h
    simp [Tree.tt] at e

/-- **The ungraded C is not a theorem of the graded logic**: at grade 10,
`□₁₀ p ∧ □₁₀ q → □₁₀ (p ∧ q)` fails in the shifted computed frame at `w₀`. -/
theorem gnsPf_not_C :
    ¬ GnsPf gnsNatGr 0
      (.imp (.cnj (.box 10 (.var 0)) (.box 10 (.var 1))) (.box 10 (.cnj (.var 0) (.var 1)))) := by
  intro h
  obtain ⟨hX, hY, hXY, -⟩ := gnsNu_not_max
  have hv := gnsNu_sound h (gnsVal2 gnsX gnsY) gnsW0
    (And.intro (Or.inr ⟨3, by omega, hX⟩) (Or.inr ⟨3, by omega, hY⟩))
  rcases hv with hv | ⟨r, hr, hv⟩
  · obtain ⟨⟨b, e⟩, -⟩ := hv .leaf
    cases e
  · exact hXY (gnsNu_mono (Nat.le_trans (show r ≤ 3 by omega) (Nat.le_max_left 3 3)) hv)

/-! ## Relation to round 9's conjunction of certificates -/

/-- The pairs whose components `C` both accepts, and the stray tree `tt`. -/
def gnsPairSet (C : Tree) : Tree → Prop := fun v =>
  v = Tree.tt ∨ ∃ a b, v = .fork a b ∧ Tree.Eval C a Tree.tt ∧ Tree.Eval C b Tree.tt

/-- `gnbAndOf C` accepts `tt`, whatever `C` is, through its triage's stem
branch. -/
theorem gnsPair_tt (C : Tree) : Tree.EvalC (gnbAndOf C) Tree.tt Tree.tt 2 :=
  Tree.EvalC.tstem (Tree.EvalC.leaf .leaf)

/-- **Round 9's conjunction tree is a sound test for `gnsPairSet C`.** -/
theorem gnsPair_sound (C : Tree) : gnsSoundFor (gnbAndOf C) (gnsPairSet C) := by
  intro v hv
  obtain ⟨n, hn⟩ := hv.cost
  cases v with
  | leaf =>
    unfold gnbAndOf at hn
    simp only [Tree.tt] at hn
    cases hn
  | stem u =>
    unfold gnbAndOf at hn
    simp only [Tree.tt] at hn
    cases hn with
    | tstem hx =>
      cases hx
      exact Or.inl rfl
  | fork a b =>
    obtain ⟨m1, m2, h1, h2, -⟩ := gnbAndOf_inv hn
    exact Or.inr ⟨a, b, rfl, h1.eval, h2.eval⟩

/-- **The conjunction law at pair worlds, with round 9's constant 5.** -/
theorem gnsPair_nb {C a b : Tree} {r s : Nat} (ha : gnsAccIn C r a) (hb : gnsAccIn C s b) :
    gnsNu.nb (r + s + 5) (.fork a b) (gnsPairSet C) := by
  obtain ⟨m1, hm1, h1⟩ := ha
  obtain ⟨m2, hm2, h2⟩ := hb
  exact ⟨gnbAndOf C, ⟨m1 + m2 + 5, by omega, gnbAndOf_run h1 h2⟩, gnsPair_sound C⟩

/-- **Round 9's budgeted conjunction, as a neighbourhood**: if the
conjunction of `J₁` and `J₂` is provable within `k`, there are certificates
whose pair has `gnsPairSet gxCheckT` as a neighbourhood at budget `k`; and
by `gnbProv2_iff` this holds as soon as `J₁`, `J₂` are provable within `r`,
`s` with `r + s + 5 ≤ k`. -/
theorem gnsCheck_nb {P : Pres} {k : Nat} {J1 J2 : Judgement} (h : gnbProv2 P k J1 J2) :
    ∃ d1 d2, gnsNu.nb k (.fork (gtEnc P J1 d1) (gtEnc P J2 d2)) (gnsPairSet gxCheckT) := by
  obtain ⟨d1, d2, m, hm, hr⟩ := h
  exact ⟨d1, d2, gnbAndOf gxCheckT, ⟨m, hm, hr⟩, gnsPair_sound gxCheckT⟩

/-- With `gnbProv2_iff`: judgements provable within `r` and `s` have
certificates whose pair has `gnsPairSet gxCheckT` as a neighbourhood at
budget `r + s + 5`. -/
theorem gnsCheck_nb_of {P : Pres} {r s : Nat} {J1 J2 : Judgement} (h1 : glProv P r J1)
    (h2 : glProv P s J2) :
    ∃ d1 d2, gnsNu.nb (r + s + 5) (.fork (gtEnc P J1 d1) (gtEnc P J2 d2)) (gnsPairSet gxCheckT) :=
  gnsCheck_nb (gnbProv2_iff.2 ⟨r, s, Nat.le_refl _, h1, h2⟩)

end Gat
end TreeCalculus

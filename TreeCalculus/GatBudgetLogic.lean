/-
# A budget logic with numbers: the conjunction law and its constant

`GatRefl` reads the runnable checker `gxCheckT` within a budget: `glProv P k J`
says some derivation of `J` in `P` is accepted within `k` steps of `EvalC`.
Read as a graded box, `□ₖ J := glProv P k J` ("`J` can be established within
budget `k`"), three of the neighbourhood-semantics laws asked about are already
there: soundness (`glProv_sound`), monotonicity in the budget (`glProv.mono`),
and necessitation only at some budget, never a uniform one
(`derivable_iff_glProv`, `gcBudget_incomplete`). This module adds the
conjunction law, with its constant computed from an actual tree.

**The conjunction tree.** `gnbAndOf C` is a tree that, applied to `△ a b`,
runs `C` on `a`; if the answer is `tt` it runs `C` on `b` and returns that
answer, and on any other first answer it returns `ff`. It is built from one
triage (to take the pair apart), one `S` node (to run `C` on `a` and feed the
verdict to a selector) and a selector made of two nested triages. Its runs are
exactly (`gnbAndOf_run`, `gnbAndOf_inv`):

  `EvalC (gnbAndOf C) (△ a b) tt m ↔ ∃ m₁ m₂, EvalC C a tt m₁ ∧ EvalC C b tt m₂ ∧ m = m₁ + m₂ + 5`.

The overhead 5 is counted rule by rule: 1 for the triage on the pair, 1 for the
`S` node, 1 for the `K` that produces the selector, 2 for the selector on `tt`.
With `C := gxCheckT` this is `gnbAndT`, and on codes it answers `tt` exactly
when both derivations are accepted (`gnbAndT_eval`), so it is the natural
conjunction of two certificates, not a new checker.

**The law, exactly.** `gnbProv2 P k J₁ J₂` says `gnbAndT` accepts some pair of
certificates for `J₁` and `J₂` within `k` steps. Then

  `gnbProv2 P k J₁ J₂ ↔ ∃ r s, r + s + 5 ≤ k ∧ glProv P r J₁ ∧ glProv P s J₂`   (`gnbProv2_iff`),

so `□ᵣ A ∧ □ₛ B → □ᵣ₊ₛ₊₅ (A ∧ B)` (`gnbAnd_intro`), and conversely. The
constant cannot be lowered, and `max r s` is never enough at the least
budgets: if `r` and `s` are the least budgets of `J₁` and `J₂`, the
conjunction holds within `k` exactly when `r + s + 5 ≤ k` (`gnbAnd_least`).
Every pair of derivable judgements has least budgets (`gnbLeast`), so for
every such pair there are `r`, `s` with `□ᵣ J₁`, `□ₛ J₂`, and not
`□_{max r s} (J₁ ∧ J₂)`, nor `□_{r+s+4} (J₁ ∧ J₂)` (`gnbAnd_not_max`). The
worked case is the empty context in monoids, provable exactly from 3,659 steps
(`glProv_teleNil_iff`): its conjunction with itself is provable exactly from
7,323 = 3,659 + 3,659 + 5 steps (`gnbAnd_teleNil`).

In the neighbourhood reading, `□ᵣ J` is the family of claims certified by a
run of cost at most `r`; the conjunction of two such neighbourhoods is a
neighbourhood only after paying both runs and the 5 steps that sequence them.

* `gnbKff`, `gnbKKff`, `gnbKKKff`, `gnbSel`, **`gnbAndOf`**, `gnbSel_tt`, `gnbKff_not_tt`
* **`gnbAndOf_run`**              **`EvalC C a tt m₁ → EvalC C b r m₂ → EvalC (gnbAndOf C) (△ a b) r (m₁ + m₂ + 5)`**
* **`gnbAndOf_inv`**              an accepting run of the conjunction is two accepting runs and 5 steps
* `gnbAndT`, **`gnbAndT_eval`**    **`Eval gnbAndT (△ (gtEnc P J₁ d₁) (gtEnc P' J₂ d₂)) tt ↔
                                  check P J₁ d₁ = true ∧ check P' J₂ d₂ = true`**
* `gnbAcc2`, `gnbProv2`, `gnbAcc2_iff`, **`gnbProv2_iff`**, `gnbProv2.mono`, `gnbProv2_comm`,
  `gnbProv2_sound`, `gnbProv2_elim`
* **`gnbAnd_intro`**              **`glProv P r J₁ → glProv P s J₂ → gnbProv2 P (r + s + 5) J₁ J₂`**
* `gnbLeast`, **`gnbAnd_least`**  at the least budgets `r`, `s`: `gnbProv2 P k J₁ J₂ ↔ r + s + 5 ≤ k`
* **`gnbAnd_not_max`**            for all derivable `J₁`, `J₂`, some `r`, `s` with `□ᵣ J₁`, `□ₛ J₂`,
                                  `¬ □_{max r s} (J₁ ∧ J₂)` and `¬ □_{r+s+4} (J₁ ∧ J₂)`
* **`gnbAnd_teleNil`**            **`gnbProv2 Mon.pres k (⊢ [] tele) (⊢ [] tele) ↔ 7323 ≤ k`**

Not proved here. The constant 5 belongs to this tree and this cost model
(`EvalC` counts rule applications); another sequencing of two runs has its
own constant, and nothing is said about trees that are not of the form
"run `C` twice". The conjunction is of two claims in the same presentation
(`gnbAcc2` itself works for any two codes). Conjunction inside a GAT is not
considered: GATs have no connectives, and the conjunction here is of
budgeted claims about the checker. The least budget of a judgement is shown
to exist, not computed, except for the empty context in monoids. The tree
`gnbAndOf C` also accepts the bare tree `tt`, through the stem branch of its
triage (`gnsPair_tt`, `GatGradedNbhdTree`); every theorem here is about pair
inputs.
-/
import TreeCalculus.GatRefl

namespace TreeCalculus
namespace Gat
open Examples

/-! ## The conjunction tree -/

/-- `K ff`: answers `ff` to every argument, in one step. -/
def gnbKff : Tree := .fork .leaf Tree.ff
/-- `K (K ff)`. -/
def gnbKKff : Tree := .fork .leaf gnbKff
/-- `K (K (K ff))`. -/
def gnbKKKff : Tree := .fork .leaf gnbKKff

/-- **The selector**: applied to the verdict `tt` it returns `C` (in two
steps), applied to any other tree it returns `gnbKff`. Two nested triages: on
`leaf` the answer is `gnbKff`; on `stem u` the inner triage returns `C` when
`u = leaf` and `gnbKff` otherwise; on a fork, `gnbKff`. -/
def gnbSel (C : Tree) : Tree :=
  .fork (.fork gnbKff (.fork (.fork C gnbKKff) gnbKKKff)) gnbKKKff

/-- **The conjunction of two runs of `C`**: on `△ a b`, the triage hands `a`
to `S (K (gnbSel C)) C`, which runs `C` on `a` and selects from the verdict
what to apply to `b`: `C` itself on `tt`, `K ff` otherwise. -/
def gnbAndOf (C : Tree) : Tree :=
  .fork (.fork .leaf .leaf) (.fork (.stem (.fork .leaf (gnbSel C))) C)

theorem gnbSel_tt (C : Tree) : Tree.EvalC (gnbSel C) Tree.tt C 2 := by
  show Tree.EvalC (.fork (.fork gnbKff (.fork (.fork C gnbKKff) gnbKKKff)) gnbKKKff)
    (.stem .leaf) C (1 + 1)
  exact Tree.EvalC.tstem (Tree.EvalC.tleaf C gnbKKff gnbKKKff)

/-- `K ff` never answers `tt`. -/
theorem gnbKff_not_tt {b : Tree} {n : Nat} : ¬ Tree.EvalC gnbKff b Tree.tt n := by
  intro h
  simp only [gnbKff, Tree.ff, Tree.tt] at h
  cases h

/-- **A run of the conjunction**: when `C` accepts `a` in `m₁` steps and
answers `r` on `b` in `m₂` steps, the conjunction answers `r` in
`m₁ + m₂ + 5` steps. -/
theorem gnbAndOf_run {C a b r : Tree} {m1 m2 : Nat} (ha : Tree.EvalC C a Tree.tt m1)
    (hb : Tree.EvalC C b r m2) : Tree.EvalC (gnbAndOf C) (.fork a b) r (m1 + m2 + 5) := by
  have h1 : Tree.EvalC (.fork (.stem (.fork .leaf (gnbSel C))) C) a C (1 + m1 + 2 + 1) :=
    Tree.EvalC.s (Tree.EvalC.k (gnbSel C) a) ha (gnbSel_tt C)
  have h2 : Tree.EvalC (.fork (.fork .leaf .leaf) (.fork (.stem (.fork .leaf (gnbSel C))) C))
      (.fork a b) r ((1 + m1 + 2 + 1) + m2 + 1) :=
    Tree.EvalC.tfork h1 hb
  exact h2.cast (by omega)

/-- **Every accepting run of the conjunction is two accepting runs of `C` and
five more steps.** -/
theorem gnbAndOf_inv {C a b : Tree} {m : Nat}
    (h : Tree.EvalC (gnbAndOf C) (.fork a b) Tree.tt m) :
    ∃ m1 m2, Tree.EvalC C a Tree.tt m1 ∧ Tree.EvalC C b Tree.tt m2 ∧ m = m1 + m2 + 5 := by
  unfold gnbAndOf at h
  cases h with
  | tfork h1 h2 =>
    cases h1 with
    | s hA hC hS =>
      cases hA
      unfold gnbSel at hS
      cases hS with
      | tleaf => exact absurd h2 gnbKff_not_tt
      | tstem hX =>
        cases hX with
        | tleaf => exact ⟨_, _, hC, h2, by omega⟩
        | tstem hK =>
          unfold gnbKKff at hK
          cases hK
          exact absurd h2 gnbKff_not_tt
        | tfork hK1 hK2 =>
          unfold gnbKKKff at hK1
          cases hK1
          unfold gnbKKff at hK2
          cases hK2
          exact absurd h2 gnbKff_not_tt
      | tfork hY1 hY2 =>
        unfold gnbKKKff at hY1
        cases hY1
        unfold gnbKKff at hY2
        cases hY2
        exact absurd h2 gnbKff_not_tt

/-! ## The conjunction of two certificates -/

/-- **The conjunction tree for the checker**: runs `gxCheckT` on two codes. -/
def gnbAndT : Tree := gnbAndOf gxCheckT

/-- On codes, the conjunction tree accepts exactly when both derivations are
accepted: it is the natural conjunction of two certificates. -/
theorem gnbAndT_eval {P P' : Pres} {J1 J2 : Judgement} {d1 d2 : Deriv} :
    Tree.Eval gnbAndT (.fork (gtEnc P J1 d1) (gtEnc P' J2 d2)) Tree.tt ↔
      check P J1 d1 = true ∧ check P' J2 d2 = true := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.cost
    obtain ⟨m1, m2, h1, h2, -⟩ := gnbAndOf_inv (C := gxCheckT) hm
    exact ⟨gxCheckT_tt.1 h1.eval, gxCheckT_tt.1 h2.eval⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨m1, e1⟩ := (gxCheckT_tt.2 h1).cost
    obtain ⟨m2, e2⟩ := (gxCheckT_tt.2 h2).cost
    exact (gnbAndOf_run (C := gxCheckT) e1 e2).eval

/-- The conjunction tree accepts the pair `(a, b)` within `k` steps. -/
def gnbAcc2 (k : Nat) (a b : Tree) : Prop :=
  ∃ m, m ≤ k ∧ Tree.EvalC gnbAndT (.fork a b) Tree.tt m

/-- **Budgeted conjunction**: some certificates of `J₁` and of `J₂` are
accepted together by the conjunction tree within `k` steps. -/
def gnbProv2 (P : Pres) (k : Nat) (J1 J2 : Judgement) : Prop :=
  ∃ d1 d2, gnbAcc2 k (gtEnc P J1 d1) (gtEnc P J2 d2)

theorem gnbAcc2_iff {k : Nat} {a b : Tree} :
    gnbAcc2 k a b ↔ ∃ r s, r + s + 5 ≤ k ∧ glAcc r a ∧ glAcc s b := by
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨m1, m2, h1, h2, rfl⟩ := gnbAndOf_inv (C := gxCheckT) h
    exact ⟨m1, m2, hm, ⟨m1, Nat.le_refl _, h1⟩, ⟨m2, Nat.le_refl _, h2⟩⟩
  · rintro ⟨r, s, hk, ⟨m1, h1, e1⟩, ⟨m2, h2, e2⟩⟩
    exact ⟨m1 + m2 + 5, by omega, gnbAndOf_run (C := gxCheckT) e1 e2⟩

/-- **The conjunction law, exactly**: the conjunction is provable within `k`
iff the two conjuncts are provable within budgets `r`, `s` with
`r + s + 5 ≤ k`. -/
theorem gnbProv2_iff {P : Pres} {k : Nat} {J1 J2 : Judgement} :
    gnbProv2 P k J1 J2 ↔ ∃ r s, r + s + 5 ≤ k ∧ glProv P r J1 ∧ glProv P s J2 := by
  constructor
  · rintro ⟨d1, d2, h⟩
    obtain ⟨r, s, hk, h1, h2⟩ := gnbAcc2_iff.1 h
    exact ⟨r, s, hk, ⟨d1, h1⟩, ⟨d2, h2⟩⟩
  · rintro ⟨r, s, hk, ⟨d1, h1⟩, ⟨d2, h2⟩⟩
    exact ⟨d1, d2, gnbAcc2_iff.2 ⟨r, s, hk, h1, h2⟩⟩

/-- **`□ᵣ A ∧ □ₛ B → □ᵣ₊ₛ₊₅ (A ∧ B)`**, the constant 5 coming from the run
of the conjunction tree. -/
theorem gnbAnd_intro {P : Pres} {r s : Nat} {J1 J2 : Judgement} (h1 : glProv P r J1)
    (h2 : glProv P s J2) : gnbProv2 P (r + s + 5) J1 J2 :=
  gnbProv2_iff.2 ⟨r, s, Nat.le_refl _, h1, h2⟩

theorem gnbProv2.mono {P : Pres} {k k' : Nat} {J1 J2 : Judgement} (h : gnbProv2 P k J1 J2)
    (hk : k ≤ k') : gnbProv2 P k' J1 J2 :=
  let ⟨d1, d2, m, hm, hr⟩ := h
  ⟨d1, d2, m, Nat.le_trans hm hk, hr⟩

theorem gnbProv2_comm {P : Pres} {k : Nat} {J1 J2 : Judgement} :
    gnbProv2 P k J1 J2 ↔ gnbProv2 P k J2 J1 := by
  constructor <;>
  · intro h
    obtain ⟨r, s, hk, h1, h2⟩ := gnbProv2_iff.1 h
    exact gnbProv2_iff.2 ⟨s, r, by omega, h2, h1⟩

/-- Each conjunct of a conjunction provable within `k` is provable within `k`
(in fact within `k - 5`). -/
theorem gnbProv2_elim {P : Pres} {k : Nat} {J1 J2 : Judgement} (h : gnbProv2 P k J1 J2) :
    glProv P (k - 5) J1 ∧ glProv P (k - 5) J2 := by
  obtain ⟨r, s, hk, h1, h2⟩ := gnbProv2_iff.1 h
  exact ⟨h1.mono (by omega), h2.mono (by omega)⟩

theorem gnbProv2_sound {P : Pres} {k : Nat} {J1 J2 : Judgement} (h : gnbProv2 P k J1 J2) :
    Derivable P J1 ∧ Derivable P J2 := by
  obtain ⟨r, s, -, h1, h2⟩ := gnbProv2_iff.1 h
  exact ⟨glProv_sound h1, glProv_sound h2⟩

/-! ## The constant is sharp, and `max r s` is never enough -/

/-- Every inhabited predicate on the naturals has a least element. -/
theorem gnbLeast {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, m < n → ¬ p m := by
  have key : ∀ N n, n ≤ N → p n → ∃ k, p k ∧ ∀ m, m < k → ¬ p m := by
    intro N
    induction N with
    | zero =>
      intro n hn hp
      exact ⟨n, hp, fun m hm => absurd hm (by omega)⟩
    | succ N ih =>
      intro n hn hp
      rcases Classical.em (∃ m, m < n ∧ p m) with hex | hex
      · obtain ⟨m, hm, hpm⟩ := hex
        exact ih m (by omega) hpm
      · exact ⟨n, hp, fun m hm hpm => hex ⟨m, hm, hpm⟩⟩
  obtain ⟨n, hn⟩ := h
  exact key n n (Nat.le_refl n) hn

/-- **At the least budgets the law is exact**: if `r` and `s` are the least
budgets of `J₁` and `J₂`, the conjunction is provable within `k` exactly when
`r + s + 5 ≤ k`. -/
theorem gnbAnd_least {P : Pres} {r s : Nat} {J1 J2 : Judgement}
    (h1 : glProv P r J1) (h1' : ∀ r', r' < r → ¬ glProv P r' J1)
    (h2 : glProv P s J2) (h2' : ∀ s', s' < s → ¬ glProv P s' J2) (k : Nat) :
    gnbProv2 P k J1 J2 ↔ r + s + 5 ≤ k := by
  constructor
  · intro h
    obtain ⟨r1, s1, hk, p1, p2⟩ := gnbProv2_iff.1 h
    have e1 : r ≤ r1 := Nat.le_of_not_lt fun hlt => h1' r1 hlt p1
    have e2 : s ≤ s1 := Nat.le_of_not_lt fun hlt => h2' s1 hlt p2
    omega
  · intro hk
    exact (gnbAnd_intro h1 h2).mono hk

/-- **For every pair of derivable judgements the conjunction fails at
`max r s`**: there are budgets `r`, `s` (the least ones) within which the
conjuncts are provable, the conjunction is provable within `k` exactly when
`r + s + 5 ≤ k`, so not within `max r s`, nor within `r + s + 4`. -/
theorem gnbAnd_not_max {P : Pres} {J1 J2 : Judgement} (hJ1 : Derivable P J1)
    (hJ2 : Derivable P J2) :
    ∃ r s, glProv P r J1 ∧ glProv P s J2 ∧ (∀ k, gnbProv2 P k J1 J2 ↔ r + s + 5 ≤ k) ∧
      ¬ gnbProv2 P (max r s) J1 J2 ∧ ¬ gnbProv2 P (r + s + 4) J1 J2 := by
  obtain ⟨r, h1, h1'⟩ := gnbLeast (derivable_iff_glProv.1 hJ1)
  obtain ⟨s, h2, h2'⟩ := gnbLeast (derivable_iff_glProv.1 hJ2)
  have hiff := gnbAnd_least h1 h1' h2 h2'
  refine ⟨r, s, h1, h2, hiff, fun h => ?_, fun h => ?_⟩
  · have := (hiff _).1 h
    have hm : max r s ≤ r + s := Nat.max_le.2 ⟨by omega, by omega⟩
    omega
  · have := (hiff _).1 h
    omega

/-- **The worked case**: `⊢ [] tele` in monoids is provable exactly from
3,659 steps, and its conjunction with itself exactly from
`7323 = 3659 + 3659 + 5` steps. -/
theorem gnbAnd_teleNil (k : Nat) :
    gnbProv2 Mon.pres k (.tele [] []) (.tele [] []) ↔ 7323 ≤ k := by
  have h1 : glProv Mon.pres 3659 (.tele [] []) := (glProv_teleNil_iff 3659).2 (Nat.le_refl _)
  have h1' : ∀ r', r' < 3659 → ¬ glProv Mon.pres r' (.tele [] []) := fun r' hr hp => by
    have := (glProv_teleNil_iff r').1 hp
    omega
  exact gnbAnd_least h1 h1' h1 h1' k

end Gat
end TreeCalculus

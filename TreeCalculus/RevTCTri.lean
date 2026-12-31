/-
# A reflective reversible tree calculus: each `tri` rule is necessary

`RevTCBounds` shows that a sub-calculus `RtcApplyF ok` that computes seven small
functions of the full calculus keeps `sym`, `eval`, `stem`, `push`, `rot`, `seq` and
at least one of the three `tri` rules, so the fewest rules is 7, 8 or 9. This module
settles it: **each `tri` rule is necessary on its own, with `eval` and every other rule
present, so the fewest is 9** among sub-calculi obtained by deleting rules.

**Why `eval` is not a shape dispatcher.** `eval` on `((△, t), x)` runs the body `t`,
so it reads the shape of the data `t`: `△` gives the `stem` rule and `△u` the `push`
rule, which is how it tells a leaf from a stem. But on a fork `t` it runs parts of
`t` as programs (`rot`, `seq`, `tri`), and a part that is a stem has no runs. A data
tree can be read in four places: as a body (`△` and `△u` are safe, forks run their
parts), as the left part `t` of a body `(t, c)` (`△` gives `rot c`, a stem `△u` gives
`seq u c` and runs `u`, a fork gives a `tri` with `c` on its third branch), as a
program (a stem has no runs), and as the left part of the input of a `tri` body (each
class needs its own `tri` rule). With the trees

* `rttS = △³△` (`tag 3`), a stem whose child `△△△` is a stem, and
* `rttF = (△³△, △△△)`, a fork whose body reading is `seq (△△△) (△△△)`, which never runs,

the first three readings each fail on `rttS` or on `rttF`, so only the input of a
`tri` body tells them apart, and only if the `tri` rules of both classes are there.
(The witnesses of `rtcF_tri_necessary`, `△△` and `((△, △), △)`, would not serve here: as the
left part of a body `△△` gives `seq △ c`, which runs `eval`.) Two invariants make this
exact.

* **`triS` and `triF`.** `RttR2 x x'`: `x'` is `x` with some copies of `rttS`
  replaced by `rttF`. `rttS` read as a body is `push △△△`, but `rttF` read as a body
  never runs; as the left part of a body `rttS` gives `seq (△△△) c`, which never runs;
  as a program `rttS` never runs. At the input of a `tri` body `rttS` needs `triS` and
  `rttF` needs `triF`. So if one of `triS`, `triF` is absent, related programs on
  related inputs give related outputs, in both directions, between any two successful
  runs (`rttSF_inv`); one side always fails where they would part.
* **`triL`.** A binary relation is not enough here: `△` and `rttS` are told apart by
  reading them as bodies, and `△` and `rttF` by reading them as the left part of a body
  on an input whose left part is a fork (`rot c` against `c` on its `triF` branch).
  `RttR3 x x₂ x₃` relates three trees that agree except that some positions hold `△`,
  `rttS` and `rttF` respectively. Every reading of such a position fails on at least
  one of the three: as a body `rttF` fails; as the left part of a body `rttS` fails; as
  a program `rttS` fails; at the input of a `tri` body `△` needs `triL`. Without
  `triL`, three related programs on related inputs give related outputs whenever all
  three runs succeed (`rttL_inv`).

The witness is `rtcTriWitness` (`RevTCBounds`), `tri id (on id swap) id`, on the three
inputs `(t, (△, △△))` with `t = △`, `rttS`, `rttF`: it swaps the right part for the
stem and fixes the other two (`rtt_witness`). No sub-calculus without `triL` computes
these three runs with one tree (`rttL_necessary`); none without `triS` or without
`triF` computes the last two (`rttSF_necessary`).

* `rttS`, `rttF`, `rttIn`, `rttOut`   the trees and the inputs
* `rttTriOk`, `rtt_triOk`         a run of a `tri` body uses the rule for its input's class
* `RttR2`, `rttSF_inv`, `rttSF_necessary`   **`triS` and `triF` are each necessary**
* `RttR3`, `rttL_inv`, `rttL_necessary`   **`triL` is necessary**
* `rtt_witness`                   the full calculus computes the witness
* `rtt_nine_necessary`            **a sub-calculus with the seven witnesses (six from
                                  `RevTCBounds`, and this one) keeps all nine rules**
* `rtt_nine_full`                 the full calculus computes them
* `rtt_nine_minimal`              **a sub-calculus in which, for every tree of the full
                                  calculus and every set of its runs, some tree has
                                  those runs, is the full calculus: the fewest is 9**

**Scope.** These are statements about sub-calculi of this calculus obtained by
deleting rules (`RtcApplyF ok`), with the same reading of trees. They do not bound the
number of rules of other designs, for instance one with a different `tri`, nor do they
say anything about simulating `tri` under an encoding of the data (a sub-calculus
might still be universal for functions on encoded trees). With all three `tri` rules
deleted, `rttSF_necessary` gives what `rtcF_tri_necessary` gives, with other
witnesses.

**Not proved here.** That without `triL` each two of `△`, `rttS`, `rttF` can be told
apart by some tree (which is why the relation for `triL` is ternary) is only argued
above, not formalised. Nothing about cost.
-/
import TreeCalculus.RevTC

namespace TreeCalculus
namespace RevTC
open Tree

/-! ## The trees -/

/-- `△³△` (`tag 3`): a stem whose child is a stem. As the left part of a body it gives
`seq (△△△) c`, which never runs. -/
abbrev rttS : Tree := stem (stem (stem leaf))

/-- `(△³△, △△△)`: a fork that never runs as a body (it reads as `seq (△△△) (△△△)`). -/
abbrev rttF : Tree := fork (stem (stem (stem leaf))) (stem (stem leaf))

/-- The input `(t, (△, △△))`. -/
def rttIn (t : Tree) : Tree := fork t (fork leaf (stem leaf))

/-- The input with its right part swapped: `(t, (△△, △))`. -/
def rttOut (t : Tree) : Tree := fork t (fork (stem leaf) leaf)

/-! ## Inversion in a fragment -/

theorem rtt_stem_unmarked {t : Tree} : ¬ RtcMarked (stem t) := by
  rintro (e | ⟨_, e⟩ | ⟨_, e⟩) <;> cases e

/-- A forward-marked program runs its body. -/
theorem rttFwdBody {ok : RtcRule → Bool} {q x y : Tree} (h : RtcRunF ok (fork leaf q) x y) :
    rtcBody (RtcRunF ok) q x y := by
  rcases rtcApplyF_form h with ⟨e, -⟩ | ⟨q', e, -, g⟩ | ⟨q', e, -⟩
  · cases e
  · cases e; exact g
  · cases e

/-- A body `(△a, b)` whose `a` is not a program that runs never runs. -/
theorem rtt_seq_dead {ok : RtcRule → Bool} {a b x y : Tree} (ha : ¬ RtcMarked a) :
    ¬ RtcRunF ok (fork leaf (fork (stem a) b)) x y := fun h => by
  obtain ⟨_, g, -⟩ := rttFwdBody h
  exact ha (rtcApplyF_marked g)

theorem rtcTriRel_leafIn {S : Tree → Tree → Tree → Prop} {a b c r y : Tree}
    (h : rtcTriRel S a b c (fork leaf r) y) : S a (fork leaf r) y := by
  rcases h with ⟨_, _, -, -, g⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩
  · exact g
  · cases e
  · cases e

theorem rtcTriRel_leafOut {S : Tree → Tree → Tree → Prop} {a b c x r : Tree}
    (h : rtcTriRel S a b c x (fork leaf r)) : S a x (fork leaf r) := by
  rcases h with ⟨_, _, -, -, g⟩ | ⟨_, _, _, _, -, e, -⟩ | ⟨_, _, _, _, _, _, -, e, -⟩
  · exact g
  · cases e
  · cases e

theorem rtcTriRel_stemIn {S : Tree → Tree → Tree → Prop} {a b c t r y : Tree}
    (h : rtcTriRel S a b c (fork (stem t) r) y) : S b (fork (stem t) r) y := by
  rcases h with ⟨_, _, e, -⟩ | ⟨_, _, _, _, -, -, g⟩ | ⟨_, _, _, _, _, _, e, -⟩
  · cases e
  · exact g
  · cases e

theorem rtcTriRel_stemOut {S : Tree → Tree → Tree → Prop} {a b c x t r : Tree}
    (h : rtcTriRel S a b c x (fork (stem t) r)) : S b x (fork (stem t) r) := by
  rcases h with ⟨_, _, -, e, -⟩ | ⟨_, _, _, _, -, -, g⟩ | ⟨_, _, _, _, _, _, -, e, -⟩
  · cases e
  · exact g
  · cases e

theorem rtcTriRel_forkIn {S : Tree → Tree → Tree → Prop} {a b c t₁ t₂ r y : Tree}
    (h : rtcTriRel S a b c (fork (fork t₁ t₂) r) y) : S c (fork (fork t₁ t₂) r) y := by
  rcases h with ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, -, -, g⟩
  · cases e
  · cases e
  · exact g

theorem rtcTriRel_forkOut {S : Tree → Tree → Tree → Prop} {a b c x s₁ s₂ r : Tree}
    (h : rtcTriRel S a b c x (fork (fork s₁ s₂) r)) : S c x (fork (fork s₁ s₂) r) := by
  rcases h with ⟨_, _, -, e, -⟩ | ⟨_, _, _, _, -, e, -⟩ | ⟨_, _, _, _, _, _, -, -, g⟩
  · cases e
  · cases e
  · exact g

/-- The `tri` rule a run on an input with this left part needs. -/
def rttTriOk (ok : RtcRule → Bool) : Tree → Prop
  | fork leaf _ => ok .triL = true
  | fork (stem _) _ => ok .triS = true
  | fork (fork _ _) _ => ok .triF = true
  | _ => True

/-- **A run of a `tri` body uses the rule for the class of its input's left part**
(and of its output's), in either direction. -/
theorem rtt_triOk {ok : RtcRule → Bool} {p x p' y : Tree} (h : RtcApplyF ok p x p' y)
    (a b c : Tree) :
    (p = fork leaf (fork (fork a b) c) ∨ p = fork (stem leaf) (fork (fork a b) c)) →
      rttTriOk ok x ∧ rttTriOk ok y := by
  induction h with
  | @sym p x p' y _ h ih =>
    have := rtcApplyF_rev h
    subst this
    intro e
    have e' : p = fork leaf (fork (fork a b) c) ∨ p = fork (stem leaf) (fork (fork a b) c) := by
      rcases e with e | e
      · right; have := congrArg rtcRev e; rwa [rtcRev_rtcRev] at this
      · left; have := congrArg rtcRev e; rwa [rtcRev_rtcRev] at this
    exact (ih e').symm
  | triL hok _ _ => intro _; exact ⟨hok, hok⟩
  | triS hok _ _ => intro _; exact ⟨hok, hok⟩
  | triF hok _ _ => intro _; exact ⟨hok, hok⟩
  | _ => rintro (e | e) <;> cases e

/-! ## `triS` and `triF` -/

/-- `RttR2 x x'`: `x'` is `x` with some copies of `rttS` replaced by `rttF`. -/
inductive RttR2 : Tree → Tree → Prop where
  | leaf : RttR2 leaf leaf
  | stem {u u' : Tree} : RttR2 u u' → RttR2 (stem u) (stem u')
  | fork {a b a' b' : Tree} : RttR2 a a' → RttR2 b b' → RttR2 (fork a b) (fork a' b')
  | slot : RttR2 (stem (stem (stem leaf))) (fork (stem (stem (stem leaf))) (stem (stem leaf)))

theorem RttR2.refl : ∀ t : Tree, RttR2 t t
  | .leaf => .leaf
  | .stem t => .stem (RttR2.refl t)
  | .fork a b => .fork (RttR2.refl a) (RttR2.refl b)

theorem rttR2_rev {p p₂ : Tree} (h : RttR2 p p₂) (hp : RtcMarked p) :
    RttR2 (rtcRev p) (rtcRev p₂) := by
  rcases hp with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · cases h; exact .leaf
  · cases h with
    | fork h1 h2 => cases h1; exact .fork (.stem .leaf) h2
  · cases h with
    | fork h1 h2 =>
      cases h1 with
      | stem h1 => cases h1; exact .fork .leaf h2

theorem rttR2_fwd {q p₂ : Tree} (h : RttR2 (fork leaf q) p₂) :
    ∃ q₂, p₂ = fork leaf q₂ ∧ RttR2 q q₂ := by
  cases h with
  | fork h1 h2 => cases h1; exact ⟨_, rfl, h2⟩

theorem rttR2_leafL {r x₂ : Tree} (h : RttR2 (fork leaf r) x₂) : ∃ r₂, x₂ = fork leaf r₂ := by
  cases h with
  | fork h1 _ => cases h1; exact ⟨_, rfl⟩

theorem rttR2_stemL {t r x₂ : Tree} (h : RttR2 (fork (stem t) r) x₂) :
    (∃ t₂ r₂, x₂ = fork (stem t₂) r₂) ∨ ∃ r₂, x₂ = fork rttF r₂ := by
  cases h with
  | fork h1 _ =>
    cases h1 with
    | stem _ => exact .inl ⟨_, _, rfl⟩
    | slot => exact .inr ⟨_, rfl⟩

theorem rttR2_forkL {t₁ t₂ r x₂ : Tree} (h : RttR2 (fork (fork t₁ t₂) r) x₂) :
    ∃ s₁ s₂ r₂, x₂ = fork (fork s₁ s₂) r₂ := by
  cases h with
  | fork h1 _ => cases h1; exact ⟨_, _, _, rfl⟩

/-- **Without `triS`, or without `triF`, `rttS` and `rttF` look alike.** Between any
two successful runs of related programs, related inputs give related outputs and
related outputs come from related inputs; `eval` and the other rules may all be
present. -/
theorem rttSF_inv {ok : RtcRule → Bool} (hSF : ok .triS = false ∨ ok .triF = false)
    {p x p' y : Tree} (h : RtcApplyF ok p x p' y) :
    ∀ p₂ x₂ y₂, RttR2 p p₂ → RtcRunF ok p₂ x₂ y₂ →
      (RttR2 x x₂ → RttR2 y y₂) ∧ (RttR2 y y₂ → RttR2 x x₂) := by
  induction h with
  | @sym p x p' y hs h ih =>
    intro p₂ y₂ x₂ hp h₂
    have hp' := rtcApplyF_rev h
    subst hp'
    have hq : RttR2 p (rtcRev p₂) := by
      have := rttR2_rev hp (rtcMarked_rev (rtcApplyF_marked h))
      rwa [rtcRev_rtcRev] at this
    obtain ⟨g1, g2⟩ := ih _ _ _ hq (h₂.rev hs)
    exact ⟨g2, g1⟩
  | @eval c x c' y _ h ih =>
    intro p₂ x₂ y₂ hp h₂
    cases hp
    have hc := rtcApplyF_rev h
    subst hc
    rcases rtcApplyF_form h₂ with ⟨-, -, c₂, x₀, y₀, rfl, rfl, g⟩ | ⟨q, e, -⟩ | ⟨q, e, -⟩
    · have hm := rtcApplyF_marked h
      constructor
      · intro hR
        cases hR with
        | fork h1 h2 => exact .fork (rttR2_rev h1 hm) ((ih _ _ _ h1 g).1 h2)
      · intro hR
        cases hR with
        | fork h1 h2 =>
          have h1' := rttR2_rev h1 (rtcMarked_rev hm)
          simp only [rtcRev_rtcRev] at h1'
          exact .fork h1' ((ih _ _ _ h1' g).2 h2)
    · cases e
    · cases e
  | stem x _ =>
    intro p₂ x₂ y₂ hp h₂
    obtain ⟨q₂, rfl, hq⟩ := rttR2_fwd hp
    cases hq
    have g : y₂ = stem x₂ := rttFwdBody h₂
    subst g
    refine ⟨fun hR => .stem hR, fun hR => ?_⟩
    cases hR with
    | stem hR => exact hR
  | push u x _ =>
    intro p₂ x₂ y₂ hp h₂
    obtain ⟨q₂, rfl, hq⟩ := rttR2_fwd hp
    cases hq with
    | stem hu =>
      have g : y₂ = fork _ x₂ := rttFwdBody h₂
      subst g
      refine ⟨fun hR => .fork hu hR, fun hR => ?_⟩
      cases hR with
      | fork _ hR => exact hR
    | slot => exact absurd h₂ (rtt_seq_dead rtt_stem_unmarked)
  | @rot a a' u v w y _ _ ih =>
    intro p₂ x₂ y₂ hp h₂
    obtain ⟨q₂, rfl, hq⟩ := rttR2_fwd hp
    cases hq with
    | fork h3 ha =>
      cases h3
      obtain ⟨u₂, v₂, w₂, y₀, rfl, g, rfl⟩ := rttFwdBody h₂
      constructor
      · intro hR
        cases hR with
        | fork hu hvw =>
          cases hvw with
          | fork hv hw => exact .fork hw ((ih _ _ _ ha g).1 (.fork hu hv))
      · intro hR
        cases hR with
        | fork hw hy =>
          have := (ih _ _ _ ha g).2 hy
          cases this with
          | fork hu hv => exact .fork hu (.fork hv hw)
  | @seq a a' b b' x y z _ h1 _ ih1 ih2 =>
    intro p₂ x₂ z₂ hp h₂
    obtain ⟨q₂, rfl, hq⟩ := rttR2_fwd hp
    cases hq with
    | fork ha hb =>
      cases ha with
      | stem ha =>
        obtain ⟨y₂, g1, g2⟩ := rttFwdBody h₂
        exact ⟨fun hR => (ih2 _ _ _ hb g2).1 ((ih1 _ _ _ ha g1).1 hR),
          fun hR => (ih1 _ _ _ ha g1).2 ((ih2 _ _ _ hb g2).2 hR)⟩
      | slot => exact absurd (rtcApplyF_marked h1) rtt_stem_unmarked
  | @triL a a' b c r r' _ _ ih =>
    intro p₂ x₂ y₂ hp h₂
    obtain ⟨q₂, rfl, hq⟩ := rttR2_fwd hp
    cases hq with
    | fork hab _ =>
      cases hab with
      | fork ha _ =>
        have g : rtcTriRel (RtcRunF ok) _ _ _ x₂ y₂ := rttFwdBody h₂
        constructor
        · intro hR
          obtain ⟨r₂, rfl⟩ := rttR2_leafL hR
          exact (ih _ _ _ ha (rtcTriRel_leafIn g)).1 hR
        · intro hR
          obtain ⟨r₂, rfl⟩ := rttR2_leafL hR
          exact (ih _ _ _ ha (rtcTriRel_leafOut g)).2 hR
  | @triS a b b' c t r t' r' hok _ ih =>
    intro p₂ x₂ y₂ hp h₂
    have hF : ok .triF = false := by
      rcases hSF with e | e
      · rw [e] at hok; cases hok
      · exact e
    obtain ⟨q₂, rfl, hq⟩ := rttR2_fwd hp
    cases hq with
    | fork hab _ =>
      cases hab with
      | @fork a b a₂ b₂ _ hb =>
        have g : rtcTriRel (RtcRunF ok) _ _ _ x₂ y₂ := rttFwdBody h₂
        have hok₂ := rtt_triOk h₂ _ _ _ (.inl rfl)
        constructor
        · intro hR
          rcases rttR2_stemL hR with ⟨t₂, r₂, rfl⟩ | ⟨r₂, rfl⟩
          · exact (ih _ _ _ hb (rtcTriRel_stemIn g)).1 hR
          · have : ok .triF = true := hok₂.1
            rw [hF] at this; cases this
        · intro hR
          rcases rttR2_stemL hR with ⟨t₂, r₂, rfl⟩ | ⟨r₂, rfl⟩
          · exact (ih _ _ _ hb (rtcTriRel_stemOut g)).2 hR
          · have : ok .triF = true := hok₂.2
            rw [hF] at this; cases this
  | @triF a b c c' t₁ t₂ r s₁ s₂ r' _ _ ih =>
    intro p₂ x₂ y₂ hp h₂
    obtain ⟨q₂, rfl, hq⟩ := rttR2_fwd hp
    cases hq with
    | fork hab hc =>
      cases hab
      have g : rtcTriRel (RtcRunF ok) _ _ _ x₂ y₂ := rttFwdBody h₂
      constructor
      · intro hR
        obtain ⟨_, _, _, rfl⟩ := rttR2_forkL hR
        exact (ih _ _ _ hc (rtcTriRel_forkIn g)).1 hR
      · intro hR
        obtain ⟨_, _, _, rfl⟩ := rttR2_forkL hR
        exact (ih _ _ _ hc (rtcTriRel_forkOut g)).2 hR

/-- **`triS` and `triF` are each necessary**: without `triS`, or without `triF`, no
tree maps `(△³△, (△, △△))` to `(△³△, (△△, △))` and fixes `((△³△, △△△), (△, △△))`. -/
theorem rttSF_necessary {ok : RtcRule → Bool} (hSF : ok .triS = false ∨ ok .triF = false)
    (p : Tree) :
    ¬ (RtcRunF ok p (rttIn rttS) (rttOut rttS) ∧ RtcRunF ok p (rttIn rttF) (rttIn rttF)) :=
  fun ⟨h, h'⟩ => by
    have := (rttSF_inv hSF h _ _ _ (RttR2.refl p) h').1 (.fork .slot (RttR2.refl _))
    cases this with
    | fork _ h2 =>
      cases h2 with
      | fork h3 _ => cases h3

/-! ## `triL` -/

/-- `RttR3 x x₂ x₃`: the three trees agree except that some positions hold `△`, `rttS`
and `rttF` respectively. -/
inductive RttR3 : Tree → Tree → Tree → Prop where
  | leaf : RttR3 leaf leaf leaf
  | stem {a b c : Tree} : RttR3 a b c → RttR3 (stem a) (stem b) (stem c)
  | fork {a b c a' b' c' : Tree} : RttR3 a b c → RttR3 a' b' c' →
      RttR3 (fork a a') (fork b b') (fork c c')
  | slot : RttR3 leaf (stem (stem (stem leaf))) (fork (stem (stem (stem leaf))) (stem (stem leaf)))

theorem RttR3.refl : ∀ t : Tree, RttR3 t t t
  | .leaf => .leaf
  | .stem t => .stem (RttR3.refl t)
  | .fork a b => .fork (RttR3.refl a) (RttR3.refl b)

theorem rttR3_rev {p p₂ p₃ : Tree} (h : RttR3 p p₂ p₃) (hp : RtcMarked p) (hp₂ : RtcMarked p₂) :
    RttR3 (rtcRev p) (rtcRev p₂) (rtcRev p₃) := by
  rcases hp with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · cases h with
    | leaf => exact .leaf
    | slot => exact absurd hp₂ rtt_stem_unmarked
  · cases h with
    | fork h1 h2 =>
      cases h1 with
      | leaf => exact .fork (.stem .leaf) h2
      | slot => rcases hp₂ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  · cases h with
    | fork h1 h2 =>
      cases h1 with
      | stem h1 =>
        cases h1 with
        | leaf => exact .fork .leaf h2
        | slot => rcases hp₂ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

theorem rttR3_fwd {q p₂ p₃ : Tree} (h : RttR3 (fork leaf q) p₂ p₃) (hm : RtcMarked p₂) :
    ∃ q₂ q₃, p₂ = fork leaf q₂ ∧ p₃ = fork leaf q₃ ∧ RttR3 q q₂ q₃ := by
  cases h with
  | fork h1 h2 =>
    cases h1 with
    | leaf => exact ⟨_, _, rfl, rfl, h2⟩
    | slot => rcases hm with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

theorem rttR3_stemL {t r x₂ x₃ : Tree} (h : RttR3 (fork (stem t) r) x₂ x₃) :
    (∃ t₂ r₂, x₂ = fork (stem t₂) r₂) ∧ ∃ t₃ r₃, x₃ = fork (stem t₃) r₃ := by
  cases h with
  | fork h1 _ => cases h1; exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

theorem rttR3_forkL {t₁ t₂ r x₂ x₃ : Tree} (h : RttR3 (fork (fork t₁ t₂) r) x₂ x₃) :
    (∃ s₁ s₂ r₂, x₂ = fork (fork s₁ s₂) r₂) ∧ ∃ s₁ s₂ r₃, x₃ = fork (fork s₁ s₂) r₃ := by
  cases h with
  | fork h1 _ => cases h1; exact ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩

/-- **Without `triL`, `△`, `rttS` and `rttF` look alike to every program that runs on
all three.** Between any three successful runs of related programs, related inputs
give related outputs and related outputs come from related inputs; `eval`, `triS`,
`triF` and the other rules may all be present. -/
theorem rttL_inv {ok : RtcRule → Bool} (hL : ok .triL = false) {p x p' y : Tree}
    (h : RtcApplyF ok p x p' y) :
    ∀ p₂ p₃ x₂ x₃ y₂ y₃, RttR3 p p₂ p₃ → RtcRunF ok p₂ x₂ y₂ → RtcRunF ok p₃ x₃ y₃ →
      (RttR3 x x₂ x₃ → RttR3 y y₂ y₃) ∧ (RttR3 y y₂ y₃ → RttR3 x x₂ x₃) := by
  induction h with
  | @sym p x p' y hs h ih =>
    intro p₂ p₃ y₂ y₃ x₂ x₃ hp h₂ h₃
    have hp' := rtcApplyF_rev h
    subst hp'
    have hq : RttR3 p (rtcRev p₂) (rtcRev p₃) := by
      have := rttR3_rev hp (rtcMarked_rev (rtcApplyF_marked h)) (rtcApplyF_marked h₂)
      rwa [rtcRev_rtcRev] at this
    obtain ⟨g1, g2⟩ := ih _ _ _ _ _ _ hq (h₂.rev hs) (h₃.rev hs)
    exact ⟨g2, g1⟩
  | @eval c x c' y _ h ih =>
    intro p₂ p₃ x₂ x₃ y₂ y₃ hp h₂ h₃
    cases hp with
    | slot => exact absurd (rtcApplyF_marked h₂) rtt_stem_unmarked
    | leaf =>
      have hc := rtcApplyF_rev h
      subst hc
      rcases rtcApplyF_form h₂ with ⟨-, -, c₂, x0₂, y0₂, rfl, rfl, g₂⟩ | ⟨q, e, -⟩ | ⟨q, e, -⟩
      · rcases rtcApplyF_form h₃ with ⟨-, -, c₃, x0₃, y0₃, rfl, rfl, g₃⟩ | ⟨q, e, -⟩ |
          ⟨q, e, -⟩
        · have hm := rtcApplyF_marked h
          have hm₂ := rtcApplyF_marked g₂
          constructor
          · intro hR
            cases hR with
            | fork h1 h2 => exact .fork (rttR3_rev h1 hm hm₂) ((ih _ _ _ _ _ _ h1 g₂ g₃).1 h2)
          · intro hR
            cases hR with
            | fork h1 h2 =>
              have h1' := rttR3_rev h1 (rtcMarked_rev hm) (rtcMarked_rev hm₂)
              simp only [rtcRev_rtcRev] at h1'
              exact .fork h1' ((ih _ _ _ _ _ _ h1' g₂ g₃).2 h2)
        · cases e
        · cases e
      · cases e
      · cases e
  | stem x _ =>
    intro p₂ p₃ x₂ x₃ y₂ y₃ hp h₂ h₃
    obtain ⟨q₂, q₃, rfl, rfl, hq⟩ := rttR3_fwd hp (rtcApplyF_marked h₂)
    cases hq with
    | slot => exact absurd h₃ (rtt_seq_dead rtt_stem_unmarked)
    | leaf =>
      have g₂ : y₂ = stem x₂ := rttFwdBody h₂
      have g₃ : y₃ = stem x₃ := rttFwdBody h₃
      subst g₂ g₃
      refine ⟨fun hR => .stem hR, fun hR => ?_⟩
      cases hR with
      | stem hR => exact hR
  | push u x _ =>
    intro p₂ p₃ x₂ x₃ y₂ y₃ hp h₂ h₃
    obtain ⟨q₂, q₃, rfl, rfl, hq⟩ := rttR3_fwd hp (rtcApplyF_marked h₂)
    cases hq with
    | stem hu =>
      have g₂ : y₂ = fork _ x₂ := rttFwdBody h₂
      have g₃ : y₃ = fork _ x₃ := rttFwdBody h₃
      subst g₂ g₃
      refine ⟨fun hR => .fork hu hR, fun hR => ?_⟩
      cases hR with
      | fork _ hR => exact hR
  | @rot a a' u v w y _ _ ih =>
    intro p₂ p₃ x₂ x₃ y₂ y₃ hp h₂ h₃
    obtain ⟨q₂, q₃, rfl, rfl, hq⟩ := rttR3_fwd hp (rtcApplyF_marked h₂)
    cases hq with
    | fork h3 ha =>
      cases h3 with
      | slot => exact absurd h₂ (rtt_seq_dead rtt_stem_unmarked)
      | leaf =>
        obtain ⟨u₂, v₂, w₂, y0₂, rfl, g₂, rfl⟩ := rttFwdBody h₂
        obtain ⟨u₃, v₃, w₃, y0₃, rfl, g₃, rfl⟩ := rttFwdBody h₃
        constructor
        · intro hR
          cases hR with
          | fork hu hvw =>
            cases hvw with
            | fork hv hw => exact .fork hw ((ih _ _ _ _ _ _ ha g₂ g₃).1 (.fork hu hv))
        · intro hR
          cases hR with
          | fork hw hy =>
            have := (ih _ _ _ _ _ _ ha g₂ g₃).2 hy
            cases this with
            | fork hu hv => exact .fork hu (.fork hv hw)
  | @seq a a' b b' x y z _ _ _ ih1 ih2 =>
    intro p₂ p₃ x₂ x₃ z₂ z₃ hp h₂ h₃
    obtain ⟨q₂, q₃, rfl, rfl, hq⟩ := rttR3_fwd hp (rtcApplyF_marked h₂)
    cases hq with
    | fork ha hb =>
      cases ha with
      | stem ha =>
        obtain ⟨y₂, g1, g2⟩ := rttFwdBody h₂
        obtain ⟨y₃, k1, k2⟩ := rttFwdBody h₃
        exact ⟨fun hR => (ih2 _ _ _ _ _ _ hb g2 k2).1 ((ih1 _ _ _ _ _ _ ha g1 k1).1 hR),
          fun hR => (ih1 _ _ _ _ _ _ ha g1 k1).2 ((ih2 _ _ _ _ _ _ hb g2 k2).2 hR)⟩
  | triL h => rw [hL] at h; cases h
  | @triS a b b' c t r t' r' _ _ ih =>
    intro p₂ p₃ x₂ x₃ y₂ y₃ hp h₂ h₃
    obtain ⟨q₂, q₃, rfl, rfl, hq⟩ := rttR3_fwd hp (rtcApplyF_marked h₂)
    cases hq with
    | fork hab _ =>
      cases hab with
      | fork _ hb =>
        have g₂ : rtcTriRel (RtcRunF ok) _ _ _ x₂ y₂ := rttFwdBody h₂
        have g₃ : rtcTriRel (RtcRunF ok) _ _ _ x₃ y₃ := rttFwdBody h₃
        constructor
        · intro hR
          obtain ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ := rttR3_stemL hR
          exact (ih _ _ _ _ _ _ hb (rtcTriRel_stemIn g₂) (rtcTriRel_stemIn g₃)).1 hR
        · intro hR
          obtain ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ := rttR3_stemL hR
          exact (ih _ _ _ _ _ _ hb (rtcTriRel_stemOut g₂) (rtcTriRel_stemOut g₃)).2 hR
  | @triF a b c c' t₁ t₂ r s₁ s₂ r' _ _ ih =>
    intro p₂ p₃ x₂ x₃ y₂ y₃ hp h₂ h₃
    obtain ⟨q₂, q₃, rfl, rfl, hq⟩ := rttR3_fwd hp (rtcApplyF_marked h₂)
    cases hq with
    | fork hab hc =>
      cases hab
      have g₂ : rtcTriRel (RtcRunF ok) _ _ _ x₂ y₂ := rttFwdBody h₂
      have g₃ : rtcTriRel (RtcRunF ok) _ _ _ x₃ y₃ := rttFwdBody h₃
      constructor
      · intro hR
        obtain ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩ := rttR3_forkL hR
        exact (ih _ _ _ _ _ _ hc (rtcTriRel_forkIn g₂) (rtcTriRel_forkIn g₃)).1 hR
      · intro hR
        obtain ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩ := rttR3_forkL hR
        exact (ih _ _ _ _ _ _ hc (rtcTriRel_forkOut g₂) (rtcTriRel_forkOut g₃)).2 hR

/-- **`triL` is necessary**: without it no tree fixes `(△, (△, △△))`, maps
`(△³△, (△, △△))` to `(△³△, (△△, △))` and fixes `((△³△, △△△), (△, △△))`. -/
theorem rttL_necessary {ok : RtcRule → Bool} (hL : ok .triL = false) (p : Tree) :
    ¬ (RtcRunF ok p (rttIn leaf) (rttIn leaf) ∧ RtcRunF ok p (rttIn rttS) (rttOut rttS) ∧
      RtcRunF ok p (rttIn rttF) (rttIn rttF)) := fun ⟨h, h', h''⟩ => by
  have := (rttL_inv hL h _ _ _ _ _ _ (RttR3.refl p) h' h'').1 (.fork .slot (RttR3.refl _))
  cases this with
  | fork _ h2 =>
    cases h2 with
    | fork h3 _ => cases h3

/-! ## The full calculus, and the minimum -/

/-- **The full calculus computes the witness**: `rtcTriWitness = tri id (on id swap) id`
fixes `(△, (△, △△))` and `((△³△, △△△), (△, △△))` and swaps the right part of
`(△³△, (△, △△))`. -/
theorem rtt_witness :
    RtcRun rtcTriWitness (rttIn leaf) (rttIn leaf) ∧
    RtcRun rtcTriWitness (rttIn rttS) (rttOut rttS) ∧
    RtcRun rtcTriWitness (rttIn rttF) (rttIn rttF) :=
  ⟨rtcRun_tri_leaf.mpr ⟨_, rfl, rtcRun_id_iff.mpr rfl⟩,
    rtcRun_tri_stem.mpr ⟨_, _, rfl, rtcRun_on_fork.mpr ⟨_, _, rtcRun_id_iff.mpr rfl,
      rtcRun_swap_fork.mpr rfl, rfl⟩⟩,
    rtcRun_tri_fork.mpr ⟨_, _, _, rfl, rtcRun_id_iff.mpr rfl⟩⟩

/-- **All nine rules are necessary.** A fragment that maps `△△ ↦ △`, `△ ↦ (△, △)`,
`x ↦ △x` (for all `x`), `△ ↦ △△△`, doubles every numeral, swaps `(△, △△)` while
fixing `(△, △)`, and has a tree with the three runs of `rtt_witness`, allows every
rule. -/
theorem rtt_nine_necessary {ok : RtcRule → Bool}
    (h₁ : ∃ p p', RtcApplyF ok p (stem leaf) p' leaf)
    (h₂ : ∃ p p', RtcApplyF ok p leaf p' (fork leaf leaf))
    (h₃ : ∃ p, ∀ x, ∃ p', RtcApplyF ok p x p' (stem x))
    (h₄ : ∃ p p', RtcApplyF ok p leaf p' (stem (stem leaf)))
    (h₅ : ∃ p, ∀ n, ∃ p', RtcApplyF ok p (RevCore.tag n) p' (RevCore.tag (2 * n)))
    (h₆ : ∃ p, RtcRunF ok p (fork leaf leaf) (fork leaf leaf) ∧
      RtcRunF ok p (fork leaf (stem leaf)) (fork (stem leaf) leaf))
    (h₇ : ∃ p, RtcRunF ok p (rttIn leaf) (rttIn leaf) ∧
      RtcRunF ok p (rttIn rttS) (rttOut rttS) ∧ RtcRunF ok p (rttIn rttF) (rttIn rttF)) :
    ∀ r, ok r = true := by
  obtain ⟨p₇, w₁, w₂, w₃⟩ := h₇
  intro r
  cases r with
  | sym =>
    cases hs : ok .sym
    · obtain ⟨p, p', h⟩ := h₁; exact absurd h (rtcF_sym_necessary hs p p')
    · rfl
  | push =>
    cases hs : ok .push
    · obtain ⟨p, p', h⟩ := h₂; exact absurd h (rtcF_push_necessary hs p p')
    · rfl
  | stem =>
    cases hs : ok .stem
    · obtain ⟨p, h⟩ := h₃; exact absurd h (rtcF_stem_necessary hs p)
    · rfl
  | seq =>
    cases hs : ok .seq
    · obtain ⟨p, p', h⟩ := h₄; exact absurd h (rtcF_seq_necessary hs p p')
    · rfl
  | eval =>
    cases hs : ok .eval
    · obtain ⟨p, h⟩ := h₅; exact absurd h (rtcF_eval_necessary hs p)
    · rfl
  | rot =>
    cases hs : ok .rot
    · obtain ⟨p, h⟩ := h₆; exact absurd h (rtcF_rot_necessary hs p)
    · rfl
  | triL =>
    cases hs : ok .triL
    · exact absurd ⟨w₁, w₂, w₃⟩ (rttL_necessary hs p₇)
    · rfl
  | triS =>
    cases hs : ok .triS
    · exact absurd ⟨w₂, w₃⟩ (rttSF_necessary (.inl hs) p₇)
    · rfl
  | triF =>
    cases hs : ok .triF
    · exact absurd ⟨w₂, w₃⟩ (rttSF_necessary (.inr hs) p₇)
    · rfl

/-- The full calculus meets the eight hypotheses of `rtt_nine_necessary`. -/
theorem rtt_nine_full :
    (∃ p p', RtcApplyF (fun _ => true) p (stem leaf) p' leaf) ∧
    (∃ p p', RtcApplyF (fun _ => true) p leaf p' (fork leaf leaf)) ∧
    (∃ p, ∀ x, ∃ p', RtcApplyF (fun _ => true) p x p' (stem x)) ∧
    (∃ p p', RtcApplyF (fun _ => true) p leaf p' (stem (stem leaf))) ∧
    (∃ p, ∀ n, ∃ p', RtcApplyF (fun _ => true) p (RevCore.tag n) p' (RevCore.tag (2 * n))) ∧
    (∃ p, RtcRunF (fun _ => true) p (fork leaf leaf) (fork leaf leaf) ∧
      RtcRunF (fun _ => true) p (fork leaf (stem leaf)) (fork (stem leaf) leaf)) ∧
    (∃ p, RtcRunF (fun _ => true) p (rttIn leaf) (rttIn leaf) ∧
      RtcRunF (fun _ => true) p (rttIn rttS) (rttOut rttS) ∧
      RtcRunF (fun _ => true) p (rttIn rttF) (rttIn rttF)) := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, -⟩ := rtc_seven_necessary
  obtain ⟨w₁, w₂, w₃⟩ := rtt_witness
  exact ⟨g₁, g₂, g₃, g₄, g₅, g₆,
    ⟨rtcTriWitness, rtcApplyF_all.mpr w₁, rtcApplyF_all.mpr w₂, rtcApplyF_all.mpr w₃⟩⟩

/-- **The fewest rules is nine.** Suppose that whenever a tree of the full calculus has
runs `x ↦ y` for all `(x, y)` in some relation `R`, some tree of the fragment has them
too (on those inputs; elsewhere it may differ). Then the fragment allows every rule.
Every fragment that computes, exactly, each partial function some tree of the full
calculus computes meets the hypothesis. -/
theorem rtt_nine_minimal {ok : RtcRule → Bool}
    (H : ∀ R : Tree → Tree → Prop, (∃ p, ∀ x y, R x y → RtcRun p x y) →
      ∃ p, ∀ x y, R x y → RtcRunF ok p x y) :
    ∀ r, ok r = true := by
  obtain ⟨w₁, w₂, w₃, w₄, ⟨w₅, w₆⟩, -⟩ := rtc_witnesses
  obtain ⟨v₁, v₂, v₃⟩ := rtt_witness
  apply rtt_nine_necessary
  · obtain ⟨p, hp⟩ := H (fun x y => x = stem leaf ∧ y = leaf)
      ⟨_, fun x y h => by obtain ⟨rfl, rfl⟩ := h; exact w₁⟩
    exact ⟨p, _, hp _ _ ⟨rfl, rfl⟩⟩
  · obtain ⟨p, hp⟩ := H (fun x y => x = leaf ∧ y = fork leaf leaf)
      ⟨_, fun x y h => by obtain ⟨rfl, rfl⟩ := h; exact w₂⟩
    exact ⟨p, _, hp _ _ ⟨rfl, rfl⟩⟩
  · obtain ⟨p, hp⟩ := H (fun x y => y = stem x) ⟨_, fun x y h => by subst h; exact w₃ x⟩
    exact ⟨p, fun x => ⟨_, hp _ _ rfl⟩⟩
  · obtain ⟨p, hp⟩ := H (fun x y => x = leaf ∧ y = stem (stem leaf))
      ⟨_, fun x y h => by obtain ⟨rfl, rfl⟩ := h; exact w₄⟩
    exact ⟨p, _, hp _ _ ⟨rfl, rfl⟩⟩
  · obtain ⟨p, hp⟩ := H (fun x y => ∃ n, x = RevCore.tag n ∧ y = RevCore.tag (2 * n))
      ⟨rtcDouble, fun x y h => by obtain ⟨n, rfl, rfl⟩ := h; exact (rtcDouble_iff n _).mpr rfl⟩
    exact ⟨p, fun n => ⟨_, hp _ _ ⟨n, rfl, rfl⟩⟩⟩
  · obtain ⟨p, hp⟩ := H (fun x y => (x = fork leaf leaf ∧ y = fork leaf leaf) ∨
        (x = fork leaf (stem leaf) ∧ y = fork (stem leaf) leaf))
      ⟨rtcSwap, fun x y h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact w₅
        · exact w₆⟩
    exact ⟨p, hp _ _ (.inl ⟨rfl, rfl⟩), hp _ _ (.inr ⟨rfl, rfl⟩)⟩
  · obtain ⟨p, hp⟩ := H (fun x y => (x = rttIn leaf ∧ y = rttIn leaf) ∨
        (x = rttIn rttS ∧ y = rttOut rttS) ∨ (x = rttIn rttF ∧ y = rttIn rttF))
      ⟨rtcTriWitness, fun x y h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact v₁
        · exact v₂
        · exact v₃⟩
    exact ⟨p, hp _ _ (.inl ⟨rfl, rfl⟩), hp _ _ (.inr (.inl ⟨rfl, rfl⟩)),
      hp _ _ (.inr (.inr ⟨rfl, rfl⟩))⟩

end RevTC
end TreeCalculus

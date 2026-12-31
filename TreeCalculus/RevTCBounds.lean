/-
# A reflective reversible tree calculus: which rules are necessary

`RtcApplyF ok` is `RtcApply` with each of the nine rules allowed or not by
`ok : RtcRule → Bool`; with every rule allowed it is `RtcApply` (`rtcApplyF_all`).
Deleting one rule and keeping the other eight, each of six rules is necessary, and so
is the group of three `tri` rules: the smaller calculus fails to compute a function
that the full calculus computes with a tree of a few nodes. Each proof is an invariant of every derivation, so it holds with
recursion through `eval` and with every other rule present.

* **`sym`.** Without it no derivation lowers the number of stems (every rule adds
  stems or keeps them; `eval` can only flip a marker `△` to `△△`), so nothing maps
  `△△` to `△` (`rtcF_sym_necessary`).
* **`push`.** Without it the number of leaves is invariant (`rtcRev` keeps it), so
  nothing maps `△` to `(△, △)` (`rtcF_push_necessary`).
* **`stem`.** Without it a stem in an output wraps a tree no larger than the
  largest tree under a stem in the input, in the program, or `△` (`push` copies
  constants of the program, and `eval` copies constants of programs in the data, which
  are part of the input); so no tree maps every `x` to `△x`
  (`rtcF_stem_necessary`).
* **`seq`.** Without it a run from `△` ends in `△△` or in `(u, △)`, and a run ending
  in `△` starts at `△△` or at some `(u, △)` (`rtcF_seq_inv`); so nothing maps `△` to `△△△`
  (`rtcF_seq_necessary`).
* **`eval`.** Without it there is no recursion, and a run changes the number of stems
  by at most the size of the program and of its reversal; so no tree doubles every
  numeral (`rtcF_eval_necessary`).
* **`rot`.** Without it related inputs give related outputs, in both directions, for
  RevNecessary's `SpineRel` (trees that agree except at the bottom of the right spine,
  where one has `△` and the other a stem): information at the end of the right spine
  never reaches a left part. So nothing swaps `(△, △△)` while fixing `(△, △)`
  (`rtcF_rot_necessary`).
* **`tri`, all three rules together.** Without them a fork `((p, q), w)` is inert in
  every reading: as a program (its left part is not a marker) and as a body (it is
  `tri`). Call `x'` related to `x` when some stems `△u` of `x` are replaced by such
  forks (`RtcSF`). The stem can only be opened by `stem` read backwards, or read as the
  body `push u`; the fork only by the pattern of `rot`; each fails on the other. So related programs on related inputs give related outputs, in both
  directions, with `eval` present (`rtcF_tri_inv`), and nothing swaps the right part of
  `(△△, (△, △△))` while fixing `(((△, △), △), (△, △△))` (`rtcF_tri_necessary`).

So no sub-calculus without one of `sym`, `eval`, `stem`, `push`, `rot`, `seq`, or
without all three `tri` rules, is universal; `rtcF_necessary_summary` collects the seven
witnesses, and `rtc_witnesses` and `RevTC.rtc_seven_necessary` show that the full
calculus computes them. A universal sub-calculus therefore has at least seven rules.

**Scope.** These are statements about sub-calculi of this one, obtained by deleting
rules. They do not bound the number of rules of other designs.

**Not proved here.** Whether each `tri` rule is necessary on its own. With `triL` and
`triF` present a fork `((p, q), w)` is no longer inert (as a body it runs `p` or `w`),
and a program can move a stem from its data into the body of a program it builds, so
`RtcSF` is not preserved. Note also that `eval` on `((△, t), x)` applies the `stem` rule
when `t = △` and the `push` rule when `t = △u`, so `eval` alone already tells a leaf
from a stem; whether it can replace `triL`, say, is open.
-/
import TreeCalculus.RevTCCore
import TreeCalculus.RevNecessary

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (nLeaves nStems tag SpineRel)

/-! ## Fragments -/

/-- The nine rules. -/
inductive RtcRule where
  | sym | eval | stem | push | rot | seq | triL | triS | triF
  deriving DecidableEq, Repr

/-- `RtcApply` with each rule allowed or not by `ok`. -/
inductive RtcApplyF (ok : RtcRule → Bool) : Tree → Tree → Tree → Tree → Prop where
  | sym {p x p' y : Tree} (h : ok .sym = true) : RtcApplyF ok p x p' y → RtcApplyF ok p' y p x
  | eval {c x c' y : Tree} (h : ok .eval = true) : RtcApplyF ok c x c' y →
      RtcApplyF ok leaf (fork c x) leaf (fork c' y)
  | stem (x : Tree) (h : ok .stem = true) :
      RtcApplyF ok (fork leaf leaf) x (fork (stem leaf) leaf) (stem x)
  | push (u x : Tree) (h : ok .push = true) :
      RtcApplyF ok (fork leaf (stem u)) x (fork (stem leaf) (stem u)) (fork u x)
  | rot {a a' u v w y : Tree} (h : ok .rot = true) : RtcApplyF ok a (fork u v) a' y →
      RtcApplyF ok (fork leaf (fork leaf a)) (fork u (fork v w))
        (fork (stem leaf) (fork leaf a)) (fork w y)
  | seq {a a' b b' x y z : Tree} (h : ok .seq = true) : RtcApplyF ok a x a' y →
      RtcApplyF ok b y b' z →
      RtcApplyF ok (fork leaf (fork (stem a) b)) x (fork (stem leaf) (fork (stem a) b)) z
  | triL {a a' b c r r' : Tree} (h : ok .triL = true) :
      RtcApplyF ok a (fork leaf r) a' (fork leaf r') →
      RtcApplyF ok (fork leaf (fork (fork a b) c)) (fork leaf r)
        (fork (stem leaf) (fork (fork a b) c)) (fork leaf r')
  | triS {a b b' c t r t' r' : Tree} (h : ok .triS = true) :
      RtcApplyF ok b (fork (stem t) r) b' (fork (stem t') r') →
      RtcApplyF ok (fork leaf (fork (fork a b) c)) (fork (stem t) r)
        (fork (stem leaf) (fork (fork a b) c)) (fork (stem t') r')
  | triF {a b c c' t₁ t₂ r s₁ s₂ r' : Tree} (h : ok .triF = true) :
      RtcApplyF ok c (fork (fork t₁ t₂) r) c' (fork (fork s₁ s₂) r') →
      RtcApplyF ok (fork leaf (fork (fork a b) c)) (fork (fork t₁ t₂) r)
        (fork (stem leaf) (fork (fork a b) c)) (fork (fork s₁ s₂) r')

/-- With every rule allowed, the fragment is the calculus. -/
theorem rtcApplyF_all {p x p' y : Tree} : RtcApplyF (fun _ => true) p x p' y ↔ RtcApply p x p' y := by
  constructor
  · intro h
    induction h with
    | sym _ _ ih => exact .sym ih
    | eval _ _ ih => exact .eval ih
    | stem x _ => exact .stem x
    | push u x _ => exact .push u x
    | rot _ _ ih => exact .rot ih
    | seq _ _ _ ih1 ih2 => exact .seq ih1 ih2
    | triL _ _ ih => exact .triL ih
    | triS _ _ ih => exact .triS ih
    | triF _ _ ih => exact .triF ih
  · intro h
    induction h with
    | sym _ ih => exact .sym rfl ih
    | eval _ ih => exact .eval rfl ih
    | stem x => exact .stem x rfl
    | push u x => exact .push u x rfl
    | rot _ ih => exact .rot rfl ih
    | seq _ _ ih1 ih2 => exact .seq rfl ih1 ih2
    | triL _ ih => exact .triL rfl ih
    | triS _ ih => exact .triS rfl ih
    | triF _ ih => exact .triF rfl ih

theorem rtcApplyF_rev {ok : RtcRule → Bool} {p x p' y : Tree} (h : RtcApplyF ok p x p' y) :
    p' = rtcRev p := by
  induction h with
  | sym _ _ ih => rw [ih, rtcRev_rtcRev]
  | _ => rfl

/-- Runs in a fragment. -/
def RtcRunF (ok : RtcRule → Bool) (p x y : Tree) : Prop := RtcApplyF ok p x (rtcRev p) y

theorem RtcApplyF.run {ok : RtcRule → Bool} {p x p' y : Tree} (h : RtcApplyF ok p x p' y) :
    RtcRunF ok p x y := by
  have := rtcApplyF_rev h
  subst this
  exact h

theorem RtcRunF.rev {ok : RtcRule → Bool} (hs : ok .sym = true) {p x y : Tree}
    (h : RtcRunF ok p x y) : RtcRunF ok (rtcRev p) y x := by
  have h' := RtcApplyF.sym hs h
  unfold RtcRunF
  rw [rtcRev_rtcRev]
  exact h'

/-- Inversion in a fragment: the judgement forms, read off the last rule up to `sym`. -/
theorem rtcApplyF_form {ok : RtcRule → Bool} {p x p' y : Tree} (h : RtcApplyF ok p x p' y) :
    rtcForm (RtcRunF ok) p x p' y := by
  induction h with
  | sym hs _ ih => exact rtcForm_sym (fun _ _ _ h => h.rev hs) ih
  | eval _ h _ =>
    exact .inl ⟨rfl, rfl, _, _, _, rfl, by rw [rtcApplyF_rev h], h.run⟩
  | stem x _ => exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
  | push u x _ => exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
  | rot _ h _ => exact .inr (.inl ⟨_, rfl, rfl, _, _, _, _, rfl, h.run, rfl⟩)
  | seq _ h1 h2 _ _ => exact .inr (.inl ⟨_, rfl, rfl, _, h1.run, h2.run⟩)
  | triL _ h _ => exact .inr (.inl ⟨_, rfl, rfl, .inl ⟨_, _, rfl, rfl, h.run⟩⟩)
  | triS _ h _ => exact .inr (.inl ⟨_, rfl, rfl, .inr (.inl ⟨_, _, _, _, rfl, rfl, h.run⟩)⟩)
  | triF _ h _ =>
    exact .inr (.inl ⟨_, rfl, rfl, .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, h.run⟩)⟩)

/-! ## Counting -/

/-- The number of nodes. -/
def rtcSize : Tree → Nat
  | leaf => 1
  | stem t => rtcSize t + 1
  | fork a b => rtcSize a + rtcSize b + 1

/-- The largest tree under a stem. -/
def rtcBig : Tree → Nat
  | leaf => 0
  | stem t => max (rtcSize t) (rtcBig t)
  | fork a b => max (rtcBig a) (rtcBig b)

theorem nLeaves_rtcRev (t : Tree) : nLeaves (rtcRev t) = nLeaves t := by
  match t with
  | leaf => rfl
  | stem _ => rfl
  | fork leaf _ => rfl
  | fork (stem leaf) _ => rfl
  | fork (stem (stem _)) _ => rfl
  | fork (stem (fork _ _)) _ => rfl
  | fork (fork _ _) _ => rfl

theorem rtcSize_rtcRev (t : Tree) :
    rtcSize (rtcRev t) ≤ rtcSize t + 1 ∧ rtcSize t ≤ rtcSize (rtcRev t) + 1 := by
  match t with
  | leaf => simp [rtcRev, rtcSize]
  | stem _ => simp [rtcRev, rtcSize]
  | fork leaf _ => simp [rtcRev, rtcSize]; omega
  | fork (stem leaf) _ => simp [rtcRev, rtcSize]; omega
  | fork (stem (stem _)) _ => simp [rtcRev, rtcSize]
  | fork (stem (fork _ _)) _ => simp [rtcRev, rtcSize]
  | fork (fork _ _) _ => simp [rtcRev, rtcSize]

theorem rtcBig_rtcRev (t : Tree) :
    rtcBig (rtcRev t) ≤ max (rtcBig t) 1 ∧ rtcBig t ≤ max (rtcBig (rtcRev t)) 1 := by
  match t with
  | leaf => simp only [rtcRev, rtcBig]; omega
  | stem _ => simp only [rtcRev, rtcBig]; omega
  | fork leaf _ => simp only [rtcRev, rtcBig, rtcSize]; omega
  | fork (stem leaf) _ => simp only [rtcRev, rtcBig, rtcSize]; omega
  | fork (stem (stem _)) _ => simp only [rtcRev, rtcBig]; omega
  | fork (stem (fork _ _)) _ => simp only [rtcRev, rtcBig]; omega
  | fork (fork _ _) _ => simp only [rtcRev, rtcBig]; omega

theorem rtcBig_lt_size : ∀ t : Tree, rtcBig t < rtcSize t
  | leaf => by simp [rtcBig, rtcSize]
  | stem t => by have := rtcBig_lt_size t; simp [rtcBig, rtcSize]; omega
  | fork a b => by
    have := rtcBig_lt_size a; have := rtcBig_lt_size b; simp [rtcBig, rtcSize]; omega

theorem nStems_le_size : ∀ t : Tree, nStems t ≤ rtcSize t
  | leaf => by simp [nStems, rtcSize]
  | stem t => by have := nStems_le_size t; simp [nStems, rtcSize]; omega
  | fork a b => by
    have := nStems_le_size a; have := nStems_le_size b; simp [nStems, rtcSize]; omega

/-! ## `sym` -/

theorem rtcF_sym_inv {ok : RtcRule → Bool} (hs : ok .sym = false) {p x p' y : Tree}
    (h : RtcApplyF ok p x p' y) : nStems x ≤ nStems y ∧ nStems p ≤ nStems p' := by
  induction h with
  | sym h => rw [hs] at h; cases h
  | eval _ _ ih => simp only [nStems]; omega
  | stem x _ => simp [nStems]
  | push u x _ => simp [nStems]
  | rot _ _ ih => simp only [nStems] at ih ⊢; omega
  | seq _ _ _ ih1 ih2 => simp only [nStems] at ih1 ih2 ⊢; omega
  | triL _ _ ih => simp only [nStems] at ih ⊢; omega
  | triS _ _ ih => simp only [nStems] at ih ⊢; omega
  | triF _ _ ih => simp only [nStems] at ih ⊢; omega

/-- **`sym` is necessary**: without it nothing maps `△△` to `△`. -/
theorem rtcF_sym_necessary {ok : RtcRule → Bool} (hs : ok .sym = false) (p p' : Tree) :
    ¬ RtcApplyF ok p (stem leaf) p' leaf := fun h => by
  have := (rtcF_sym_inv hs h).1
  simp [nStems] at this

/-! ## `push` -/

theorem rtcF_push_inv {ok : RtcRule → Bool} (hp : ok .push = false) {p x p' y : Tree}
    (h : RtcApplyF ok p x p' y) : nLeaves x = nLeaves y ∧ nLeaves p = nLeaves p' := by
  induction h with
  | sym _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | eval _ _ ih => obtain ⟨h1, h2⟩ := ih; simp only [nLeaves]; exact ⟨by omega, trivial⟩
  | stem x _ => simp [nLeaves]
  | push u x h => rw [hp] at h; cases h
  | rot _ _ ih => obtain ⟨h1, h2⟩ := ih; simp only [nLeaves] at h1 ⊢; exact ⟨by omega, trivial⟩
  | seq _ _ _ ih1 ih2 =>
    obtain ⟨h1, -⟩ := ih1; obtain ⟨h2, -⟩ := ih2; simp only [nLeaves]; exact ⟨by omega, trivial⟩
  | triL _ _ ih => obtain ⟨h1, -⟩ := ih; simp only [nLeaves] at h1 ⊢; exact ⟨by omega, trivial⟩
  | triS _ _ ih => obtain ⟨h1, -⟩ := ih; simp only [nLeaves] at h1 ⊢; exact ⟨by omega, trivial⟩
  | triF _ _ ih => obtain ⟨h1, -⟩ := ih; simp only [nLeaves] at h1 ⊢; exact ⟨by omega, trivial⟩

/-- **`push` is necessary**: without it nothing maps `△` to `(△, △)`. -/
theorem rtcF_push_necessary {ok : RtcRule → Bool} (hp : ok .push = false) (p p' : Tree) :
    ¬ RtcApplyF ok p leaf p' (fork leaf leaf) := fun h => by
  have := (rtcF_push_inv hp h).1
  simp [nLeaves] at this

/-! ## `stem` -/

theorem rtcBig_fwd_bwd (q : Tree) :
    rtcBig (fork (stem leaf) q) ≤ max (rtcBig (fork leaf q)) 1 ∧
      rtcBig (fork leaf q) ≤ max (rtcBig (fork (stem leaf) q)) 1 :=
  rtcBig_rtcRev (fork leaf q)

theorem rtcF_stem_inv {ok : RtcRule → Bool} (hst : ok .stem = false) {p x p' y : Tree}
    (h : RtcApplyF ok p x p' y) :
    rtcBig y ≤ max (rtcBig x) (max (rtcBig p) 1) ∧ rtcBig x ≤ max (rtcBig y) (max (rtcBig p) 1) ∧
      rtcBig p' ≤ max (rtcBig p) 1 ∧ rtcBig p ≤ max (rtcBig p') 1 := by
  induction h with
  | sym _ h ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, h4, h3⟩ <;> omega
  | eval _ _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e1 : ∀ c x : Tree, rtcBig (fork c x) = max (rtcBig c) (rtcBig x) := fun _ _ => rfl
    rw [e1, e1]
    have e0 : rtcBig leaf = 0 := rfl
    rw [e0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | stem x h => rw [hst] at h; cases h
  | push u x _ =>
    have := rtcBig_lt_size u
    have hp : rtcBig (fork leaf (stem u)) = max (rtcSize u) (rtcBig u) := by
      simp only [rtcBig]; omega
    have hr := rtcBig_fwd_bwd (stem u)
    have e1 : rtcBig (fork u x) = max (rtcBig u) (rtcBig x) := rfl
    rw [e1, hp]
    rw [hp] at hr
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | @rot a a' u v w y _ _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hp : rtcBig (fork leaf (fork leaf a)) = rtcBig a := by
      simp only [rtcBig]; omega
    have hr := rtcBig_fwd_bwd (fork leaf a)
    rw [hp] at hr
    have e1 : ∀ c x : Tree, rtcBig (fork c x) = max (rtcBig c) (rtcBig x) := fun _ _ => rfl
    rw [e1] at h1 h2
    rw [e1, e1, e1, hp]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | @seq a a' b b' x y z _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2, -, -⟩ := ih1
    obtain ⟨g1, g2, -, -⟩ := ih2
    have ha : rtcBig a ≤ rtcBig (fork leaf (fork (stem a) b)) := by simp only [rtcBig]; omega
    have hb : rtcBig b ≤ rtcBig (fork leaf (fork (stem a) b)) := by simp only [rtcBig]; omega
    have hr := rtcBig_fwd_bwd (fork (stem a) b)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | @triL a a' b c r r' _ _ ih =>
    obtain ⟨h1, h2, -, -⟩ := ih
    have ha : rtcBig a ≤ rtcBig (fork leaf (fork (fork a b) c)) := by simp only [rtcBig]; omega
    have hr := rtcBig_fwd_bwd (fork (fork a b) c)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | @triS a b b' c t r t' r' _ _ ih =>
    obtain ⟨h1, h2, -, -⟩ := ih
    have hb : rtcBig b ≤ rtcBig (fork leaf (fork (fork a b) c)) := by simp only [rtcBig]; omega
    have hr := rtcBig_fwd_bwd (fork (fork a b) c)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | @triF a b c c' t₁ t₂ r s₁ s₂ r' _ _ ih =>
    obtain ⟨h1, h2, -, -⟩ := ih
    have hc : rtcBig c ≤ rtcBig (fork leaf (fork (fork a b) c)) := by simp only [rtcBig]; omega
    have hr := rtcBig_fwd_bwd (fork (fork a b) c)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- A right comb of `n` forks: no stems. -/
def rtcComb : Nat → Tree
  | 0 => leaf
  | n + 1 => fork leaf (rtcComb n)

theorem rtcComb_big (n : Nat) : rtcBig (rtcComb n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rtcComb, rtcBig, ih]

theorem rtcComb_size (n : Nat) : rtcSize (rtcComb n) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rtcComb, rtcSize, ih]; omega

/-- **`stem` is necessary**: without it no tree maps every `x` to `△x`; it fails on a
stem-free comb larger than every tree under a stem in the program. -/
theorem rtcBig_stem_comb (n : Nat) : rtcBig (stem (rtcComb n)) = 2 * n + 1 := by
  simp only [rtcBig, rtcComb_big, rtcComb_size]; omega

theorem rtcF_stem_necessary {ok : RtcRule → Bool} (hst : ok .stem = false) (p : Tree) :
    ¬ ∀ x, ∃ p', RtcApplyF ok p x p' (stem x) := fun h => by
  obtain ⟨p', hp⟩ := h (rtcComb (rtcBig p + 1))
  have := (rtcF_stem_inv hst hp).1
  rw [rtcBig_stem_comb, rtcComb_big] at this
  omega

/-! ## `seq` -/

/-- The outputs of a `seq`-free run from `△`. -/
def RtcFromLeaf (t : Tree) : Prop := t = stem leaf ∨ ∃ u, t = fork u leaf

theorem rtcF_seq_inv {ok : RtcRule → Bool} (hq : ok .seq = false) {p x p' y : Tree}
    (h : RtcApplyF ok p x p' y) : (x = leaf → RtcFromLeaf y) ∧ (y = leaf → RtcFromLeaf x) := by
  induction h with
  | sym _ _ ih => exact ⟨ih.2, ih.1⟩
  | eval => exact ⟨nofun, nofun⟩
  | stem x _ => exact ⟨fun e => (by subst e; exact Or.inl rfl), nofun⟩
  | push u x _ => exact ⟨fun e => (by subst e; exact Or.inr ⟨u, rfl⟩), nofun⟩
  | rot => exact ⟨nofun, nofun⟩
  | seq h => rw [hq] at h; cases h
  | triL => exact ⟨nofun, nofun⟩
  | triS => exact ⟨nofun, nofun⟩
  | triF => exact ⟨nofun, nofun⟩

/-- **`seq` is necessary**: without it nothing maps `△` to `△△△`. -/
theorem rtcF_seq_necessary {ok : RtcRule → Bool} (hq : ok .seq = false) (p p' : Tree) :
    ¬ RtcApplyF ok p leaf p' (stem (stem leaf)) := fun h => by
  rcases (rtcF_seq_inv hq h).1 rfl with e | ⟨u, e⟩ <;> cases e

/-! ## `eval` -/

/-- The weight of a program: its size plus the size of its reversal. -/
def rtcWeight (p : Tree) : Nat := rtcSize p + rtcSize (rtcRev p)

theorem rtcWeight_rev (p : Tree) : rtcWeight (rtcRev p) = rtcWeight p := by
  simp only [rtcWeight, rtcRev_rtcRev]; omega

theorem rtcWeight_le (p : Tree) : rtcWeight p ≤ 2 * rtcSize p + 1 := by
  have := (rtcSize_rtcRev p).1; simp only [rtcWeight]; omega

theorem rtcWeight_fwd (q : Tree) : rtcWeight (fork leaf q) = 2 * rtcSize q + 5 := by
  simp only [rtcWeight, rtcRev, rtcSize]; omega

theorem rtcF_eval_inv {ok : RtcRule → Bool} (he : ok .eval = false) {p x p' y : Tree}
    (h : RtcApplyF ok p x p' y) :
    nStems y ≤ nStems x + rtcWeight p ∧ nStems x ≤ nStems y + rtcWeight p := by
  induction h with
  | @sym p x p' y _ h ih =>
    have := rtcApplyF_rev h
    subst this
    rw [rtcWeight_rev]
    exact ⟨ih.2, ih.1⟩
  | eval h => rw [he] at h; cases h
  | stem x _ =>
    rw [rtcWeight_fwd]; simp only [nStems, rtcSize]; constructor <;> omega
  | push u x _ =>
    have := nStems_le_size u
    rw [rtcWeight_fwd]; simp only [nStems, rtcSize]; constructor <;> omega
  | @rot a a' u v w y _ _ ih =>
    have := rtcWeight_le a
    obtain ⟨h1, h2⟩ := ih
    rw [rtcWeight_fwd]; simp only [nStems, rtcSize] at h1 h2 ⊢; constructor <;> omega
  | @seq a a' b b' x y z _ _ _ ih1 ih2 =>
    have := rtcWeight_le a; have := rtcWeight_le b
    obtain ⟨h1, h2⟩ := ih1; obtain ⟨g1, g2⟩ := ih2
    rw [rtcWeight_fwd]; simp only [rtcSize]; constructor <;> omega
  | @triL a a' b c r r' _ _ ih =>
    have := rtcWeight_le a
    obtain ⟨h1, h2⟩ := ih
    rw [rtcWeight_fwd]; simp only [rtcSize]; constructor <;> omega
  | @triS a b b' c t r t' r' _ _ ih =>
    have := rtcWeight_le b
    obtain ⟨h1, h2⟩ := ih
    rw [rtcWeight_fwd]; simp only [rtcSize]; constructor <;> omega
  | @triF a b c c' t₁ t₂ r s₁ s₂ r' _ _ ih =>
    have := rtcWeight_le c
    obtain ⟨h1, h2⟩ := ih
    rw [rtcWeight_fwd]; simp only [rtcSize]; constructor <;> omega

theorem nStems_tag (n : Nat) : nStems (tag n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tag, nStems, ih]

/-- **`eval` is necessary**: without it no tree doubles every numeral. -/
theorem rtcF_eval_necessary {ok : RtcRule → Bool} (he : ok .eval = false) (p : Tree) :
    ¬ ∀ n, ∃ p', RtcApplyF ok p (tag n) p' (tag (2 * n)) := fun h => by
  obtain ⟨p', hp⟩ := h (rtcWeight p + 1)
  have := (rtcF_eval_inv he hp).1
  rw [nStems_tag, nStems_tag] at this
  omega

/-! ## `rot` -/

theorem spineRel_fork_inv {a b t : Tree} (h : SpineRel (fork a b) t) :
    ∃ b', t = fork a b' ∧ SpineRel b b' := by
  cases h with
  | fork _ h => exact ⟨_, rfl, h⟩

theorem spineRel_fork_inv' {a b t : Tree} (h : SpineRel t (fork a b)) :
    ∃ b', t = fork a b' ∧ SpineRel b' b := by
  cases h with
  | fork _ h => exact ⟨_, rfl, h⟩

theorem spineRel_stem_stem {a b : Tree} (h : SpineRel (stem a) (stem b)) : SpineRel a b := by
  cases h with
  | stem h => exact h

theorem rtcF_rot_inv {ok : RtcRule → Bool} (hr : ok .rot = false) {p x p' y : Tree}
    (h : RtcApplyF ok p x p' y) :
    ∀ x₂ y₂, RtcRunF ok p x₂ y₂ → (SpineRel x x₂ → SpineRel y y₂) ∧ (SpineRel y y₂ → SpineRel x x₂) := by
  induction h with
  | @sym p x p' y hs h ih =>
    intro y₂ x₂ h₂
    have hp := rtcApplyF_rev h
    subst hp
    have h₂' := h₂.rev hs
    rw [rtcRev_rtcRev] at h₂'
    exact ⟨(ih _ _ h₂').2, (ih _ _ h₂').1⟩
  | @eval c x c' y _ h ih =>
    intro x₂ y₂ h₂
    have hc := rtcApplyF_rev h
    subst hc
    rcases rtcApplyF_form h₂ with ⟨-, -, c₂, x₀, y₀, rfl, rfl, g⟩ | ⟨q, e, -⟩ | ⟨q, e, -⟩
    · constructor
      · intro hR
        obtain ⟨b', e, hb⟩ := spineRel_fork_inv hR
        cases e
        exact .fork _ ((ih _ _ g).1 hb)
      · intro hR
        obtain ⟨b', e, hb⟩ := spineRel_fork_inv hR
        injection e with e1 e2
        have := rtcRev_injective e1
        subst this e2
        exact .fork _ ((ih _ _ g).2 hb)
    · cases e
    · cases e
  | stem x _ =>
    intro x₂ y₂ h₂
    rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
    · cases e
    · cases e
      simp only [rtcBody] at g
      subst g
      exact ⟨fun hR => .stem hR, spineRel_stem_stem⟩
    · cases e
  | push u x _ =>
    intro x₂ y₂ h₂
    rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
    · cases e
    · cases e
      simp only [rtcBody] at g
      subst g
      refine ⟨fun hR => .fork _ hR, fun hR => ?_⟩
      obtain ⟨b', e, hb⟩ := spineRel_fork_inv hR
      cases e
      exact hb
    · cases e
  | rot h => rw [hr] at h; cases h
  | seq _ _ _ ih1 ih2 =>
    intro x₂ z₂ h₂
    rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
    · cases e
    · cases e
      obtain ⟨y₂, g1, g2⟩ := g
      exact ⟨fun hR => (ih2 _ _ g2).1 ((ih1 _ _ g1).1 hR),
        fun hR => (ih1 _ _ g1).2 ((ih2 _ _ g2).2 hR)⟩
    · cases e
  | triL _ _ ih =>
    intro x₂ y₂ h₂
    rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
    · cases e
    · cases e
      constructor
      · intro hR
        obtain ⟨b', rfl, -⟩ := spineRel_fork_inv hR
        rcases g with ⟨_, _, -, -, g⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩
        · exact (ih _ _ g).1 hR
        · cases e
        · cases e
      · intro hR
        obtain ⟨b', rfl, -⟩ := spineRel_fork_inv hR
        rcases g with ⟨_, _, -, -, g⟩ | ⟨_, _, _, _, -, e, -⟩ | ⟨_, _, _, _, _, _, -, e, -⟩
        · exact (ih _ _ g).2 hR
        · cases e
        · cases e
    · cases e
  | triS _ _ ih =>
    intro x₂ y₂ h₂
    rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
    · cases e
    · cases e
      constructor
      · intro hR
        obtain ⟨b', rfl, -⟩ := spineRel_fork_inv hR
        rcases g with ⟨_, _, e, -⟩ | ⟨_, _, _, _, -, -, g⟩ | ⟨_, _, _, _, _, _, e, -⟩
        · cases e
        · exact (ih _ _ g).1 hR
        · cases e
      · intro hR
        obtain ⟨b', rfl, -⟩ := spineRel_fork_inv hR
        rcases g with ⟨_, _, -, e, -⟩ | ⟨_, _, _, _, -, -, g⟩ | ⟨_, _, _, _, _, _, -, e, -⟩
        · cases e
        · exact (ih _ _ g).2 hR
        · cases e
    · cases e
  | triF _ _ ih =>
    intro x₂ y₂ h₂
    rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
    · cases e
    · cases e
      constructor
      · intro hR
        obtain ⟨b', rfl, -⟩ := spineRel_fork_inv hR
        rcases g with ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, -, -, g⟩
        · cases e
        · cases e
        · exact (ih _ _ g).1 hR
      · intro hR
        obtain ⟨b', rfl, -⟩ := spineRel_fork_inv hR
        rcases g with ⟨_, _, -, e, -⟩ | ⟨_, _, _, _, -, e, -⟩ | ⟨_, _, _, _, _, _, -, -, g⟩
        · cases e
        · cases e
        · exact (ih _ _ g).2 hR
    · cases e

/-- **`rot` is necessary**: without it no tree swaps `(△, △△)` while fixing `(△, △)`. -/
theorem rtcF_rot_necessary {ok : RtcRule → Bool} (hr : ok .rot = false) (p : Tree) :
    ¬ (RtcRunF ok p (fork leaf leaf) (fork leaf leaf) ∧
      RtcRunF ok p (fork leaf (stem leaf)) (fork (stem leaf) leaf)) := fun ⟨h, h'⟩ => by
  have := (rtcF_rot_inv hr h _ _ h').1 (.fork _ (.leafStem _))
  cases this

/-! ## `tri`

With all three `tri` rules deleted, a tree `((p, q), w)` is inert in every reading: as a
program its left part is not a marker, and as a body it is `tri`. So a stem `△u` and a
fork `((p, q), w)` look alike to every program: the first can only be opened by `stem`
read backwards, the second by `rot`, and each fails on the other. -/

/-- `RtcSF x x'`: `x'` is `x` with some stems `△u` replaced by forks `((p, q), w)`. -/
inductive RtcSF : Tree → Tree → Prop where
  | leaf : RtcSF leaf leaf
  | stem {u u' : Tree} : RtcSF u u' → RtcSF (stem u) (stem u')
  | fork {a b a' b' : Tree} : RtcSF a a' → RtcSF b b' → RtcSF (fork a b) (fork a' b')
  | sf (u p q w : Tree) : RtcSF (stem u) (fork (fork p q) w)

theorem RtcSF.refl : ∀ t : Tree, RtcSF t t
  | .leaf => .leaf
  | .stem t => .stem (RtcSF.refl t)
  | .fork a b => .fork (RtcSF.refl a) (RtcSF.refl b)

/-- A program that runs: `△`, `(△, q)` or `(△△, q)`. -/
def RtcMarked (p : Tree) : Prop := p = leaf ∨ (∃ q, p = fork leaf q) ∨ ∃ q, p = fork (stem leaf) q

theorem rtcApplyF_marked {ok : RtcRule → Bool} {p x p' y : Tree} (h : RtcApplyF ok p x p' y) :
    RtcMarked p := by
  rcases rtcApplyF_form h with ⟨h0, -⟩ | ⟨q, h0, -⟩ | ⟨q, h0, -⟩
  · exact .inl h0
  · exact .inr (.inl ⟨q, h0⟩)
  · exact .inr (.inr ⟨q, h0⟩)

theorem rtcSF_rev {p p₂ : Tree} (h : RtcSF p p₂) (hp : RtcMarked p) (hp₂ : RtcMarked p₂) :
    RtcSF (rtcRev p) (rtcRev p₂) := by
  rcases hp with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · cases h; exact .leaf
  · cases h with
    | fork h1 h2 => cases h1; exact .fork (.stem .leaf) h2
  · cases h with
    | fork h1 h2 =>
      cases h1 with
      | stem h1 => cases h1; exact .fork .leaf h2
      | sf =>
        rcases hp₂ with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

theorem rtcMarked_rev {p : Tree} (h : RtcMarked p) : RtcMarked (rtcRev p) := by
  rcases h with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact .inl rfl
  · exact .inr (.inr ⟨q, rfl⟩)
  · exact .inr (.inl ⟨q, rfl⟩)

/-- Without the `tri` rules, `tri` bodies have no runs. -/
theorem rtcF_noTri {ok : RtcRule → Bool} (hL : ok .triL = false) (hS : ok .triS = false)
    (hF : ok .triF = false) {p x p' y : Tree} (h : RtcApplyF ok p x p' y) :
    ∀ a b c, p ≠ fork leaf (fork (fork a b) c) ∧ p ≠ fork (stem leaf) (fork (fork a b) c) := by
  induction h with
  | @sym p x p' y _ h ih =>
    have := rtcApplyF_rev h
    subst this
    intro a b c
    obtain ⟨h1, h2⟩ := ih a b c
    refine ⟨fun e => h2 ?_, fun e => h1 ?_⟩
    · have := congrArg rtcRev e; rwa [rtcRev_rtcRev] at this
    · have := congrArg rtcRev e; rwa [rtcRev_rtcRev] at this
  | triL h => rw [hL] at h; cases h
  | triS h => rw [hS] at h; cases h
  | triF h => rw [hF] at h; cases h
  | _ => intro a b c; exact ⟨nofun, nofun⟩

theorem rtcF_tri_inv {ok : RtcRule → Bool} (hL : ok .triL = false) (hS : ok .triS = false)
    (hF : ok .triF = false) {p x p' y : Tree} (h : RtcApplyF ok p x p' y) :
    ∀ p₂ x₂ y₂, RtcSF p p₂ → RtcRunF ok p₂ x₂ y₂ →
      (RtcSF x x₂ → RtcSF y y₂) ∧ (RtcSF y y₂ → RtcSF x x₂) := by
  induction h with
  | @sym p x p' y hs h ih =>
    intro p₂ y₂ x₂ hp h₂
    have hp' := rtcApplyF_rev h
    subst hp'
    have h₂' := h₂.rev hs
    have hm := rtcApplyF_marked h
    have hm₂ := rtcApplyF_marked h₂
    have hp₂ : RtcSF p (rtcRev p₂) := by
      have := rtcSF_rev hp (rtcMarked_rev hm) hm₂
      rwa [rtcRev_rtcRev] at this
    obtain ⟨g1, g2⟩ := ih _ _ _ hp₂ h₂'
    exact ⟨g2, g1⟩
  | @eval c x c' y _ h ih =>
    intro p₂ x₂ y₂ hp h₂
    cases hp
    have hc := rtcApplyF_rev h
    subst hc
    rcases rtcApplyF_form h₂ with ⟨-, -, c₂, x₀, y₀, rfl, rfl, g⟩ | ⟨q, e, -⟩ | ⟨q, e, -⟩
    · have hm := rtcApplyF_marked h
      have hm₂ := rtcApplyF_marked g
      constructor
      · intro hR
        cases hR with
        | fork h1 h2 => exact .fork (rtcSF_rev h1 hm hm₂) ((ih _ _ _ h1 g).1 h2)
      · intro hR
        cases hR with
        | fork h1 h2 =>
          have h1' := rtcSF_rev h1 (rtcMarked_rev hm) (rtcMarked_rev hm₂)
          rw [rtcRev_rtcRev, rtcRev_rtcRev] at h1'
          exact .fork h1' ((ih _ _ _ h1' g).2 h2)
    · cases e
    · cases e
  | stem x _ =>
    intro p₂ x₂ y₂ hp h₂
    cases hp with
    | fork h1 h2 =>
      cases h1; cases h2
      rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
      · cases e
      · cases e
        simp only [rtcBody] at g
        subst g
        refine ⟨fun hR => .stem hR, fun hR => ?_⟩
        cases hR with
        | stem hR => exact hR
      · cases e
  | push u x _ =>
    intro p₂ x₂ y₂ hp h₂
    cases hp with
    | fork h1 h2 =>
      cases h1
      cases h2 with
      | stem hu =>
        rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
        · cases e
        · cases e
          simp only [rtcBody] at g
          subst g
          refine ⟨fun hR => .fork hu hR, fun hR => ?_⟩
          cases hR with
          | fork _ hR => exact hR
        · cases e
      | sf =>
        exact absurd rfl ((rtcF_noTri hL hS hF h₂) _ _ _).1
  | @rot a a' u v w y _ _ ih =>
    intro p₂ x₂ y₂ hp h₂
    cases hp with
    | fork h1 h2 =>
      cases h1
      cases h2 with
      | fork h3 ha =>
        cases h3
        rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
        · cases e
        · cases e
          obtain ⟨u₂, v₂, w₂, y₀, rfl, g1, rfl⟩ := g
          constructor
          · intro hR
            cases hR with
            | fork hu hvw =>
              cases hvw with
              | fork hv hw => exact .fork hw ((ih _ _ _ ha g1).1 (.fork hu hv))
          · intro hR
            cases hR with
            | fork hw hy =>
              have := (ih _ _ _ ha g1).2 hy
              cases this with
              | fork hu hv => exact .fork hu (.fork hv hw)
        · cases e
  | @seq a a' b b' x y z _ _ _ ih1 ih2 =>
    intro p₂ x₂ z₂ hp h₂
    cases hp with
    | fork h1 h2 =>
      cases h1
      cases h2 with
      | fork ha hb =>
        cases ha with
        | stem ha =>
          rcases rtcApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
          · cases e
          · cases e
            obtain ⟨y₂, g1, g2⟩ := g
            exact ⟨fun hR => (ih2 _ _ _ hb g2).1 ((ih1 _ _ _ ha g1).1 hR),
              fun hR => (ih1 _ _ _ ha g1).2 ((ih2 _ _ _ hb g2).2 hR)⟩
          · cases e
        | sf =>
          exact absurd rfl ((rtcF_noTri hL hS hF h₂) _ _ _).1
  | triL h => rw [hL] at h; cases h
  | triS h => rw [hS] at h; cases h
  | triF h => rw [hF] at h; cases h

/-- **`tri` is necessary**: without its three rules no tree swaps the right part of
`(△△, (△, △△))` while fixing `(((△, △), △), (△, △△))`. -/
theorem rtcF_tri_necessary {ok : RtcRule → Bool} (hL : ok .triL = false) (hS : ok .triS = false)
    (hF : ok .triF = false) (p : Tree) :
    ¬ (RtcRunF ok p (fork (stem leaf) (fork leaf (stem leaf))) (fork (stem leaf) (fork (stem leaf) leaf)) ∧
      RtcRunF ok p (fork (fork (fork leaf leaf) leaf) (fork leaf (stem leaf)))
        (fork (fork (fork leaf leaf) leaf) (fork leaf (stem leaf)))) := fun ⟨h, h'⟩ => by
  have := (rtcF_tri_inv hL hS hF h _ _ _ (RtcSF.refl p) h').1
    (.fork (.sf _ _ _ _) (RtcSF.refl _))
  cases this with
  | fork _ h2 =>
    cases h2 with
    | fork h3 _ => cases h3

/-! ## Summary -/

/-- **Six of the nine rules are necessary, and so is one of the three `tri` rules.** A
fragment that maps `△△ ↦ △`, `△ ↦ (△, △)`, `x ↦ △x` (for all `x`), `△ ↦ △△△`, doubles
every numeral, swaps `(△, △△)` while fixing `(△, △)`, and swaps the right part of
`(△△, (△, △△))` while fixing `(((△, △), △), (△, △△))`, allows `sym`, `push`, `stem`,
`seq`, `eval`, `rot`, and at least one `tri` rule. -/
theorem rtcF_necessary_summary {ok : RtcRule → Bool}
    (h₁ : ∃ p p', RtcApplyF ok p (stem leaf) p' leaf)
    (h₂ : ∃ p p', RtcApplyF ok p leaf p' (fork leaf leaf))
    (h₃ : ∃ p, ∀ x, ∃ p', RtcApplyF ok p x p' (stem x))
    (h₄ : ∃ p p', RtcApplyF ok p leaf p' (stem (stem leaf)))
    (h₅ : ∃ p, ∀ n, ∃ p', RtcApplyF ok p (tag n) p' (tag (2 * n)))
    (h₆ : ∃ p, RtcRunF ok p (fork leaf leaf) (fork leaf leaf) ∧
      RtcRunF ok p (fork leaf (stem leaf)) (fork (stem leaf) leaf))
    (h₇ : ∃ p, RtcRunF ok p (fork (stem leaf) (fork leaf (stem leaf)))
        (fork (stem leaf) (fork (stem leaf) leaf)) ∧
      RtcRunF ok p (fork (fork (fork leaf leaf) leaf) (fork leaf (stem leaf)))
        (fork (fork (fork leaf leaf) leaf) (fork leaf (stem leaf)))) :
    ok .sym = true ∧ ok .push = true ∧ ok .stem = true ∧ ok .seq = true ∧
      ok .eval = true ∧ ok .rot = true ∧
      (ok .triL = true ∨ ok .triS = true ∨ ok .triF = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hs : ok .sym
    · obtain ⟨p, p', h⟩ := h₁; exact absurd h (rtcF_sym_necessary hs p p')
    · rfl
  · cases hs : ok .push
    · obtain ⟨p, p', h⟩ := h₂; exact absurd h (rtcF_push_necessary hs p p')
    · rfl
  · cases hs : ok .stem
    · obtain ⟨p, h⟩ := h₃; exact absurd h (rtcF_stem_necessary hs p)
    · rfl
  · cases hs : ok .seq
    · obtain ⟨p, p', h⟩ := h₄; exact absurd h (rtcF_seq_necessary hs p p')
    · rfl
  · cases hs : ok .eval
    · obtain ⟨p, h⟩ := h₅; exact absurd h (rtcF_eval_necessary hs p)
    · rfl
  · cases hs : ok .rot
    · obtain ⟨p, h⟩ := h₆; exact absurd h (rtcF_rot_necessary hs p)
    · rfl
  · cases hL : ok .triL
    · cases hS : ok .triS
      · cases hF : ok .triF
        · obtain ⟨p, h⟩ := h₇; exact absurd h (rtcF_tri_necessary hL hS hF p)
        · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
    · exact .inl rfl

/-! ## In the full calculus -/

/-- On `(t, (u, v))`: swap `u` and `v` when `t` is a stem, nothing otherwise. -/
def rtcTriWitness : Tree := rtcTri rtcId (rtcOn rtcId rtcSwap) rtcId

/-- The seven witnesses are computed in the full calculus by small trees. -/
theorem rtc_witnesses :
    RtcRun (rtcRev rtcStemP) (stem leaf) leaf ∧
    RtcRun (rtcPush leaf) leaf (fork leaf leaf) ∧
    (∀ x, RtcRun rtcStemP x (stem x)) ∧
    RtcRun (rtcSeq rtcStemP rtcStemP) leaf (stem (stem leaf)) ∧
    (RtcRun rtcSwap (fork leaf leaf) (fork leaf leaf) ∧
      RtcRun rtcSwap (fork leaf (stem leaf)) (fork (stem leaf) leaf)) ∧
    (RtcRun rtcTriWitness (fork (stem leaf) (fork leaf (stem leaf)))
        (fork (stem leaf) (fork (stem leaf) leaf)) ∧
      RtcRun rtcTriWitness (fork (fork (fork leaf leaf) leaf) (fork leaf (stem leaf)))
        (fork (fork (fork leaf leaf) leaf) (fork leaf (stem leaf)))) :=
  ⟨rtcRun_stemInv_iff.mpr rfl, rtcRun_push_iff.mpr rfl, fun _ => rtcRun_stemP_iff.mpr rfl,
    (rtcRun_stemP_iff.mpr rfl).seq (rtcRun_stemP_iff.mpr rfl),
    ⟨rtcRun_swap_fork.mpr rfl, rtcRun_swap_fork.mpr rfl⟩,
    rtcRun_tri_stem.mpr ⟨_, _, rfl, rtcRun_on_fork.mpr ⟨_, _, rtcRun_id_iff.mpr rfl,
      rtcRun_swap_fork.mpr rfl, rfl⟩⟩,
    rtcRun_tri_fork.mpr ⟨_, _, _, rfl, rtcRun_id_iff.mpr rfl⟩⟩

end RevTC
end TreeCalculus

/-
# A reflective reversible tree calculus in six rules: every rule is necessary

`RtdApplyF ok` is the six-rule calculus of `RevTCDesignCore` with each rule allowed or
not by `ok : RtdName → Bool`; with every rule allowed it is `RtdApply`
(`rtdApplyF_all`). Deleting any one of the six rules loses a function that the full
calculus computes with a small tree. The invariants are those of `RevTCBounds`, which
carry over because each rule of the six-rule calculus does what the rule of the same
name does there (`seq` and `push` only read their parts from other positions of the
body).

| deleted | what fails | why |
|---|---|---|
| `sym`  | `△△ ↦ △` | stems never decrease (`rtdF_sym_necessary`) |
| `push` | `△ ↦ (△, △)` | the number of leaves is invariant (`rtdF_push_necessary`) |
| `stem` | `x ↦ △x` for every `x` | a stem wraps only trees already present (`rtdF_stem_necessary`) |
| `seq`  | `△ ↦ △△△` | runs from `△` have two shapes (`rtdF_seq_necessary`) |
| `eval` | doubling every numeral | the change in stems is bounded by the program (`rtdF_eval_necessary`) |
| `rot`  | swapping `(△, △△)` while fixing `(△, △)` | `SpineRel` is preserved (`rtdF_rot_necessary`) |

`rtdF_necessary_summary` collects them, and `rtd_six_necessary` shows that the full
calculus computes the six witnesses. So no sub-calculus obtained by deleting rules has
fewer than six rules and the same abilities.

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.RevTCDesignCompile

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (nLeaves nStems tag SpineRel)

/-! ## Fragments -/

/-- The six rules. -/
inductive RtdName where
  | sym | eval | stem | rot | seq | push
  deriving DecidableEq, Repr

/-- `RtdApply` with each rule allowed or not by `ok`. -/
inductive RtdApplyF (ok : RtdName → Bool) : Tree → Tree → Tree → Tree → Prop where
  | sym {p x p' y : Tree} (h : ok .sym = true) : RtdApplyF ok p x p' y → RtdApplyF ok p' y p x
  | eval {c x c' y : Tree} (h : ok .eval = true) : RtdApplyF ok c x c' y →
      RtdApplyF ok leaf (fork c x) leaf (fork c' y)
  | stem (x : Tree) (h : ok .stem = true) :
      RtdApplyF ok (fork leaf leaf) x (fork (stem leaf) leaf) (stem x)
  | rot {a a' u v w y : Tree} (h : ok .rot = true) : RtdApplyF ok a (fork u v) a' y →
      RtdApplyF ok (fork leaf (fork leaf a)) (fork u (fork v w))
        (fork (stem leaf) (fork leaf a)) (fork w y)
  | seq {k a a' b b' x y z : Tree} (h : ok .seq = true) : RtdApplyF ok a x a' y →
      RtdApplyF ok b y b' z →
      RtdApplyF ok (fork leaf (fork (stem k) (fork a b))) x
        (fork (stem leaf) (fork (stem k) (fork a b))) z
  | push (k₁ k₂ u x : Tree) (h : ok .push = true) :
      RtdApplyF ok (fork leaf (fork (fork k₁ k₂) u)) x
        (fork (stem leaf) (fork (fork k₁ k₂) u)) (fork u x)

/-- With every rule allowed, the fragment is the calculus. -/
theorem rtdApplyF_all {p x p' y : Tree} : RtdApplyF (fun _ => true) p x p' y ↔ RtdApply p x p' y := by
  constructor
  · intro h
    induction h with
    | sym _ _ ih => exact .sym ih
    | eval _ _ ih => exact .eval ih
    | stem x _ => exact .stem x
    | rot _ _ ih => exact .rot ih
    | seq _ _ _ ih1 ih2 => exact .seq ih1 ih2
    | push k₁ k₂ u x _ => exact .push k₁ k₂ u x
  · intro h
    induction h with
    | sym _ ih => exact .sym rfl ih
    | eval _ ih => exact .eval rfl ih
    | stem x => exact .stem x rfl
    | rot _ ih => exact .rot rfl ih
    | seq _ _ ih1 ih2 => exact .seq rfl ih1 ih2
    | push k₁ k₂ u x => exact .push k₁ k₂ u x rfl

theorem rtdApplyF_rev {ok : RtdName → Bool} {p x p' y : Tree} (h : RtdApplyF ok p x p' y) :
    p' = rtcRev p := by
  induction h with
  | sym _ _ ih => rw [ih, rtcRev_rtcRev]
  | _ => rfl

/-- Runs in a fragment. -/
def RtdRunF (ok : RtdName → Bool) (p x y : Tree) : Prop := RtdApplyF ok p x (rtcRev p) y

theorem RtdApplyF.run {ok : RtdName → Bool} {p x p' y : Tree} (h : RtdApplyF ok p x p' y) :
    RtdRunF ok p x y := by
  have := rtdApplyF_rev h
  subst this
  exact h

theorem RtdRunF.rev {ok : RtdName → Bool} (hs : ok .sym = true) {p x y : Tree}
    (h : RtdRunF ok p x y) : RtdRunF ok (rtcRev p) y x := by
  have h' := RtdApplyF.sym hs h
  unfold RtdRunF
  rw [rtcRev_rtcRev]
  exact h'

/-- Inversion in a fragment. -/
theorem rtdApplyF_form {ok : RtdName → Bool} {p x p' y : Tree} (h : RtdApplyF ok p x p' y) :
    rtdForm (RtdRunF ok) p x p' y := by
  induction h with
  | sym hs _ ih => exact rtdForm_sym (fun _ _ _ h => h.rev hs) ih
  | eval _ h _ =>
    exact .inl ⟨rfl, rfl, _, _, _, rfl, by rw [rtdApplyF_rev h], h.run⟩
  | stem x _ => exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
  | rot _ h _ => exact .inr (.inl ⟨_, rfl, rfl, _, _, _, _, rfl, h.run, rfl⟩)
  | seq _ h1 h2 _ _ => exact .inr (.inl ⟨_, rfl, rfl, _, h1.run, h2.run⟩)
  | push k₁ k₂ u x _ => exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)

/-! ## `sym` -/

theorem rtdF_sym_inv {ok : RtdName → Bool} (hs : ok .sym = false) {p x p' y : Tree}
    (h : RtdApplyF ok p x p' y) : nStems x ≤ nStems y ∧ nStems p ≤ nStems p' := by
  induction h with
  | sym h => rw [hs] at h; cases h
  | eval _ _ ih => simp only [nStems]; omega
  | stem x _ => simp [nStems]
  | rot _ _ ih => simp only [nStems] at ih ⊢; omega
  | seq _ _ _ ih1 ih2 => simp only [nStems] at ih1 ih2 ⊢; omega
  | push k₁ k₂ u x _ => simp [nStems]

/-- **`sym` is necessary**: without it nothing maps `△△` to `△`. -/
theorem rtdF_sym_necessary {ok : RtdName → Bool} (hs : ok .sym = false) (p p' : Tree) :
    ¬ RtdApplyF ok p (stem leaf) p' leaf := fun h => by
  have := (rtdF_sym_inv hs h).1
  simp [nStems] at this

/-! ## `push` -/

theorem rtdF_push_inv {ok : RtdName → Bool} (hp : ok .push = false) {p x p' y : Tree}
    (h : RtdApplyF ok p x p' y) : nLeaves x = nLeaves y ∧ nLeaves p = nLeaves p' := by
  induction h with
  | sym _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | eval _ _ ih => obtain ⟨h1, h2⟩ := ih; simp only [nLeaves]; exact ⟨by omega, trivial⟩
  | stem x _ => simp [nLeaves]
  | rot _ _ ih => obtain ⟨h1, h2⟩ := ih; simp only [nLeaves] at h1 ⊢; exact ⟨by omega, trivial⟩
  | seq _ _ _ ih1 ih2 =>
    obtain ⟨h1, -⟩ := ih1; obtain ⟨h2, -⟩ := ih2; simp only [nLeaves]; exact ⟨by omega, trivial⟩
  | push k₁ k₂ u x h => rw [hp] at h; cases h

/-- **`push` is necessary**: without it nothing maps `△` to `(△, △)`. -/
theorem rtdF_push_necessary {ok : RtdName → Bool} (hp : ok .push = false) (p p' : Tree) :
    ¬ RtdApplyF ok p leaf p' (fork leaf leaf) := fun h => by
  have := (rtdF_push_inv hp h).1
  simp [nLeaves] at this

/-! ## `stem` -/

theorem rtdF_stem_inv {ok : RtdName → Bool} (hst : ok .stem = false) {p x p' y : Tree}
    (h : RtdApplyF ok p x p' y) :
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
  | @seq k a a' b b' x y z _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2, -, -⟩ := ih1
    obtain ⟨g1, g2, -, -⟩ := ih2
    have ha : rtcBig a ≤ rtcBig (fork leaf (fork (stem k) (fork a b))) := by
      simp only [rtcBig]; omega
    have hb : rtcBig b ≤ rtcBig (fork leaf (fork (stem k) (fork a b))) := by
      simp only [rtcBig]; omega
    have hr := rtcBig_fwd_bwd (fork (stem k) (fork a b))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  | push k₁ k₂ u x _ =>
    have hu : rtcBig u ≤ rtcBig (fork leaf (fork (fork k₁ k₂) u)) := by
      simp only [rtcBig]; omega
    have hr := rtcBig_fwd_bwd (fork (fork k₁ k₂) u)
    have e1 : rtcBig (fork u x) = max (rtcBig u) (rtcBig x) := rfl
    rw [e1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **`stem` is necessary**: without it no tree maps every `x` to `△x`. -/
theorem rtdF_stem_necessary {ok : RtdName → Bool} (hst : ok .stem = false) (p : Tree) :
    ¬ ∀ x, ∃ p', RtdApplyF ok p x p' (stem x) := fun h => by
  obtain ⟨p', hp⟩ := h (rtcComb (rtcBig p + 1))
  have := (rtdF_stem_inv hst hp).1
  rw [rtcBig_stem_comb, rtcComb_big] at this
  omega

/-! ## `seq` -/

theorem rtdF_seq_inv {ok : RtdName → Bool} (hq : ok .seq = false) {p x p' y : Tree}
    (h : RtdApplyF ok p x p' y) : (x = leaf → RtcFromLeaf y) ∧ (y = leaf → RtcFromLeaf x) := by
  induction h with
  | sym _ _ ih => exact ⟨ih.2, ih.1⟩
  | eval => exact ⟨nofun, nofun⟩
  | stem x _ => exact ⟨fun e => (by subst e; exact Or.inl rfl), nofun⟩
  | rot => exact ⟨nofun, nofun⟩
  | seq h => rw [hq] at h; cases h
  | push k₁ k₂ u x _ => exact ⟨fun e => (by subst e; exact Or.inr ⟨u, rfl⟩), nofun⟩

/-- **`seq` is necessary**: without it nothing maps `△` to `△△△`. -/
theorem rtdF_seq_necessary {ok : RtdName → Bool} (hq : ok .seq = false) (p p' : Tree) :
    ¬ RtdApplyF ok p leaf p' (stem (stem leaf)) := fun h => by
  rcases (rtdF_seq_inv hq h).1 rfl with e | ⟨u, e⟩ <;> cases e

/-! ## `eval` -/

theorem rtdF_eval_inv {ok : RtdName → Bool} (he : ok .eval = false) {p x p' y : Tree}
    (h : RtdApplyF ok p x p' y) :
    nStems y ≤ nStems x + rtcWeight p ∧ nStems x ≤ nStems y + rtcWeight p := by
  induction h with
  | @sym p x p' y _ h ih =>
    have := rtdApplyF_rev h
    subst this
    rw [rtcWeight_rev]
    exact ⟨ih.2, ih.1⟩
  | eval h => rw [he] at h; cases h
  | stem x _ =>
    rw [rtcWeight_fwd]; simp only [nStems, rtcSize]; constructor <;> omega
  | @rot a a' u v w y _ _ ih =>
    have := rtcWeight_le a
    obtain ⟨h1, h2⟩ := ih
    rw [rtcWeight_fwd]; simp only [nStems, rtcSize] at h1 h2 ⊢; constructor <;> omega
  | @seq k a a' b b' x y z _ _ _ ih1 ih2 =>
    have := rtcWeight_le a; have := rtcWeight_le b
    obtain ⟨h1, h2⟩ := ih1; obtain ⟨g1, g2⟩ := ih2
    rw [rtcWeight_fwd]; simp only [rtcSize]; constructor <;> omega
  | push k₁ k₂ u x _ =>
    have := nStems_le_size u
    rw [rtcWeight_fwd]; simp only [nStems, rtcSize]; constructor <;> omega

/-- **`eval` is necessary**: without it no tree doubles every numeral. -/
theorem rtdF_eval_necessary {ok : RtdName → Bool} (he : ok .eval = false) (p : Tree) :
    ¬ ∀ n, ∃ p', RtdApplyF ok p (tag n) p' (tag (2 * n)) := fun h => by
  obtain ⟨p', hp⟩ := h (rtcWeight p + 1)
  have := (rtdF_eval_inv he hp).1
  rw [nStems_tag, nStems_tag] at this
  omega

/-! ## `rot` -/

theorem rtdF_rot_inv {ok : RtdName → Bool} (hr : ok .rot = false) {p x p' y : Tree}
    (h : RtdApplyF ok p x p' y) :
    ∀ x₂ y₂, RtdRunF ok p x₂ y₂ → (SpineRel x x₂ → SpineRel y y₂) ∧ (SpineRel y y₂ → SpineRel x x₂) := by
  induction h with
  | @sym p x p' y hs h ih =>
    intro y₂ x₂ h₂
    have hp := rtdApplyF_rev h
    subst hp
    have h₂' := h₂.rev hs
    rw [rtcRev_rtcRev] at h₂'
    exact ⟨(ih _ _ h₂').2, (ih _ _ h₂').1⟩
  | @eval c x c' y _ h ih =>
    intro x₂ y₂ h₂
    have hc := rtdApplyF_rev h
    subst hc
    rcases rtdApplyF_form h₂ with ⟨-, -, c₂, x₀, y₀, rfl, rfl, g⟩ | ⟨q, e, -⟩ | ⟨q, e, -⟩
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
    rcases rtdApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
    · cases e
    · cases e
      simp only [rtdBody] at g
      subst g
      exact ⟨fun hR => .stem hR, spineRel_stem_stem⟩
    · cases e
  | rot h => rw [hr] at h; cases h
  | seq _ _ _ ih1 ih2 =>
    intro x₂ z₂ h₂
    rcases rtdApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
    · cases e
    · cases e
      obtain ⟨y₂, g1, g2⟩ := g
      exact ⟨fun hR => (ih2 _ _ g2).1 ((ih1 _ _ g1).1 hR),
        fun hR => (ih1 _ _ g1).2 ((ih2 _ _ g2).2 hR)⟩
    · cases e
  | push k₁ k₂ u x _ =>
    intro x₂ y₂ h₂
    rcases rtdApplyF_form h₂ with ⟨e, -⟩ | ⟨q, e, -, g⟩ | ⟨q, e, -⟩
    · cases e
    · cases e
      simp only [rtdBody] at g
      subst g
      refine ⟨fun hR => .fork _ hR, fun hR => ?_⟩
      obtain ⟨b', e, hb⟩ := spineRel_fork_inv hR
      cases e
      exact hb
    · cases e

/-- **`rot` is necessary**: without it no tree swaps `(△, △△)` while fixing `(△, △)`. -/
theorem rtdF_rot_necessary {ok : RtdName → Bool} (hr : ok .rot = false) (p : Tree) :
    ¬ (RtdRunF ok p (fork leaf leaf) (fork leaf leaf) ∧
      RtdRunF ok p (fork leaf (stem leaf)) (fork (stem leaf) leaf)) := fun ⟨h, h'⟩ => by
  have := (rtdF_rot_inv hr h _ _ h').1 (.fork _ (.leafStem _))
  cases this

/-! ## Summary -/

/-- **All six rules are necessary.** A fragment that maps `△△ ↦ △`, `△ ↦ (△, △)`,
`x ↦ △x` (for all `x`), `△ ↦ △△△`, doubles every numeral, and swaps `(△, △△)` while
fixing `(△, △)`, allows all six rules. -/
theorem rtdF_necessary_summary {ok : RtdName → Bool}
    (h₁ : ∃ p p', RtdApplyF ok p (stem leaf) p' leaf)
    (h₂ : ∃ p p', RtdApplyF ok p leaf p' (fork leaf leaf))
    (h₃ : ∃ p, ∀ x, ∃ p', RtdApplyF ok p x p' (stem x))
    (h₄ : ∃ p p', RtdApplyF ok p leaf p' (stem (stem leaf)))
    (h₅ : ∃ p, ∀ n, ∃ p', RtdApplyF ok p (tag n) p' (tag (2 * n)))
    (h₆ : ∃ p, RtdRunF ok p (fork leaf leaf) (fork leaf leaf) ∧
      RtdRunF ok p (fork leaf (stem leaf)) (fork (stem leaf) leaf)) :
    ∀ r, ok r = true := by
  intro r
  cases r with
  | sym => cases hs : ok .sym
           · obtain ⟨p, p', h⟩ := h₁; exact absurd h (rtdF_sym_necessary hs p p')
           · rfl
  | push => cases hs : ok .push
            · obtain ⟨p, p', h⟩ := h₂; exact absurd h (rtdF_push_necessary hs p p')
            · rfl
  | stem => cases hs : ok .stem
            · obtain ⟨p, h⟩ := h₃; exact absurd h (rtdF_stem_necessary hs p)
            · rfl
  | seq => cases hs : ok .seq
           · obtain ⟨p, p', h⟩ := h₄; exact absurd h (rtdF_seq_necessary hs p p')
           · rfl
  | eval => cases hs : ok .eval
            · obtain ⟨p, h⟩ := h₅; exact absurd h (rtdF_eval_necessary hs p)
            · rfl
  | rot => cases hs : ok .rot
           · obtain ⟨p, h⟩ := h₆; exact absurd h (rtdF_rot_necessary hs p)
           · rfl

/-- **The full calculus computes the six witnesses.** -/
theorem rtd_six_necessary :
    (∃ p p', RtdApplyF (fun _ => true) p (stem leaf) p' leaf) ∧
    (∃ p p', RtdApplyF (fun _ => true) p leaf p' (fork leaf leaf)) ∧
    (∃ p, ∀ x, ∃ p', RtdApplyF (fun _ => true) p x p' (stem x)) ∧
    (∃ p p', RtdApplyF (fun _ => true) p leaf p' (stem (stem leaf))) ∧
    (∃ p, ∀ n, ∃ p', RtdApplyF (fun _ => true) p (tag n) p' (tag (2 * n))) ∧
    (∃ p, RtdRunF (fun _ => true) p (fork leaf leaf) (fork leaf leaf) ∧
      RtdRunF (fun _ => true) p (fork leaf (stem leaf)) (fork (stem leaf) leaf)) :=
  ⟨⟨_, _, rtdApplyF_all.mpr (rtdRun_stemInv_iff.mpr rfl)⟩,
    ⟨_, _, rtdApplyF_all.mpr (rtdRun_push_iff.mpr rfl)⟩,
    ⟨_, fun _ => ⟨_, rtdApplyF_all.mpr (rtdRun_stemP_iff.mpr rfl)⟩⟩,
    ⟨_, _, rtdApplyF_all.mpr ((rtdRun_stemP_iff.mpr rfl).seq (rtdRun_stemP_iff.mpr rfl))⟩,
    ⟨rtdDouble, fun n => ⟨_, rtdApplyF_all.mpr ((rtdDouble_iff n _).mpr rfl)⟩⟩,
    ⟨rtdSwap, rtdApplyF_all.mpr (rtdRun_swap_fork.mpr rfl),
      rtdApplyF_all.mpr (rtdRun_swap_fork.mpr rfl)⟩⟩

end RevTC
end TreeCalculus

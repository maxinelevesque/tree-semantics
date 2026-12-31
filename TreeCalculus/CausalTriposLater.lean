/-
# Suspended later and a uniform realized Löb rule on causal time

`CPred.later` shifts a suspension over all strict causal predecessors.
The modal laws are realized uniformly by executable trees. **`CPred.lob_spec`**
uses well-founded induction to show that the very same `lobT` as in
`GuardedTripos` transforms any realizer of later-implication into a realizer
of its conclusion. **`CPred.lob`** packages this as uniform entailment.
**`CPred.not_later_bot`** proves non-reflexivity on every nonempty causal order.

Not proved here. No net execution theorem follows from causal well-foundedness
alone. No cost bound or generalization of budget-indexed function types is
asserted; arbitrary causal events do not supply numerical evaluation budgets.
-/
import TreeCalculus.CausalTripos

namespace TreeCalculus.Causal.Tripos

open Tree Tree.Expr

universe u v w

namespace CPred
variable {E : Type u} {T : Time E} {X : Type v} {Y : Type w}

/-- Suspension: a realizer is a tree that, applied to a leaf, returns a
realizer of `φ`. -/
def thunk (φ : CPred T X) : CPred T X :=
  ⟨fun x n t => ∃ b, Eval t leaf b ∧ φ.P x n b, fun hd ⟨b, hb, h⟩ => ⟨b, hb, φ.down hd h⟩⟩

/-- The plain index shift: at event `n`, a realizer of `φ` at every strict predecessor.
At any minimal event every tree realizes it. -/
def shift (φ : CPred T X) : CPred T X :=
  ⟨fun x n t => ∀ m, T.lt m n → φ.P x m t, fun hd h m hm => h m (T.lt_of_lt_le hm hd)⟩

/-- **Later.** The shift of the suspension: at event `n`, a tree that, applied to
a leaf, returns a realizer of `φ` at every strict predecessor. At any minimal
event every tree realizes it. -/
def later (φ : CPred T X) : CPred T X := shift (thunk φ)

/-- Forcing a suspension. -/
def forceT : Tree := lam ρ0 (.app (.var none) (.const leaf))

theorem thunk_ent (φ : CPred T X) : CEnt (thunk φ) φ :=
  ⟨forceT, fun _ _ _ ⟨b, hb, h⟩ => ⟨b, lam_spec (Ev.app (Ev.var none) (.const _) hb), h⟩⟩

theorem ent_thunk (φ : CPred T X) : CEnt φ (thunk φ) :=
  ⟨kT, fun _ _ a ha => ⟨fork leaf a, Eval.stem _ _, a, Eval.k _ _, ha⟩⟩

theorem reindex_later (f : X → Y) (φ : CPred T Y) :
    reindex f (later φ) = later (reindex f φ) := rfl

/-- **Next**: `φ ⊢ ▷φ`. -/
theorem next (φ : CPred T X) : CEnt φ (later φ) :=
  ⟨kT, fun _ _ a ha => ⟨fork leaf a, Eval.stem _ _, fun _ hm =>
    ⟨a, Eval.k _ _, φ.down (Or.inr hm) ha⟩⟩⟩

/-- The plain shift entails `later`. -/
theorem shift_later (φ : CPred T X) : CEnt (shift φ) (later φ) :=
  ⟨kT, fun _ _ a ha => ⟨fork leaf a, Eval.stem _ _, fun m hm => ⟨a, Eval.k _ _, ha m hm⟩⟩⟩

/-- `λt. λ_. e (t △)`. -/
def laterMapT (e : Tree) : Tree :=
  lam ρ0 (abs (.app (.const e) (.app (.var (some none)) (.const leaf))))

/-- **`▷` is monotone.** The realizer never forces its argument; it builds a
suspension that does. -/
theorem later_mono {φ ψ : CPred T X} (h : CEnt φ ψ) : CEnt (later φ) (later ψ) := by
  obtain ⟨e, he⟩ := h
  refine ⟨laterMapT e, fun x n t ht => ⟨_, lam_spec (lam_ev _ _), fun m hm => ?_⟩⟩
  obtain ⟨a, ha, hφ⟩ := ht m hm
  obtain ⟨b, hb, hψ⟩ := he x m a hφ
  exact ⟨b, lam_spec (Ev.app (.const _) (Ev.app (Ev.var (some none)) (.const _) ha) hb), hψ⟩

/-- **`▷` preserves conjunction**, one way. -/
theorem later_conj (φ ψ : CPred T X) : CEnt (later (conj φ ψ)) (conj (later φ) (later ψ)) := by
  refine ⟨lam ρ0 (consE (abs (.app (.const fstT) (.app (.var (some none)) (.const leaf))))
      (abs (.app (.const sndT) (.app (.var (some none)) (.const leaf))))),
    fun x n t ht => ⟨_, lam_spec (consE_ev (lam_ev _ _) (lam_ev _ _)), _, _, rfl,
      fun m hm => ?_, fun m hm => ?_⟩⟩
  · obtain ⟨c, hc, a, b, rfl, ha, _⟩ := ht m hm
    exact ⟨a, lam_spec (Ev.app (.const _) (Ev.app (Ev.var (some none)) (.const _) hc)
      (fstT_eval _ _)), ha⟩
  · obtain ⟨c, hc, a, b, rfl, _, hb⟩ := ht m hm
    exact ⟨b, lam_spec (Ev.app (.const _) (Ev.app (Ev.var (some none)) (.const _) hc)
      (sndT_eval _ _)), hb⟩

/-- **`▷` preserves conjunction**, the other way. -/
theorem conj_later (φ ψ : CPred T X) : CEnt (conj (later φ) (later ψ)) (later (conj φ ψ)) := by
  refine ⟨lam ρ0 (abs (consE
      (.app (.app (.const fstT) (.var (some none))) (.const leaf))
      (.app (.app (.const sndT) (.var (some none))) (.const leaf)))), ?_⟩
  rintro x n p ⟨u, v, rfl, hu, hv⟩
  refine ⟨_, lam_spec (lam_ev _ _), fun m hm => ?_⟩
  obtain ⟨a, ha, hφ⟩ := hu m hm
  obtain ⟨b, hb, hψ⟩ := hv m hm
  exact ⟨fork a b, lam_spec (consE_ev
    (Ev.app (Ev.app (.const _) (Ev.var (some none)) (fstT_eval _ _)) (.const _) ha)
    (Ev.app (Ev.app (.const _) (Ev.var (some none)) (sndT_eval _ _)) (.const _) hb)),
    a, b, rfl, hφ, hψ⟩

/-- **K**: `▷(φ ⇒ ψ) ∧ ▷φ ⊢ ▷ψ`. -/
theorem later_K (φ ψ : CPred T X) : CEnt (conj (later (imp φ ψ)) (later φ)) (later ψ) := by
  refine ⟨lam ρ0 (abs (.app
      (.app (.app (.const fstT) (.var (some none))) (.const leaf))
      (.app (.app (.const sndT) (.var (some none))) (.const leaf)))), ?_⟩
  rintro x n p ⟨u, v, rfl, hu, hv⟩
  refine ⟨_, lam_spec (lam_ev _ _), fun m hm => ?_⟩
  obtain ⟨g, hg, himp⟩ := hu m hm
  obtain ⟨a, ha, hφ⟩ := hv m hm
  obtain ⟨b, hb, hψ⟩ := himp m (T.le_refl m) a hφ
  exact ⟨b, lam_spec (Ev.app
    (Ev.app (Ev.app (.const _) (Ev.var (some none)) (fstT_eval _ _)) (.const _) hg)
    (Ev.app (Ev.app (.const _) (Ev.var (some none)) (sndT_eval _ _)) (.const _) ha) hb), hψ⟩

/-- **4**: `▷φ ⊢ ▷▷φ`. -/
theorem later_four (φ : CPred T X) : CEnt (later φ) (later (later φ)) :=
  ⟨kT, fun _ _ t ht => ⟨fork leaf t, Eval.stem _ _, fun _ hm =>
    ⟨t, Eval.k _ _, (later φ).down (Or.inr hm) ht⟩⟩⟩

/-- The same executable Löb tree is used for every causal order. -/
abbrev lobT : Tree := Tree.GPred.lobT

/-- The suspended fixed point unfolds when applied to a leaf. -/
theorem lob_fold {e r : Tree}
    (h : Eval e (fixOf (lam (ext ρ0 e) (abs Tree.GPred.lobBody))) r) :
    Eval (fixOf (lam (ext ρ0 e) (abs Tree.GPred.lobBody))) leaf r :=
  Tree.GPred.lob_fold h

/-- **The Löb rule, pointwise.** Whatever realizes `▷φ ⇒ φ` at event `n`, `lobT`
turns it into a realizer of `φ` at event `n`. -/
theorem lob_spec (φ : CPred T X) {x : X} {n : E} {e : Tree} (he : (imp (later φ) φ).P x n e) :
    ∃ b, Eval lobT e b ∧ φ.P x n b := by
  have key : ∀ m, T.le m n →
      ∃ b, Eval e (fixOf (lam (ext ρ0 e) (abs Tree.GPred.lobBody))) b ∧ φ.P x m b := by
    intro m
    induction m using T.wf.induction with
    | h m ih =>
      intro hm
      refine he m hm _ ?_
      intro k hk
      obtain ⟨b, hb, hφ⟩ := ih k hk (T.le_trans (Or.inr hk) hm)
      exact ⟨b, lob_fold hb, hφ⟩
  obtain ⟨b, hb, hφ⟩ := key n (T.le_refl n)
  exact ⟨b, lam_spec (Ev.app (Ev.var none)
    (Ev.app (.const _) (lam_ev _ _) (fixT_eval _)) hb), hφ⟩

/-- **The Löb rule as an entailment**: `(▷φ ⇒ φ) ⊢ φ`, realized by `lobT`
for every `φ`. -/
theorem lob (φ : CPred T X) : CEnt (imp (later φ) φ) φ :=
  ⟨lobT, fun _ _ _ he => lob_spec φ he⟩

/-- **The Löb axiom is valid**: `⊤ ⊢ (▷φ ⇒ φ) ⇒ φ`. -/
theorem lob_valid (φ : CPred T X) : CEnt top (imp (imp (later φ) φ) φ) :=
  (imp_adj _ _ _).mp ((conj_right _ _).trans (lob φ))

/-- **The Löb rule**: if `χ ∧ ▷φ ⊢ φ` then `χ ⊢ φ`. -/
theorem lob_rule {χ φ : CPred T X} (h : CEnt (conj χ (later φ)) φ) : CEnt χ φ :=
  ((imp_adj _ _ _).mp h).trans (lob φ)

/-- **GL's form**: `▷(▷φ ⇒ φ) ⊢ ▷φ`. -/
theorem lob_GL (φ : CPred T X) : CEnt (later (imp (later φ) φ)) (later φ) :=
  later_mono (lob φ)

/-- Later bottom cannot entail bottom on a nonempty causal order. -/
theorem not_later_bot [Nonempty E] :
    ¬ CEnt (later (bot : CPred T Unit)) bot := by
  intro h
  have hb : CEnt (top : CPred T Unit) bot :=
    lob_rule ((conj_right _ _).trans h)
  obtain ⟨r, hr⟩ := hb
  obtain ⟨_, _, hf⟩ := hr () (Classical.choice ‹Nonempty E›) leaf trivial
  exact hf

end CPred
end TreeCalculus.Causal.Tripos

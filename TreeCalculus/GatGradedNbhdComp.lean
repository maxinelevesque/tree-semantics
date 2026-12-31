/-
# Completeness of the graded neighbourhood logic

`GatGradedNbhd` gave a Hilbert system `GnsPf Gr n` for graded neighbourhood
frames and proved it sound for budget frames. This module proves the converse:
every formula valid in all budget frames is a theorem. The proof is the
canonical-model construction for monotone neighbourhood logics (Hansen, Kupke
and Pacuit), carried out with graded neighbourhoods; it works unchanged for the
logic extended by any family of graded 4 axioms `□_a φ → □_b □_c φ`, which is
proved complete for the frames satisfying the matching frame condition.

**The logic with graded 4.** `GncPf Gr n S4` is `GnsPf Gr n` with one more
axiom scheme, `□_a φ → □_b □_c φ` for every triple with `S4 a b c`. Its frame
condition is `GncFour F a b c`: `X ∈ ν_a(w) → {v | X ∈ ν_c(v)} ∈ ν_b(w)`. With
`S4` empty it proves exactly what `GnsPf` proves (`gncOfGnsPf`, `gncToGnsPf`).
It is sound for budget frames satisfying `GncFour` at the triples of `S4`
(`gncPf_sound`).

**The canonical model.** Hypothetical derivations `GncDer Γ φ` (from
hypotheses `Γ`, the theorems and modus ponens) satisfy the deduction theorem
(`gncDer_ded`). A set is maximal consistent (`GncMCS`) when it does not derive
`⊥` and contains `φ` or `¬φ` for every `φ`. Worlds of the canonical frame are
the maximal consistent sets, and a set of worlds `X` is a neighbourhood of `Γ`
at grade `g` when some `□_g ψ ∈ Γ` has its truth set `|ψ|` inside `X`
(`gncCan`, the supplementation of the smallest canonical neighbourhood
function). Each axiom makes the matching frame condition hold: Mono, T, N, C
and the graded 4 axioms are canonical (`gncCan_budget`, `gncCan_four`). The
truth lemma `w ⊨ φ ↔ φ ∈ w` (`gncTruth`) needs, in the case of `□_g`, that
`|ψ| ⊆ |φ|` implies `⊢ ψ → φ` (`gncLind_imp`), which is Lindenbaum's lemma.

**Lindenbaum's lemma without Zorn.** Lean's core library has no Zorn's lemma,
so consistent sets are extended along an enumeration: given lists
`L : ℕ → List (GnsFm G)` covering all formulas, stage `k + 1` decides every
formula of `L k` in turn, adding it when that stays consistent and its negation
otherwise; the union of the stages is maximal consistent, because derivations
are finite (`gncLind`). Formulas over a grade set covered by lists
`gL : ℕ → List G` are covered by `gncFmL gL` (`gncFmL_cover`), so completeness
holds for every countable set of grades, and in particular for `ℕ`.

* `GncFour`, **`GncPf`**, `gncOfGnsPf`, `gncToGnsPf`, **`gncPf_sound`**
* `GncDer`, `gncIns`, `gncPf_id`, `gncDer_mono`, **`gncDer_ded`**, `gncDer_nil`, `gncDer_efq`,
  `gncDer_byContra`
* `GncMCS`, `gncMCS_der`, `gncMCS_thm`, `gncMCS_mp`, `gncMCS_bot`, `gncMCS_impI`, `gncMCS_cnj`
* `gncExt`, `gncExtL`, `gncChain`, `gncLim`, **`gncLind`**
                                  **`(∀ φ, ∃ k, φ ∈ L k) → ¬ GncDer Γ₀ ⊥ →
                                  ∃ Δ, GncMCS Δ ∧ Γ₀ ⊆ Δ`**
* `GncW`, `gncCan`, `gncCanV`, `gncLind_imp`, **`gncTruth`**, **`gncCan_budget`**, **`gncCan_four`**
* `gncGrUpTo`, `gncFmL`, **`gncFmL_cover`**
* **`gncPf_complete`**            **`GncPf Gr n S4 φ ↔ ∀ W (F : GnsFrame G W), F.Budget Gr n →
                                  (∀ a b c, S4 a b c → GncFour F a b c) → gnsValid F φ`**
                                  (for grades covered by lists)
* **`gncGnsPf_complete`**         **`GnsPf Gr n φ ↔ ∀ W F, F.Budget Gr n → gnsValid F φ`**
* **`gncGnsPf_complete_nat`**     the same for every preordered monoid structure on `ℕ`

Not proved here. Completeness is proved for countable sets of grades only: the
Lindenbaum construction enumerates formulas, and an uncountable grade set would
need Zorn's lemma, which core Lean does not provide. Completeness is weak (a
valid formula is a theorem), not strong (consequence from arbitrary sets of
premises), although the canonical model would give the latter too. Neither
decidability nor the finite model property is proved. Graded 5 is not added to
the logic: the canonicity argument used for graded 4 does not carry over (the
frame condition of 5 quantifies over all sets of worlds, not only truth sets),
and no completeness result is claimed for it.
Completeness is relative to the class of all budget frames; the logic is not
complete for the single computational frame of `GatGradedNbhdTree`, and no
axiomatization of that frame's validities is attempted.
-/
import TreeCalculus.GatGradedNbhd

namespace TreeCalculus
namespace Gat

/-! ## The logic with graded 4 axioms -/

/-- **The frame condition of graded 4 at `(a, b, c)`**:
`X ∈ ν_a(w) → {v | X ∈ ν_c(v)} ∈ ν_b(w)`. -/
def GncFour {G W : Type} (F : GnsFrame G W) (a b c : G) : Prop :=
  ∀ (w : W) (X : W → Prop), F.nb a w X → F.nb b w (fun v => F.nb c v X)

/-- **The graded logic with graded 4 axioms**: `GnsPf Gr n` together with
`□_a φ → □_b □_c φ` for every triple `(a, b, c)` with `S4 a b c`. -/
inductive GncPf {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop) :
    GnsFm G → Prop where
  | ak (φ ψ : GnsFm G) : GncPf Gr n S4 (.imp φ (.imp ψ φ))
  | as (φ ψ χ : GnsFm G) :
      GncPf Gr n S4 (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | dne (φ : GnsFm G) : GncPf Gr n S4 (.imp (.imp (.imp φ .bot) .bot) φ)
  | top : GncPf Gr n S4 .top
  | cnjI (φ ψ : GnsFm G) : GncPf Gr n S4 (.imp φ (.imp ψ (.cnj φ ψ)))
  | cnjL (φ ψ : GnsFm G) : GncPf Gr n S4 (.imp (.cnj φ ψ) φ)
  | cnjR (φ ψ : GnsFm G) : GncPf Gr n S4 (.imp (.cnj φ ψ) ψ)
  | mp {φ ψ : GnsFm G} : GncPf Gr n S4 (.imp φ ψ) → GncPf Gr n S4 φ → GncPf Gr n S4 ψ
  | rm (g : G) {φ ψ : GnsFm G} :
      GncPf Gr n S4 (.imp φ ψ) → GncPf Gr n S4 (.imp (.box g φ) (.box g ψ))
  | mono {a b : G} (φ : GnsFm G) : Gr.le a b → GncPf Gr n S4 (.imp (.box a φ) (.box b φ))
  | tax (g : G) (φ : GnsFm G) : GncPf Gr n S4 (.imp (.box g φ) φ)
  | nax : GncPf Gr n S4 (.box n .top)
  | cax (a b : G) (φ ψ : GnsFm G) :
      GncPf Gr n S4 (.imp (.cnj (.box a φ) (.box b ψ)) (.box (Gr.op a b) (.cnj φ ψ)))
  | four {a b c : G} (φ : GnsFm G) : S4 a b c →
      GncPf Gr n S4 (.imp (.box a φ) (.box b (.box c φ)))

/-- Every theorem of `GnsPf` is a theorem of `GncPf`. -/
theorem gncOfGnsPf {G : Type} {Gr : GnsGr G} {n : G} {S4 : G → G → G → Prop} {φ : GnsFm G}
    (h : GnsPf Gr n φ) : GncPf Gr n S4 φ := by
  induction h with
  | ak φ ψ => exact .ak φ ψ
  | as φ ψ χ => exact .as φ ψ χ
  | dne φ => exact .dne φ
  | top => exact .top
  | cnjI φ ψ => exact .cnjI φ ψ
  | cnjL φ ψ => exact .cnjL φ ψ
  | cnjR φ ψ => exact .cnjR φ ψ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | rm g _ ih => exact .rm g ih
  | mono φ hab => exact .mono φ hab
  | tax g φ => exact .tax g φ
  | nax => exact .nax
  | cax a b φ ψ => exact .cax a b φ ψ

/-- With no graded 4 axioms, `GncPf` is `GnsPf`. -/
theorem gncToGnsPf {G : Type} {Gr : GnsGr G} {n : G} {φ : GnsFm G}
    (h : GncPf Gr n (fun _ _ _ => False) φ) : GnsPf Gr n φ := by
  induction h with
  | ak φ ψ => exact .ak φ ψ
  | as φ ψ χ => exact .as φ ψ χ
  | dne φ => exact .dne φ
  | top => exact .top
  | cnjI φ ψ => exact .cnjI φ ψ
  | cnjL φ ψ => exact .cnjL φ ψ
  | cnjR φ ψ => exact .cnjR φ ψ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | rm g _ ih => exact .rm g ih
  | mono φ hab => exact .mono φ hab
  | tax g φ => exact .tax g φ
  | nax => exact .nax
  | cax a b φ ψ => exact .cax a b φ ψ
  | four _ h => exact h.elim

/-- **Soundness**: theorems of `GncPf Gr n S4` are valid in every budget frame
that satisfies `GncFour` at the triples of `S4`. -/
theorem gncPf_sound {G : Type} {Gr : GnsGr G} {n : G} {S4 : G → G → G → Prop} {φ : GnsFm G}
    (h : GncPf Gr n S4 φ) {W : Type} {F : GnsFrame G W} (hF : F.Budget Gr n)
    (h4 : ∀ a b c, S4 a b c → GncFour F a b c) : gnsValid F φ := by
  intro V
  induction h with
  | ak φ ψ => intro w h1 _; exact h1
  | as φ ψ χ => intro w h1 h2 h3; exact h1 h3 (h2 h3)
  | dne φ =>
    intro w h1
    exact Classical.byContradiction fun h2 => h1 h2
  | top => intro w; exact trivial
  | cnjI φ ψ => intro w h1 h2; exact And.intro h1 h2
  | cnjL φ ψ => intro w h1; exact And.left h1
  | cnjR φ ψ => intro w h1; exact And.right h1
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | rm g _ ih => intro w h1; exact hF.up (fun v hv => ih v hv) h1
  | mono φ hab => intro w h1; exact hF.mono hab h1
  | tax g φ => intro w h1; exact hF.refl h1
  | nax => intro w; exact hF.top w
  | cax a b φ ψ => intro w h1; exact hF.conj (And.left h1) (And.right h1)
  | @four a b c φ hs => intro w h1; exact h4 a b c hs w _ h1

/-! ## Derivations from hypotheses -/

/-- **Derivations from hypotheses `Γ`**: members of `Γ`, theorems, and modus
ponens. -/
inductive GncDer {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop)
    (Γ : GnsFm G → Prop) : GnsFm G → Prop where
  | hyp {φ : GnsFm G} : Γ φ → GncDer Gr n S4 Γ φ
  | thm {φ : GnsFm G} : GncPf Gr n S4 φ → GncDer Gr n S4 Γ φ
  | mp {φ ψ : GnsFm G} : GncDer Gr n S4 Γ (.imp φ ψ) → GncDer Gr n S4 Γ φ → GncDer Gr n S4 Γ ψ

/-- `Γ` with `φ` added. -/
def gncIns {G : Type} (φ : GnsFm G) (Γ : GnsFm G → Prop) : GnsFm G → Prop :=
  fun χ => χ = φ ∨ Γ χ

/-- **Maximal consistent sets**: `⊥` is not derivable, and every formula or its
negation belongs to the set. -/
structure GncMCS {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop)
    (Γ : GnsFm G → Prop) : Prop where
  cons : ¬ GncDer Gr n S4 Γ .bot
  comp : ∀ φ, Γ φ ∨ Γ (.imp φ .bot)

/-- One Lindenbaum step: add `φ` if that stays consistent, `¬φ` otherwise. -/
def gncExt {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop) (Γ : GnsFm G → Prop)
    (φ : GnsFm G) : GnsFm G → Prop :=
  fun χ => Γ χ ∨ (¬ GncDer Gr n S4 (gncIns φ Γ) .bot ∧ χ = φ) ∨
    (GncDer Gr n S4 (gncIns φ Γ) .bot ∧ χ = .imp φ .bot)

/-- Lindenbaum steps along a list. -/
def gncExtL {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop) :
    (GnsFm G → Prop) → List (GnsFm G) → GnsFm G → Prop
  | Γ, [] => Γ
  | Γ, φ :: l => gncExtL Gr n S4 (gncExt Gr n S4 Γ φ) l

/-- The Lindenbaum chain: stage `k + 1` decides the formulas of `L k`. -/
def gncChain {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop) (Γ0 : GnsFm G → Prop)
    (L : Nat → List (GnsFm G)) : Nat → GnsFm G → Prop
  | 0 => Γ0
  | k + 1 => gncExtL Gr n S4 (gncChain Gr n S4 Γ0 L k) (L k)

/-- The union of the chain. -/
def gncLim {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop) (Γ0 : GnsFm G → Prop)
    (L : Nat → List (GnsFm G)) : GnsFm G → Prop :=
  fun χ => ∃ k, gncChain Gr n S4 Γ0 L k χ

/-- **The worlds of the canonical model**: maximal consistent sets. -/
abbrev GncW {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop) : Type :=
  {Γ : GnsFm G → Prop // GncMCS Gr n S4 Γ}

/-- **The canonical frame**: `X ∈ ν_g(Γ)` iff some `□_g ψ ∈ Γ` has `|ψ| ⊆ X`. -/
def gncCan {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop) :
    GnsFrame G (GncW Gr n S4) :=
  ⟨fun g Γ X => ∃ ψ, Γ.1 (.box g ψ) ∧ ∀ Δ : GncW Gr n S4, Δ.1 ψ → X Δ⟩

/-- The canonical valuation. -/
def gncCanV {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop) :
    Nat → GncW Gr n S4 → Prop :=
  fun i Γ => Γ.1 (.var i)

section GncCanon

variable {G : Type} {Gr : GnsGr G} {n : G} {S4 : G → G → G → Prop}

/-! ## Propositional facts -/

theorem gncPf_id (φ : GnsFm G) : GncPf Gr n S4 (.imp φ φ) :=
  .mp (.mp (.as φ (.imp φ φ) φ) (.ak φ (.imp φ φ))) (.ak φ φ)

theorem gncDer_mono {Γ Δ : GnsFm G → Prop} (hs : ∀ χ, Γ χ → Δ χ) {φ : GnsFm G}
    (h : GncDer Gr n S4 Γ φ) : GncDer Gr n S4 Δ φ := by
  induction h with
  | hyp hφ => exact .hyp (hs _ hφ)
  | thm hp => exact .thm hp
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- **The deduction theorem.** -/
theorem gncDer_ded {Γ : GnsFm G → Prop} {φ ψ : GnsFm G} (h : GncDer Gr n S4 (gncIns φ Γ) ψ) :
    GncDer Gr n S4 Γ (.imp φ ψ) := by
  induction h with
  | @hyp χ hχ =>
    rcases hχ with e | hχ
    · subst e
      exact .thm (gncPf_id _)
    · exact .mp (.thm (.ak χ φ)) (.hyp hχ)
  | @thm χ hp => exact .mp (.thm (.ak χ φ)) (.thm hp)
  | @mp a b _ _ ih1 ih2 => exact .mp (.mp (.thm (.as φ a b)) ih1) ih2

/-- Derivations from no hypotheses are theorems. -/
theorem gncDer_nil {φ : GnsFm G} (h : GncDer Gr n S4 (fun _ => False) φ) : GncPf Gr n S4 φ := by
  induction h with
  | hyp hφ => exact hφ.elim
  | thm hp => exact hp
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Ex falso. -/
theorem gncDer_efq {Γ : GnsFm G → Prop} (h : GncDer Gr n S4 Γ .bot) (ψ : GnsFm G) :
    GncDer Gr n S4 Γ ψ :=
  .mp (.thm (.dne ψ)) (.mp (.thm (.ak .bot (.imp ψ .bot))) h)

/-- From `Γ, ¬φ ⊢ ⊥` to `Γ ⊢ φ`. -/
theorem gncDer_byContra {Γ : GnsFm G → Prop} {φ : GnsFm G}
    (h : GncDer Gr n S4 (gncIns (.imp φ .bot) Γ) .bot) : GncDer Gr n S4 Γ φ :=
  .mp (.thm (.dne φ)) (gncDer_ded h)

/-! ## Maximal consistent sets -/

theorem gncMCS_der {Γ : GnsFm G → Prop} (hΓ : GncMCS Gr n S4 Γ) {φ : GnsFm G}
    (h : GncDer Gr n S4 Γ φ) : Γ φ :=
  (hΓ.comp φ).resolve_right fun hn => hΓ.cons (.mp (.hyp hn) h)

theorem gncMCS_thm {Γ : GnsFm G → Prop} (hΓ : GncMCS Gr n S4 Γ) {φ : GnsFm G}
    (h : GncPf Gr n S4 φ) : Γ φ :=
  gncMCS_der hΓ (.thm h)

theorem gncMCS_mp {Γ : GnsFm G → Prop} (hΓ : GncMCS Gr n S4 Γ) {φ ψ : GnsFm G}
    (h1 : Γ (.imp φ ψ)) (h2 : Γ φ) : Γ ψ :=
  gncMCS_der hΓ (.mp (.hyp h1) (.hyp h2))

theorem gncMCS_bot {Γ : GnsFm G → Prop} (hΓ : GncMCS Gr n S4 Γ) : ¬ Γ .bot :=
  fun h => hΓ.cons (.hyp h)

theorem gncMCS_impI {Γ : GnsFm G → Prop} (hΓ : GncMCS Gr n S4 Γ) {φ ψ : GnsFm G}
    (h : Γ φ → Γ ψ) : Γ (.imp φ ψ) := by
  rcases hΓ.comp φ with hφ | hφ
  · exact gncMCS_der hΓ (.mp (.thm (.ak ψ φ)) (.hyp (h hφ)))
  · exact gncMCS_der hΓ (gncDer_ded (gncDer_efq (.mp (.hyp (Or.inr hφ)) (.hyp (Or.inl rfl))) ψ))

theorem gncMCS_cnj {Γ : GnsFm G → Prop} (hΓ : GncMCS Gr n S4 Γ) {φ ψ : GnsFm G} :
    Γ (.cnj φ ψ) ↔ Γ φ ∧ Γ ψ :=
  ⟨fun h => ⟨gncMCS_mp hΓ (gncMCS_thm hΓ (.cnjL φ ψ)) h,
      gncMCS_mp hΓ (gncMCS_thm hΓ (.cnjR φ ψ)) h⟩,
    fun h => gncMCS_mp hΓ (gncMCS_mp hΓ (gncMCS_thm hΓ (.cnjI φ ψ)) h.1) h.2⟩

/-! ## Lindenbaum's lemma along an enumeration -/

theorem gncExt_cons {Γ : GnsFm G → Prop} {φ : GnsFm G} (h : ¬ GncDer Gr n S4 Γ .bot) :
    ¬ GncDer Gr n S4 (gncExt Gr n S4 Γ φ) .bot := by
  intro hd
  rcases Classical.em (GncDer Gr n S4 (gncIns φ Γ) .bot) with hc | hc
  · have hs : ∀ χ, gncExt Gr n S4 Γ φ χ → gncIns (.imp φ .bot) Γ χ := by
      intro χ hχ
      rcases hχ with hχ | ⟨h1, -⟩ | ⟨-, e⟩
      · exact Or.inr hχ
      · exact absurd hc h1
      · exact Or.inl e
    exact h (.mp (gncDer_ded (gncDer_mono hs hd)) (gncDer_ded hc))
  · have hs : ∀ χ, gncExt Gr n S4 Γ φ χ → gncIns φ Γ χ := by
      intro χ hχ
      rcases hχ with hχ | ⟨-, e⟩ | ⟨h1, -⟩
      · exact Or.inr hχ
      · exact Or.inl e
      · exact absurd h1 hc
    exact hc (gncDer_mono hs hd)

theorem gncExt_dec (Γ : GnsFm G → Prop) (φ : GnsFm G) :
    gncExt Gr n S4 Γ φ φ ∨ gncExt Gr n S4 Γ φ (.imp φ .bot) := by
  rcases Classical.em (GncDer Gr n S4 (gncIns φ Γ) .bot) with hc | hc
  · exact Or.inr (Or.inr (Or.inr ⟨hc, rfl⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨hc, rfl⟩))

theorem gncExtL_sub (l : List (GnsFm G)) :
    ∀ {Γ : GnsFm G → Prop} {χ : GnsFm G}, Γ χ → gncExtL Gr n S4 Γ l χ := by
  induction l with
  | nil => intro Γ χ h; exact h
  | cons φ l ih =>
    intro Γ χ h
    show gncExtL Gr n S4 (gncExt Gr n S4 Γ φ) l χ
    exact ih (Or.inl h)

theorem gncExtL_cons (l : List (GnsFm G)) :
    ∀ {Γ : GnsFm G → Prop}, ¬ GncDer Gr n S4 Γ .bot → ¬ GncDer Gr n S4 (gncExtL Gr n S4 Γ l) .bot := by
  induction l with
  | nil => intro Γ h; exact h
  | cons φ l ih => intro Γ h; exact ih (gncExt_cons h)

theorem gncExtL_dec (l : List (GnsFm G)) :
    ∀ {Γ : GnsFm G → Prop} {φ : GnsFm G}, φ ∈ l →
      gncExtL Gr n S4 Γ l φ ∨ gncExtL Gr n S4 Γ l (.imp φ .bot) := by
  induction l with
  | nil => intro Γ φ h; cases h
  | cons ψ l ih =>
    intro Γ φ h
    rcases List.mem_cons.1 h with e | h
    · subst e
      rcases gncExt_dec (Gr := Gr) (n := n) (S4 := S4) Γ φ with h1 | h1
      · exact Or.inl (gncExtL_sub l h1)
      · exact Or.inr (gncExtL_sub l h1)
    · exact ih h

theorem gncChain_mono {Γ0 : GnsFm G → Prop} {L : Nat → List (GnsFm G)} {i j : Nat} (hij : i ≤ j)
    {χ : GnsFm G} (h : gncChain Gr n S4 Γ0 L i χ) : gncChain Gr n S4 Γ0 L j χ := by
  induction hij with
  | refl => exact h
  | step _ ih => exact gncExtL_sub _ ih

theorem gncChain_cons {Γ0 : GnsFm G → Prop} {L : Nat → List (GnsFm G)}
    (h0 : ¬ GncDer Gr n S4 Γ0 .bot) : ∀ k, ¬ GncDer Gr n S4 (gncChain Gr n S4 Γ0 L k) .bot
  | 0 => h0
  | k + 1 => gncExtL_cons (L k) (gncChain_cons h0 k)

theorem gncLim_fin {Γ0 : GnsFm G → Prop} {L : Nat → List (GnsFm G)} {φ : GnsFm G}
    (h : GncDer Gr n S4 (gncLim Gr n S4 Γ0 L) φ) :
    ∃ k, GncDer Gr n S4 (gncChain Gr n S4 Γ0 L k) φ := by
  induction h with
  | hyp hφ =>
    obtain ⟨k, hk⟩ := hφ
    exact ⟨k, .hyp hk⟩
  | thm hp => exact ⟨0, .thm hp⟩
  | mp _ _ ih1 ih2 =>
    obtain ⟨k1, h1⟩ := ih1
    obtain ⟨k2, h2⟩ := ih2
    exact ⟨max k1 k2,
      .mp (gncDer_mono (fun _ hχ => gncChain_mono (Nat.le_max_left k1 k2) hχ) h1)
        (gncDer_mono (fun _ hχ => gncChain_mono (Nat.le_max_right k1 k2) hχ) h2)⟩

/-- **Lindenbaum's lemma**: given lists covering all formulas, every
consistent set extends to a maximal consistent one. -/
theorem gncLind {Γ0 : GnsFm G → Prop} (L : Nat → List (GnsFm G)) (hL : ∀ φ, ∃ k, φ ∈ L k)
    (h0 : ¬ GncDer Gr n S4 Γ0 .bot) : ∃ Δ, GncMCS Gr n S4 Δ ∧ ∀ χ, Γ0 χ → Δ χ := by
  refine ⟨gncLim Gr n S4 Γ0 L, ⟨?_, ?_⟩, fun χ h => ⟨0, h⟩⟩
  · intro hd
    obtain ⟨k, hk⟩ := gncLim_fin hd
    exact gncChain_cons h0 k hk
  · intro φ
    obtain ⟨k, hk⟩ := hL φ
    rcases gncExtL_dec (L k) (Γ := gncChain Gr n S4 Γ0 L k) hk with h | h
    · exact Or.inl ⟨k + 1, h⟩
    · exact Or.inr ⟨k + 1, h⟩

/-! ## The canonical model -/

/-- If every maximal consistent set containing `ψ` contains `φ`, then
`⊢ ψ → φ`. -/
theorem gncLind_imp (L : Nat → List (GnsFm G)) (hL : ∀ φ, ∃ k, φ ∈ L k) {ψ φ : GnsFm G}
    (h : ∀ Δ : GncW Gr n S4, Δ.1 ψ → Δ.1 φ) : GncPf Gr n S4 (.imp ψ φ) := by
  apply Classical.byContradiction
  intro hn
  have h0 : ¬ GncDer Gr n S4 (gncIns (.imp φ .bot) (gncIns ψ (fun _ => False))) .bot :=
    fun hd => hn (gncDer_nil (gncDer_ded (gncDer_byContra hd)))
  obtain ⟨Δ, hΔ, hsub⟩ := gncLind L hL h0
  have hψ : Δ ψ := hsub ψ (Or.inr (Or.inl rfl))
  have hφ' : Δ (.imp φ .bot) := hsub _ (Or.inl rfl)
  exact gncMCS_bot hΔ (gncMCS_mp hΔ hφ' (h ⟨Δ, hΔ⟩ hψ))

/-- **The truth lemma**: in the canonical model, `Γ ⊨ φ` iff `φ ∈ Γ`. -/
theorem gncTruth (L : Nat → List (GnsFm G)) (hL : ∀ φ, ∃ k, φ ∈ L k) (φ : GnsFm G) :
    ∀ Γ : GncW Gr n S4, gnsSat (gncCan Gr n S4) (gncCanV Gr n S4) φ Γ ↔ Γ.1 φ := by
  induction φ with
  | var i => intro Γ; exact Iff.rfl
  | top => intro Γ; exact ⟨fun _ => gncMCS_thm Γ.2 .top, fun _ => trivial⟩
  | bot => intro Γ; exact ⟨False.elim, gncMCS_bot Γ.2⟩
  | imp φ ψ ih1 ih2 =>
    intro Γ
    exact ⟨fun h => gncMCS_impI Γ.2 fun hφ => (ih2 Γ).1 (h ((ih1 Γ).2 hφ)),
      fun h hs => (ih2 Γ).2 (gncMCS_mp Γ.2 h ((ih1 Γ).1 hs))⟩
  | cnj φ ψ ih1 ih2 =>
    intro Γ
    exact (and_congr (ih1 Γ) (ih2 Γ)).trans (gncMCS_cnj Γ.2).symm
  | box g φ ih =>
    intro Γ
    constructor
    · rintro ⟨ψ, hψ, hs⟩
      exact gncMCS_mp Γ.2
        (gncMCS_thm Γ.2 (.rm g (gncLind_imp L hL fun Δ hΔ => (ih Δ).1 (hs Δ hΔ)))) hψ
    · intro h
      exact ⟨φ, h, fun Δ hΔ => (ih Δ).2 hΔ⟩

/-- **The canonical frame is a budget frame.** -/
theorem gncCan_budget : (gncCan Gr n S4).Budget Gr n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b Γ X hab h
    obtain ⟨ψ, hψ, hs⟩ := h
    exact ⟨ψ, gncMCS_mp Γ.2 (gncMCS_thm Γ.2 (.mono ψ hab)) hψ, hs⟩
  · intro g Γ X Y hXY h
    obtain ⟨ψ, hψ, hs⟩ := h
    exact ⟨ψ, hψ, fun Δ hΔ => hXY Δ (hs Δ hΔ)⟩
  · intro g Γ X h
    obtain ⟨ψ, hψ, hs⟩ := h
    exact hs Γ (gncMCS_mp Γ.2 (gncMCS_thm Γ.2 (.tax g ψ)) hψ)
  · intro Γ
    exact ⟨.top, gncMCS_thm Γ.2 .nax, fun _ _ => trivial⟩
  · intro a b Γ X Y hX hY
    obtain ⟨ψ, hψ, hs⟩ := hX
    obtain ⟨χ, hχ, ht⟩ := hY
    refine ⟨.cnj ψ χ, gncMCS_mp Γ.2 (gncMCS_thm Γ.2 (.cax a b ψ χ)) ((gncMCS_cnj Γ.2).2 ⟨hψ, hχ⟩),
      fun Δ hΔ => ?_⟩
    obtain ⟨h1, h2⟩ := (gncMCS_cnj Δ.2).1 hΔ
    exact ⟨hs Δ h1, ht Δ h2⟩

/-- **The graded 4 axioms are canonical.** -/
theorem gncCan_four {a b c : G} (h : S4 a b c) : GncFour (gncCan Gr n S4) a b c := by
  intro Γ X hX
  obtain ⟨ψ, hψ, hs⟩ := hX
  exact ⟨.box c ψ, gncMCS_mp Γ.2 (gncMCS_thm Γ.2 (.four ψ h)) hψ, fun Δ hΔ => ⟨ψ, hΔ, hs⟩⟩

/-- Completeness, given lists covering all formulas. -/
theorem gncPf_complete_of (L : Nat → List (GnsFm G)) (hL : ∀ φ, ∃ k, φ ∈ L k) {φ : GnsFm G}
    (h : ∀ (W : Type) (F : GnsFrame G W), F.Budget Gr n →
      (∀ a b c, S4 a b c → GncFour F a b c) → gnsValid F φ) : GncPf Gr n S4 φ := by
  apply Classical.byContradiction
  intro hn
  have h0 : ¬ GncDer Gr n S4 (gncIns (.imp φ .bot) (fun _ => False)) .bot :=
    fun hd => hn (gncDer_nil (gncDer_byContra hd))
  obtain ⟨Δ, hΔ, hsub⟩ := gncLind L hL h0
  have hv := h (GncW Gr n S4) (gncCan Gr n S4) gncCan_budget (fun _ _ _ hs => gncCan_four hs)
    (gncCanV Gr n S4) ⟨Δ, hΔ⟩
  have hφ : Δ φ := (gncTruth L hL φ ⟨Δ, hΔ⟩).1 hv
  exact gncMCS_bot hΔ (gncMCS_mp hΔ (hsub _ (Or.inl rfl)) hφ)

end GncCanon

/-! ## Enumerating formulas over countable grades -/

/-- The grades listed at stages `0, …, k`. -/
def gncGrUpTo {G : Type} (gL : Nat → List G) (k : Nat) : List G :=
  (List.range (k + 1)).flatMap gL

/-- Formulas of depth at most `k`, with variables below `k` and grades listed
by stage `k - 1`. -/
def gncFmL {G : Type} (gL : Nat → List G) : Nat → List (GnsFm G)
  | 0 => []
  | k + 1 =>
    (List.range (k + 1)).map GnsFm.var ++ [GnsFm.top, GnsFm.bot] ++
      (gncFmL gL k).flatMap (fun a => (gncFmL gL k).map (GnsFm.imp a)) ++
      (gncFmL gL k).flatMap (fun a => (gncFmL gL k).map (GnsFm.cnj a)) ++
      (gncGrUpTo gL k).flatMap (fun g => (gncFmL gL k).map (GnsFm.box g))

section GncEnum

variable {G : Type} {gL : Nat → List G}

theorem gncFmL_var {i k : Nat} (h : i < k + 1) : GnsFm.var i ∈ gncFmL gL (k + 1) := by
  simp only [gncFmL]
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
    (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩))))))))

theorem gncFmL_top {k : Nat} : (GnsFm.top : GnsFm G) ∈ gncFmL gL (k + 1) := by
  simp only [gncFmL]
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
    (List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))))))))

theorem gncFmL_bot {k : Nat} : (GnsFm.bot : GnsFm G) ∈ gncFmL gL (k + 1) := by
  simp only [gncFmL]
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
    (List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl rfl)))))))))))

theorem gncFmL_imp {k : Nat} {φ ψ : GnsFm G} (h1 : φ ∈ gncFmL gL k) (h2 : ψ ∈ gncFmL gL k) :
    GnsFm.imp φ ψ ∈ gncFmL gL (k + 1) := by
  simp only [gncFmL]
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
    (List.mem_flatMap.2 ⟨φ, h1, List.mem_map.2 ⟨ψ, h2, rfl⟩⟩))))))

theorem gncFmL_cnj {k : Nat} {φ ψ : GnsFm G} (h1 : φ ∈ gncFmL gL k) (h2 : ψ ∈ gncFmL gL k) :
    GnsFm.cnj φ ψ ∈ gncFmL gL (k + 1) := by
  simp only [gncFmL]
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
    (List.mem_flatMap.2 ⟨φ, h1, List.mem_map.2 ⟨ψ, h2, rfl⟩⟩))))

theorem gncFmL_box {k : Nat} {g : G} {φ : GnsFm G} (hg : g ∈ gncGrUpTo gL k)
    (h : φ ∈ gncFmL gL k) : GnsFm.box g φ ∈ gncFmL gL (k + 1) := by
  simp only [gncFmL]
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨φ, h, rfl⟩⟩))

theorem gncGrUpTo_mem {g : G} {k0 k : Nat} (hg : g ∈ gL k0) (hk : k0 < k + 1) :
    g ∈ gncGrUpTo gL k :=
  List.mem_flatMap.2 ⟨k0, List.mem_range.2 hk, hg⟩

/-- **Every formula is listed from some stage on.** -/
theorem gncFmL_cover (hgL : ∀ g, ∃ k, g ∈ gL k) :
    ∀ φ : GnsFm G, ∃ k, ∀ j, k ≤ j → φ ∈ gncFmL gL j := by
  intro φ
  induction φ with
  | var i =>
    refine ⟨i + 1, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact gncFmL_var (by omega)
  | top =>
    refine ⟨1, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact gncFmL_top
  | bot =>
    refine ⟨1, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact gncFmL_bot
  | imp φ ψ ih1 ih2 =>
    obtain ⟨k1, h1⟩ := ih1
    obtain ⟨k2, h2⟩ := ih2
    refine ⟨k1 + k2 + 1, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact gncFmL_imp (h1 j (by omega)) (h2 j (by omega))
  | cnj φ ψ ih1 ih2 =>
    obtain ⟨k1, h1⟩ := ih1
    obtain ⟨k2, h2⟩ := ih2
    refine ⟨k1 + k2 + 1, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact gncFmL_cnj (h1 j (by omega)) (h2 j (by omega))
  | box g φ ih =>
    obtain ⟨k1, h1⟩ := ih
    obtain ⟨k0, h0⟩ := hgL g
    refine ⟨k1 + k0 + 1, fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact gncFmL_box (gncGrUpTo_mem h0 (by omega)) (h1 j (by omega))

theorem gncFmL_cover' (hgL : ∀ g, ∃ k, g ∈ gL k) (φ : GnsFm G) : ∃ k, φ ∈ gncFmL gL k :=
  let ⟨k, h⟩ := gncFmL_cover hgL φ
  ⟨k, h k (Nat.le_refl k)⟩

end GncEnum

/-! ## Completeness -/

/-- **Completeness of the graded logic with graded 4 axioms**, for every
countable set of grades: a formula is a theorem iff it is valid in every budget
frame satisfying the frame condition of each graded 4 axiom. -/
theorem gncPf_complete {G : Type} (Gr : GnsGr G) (n : G) (S4 : G → G → G → Prop)
    (gL : Nat → List G) (hgL : ∀ g, ∃ k, g ∈ gL k) (φ : GnsFm G) :
    GncPf Gr n S4 φ ↔ ∀ (W : Type) (F : GnsFrame G W), F.Budget Gr n →
      (∀ a b c, S4 a b c → GncFour F a b c) → gnsValid F φ :=
  ⟨fun h _ _ hF h4 => gncPf_sound h hF h4,
    fun h => gncPf_complete_of (gncFmL gL) (gncFmL_cover' hgL) h⟩

/-- **Completeness of `GnsPf` for budget frames**, for every countable set of
grades. -/
theorem gncGnsPf_complete {G : Type} (Gr : GnsGr G) (n : G) (gL : Nat → List G)
    (hgL : ∀ g, ∃ k, g ∈ gL k) (φ : GnsFm G) :
    GnsPf Gr n φ ↔ ∀ (W : Type) (F : GnsFrame G W), F.Budget Gr n → gnsValid F φ :=
  ⟨fun h _ _ hF => gnsPf_sound h hF,
    fun h => gncToGnsPf ((gncPf_complete Gr n (fun _ _ _ => False) gL hgL φ).2
      fun W F hF _ => h W F hF)⟩

/-- **Completeness for budgets in `ℕ`**, for every preordered monoid structure
on `ℕ` (in particular `gnsNatGr`). -/
theorem gncGnsPf_complete_nat (Gr : GnsGr Nat) (n : Nat) (φ : GnsFm Nat) :
    GnsPf Gr n φ ↔ ∀ (W : Type) (F : GnsFrame Nat W), F.Budget Gr n → gnsValid F φ :=
  gncGnsPf_complete Gr n (fun k => [k]) (fun g => ⟨g, List.mem_singleton.2 rfl⟩) φ

end Gat
end TreeCalculus

/-
# Knowing on a budget: several agents, everyone knows, and common knowledge, in graded frames

The graded neighbourhood frames of `GatGradedNbhd` have one agent. Here each
agent `i` has its own graded frame, `F i`, and the language has a knowledge box
`K_i^g` for every agent and grade, an "everyone knows" operator `E_ρ` at a
budget profile `ρ : I → G` (agent `i` at grade `ρ i`), and budgeted common
knowledge `C_σ` at a schedule `σ : ℕ → I → G` (the `j`-th level of nesting at
profile `σ j`). This is the abstract half of the item; the computational
instance, in which an agent knows a sentence when its checker accepts a proof of
it within the budget, is `GatBudgetKnowComp`, and the comparison of the two is
`GatBudgetKnowFix`.

**Semantics.** `w ⊨ K_i^g φ` iff the truth set of `φ` is in `ν^i_g(w)`;
`w ⊨ E_ρ φ` iff `w ⊨ K_i^{ρ i} φ` for every agent `i`. The iterate `E_σ^n` uses
the profile `σ 0` outermost and `σ (n−1)` innermost:
`E_σ^0 X = X` and `E_σ^{n+1} X = E_{σ 0} (E_{σ↑}^n X)` with `σ↑ j = σ (j+1)`
(`gbwIt`). Common knowledge is the iterate view: `w ⊨ C_σ φ` iff
`w ⊨ E_σ^{n+1} φ` for every `n` (`gbwCK`). With a constant schedule this is
`E_g φ ∧ E_g E_g φ ∧ …` at one grade; a growing schedule lets every level have
its own budget.

**The logic** `GbwPf Gr n`: propositional axioms and modus ponens; for each
agent the graded axioms of `GnsPf` (RM, Mono, T, N at grade `n`, graded C);
`E`-elimination `E_ρ φ → K_i^{ρ i} φ` and the rule `E`-introduction (from
`ψ → K_i^{ρ i} φ` for every `i`, infer `ψ → E_ρ φ`); `C`-elimination
`C_σ φ → E_σ^{m+1} φ` for every `m`; and the induction rule (from `ψ → φ` and
`ψ → E_{σ j} ψ` for every `j`, infer `ψ → C_σ φ`). The two rules with a premise
for every agent and every level are infinitary, which is harmless for a
soundness proof. Then (`gbwPf_sound`):

  `GbwPf Gr n φ → (∀ i, (F i).Budget Gr n) → gbwValid F φ`.

The induction rule is sound because neighbourhoods are upward closed: a
self-evident set (`Y ⊆ E_{σ j} Y` for every level `j`) inside `X` is inside
every iterate (`gbwIt_of_selfEv`). This is Barwise's "fixed point gives the
iterates" direction, and it holds in every frame with M. The computational
instance does not satisfy it (`GatBudgetKnowFix`): there knowledge is of
sentences, not of truth sets, and the fixed point is reached at a finite
budget while the iterates are not.

**Grade arithmetic for `E`**, derived in the logic: `E` is monotone in the
profile (`GbwPf.evMono`), and everyone's conjunction law adds profiles
pointwise (`GbwPf.evConj`): `E_ρ φ ∧ E_{ρ'} ψ → E_{ρ ⊕ ρ'} (φ ∧ ψ)`.

**Extensionality.** In every frame, knowledge depends only on truth sets: if
`φ` and `ψ` have the same truth set, `K_i^g φ` and `K_i^g ψ` do (`gbwRE`). This
is the property the computational instance lacks (`gbwNotRE`, in `GatBudgetKnowComp`),
and it is why the frames, unlike the checker, are logically omniscient about
equivalents.

**Related work.** Common knowledge as iterate and as fixed point: Lewis
(1969), Barwise ("Three views of common knowledge", TARK 1988), Halpern and
Moses (JACM 1990), Fagin, Halpern, Moses and Vardi (1995), where the standard
logic has the fixed-point axiom and the induction rule; explicit common
knowledge as an arbitrary fixed point: Artemov ("Justified common knowledge",
TCS 2006), Bucheli, Kuznets and Studer (JANCL 2011). Budget-indexed knowledge
with stipulated costs: Balbiani et al. (Stratified Evidence Logics, IJCAI
2019), Naumov and Tao (AAMAS 2015). Here the grades are those of graded
neighbourhood frames, and in the computational instances they are read off a
checker.

**A computational instance with different agents.** Agent `i` may only use the
tests in a class `T i` of trees closed under round 10's conjunction tree
`gnsAndT`; `X ∈ ν^i_r(w)` iff some test of `T i` accepts `w` within `r` steps and
accepts only members of `X` (`gbwNuT`). Shifted by 7, each is a budget frame
(`gbwNuT_budget`), so the logic is sound for every family of test classes
(`gbwNu_sound`). With `T i` = all trees this is round 10's `gnsNu`.

* `GbwFm`, `gbwE`, `gbwIt`, `gbwCK`, `gbwSat`, `gbwValid`, `gbwEvIt`, **`gbwSat_evIt`**
* `GbwPf`, `GbwPf.nec`, `GbwPf.trans`, `GbwPf.pair`
* **`gbwIt_of_selfEv`**           **a self-evident `Y ⊆ X` lies inside every iterate `E_σ^n X`**
* **`gbwPf_sound`**               **`GbwPf Gr n φ → (∀ i, (F i).Budget Gr n) → gbwValid F φ`**
* **`GbwPf.evConj`**              `⊢ E_ρ φ ∧ E_{ρ'} ψ → E_{ρ ⊕ ρ'} (φ ∧ ψ)`; `GbwPf.evMono`,
                                  `GbwPf.evT`, `GbwPf.ckE0`
* `gbwE_conj`, **`gbwRE`**        the same law in frames; extensionality of knowledge
* `gbwNuT`, `GbwTestsClosed`, **`gbwNuT_budget`**, **`gbwNu_sound`**   agents restricted to test classes

Not proved here. Completeness of `GbwPf` is not proved (the one-agent graded
logic is complete for countable grades, `GatGradedNbhdComp`; the multi-agent
logic with `E` and `C` is not treated). The fixed-point axiom
`C_σ φ → E_{σ 0} (φ ∧ C_{σ↑} φ)` is not in the logic and is not claimed valid:
it needs `E` to commute with the intersection of all levels, which
neighbourhood frames do not give; whether it fails in some budget frame is not
shown here. The induction rule has a premise for every level; a finitary
version (one premise with a constant schedule) is an instance. No
correspondence results (frame condition iff axiom) are proved for `E` and `C`,
which are defined from the agents' frames. The test-class instance is given
for its soundness only; no separation between agents with different classes is
proved.
-/
import TreeCalculus.GatGradedNbhdTree

namespace TreeCalculus
namespace Gat

/-! ## Formulas and semantics -/

/-- Formulas with a knowledge box for every agent and grade, "everyone knows"
at a profile, and common knowledge at a schedule. -/
inductive GbwFm (G I : Type) where
  | var : Nat → GbwFm G I
  | top : GbwFm G I
  | bot : GbwFm G I
  | imp : GbwFm G I → GbwFm G I → GbwFm G I
  | cnj : GbwFm G I → GbwFm G I → GbwFm G I
  | kn : I → G → GbwFm G I → GbwFm G I
  | ev : (I → G) → GbwFm G I → GbwFm G I
  | ck : (Nat → I → G) → GbwFm G I → GbwFm G I

section Sem

variable {G I W : Type}

/-- **Everyone knows** at the profile `ρ`: each agent `i` at grade `ρ i`. -/
def gbwE (F : I → GnsFrame G W) (ρ : I → G) (X : W → Prop) : W → Prop :=
  fun w => ∀ i, (F i).nb (ρ i) w X

/-- **The iterate** `E_σ^n`: the profile `σ 0` outermost. -/
def gbwIt (F : I → GnsFrame G W) : (Nat → I → G) → Nat → (W → Prop) → (W → Prop)
  | _, 0, X => X
  | σ, n + 1, X => gbwE F (σ 0) (gbwIt F (fun j => σ (j + 1)) n X)

/-- **Budgeted common knowledge** at the schedule `σ`: every iterate. -/
def gbwCK (F : I → GnsFrame G W) (σ : Nat → I → G) (X : W → Prop) : W → Prop :=
  fun w => ∀ n, gbwIt F σ (n + 1) X w

/-- **Truth** at `w` in the multi-agent frame `F` under the valuation `V`. -/
def gbwSat (F : I → GnsFrame G W) (V : Nat → W → Prop) : GbwFm G I → W → Prop
  | .var i, w => V i w
  | .top, _ => True
  | .bot, _ => False
  | .imp φ ψ, w => gbwSat F V φ w → gbwSat F V ψ w
  | .cnj φ ψ, w => gbwSat F V φ w ∧ gbwSat F V ψ w
  | .kn i g φ, w => (F i).nb g w (fun v => gbwSat F V φ v)
  | .ev ρ φ, w => gbwE F ρ (fun v => gbwSat F V φ v) w
  | .ck σ φ, w => gbwCK F σ (fun v => gbwSat F V φ v) w

/-- Validity: true at every world under every valuation. -/
def gbwValid (F : I → GnsFrame G W) (φ : GbwFm G I) : Prop :=
  ∀ (V : Nat → W → Prop) (w : W), gbwSat F V φ w

/-- The iterate as a formula. -/
def gbwEvIt : (Nat → I → G) → Nat → GbwFm G I → GbwFm G I
  | _, 0, φ => φ
  | σ, n + 1, φ => .ev (σ 0) (gbwEvIt (fun j => σ (j + 1)) n φ)

/-- The formula iterate means the semantic iterate. -/
theorem gbwSat_evIt (F : I → GnsFrame G W) (V : Nat → W → Prop) :
    ∀ (n : Nat) (σ : Nat → I → G) (φ : GbwFm G I),
      (fun v => gbwSat F V (gbwEvIt σ n φ) v) = gbwIt F σ n (fun v => gbwSat F V φ v)
  | 0, _, _ => rfl
  | n + 1, σ, φ => by
    funext w
    show gbwE F (σ 0) (fun v => gbwSat F V (gbwEvIt (fun j => σ (j + 1)) n φ) v) w
      = gbwE F (σ 0) (gbwIt F (fun j => σ (j + 1)) n (fun v => gbwSat F V φ v)) w
    rw [gbwSat_evIt F V n (fun j => σ (j + 1)) φ]

/-- **A self-evident set inside `X` lies inside every iterate**: if `Y ⊆ X` and
`Y ⊆ E_{σ j} Y` for every level `j`, then `Y ⊆ E_σ^n X` for every `n`. Only
upward closure (M) is used. -/
theorem gbwIt_of_selfEv {F : I → GnsFrame G W} (hU : ∀ i, (F i).Up) {X Y : W → Prop}
    (hYX : ∀ w, Y w → X w) :
    ∀ (n : Nat) (σ : Nat → I → G), (∀ j w, Y w → gbwE F (σ j) Y w) →
      ∀ w, Y w → gbwIt F σ n X w
  | 0, _, _, w, hw => hYX w hw
  | n + 1, σ, hσ, w, hw => by
    show ∀ i, (F i).nb (σ 0 i) w (gbwIt F (fun j => σ (j + 1)) n X)
    intro i
    exact hU i (fun v hv => gbwIt_of_selfEv hU hYX n (fun j => σ (j + 1))
      (fun j => hσ (j + 1)) v hv) (hσ 0 w hw i)

/-- Everyone's conjunction law, in frames: profiles add pointwise. -/
theorem gbwE_conj (Gr : GnsGr G) {F : I → GnsFrame G W} (hC : ∀ i, (F i).Conj Gr)
    {ρ ρ' : I → G} {X Y : W → Prop} {w : W} (hX : gbwE F ρ X w) (hY : gbwE F ρ' Y w) :
    gbwE F (fun i => Gr.op (ρ i) (ρ' i)) (fun v => X v ∧ Y v) w :=
  fun i => hC i (hX i) (hY i)

/-- **Extensionality**: in a frame, knowledge depends only on the truth set. -/
theorem gbwRE (F : I → GnsFrame G W) (V : Nat → W → Prop) {φ ψ : GbwFm G I}
    (h : ∀ v, gbwSat F V φ v ↔ gbwSat F V ψ v) (i : I) (g : G) (w : W) :
    gbwSat F V (.kn i g φ) w ↔ gbwSat F V (.kn i g ψ) w := by
  have e : (fun v => gbwSat F V φ v) = (fun v => gbwSat F V ψ v) :=
    funext fun v => propext (h v)
  show (F i).nb g w (fun v => gbwSat F V φ v) ↔ (F i).nb g w (fun v => gbwSat F V ψ v)
  rw [e]

end Sem

/-! ## The logic -/

/-- **The multi-agent graded logic**, with N at grade `n` for every agent. -/
inductive GbwPf {G I : Type} (Gr : GnsGr G) (n : G) : GbwFm G I → Prop where
  | ak (φ ψ : GbwFm G I) : GbwPf Gr n (.imp φ (.imp ψ φ))
  | as (φ ψ χ : GbwFm G I) :
      GbwPf Gr n (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | dne (φ : GbwFm G I) : GbwPf Gr n (.imp (.imp (.imp φ .bot) .bot) φ)
  | top : GbwPf Gr n .top
  | cnjI (φ ψ : GbwFm G I) : GbwPf Gr n (.imp φ (.imp ψ (.cnj φ ψ)))
  | cnjL (φ ψ : GbwFm G I) : GbwPf Gr n (.imp (.cnj φ ψ) φ)
  | cnjR (φ ψ : GbwFm G I) : GbwPf Gr n (.imp (.cnj φ ψ) ψ)
  | mp {φ ψ : GbwFm G I} : GbwPf Gr n (.imp φ ψ) → GbwPf Gr n φ → GbwPf Gr n ψ
  | rm (i : I) (g : G) {φ ψ : GbwFm G I} :
      GbwPf Gr n (.imp φ ψ) → GbwPf Gr n (.imp (.kn i g φ) (.kn i g ψ))
  | mono (i : I) {a b : G} (φ : GbwFm G I) : Gr.le a b →
      GbwPf Gr n (.imp (.kn i a φ) (.kn i b φ))
  | tax (i : I) (g : G) (φ : GbwFm G I) : GbwPf Gr n (.imp (.kn i g φ) φ)
  | nax (i : I) : GbwPf Gr n (.kn i n .top)
  | cax (i : I) (a b : G) (φ ψ : GbwFm G I) :
      GbwPf Gr n (.imp (.cnj (.kn i a φ) (.kn i b ψ)) (.kn i (Gr.op a b) (.cnj φ ψ)))
  | evE (ρ : I → G) (i : I) (φ : GbwFm G I) : GbwPf Gr n (.imp (.ev ρ φ) (.kn i (ρ i) φ))
  | evI (ρ : I → G) {ψ φ : GbwFm G I} :
      (∀ i, GbwPf Gr n (.imp ψ (.kn i (ρ i) φ))) → GbwPf Gr n (.imp ψ (.ev ρ φ))
  | ckE (σ : Nat → I → G) (m : Nat) (φ : GbwFm G I) :
      GbwPf Gr n (.imp (.ck σ φ) (gbwEvIt σ (m + 1) φ))
  | ckI (σ : Nat → I → G) {ψ φ : GbwFm G I} : GbwPf Gr n (.imp ψ φ) →
      (∀ j, GbwPf Gr n (.imp ψ (.ev (σ j) ψ))) → GbwPf Gr n (.imp ψ (.ck σ φ))

namespace GbwPf

variable {G I : Type} {Gr : GnsGr G} {n : G}

/-- Necessitation for agent `i` at grade `n`. -/
theorem nec (i : I) {φ : GbwFm G I} (h : GbwPf Gr n φ) : GbwPf Gr n (.kn i n φ) :=
  .mp (.rm i n (.mp (.ak φ .top) h)) (.nax i)

/-- Chaining implications. -/
theorem trans {A B C : GbwFm G I} (h1 : GbwPf Gr n (.imp A B)) (h2 : GbwPf Gr n (.imp B C)) :
    GbwPf Gr n (.imp A C) :=
  .mp (.mp (.as A B C) (.mp (.ak (.imp B C) A) h2)) h1

/-- Pairing two consequences. -/
theorem pair {A B C : GbwFm G I} (h1 : GbwPf Gr n (.imp A B)) (h2 : GbwPf Gr n (.imp A C)) :
    GbwPf Gr n (.imp A (.cnj B C)) :=
  .mp (.mp (.as A C (.cnj B C)) (trans h1 (.cnjI B C))) h2

/-- **Everyone's conjunction law**: `E_ρ φ ∧ E_{ρ'} ψ → E_{ρ ⊕ ρ'} (φ ∧ ψ)`. -/
theorem evConj (ρ ρ' : I → G) (φ ψ : GbwFm G I) :
    GbwPf Gr n (.imp (.cnj (.ev ρ φ) (.ev ρ' ψ))
      (.ev (fun i => Gr.op (ρ i) (ρ' i)) (.cnj φ ψ))) :=
  .evI _ fun i => trans
    (pair (trans (.cnjL _ _) (.evE ρ i φ)) (trans (.cnjR _ _) (.evE ρ' i ψ)))
    (.cax i (ρ i) (ρ' i) φ ψ)

/-- `E` is monotone in the profile. -/
theorem evMono {ρ ρ' : I → G} (h : ∀ i, Gr.le (ρ i) (ρ' i)) (φ : GbwFm G I) :
    GbwPf Gr n (.imp (.ev ρ φ) (.ev ρ' φ)) :=
  .evI _ fun i => trans (.evE ρ i φ) (.mono i φ (h i))

/-- With at least one agent, what everyone knows is true. -/
theorem evT (i₀ : I) (ρ : I → G) (φ : GbwFm G I) : GbwPf Gr n (.imp (.ev ρ φ) φ) :=
  trans (.evE ρ i₀ φ) (.tax i₀ (ρ i₀) φ)

/-- Common knowledge gives the first level. -/
theorem ckE0 (σ : Nat → I → G) (φ : GbwFm G I) : GbwPf Gr n (.imp (.ck σ φ) (.ev (σ 0) φ)) :=
  .ckE σ 0 φ

end GbwPf

/-- **Soundness**: every theorem of the multi-agent logic is valid in every
family of budget frames. -/
theorem gbwPf_sound {G I : Type} {Gr : GnsGr G} {n : G} {φ : GbwFm G I} (h : GbwPf Gr n φ)
    {W : Type} {F : I → GnsFrame G W} (hF : ∀ i, (F i).Budget Gr n) : gbwValid F φ := by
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
  | rm i g _ ih => intro w h1; exact (hF i).up (fun v hv => ih v hv) h1
  | mono i φ hab => intro w h1; exact (hF i).mono hab h1
  | tax i g φ => intro w h1; exact (hF i).refl h1
  | nax i => intro w; exact (hF i).top w
  | cax i a b φ ψ => intro w h1; exact (hF i).conj (And.left h1) (And.right h1)
  | evE ρ i φ => intro w h1; exact h1 i
  | evI ρ _ ih => intro w h1 i; exact ih i w h1
  | ckE σ m φ =>
    intro w h1
    rw [show gbwSat F V (gbwEvIt σ (m + 1) φ) w
        = gbwIt F σ (m + 1) (fun v => gbwSat F V φ v) w
      from congrFun (gbwSat_evIt F V (m + 1) σ φ) w]
    exact h1 m
  | ckI σ _ _ ih1 ih2 =>
    intro w hw m
    exact gbwIt_of_selfEv (fun i => (hF i).up) ih1 (m + 1) σ ih2 w hw

/-! ## Agents restricted to test classes -/

/-- Agent's neighbourhoods when only the tests in `T` may be used. -/
def gbwNuT (T : Tree → Prop) : GnsFrame Nat Tree :=
  ⟨fun r w X => ∃ p, T p ∧ gnsAccIn p r w ∧ gnsSoundFor p X⟩

/-- A test class closed under round 10's conjunction tree. -/
def GbwTestsClosed (T : Tree → Prop) : Prop := ∀ p q, T p → T q → T (gnsAndT p q)

theorem gbwNuT_up (T : Tree → Prop) : (gbwNuT T).Up := by
  intro g w X Y hXY h
  obtain ⟨p, hT, hp, hs⟩ := h
  exact ⟨p, hT, hp, fun v hv => hXY v (hs v hv)⟩

theorem gbwNuT_refl (T : Tree → Prop) : (gbwNuT T).Refl := by
  intro g w X h
  obtain ⟨p, -, ⟨m, -, hp⟩, hs⟩ := h
  exact hs w hp.eval

theorem gbwNuT_conj {T : Tree → Prop} (hT : GbwTestsClosed T) : (gbwNuT T).ConjOff 7 := by
  intro r s w X Y hX hY
  obtain ⟨p, tp, ⟨m1, hm1, h1⟩, hp⟩ := hX
  obtain ⟨q, tq, ⟨m2, hm2, h2⟩, hq⟩ := hY
  exact ⟨gnsAndT p q, hT p q tp tq, ⟨m1 + m2 + 7, by omega, gnsAndT_run h1 h2⟩,
    gnsAndT_sound hp hq⟩

/-- **Each test class closed under conjunction gives a budget frame**, after
the shift by 7. -/
theorem gbwNuT_budget {T : Tree → Prop} (hT : GbwTestsClosed T) :
    (gnsShift (gbwNuT T) 7).Budget gnsNatGr 0 :=
  gnsShift_budget (gbwNuT_up T) (gbwNuT_refl T) (gbwNuT_conj hT)

/-- **Soundness for agents with their own test classes.** -/
theorem gbwNu_sound {I : Type} {T : I → Tree → Prop} (hT : ∀ i, GbwTestsClosed (T i))
    {φ : GbwFm Nat I} (h : GbwPf gnsNatGr 0 φ) :
    gbwValid (fun i => gnsShift (gbwNuT (T i)) 7) φ :=
  gbwPf_sound h fun i => gbwNuT_budget (hT i)

end Gat
end TreeCalculus

/-
# Reflection one grade down: budgeted provability and reflective extensions

The runnable checker `gxCheckT` (`GatRun`) decides derivations of every GAT,
and its runs have an exact cost (`EvalC`, the number of rule applications,
computed by the machine `fxRun`). This module asks what a theory gains by
trusting that checker on runs that have *finished within a budget*, and
proves that the trust is sound: it changes neither the models nor the
derivable judgements, only which judgements are axioms.

**Budgeted provability.** `glProv P k J` says that some derivation `d` of `J`
in `P` is accepted by `gxCheckT` within `k` steps: `EvalC gxCheckT
(gtEnc P J d) tt m` for some `m ≤ k`. It is decided, derivation by
derivation, by running the machine with fuel `3k + 1` (`glCheckK`,
`glCheckK_iff`). It is monotone in `k`, sound for derivability, and every
derivable judgement is provable at some budget (`derivable_iff_glProv`). The
budget is a real restriction: `⊢ [] tele` in the theory of monoids is
provable within `k` steps exactly when `k ≥ 3659` (`glProv_teleNil_iff`,
from the kernel's run of the tree in `GatRun`), so at budget 3658 a derivable
judgement is not provable.

**Reflective extensions.** `glRefl P k C` extends `P` by axioms: for each
candidate `(J, ds)` in the list `C`, where `J` is a term or sort equation, it
adopts `J` as an axiom when the budgeted run accepts, within `k` steps, `J`
itself and the well-formedness conditions of the new declaration (its
context, its sorts, the typing of its two sides; `glObl`), the derivations
being `ds`. The adoption is decided by running the tree (`glCheckK`), so
`glRefl` is computable. What is trusted is a verdict that has been reached
within budget, never a claim that a run will succeed: this is the
partial-correctness reading of `GradedLob`'s box `GBox`.

Every adopted declaration is *justified* by `P` (`glJustified`): it is well
formed over `P` and its equation is derivable in `P`. For any extension
`P ++ E` by justified declarations:

* the models are the same (`glExt_isModel_iff`): a model of `P` satisfies the
  new axioms by soundness (`Model.sound`), and a model of `P ++ E` restricts
  to `P`;
* the derivable judgements are the same (`glExt_derivable_iff`): an instance
  of a new axiom at a substitution `σ` is replaced by the derivation of its
  equation in `P`, substituted along `σ` (`gm_subst_derivable`);
* `P ++ E` is well formed when `P` is (`glExt_WF`), the inclusion
  `P → P ++ E` is a well-formed morphism (`gmIncl_WF`), and so is the identity
  of `P ++ E` read as a morphism back to `P` (`glExt_retract_WF`): the
  extension is a retract of `P`, and models move both ways.

**The tower.** `glTower P ks Cs` iterates: level `n + 1` is the reflective
extension of level `n` at budget `ks n` with candidates `Cs n`. Level `n + 1`
trusts the checker on level `n`'s finished runs, one grade down. Every level
is well formed, has the models of `P` and the derivable judgements of `P`
(`glTower_isModel_iff`, `glTower_derivable_iff`), and any two levels `m ≤ n`
are related by an inclusion and a retraction, both well-formed morphisms
(`glTower_incl_WF`, `glTower_retract_WF`). Everything here is metatheory: the
budget, the adoption and the tower are Lean definitions about trees; the only
tree is the checker.

* `glAcc`, **`glProv`**, `glAcc.mono`, `glProv.mono`
                                  **`glProv P k J := ∃ d, ∃ m ≤ k, EvalC gxCheckT (gtEnc P J d) tt m`**
* `glVerdictK`, **`glRunK`**, **`glRunK_iff`**, `glCheckK`, `glCheckK_iff`, `glProv_iff_check`,
  `glProv_iff_run`                the budgeted verdict, computed by running `fxRun` with fuel `3k + 1`
* **`glProv_sound`**, `glProv_complete`, **`derivable_iff_glProv`**
                                  **`Derivable P J ↔ ∃ k, glProv P k J`**
* `glProv_holds`                  semantic reflection at every budget: a judgement provable within
                                  `k` holds in every model
* `gl_teleNil_only`, **`glProv_teleNil_iff`**, `glProv_strict`
                                  **`glProv Mon.pres k (⊢ [] tele) ↔ 3659 ≤ k`**
* `glAxOf`, `glObl`, `glAccAll`, `glAdopt`, `glReflAx`, **`glRefl`**   the reflective extension
* `glJustified`, `glAdopt_justified`, **`glReflAx_justified`**   adopted axioms are justified by `P`
* **`glExt_isModel`**, `glExt_restrict`, **`glExt_isModel_iff`**   the same models
* **`glExt_conservative`**, **`glExt_derivable_iff`**   the same derivable judgements
* `glDeclWF_append`, **`glExt_WF`**, `glExt_incl_WF`, **`glExt_retract_WF`**
                                  well formed; inclusion and retraction are well-formed morphisms
* `glRefl_isModel_iff`, `glRefl_derivable_iff`, `glRefl_WF`, `glRefl_incl_WF`, `glRefl_retract_WF`
* `glProv_all`, `glAccAll_complete`, **`glRefl_adopts`**   every equation whose conditions are
                                  derivable is adopted at some budget, with some certificates
* **`glTower`**, `glTower_WF`, **`glTower_isModel_iff`**, **`glTower_derivable_iff`**,
  `glTower_prefix`, **`glTower_incl_WF`**, **`glTower_retract_WF`**, `glTower_holds`

Not proved here. Any lower bound on the cost of `gxCheckT` beyond the
kernel-checked example; `GatCost` proves one, in the height of the derivation,
and with it that for every budget `k` some derivable judgement is not
provable within `k` (`gcBudget_incomplete`). Whether adopting an axiom
shortens derivations, and by how much (a speed-up in the sense of Pudlák or
Critch): the reflected axiom is derived by one axiom node and an argument
list, but the cost of checking that, and the cost of the derivation it
replaces, are not compared. Reflection of typing judgements (a GAT has no
declaration that adds a typing as an axiom; only equations are adopted).
The self-referential versions, where the checker trusts itself, are in
`GatReflLob`; a GAT whose operations speak about codes and verdicts, with the
reflection rule stated inside, is in `GatReflCode`.
-/
import TreeCalculus.GatRun
import TreeCalculus.GatMorphPresup

namespace TreeCalculus
namespace Gat
open Examples

universe u

/-! ## Budgeted provability -/

/-- **The runnable checker accepts `a` within `k` steps** of `EvalC`. -/
def glAcc (k : Nat) (a : Tree) : Prop := ∃ m, m ≤ k ∧ Tree.EvalC gxCheckT a Tree.tt m

/-- **Budgeted provability**: some derivation of `J` in `P` is accepted by the
runnable checker within `k` steps. -/
def glProv (P : Pres) (k : Nat) (J : Judgement) : Prop := ∃ d, glAcc k (gtEnc P J d)

theorem glAcc.mono {k k' : Nat} {a : Tree} (h : glAcc k a) (hk : k ≤ k') : glAcc k' a :=
  let ⟨m, hm, hc⟩ := h
  ⟨m, Nat.le_trans hm hk, hc⟩

theorem glProv.mono {P : Pres} {k k' : Nat} {J : Judgement} (h : glProv P k J) (hk : k ≤ k') :
    glProv P k' J :=
  let ⟨d, hd⟩ := h
  ⟨d, hd.mono hk⟩

/-- The verdict of a run within budget `k`: `true` when the machine answered
`tt` after at most `k` rule applications. -/
def glVerdictK (k : Nat) : Option (Tree × Nat) → Bool
  | some (.stem .leaf, m) => decide (m ≤ k)
  | _ => false

theorem glVerdictK_true {k : Nat} : ∀ {o : Option (Tree × Nat)}, glVerdictK k o = true →
    ∃ m, m ≤ k ∧ o = some (Tree.tt, m)
  | some (.stem .leaf, m), h => ⟨m, of_decide_eq_true h, rfl⟩
  | none, h => by simp [glVerdictK] at h
  | some (.leaf, _), h => by simp [glVerdictK] at h
  | some (.stem (.stem _), _), h => by simp [glVerdictK] at h
  | some (.stem (.fork _ _), _), h => by simp [glVerdictK] at h
  | some (.fork _ _, _), h => by simp [glVerdictK] at h

theorem glVerdictK_tt {k m : Nat} : glVerdictK k (some (Tree.tt, m)) = decide (m ≤ k) := rfl

/-- **The budgeted verdict on any tree, computed by running the checker
tree**: the machine `fxRun` with fuel `3k + 1` (enough for every run of cost
at most `k`, `fxRun_complete`). -/
def glRunK (k : Nat) (a : Tree) : Bool := glVerdictK k (Tree.fxRun (3 * k + 1) gxCheckT a)

/-- **The budgeted run decides acceptance within budget**, on every tree. -/
theorem glRunK_iff {k : Nat} {a : Tree} : glRunK k a = true ↔ glAcc k a := by
  constructor
  · intro h
    obtain ⟨m, hm, hr⟩ := glVerdictK_true h
    exact ⟨m, hm, Tree.fxRun_sound hr⟩
  · rintro ⟨m, hm, hc⟩
    have hr := Tree.fxRun_complete hc (n := 3 * k + 1) (by omega)
    unfold glRunK
    rw [hr, glVerdictK_tt]
    exact decide_eq_true hm

/-- **The budgeted check** of a derivation. -/
def glCheckK (P : Pres) (k : Nat) (J : Judgement) (d : Deriv) : Bool := glRunK k (gtEnc P J d)

theorem glCheckK_iff {P : Pres} {k : Nat} {J : Judgement} {d : Deriv} :
    glCheckK P k J d = true ↔ glAcc k (gtEnc P J d) :=
  glRunK_iff

theorem glProv_iff_check {P : Pres} {k : Nat} {J : Judgement} :
    glProv P k J ↔ ∃ d, glCheckK P k J d = true :=
  ⟨fun ⟨d, h⟩ => ⟨d, glCheckK_iff.2 h⟩, fun ⟨d, h⟩ => ⟨d, glCheckK_iff.1 h⟩⟩

/-- Budgeted provability in terms of the machine. -/
theorem glProv_iff_run {P : Pres} {k : Nat} {J : Judgement} :
    glProv P k J ↔ ∃ d m, m ≤ k ∧
      Tree.fxRun (3 * k + 1) gxCheckT (gtEnc P J d) = some (Tree.tt, m) := by
  constructor
  · rintro ⟨d, m, hm, hc⟩
    exact ⟨d, m, hm, Tree.fxRun_complete hc (by omega)⟩
  · rintro ⟨d, m, hm, hr⟩
    exact ⟨d, m, hm, Tree.fxRun_sound hr⟩

/-- **Budgeted provability is sound**: what the checker accepts within any
budget is derivable. -/
theorem glProv_sound {P : Pres} {k : Nat} {J : Judgement} (h : glProv P k J) : Derivable P J :=
  let ⟨_, _, _, hc⟩ := h
  gxCheckT_sound hc.eval

/-- Every derivable judgement is provable at some budget. -/
theorem glProv_complete {P : Pres} {J : Judgement} (h : Derivable P J) : ∃ k, glProv P k J := by
  obtain ⟨d, hd⟩ := gxCheckT_complete h
  obtain ⟨m, hm⟩ := hd.cost
  exact ⟨m, d, m, Nat.le_refl _, hm⟩

/-- **Derivability is provability at some budget.** -/
theorem derivable_iff_glProv {P : Pres} {J : Judgement} : Derivable P J ↔ ∃ k, glProv P k J :=
  ⟨glProv_complete, fun ⟨_, h⟩ => glProv_sound h⟩

/-- **Semantic reflection, at every budget**: a judgement accepted within `k`
steps holds in every model of a well-formed presentation. -/
theorem glProv_holds {V : Type u} [Inhabited V] {P : Pres} {k : Nat} {J : Judgement}
    {M : Model V} (hP : P.WF) (hM : M.IsModel P) (h : glProv P k J) : M.Holds J :=
  Model.sound_of_WF hP hM (glProv_sound h)

/-! ### The budget is a real restriction -/

/-- The only accepted derivation of an empty telescope is `teleNil`. -/
theorem gl_teleNil_only {P : Pres} {Γ : Ctx} {d : Deriv} (h : check P (.tele Γ []) d = true) :
    d = .teleNil := by
  cases d <;> simp [check] at h ⊢

/-- **`⊢ [] tele` in the theory of monoids is provable within `k` steps
exactly when `k ≥ 3659`**: its only accepted derivation costs exactly 3,659
steps (the kernel's run of the tree, `gxCheckT_teleNil_cost`). -/
theorem glProv_teleNil_iff (k : Nat) : glProv Mon.pres k (.tele [] []) ↔ 3659 ≤ k := by
  constructor
  · rintro ⟨d, m, hm, hc⟩
    have hd : check Mon.pres (.tele [] []) d = true := gxCheckT_tt.1 hc.eval
    have e := gl_teleNil_only hd
    subst e
    have := (hc.det gxCheckT_teleNil_cost).2
    omega
  · intro hk
    exact ⟨.teleNil, 3659, hk, gxCheckT_teleNil_cost⟩

/-- Below its cost, a derivable judgement is not provable. -/
theorem glProv_strict :
    Derivable Mon.pres (.tele [] []) ∧ ¬ glProv Mon.pres 3658 (.tele [] []) :=
  ⟨.teleNil, fun h => absurd ((glProv_teleNil_iff 3658).1 h) (by decide)⟩

/-! ## Reflective extensions -/

/-- The declaration that adopts an equation as an axiom; other judgements are
not adopted (a GAT has no declaration form for them). -/
def glAxOf : Judgement → Option Decl
  | .tmEq Γ t u A => some (.ax Γ t u A)
  | .sortEq Γ A B => some (.sortAx Γ A B)
  | _ => none

/-- What a candidate must be accepted on: the well-formedness conditions of
its declaration (`Decl.WF`), then the equation itself. -/
def glObl : Judgement → List Judgement
  | .tmEq Γ t u A => [.ctx Γ, .sort Γ A, .tm Γ t A, .tm Γ u A, .tmEq Γ t u A]
  | .sortEq Γ A B => [.ctx Γ, .sort Γ A, .sort Γ B, .sortEq Γ A B]
  | _ => []

/-- Every judgement of the list is accepted within `k`, the `i`-th with the
`i`-th derivation. -/
def glAccAll (P : Pres) (k : Nat) : List Judgement → List Deriv → Bool
  | [], _ => true
  | J :: Js, ds => glCheckK P k J (ds.headD default) && glAccAll P k Js ds.tail

theorem glAccAll_prov {P : Pres} {k : Nat} :
    ∀ {Js : List Judgement} {ds : List Deriv}, glAccAll P k Js ds = true → ∀ J ∈ Js, glProv P k J
  | [], _, _, J, hJ => by simp at hJ
  | J' :: Js, ds, h, J, hJ => by
    simp only [glAccAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hJ with e | hJ
    · subst e
      exact ⟨_, glCheckK_iff.1 h.1⟩
    · exact glAccAll_prov h.2 J hJ

theorem glAccAll_complete {P : Pres} {k : Nat} :
    ∀ {Js : List Judgement}, (∀ J ∈ Js, glProv P k J) → ∃ ds, glAccAll P k Js ds = true
  | [], _ => ⟨[], rfl⟩
  | J :: Js, h => by
    obtain ⟨d, hd⟩ := h J (by simp)
    obtain ⟨ds, hds⟩ := glAccAll_complete (Js := Js) (fun J' hJ' => h J' (by simp [hJ']))
    exact ⟨d :: ds, by simp [glAccAll, glCheckK_iff.2 hd, hds]⟩

/-- **Adopt a candidate** `(J, ds)` when the budgeted run accepts its
conditions and itself, the derivations being `ds`. -/
def glAdopt (P : Pres) (k : Nat) (c : Judgement × List Deriv) : Pres :=
  if glAccAll P k (glObl c.1) c.2 then (glAxOf c.1).toList else []

/-- The adopted axioms of a list of candidates. -/
def glReflAx (P : Pres) (k : Nat) : List (Judgement × List Deriv) → Pres
  | [] => []
  | c :: C => glAdopt P k c ++ glReflAx P k C

/-- **The reflective extension** of `P` at budget `k`: `P`, then every
candidate equation of `C` whose certificates the checker accepts within `k`
steps. -/
def glRefl (P : Pres) (k : Nat) (C : List (Judgement × List Deriv)) : Pres := P ++ glReflAx P k C

/-- **A declaration justified by `P`**: an axiom, well formed over `P`, whose
equation is derivable in `P`. -/
def glJustified (P : Pres) : Decl → Prop
  | .ax Γ t u A => Decl.WF P (.ax Γ t u A) ∧ Derivable P (.tmEq Γ t u A)
  | .sortAx Γ A B => Decl.WF P (.sortAx Γ A B) ∧ Derivable P (.sortEq Γ A B)
  | _ => False

theorem glAdopt_justified {P : Pres} {k : Nat} {c : Judgement × List Deriv} {D : Decl}
    (hD : D ∈ glAdopt P k c) : glJustified P D := by
  obtain ⟨J, ds⟩ := c
  dsimp only [glAdopt] at hD
  split at hD
  · rename_i h
    have hp := glAccAll_prov h
    have dv : ∀ J' ∈ glObl J, Derivable P J' := fun J' hJ' => glProv_sound (hp J' hJ')
    cases J with
    | tmEq Γ t u A =>
      have e : D = .ax Γ t u A := by simpa [glAxOf] using hD
      subst e
      exact ⟨⟨dv _ (by simp [glObl]), dv _ (by simp [glObl]), dv _ (by simp [glObl]),
        dv _ (by simp [glObl])⟩, dv _ (by simp [glObl])⟩
    | sortEq Γ A B =>
      have e : D = .sortAx Γ A B := by simpa [glAxOf] using hD
      subst e
      exact ⟨⟨dv _ (by simp [glObl]), dv _ (by simp [glObl]), dv _ (by simp [glObl])⟩,
        dv _ (by simp [glObl])⟩
    | tele _ _ => simp [glAxOf] at hD
    | sort _ _ => simp [glAxOf] at hD
    | tm _ _ _ => simp [glAxOf] at hD
    | args _ _ _ _ => simp [glAxOf] at hD
    | argsEq _ _ _ _ _ => simp [glAxOf] at hD
  · simp at hD

/-- **Every adopted axiom is justified by `P`.** -/
theorem glReflAx_justified {P : Pres} {k : Nat} :
    ∀ {C : List (Judgement × List Deriv)} {D : Decl}, D ∈ glReflAx P k C → glJustified P D
  | [], _, hD => by simp [glReflAx] at hD
  | c :: C, D, hD => by
    simp only [glReflAx, List.mem_append] at hD
    rcases hD with hD | hD
    · exact glAdopt_justified hD
    · exact glReflAx_justified hD

/-! ## Extensions by justified declarations -/

theorem glGet_append {P E : Pres} {i : Nat} {D : Decl} (h : (P ++ E)[i]? = some D) :
    P[i]? = some D ∨ D ∈ E := by
  by_cases hi : i < P.length
  · rw [List.getElem?_append_left hi] at h
    exact .inl h
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
    exact .inr (List.mem_of_getElem? h)

/-- **A model of `P` is a model of every justified extension**: the new axioms
hold by soundness. -/
theorem glExt_isModel {V : Type u} [Inhabited V] {M : Model V} {P E : Pres} (hP : P.scoped = true)
    (hE : ∀ D ∈ E, glJustified P D) (hM : M.IsModel P) : M.IsModel (P ++ E) where
  symm := hM.symm
  trans := hM.trans
  decl := by
    intro i D hD
    rcases glGet_append hD with h | h
    · exact hM.decl i D h
    · have hj := hE D h
      cases D with
      | ax Γ t u A => exact Model.sound hP hM hj.2
      | sortAx Γ A B => exact Model.sound hP hM hj.2
      | sort _ => exact False.elim hj
      | op _ _ => exact False.elim hj

/-- A model of an extension is a model of `P`. -/
theorem glExt_restrict {V : Type u} [Inhabited V] {M : Model V} {P E : Pres}
    (hM : M.IsModel (P ++ E)) : M.IsModel P where
  symm := hM.symm
  trans := hM.trans
  decl := fun i D hD => hM.decl i D (by rw [List.getElem?_append_left (lt_of_getElem?_some hD)]; exact hD)

/-- **A justified extension has exactly the models of `P`.** -/
theorem glExt_isModel_iff {V : Type u} [Inhabited V] {M : Model V} {P E : Pres}
    (hP : P.scoped = true) (hE : ∀ D ∈ E, glJustified P D) : M.IsModel (P ++ E) ↔ M.IsModel P :=
  ⟨glExt_restrict, glExt_isModel hP hE⟩

/-- **A justified extension is conservative**: an instance of a new axiom is
replaced by the derivation of its equation in `P`, substituted. -/
theorem glExt_conservative {P E : Pres} (hP : P.scoped = true) (hE : ∀ D ∈ E, glJustified P D)
    {J : Judgement} (h : Derivable (P ++ E) J) : Derivable P J := by
  induction h with
  | teleNil => exact .teleNil
  | teleCons _ _ ih1 ih2 => exact .teleCons ih1 ih2
  | sortSym hS _ ih =>
    rcases glGet_append hS with h | h
    · exact .sortSym h ih
    · exact False.elim (hE _ h)
  | var _ hi ih => exact .var ih hi
  | op hf _ ih =>
    rcases glGet_append hf with h | h
    · exact .op h ih
    · exact False.elim (hE _ h)
  | conv _ _ ih1 ih2 => exact .conv ih1 ih2
  | refl _ ih => exact .refl ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | convEq _ _ ih1 ih2 => exact .convEq ih1 ih2
  | opCong hf _ ih =>
    rcases glGet_append hf with h | h
    · exact .opCong h ih
    · exact False.elim (hE _ h)
  | ax hk _ ih =>
    rcases glGet_append hk with h | h
    · exact .ax h ih
    · exact gm_subst_derivable (J := .tmEq _ _ _ _) hP trivial (hE _ h).2 ih
  | sortRefl _ ih => exact .sortRefl ih
  | sortSymm _ ih => exact .sortSymm ih
  | sortTrans _ _ ih1 ih2 => exact .sortTrans ih1 ih2
  | sortCong hS _ ih =>
    rcases glGet_append hS with h | h
    · exact .sortCong h ih
    · exact False.elim (hE _ h)
  | sortAx hk _ ih =>
    rcases glGet_append hk with h | h
    · exact .sortAx h ih
    · exact gm_subst_derivable (J := .sortEq _ _ _) hP trivial (hE _ h).2 ih
  | argsNil _ ih => exact .argsNil ih
  | argsCons _ _ ih1 ih2 => exact .argsCons ih1 ih2
  | argsEqNil _ ih => exact .argsEqNil ih
  | argsEqCons _ _ ih1 ih2 => exact .argsEqCons ih1 ih2

/-- **A justified extension has exactly the derivable judgements of `P`.** -/
theorem glExt_derivable_iff {P E : Pres} (hP : P.scoped = true) (hE : ∀ D ∈ E, glJustified P D)
    {J : Judgement} : Derivable (P ++ E) J ↔ Derivable P J :=
  ⟨glExt_conservative hP hE, gm_derivable_append E⟩

theorem glDeclWF_append {P : Pres} (E : Pres) {D : Decl} (h : D.WF P) : D.WF (P ++ E) := by
  cases D with
  | sort Δ =>
    simp only [Decl.WF] at h ⊢
    exact gm_derivable_append E h
  | op Δ B =>
    simp only [Decl.WF] at h ⊢
    exact ⟨gm_derivable_append E h.1, gm_derivable_append E h.2⟩
  | ax Δ l r A =>
    simp only [Decl.WF] at h ⊢
    exact ⟨gm_derivable_append E h.1, gm_derivable_append E h.2.1,
      gm_derivable_append E h.2.2.1, gm_derivable_append E h.2.2.2⟩
  | sortAx Δ A B =>
    simp only [Decl.WF] at h ⊢
    exact ⟨gm_derivable_append E h.1, gm_derivable_append E h.2.1, gm_derivable_append E h.2.2⟩

theorem glTake_append (P E : Pres) (j : Nat) : (P ++ E).take (P.length + j) = P ++ E.take j := by
  induction P with
  | nil => simp
  | cons D P ih =>
    rw [List.length_cons, Nat.add_right_comm, List.cons_append, List.take_succ_cons, ih,
      List.cons_append]

/-- **A justified extension of a well-formed presentation is well formed.** -/
theorem glExt_WF {P E : Pres} (hP : P.WF) (hE : ∀ D ∈ E, glJustified P D) : (P ++ E).WF := by
  intro i D hD
  by_cases hi : i < P.length
  · rw [List.getElem?_append_left hi] at hD
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
    exact hP i D hD
  · have hle := Nat.le_of_not_lt hi
    rw [List.getElem?_append_right hle] at hD
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [glTake_append]
    have hj := hE D (List.mem_of_getElem? hD)
    cases D with
    | ax Γ t u A => exact glDeclWF_append _ hj.1
    | sortAx Γ A B => exact glDeclWF_append _ hj.1
    | sort _ => exact False.elim hj
    | op _ _ => exact False.elim hj

/-- The inclusion `P → P ++ E` is a well-formed morphism (`gmIncl_WF`). -/
theorem glExt_incl_WF {P : Pres} (hP : P.WF) (E : Pres) : gmWF P (P ++ E) (gmIdM P) :=
  gmIncl_WF hP E

/-- **The retraction**: the identity of a justified extension, read as a
morphism back to `P`, is well formed. Its obligations are those of the
identity (`gmIdM_WF`), moved to `P` by conservativity. -/
theorem glExt_retract_WF {P E : Pres} (hP : P.WF) (hE : ∀ D ∈ E, glJustified P D) :
    gmWF (P ++ E) P (gmIdM (P ++ E)) := by
  have hQ := gmIdM_WF (glExt_WF hP hE)
  exact ⟨hQ.1, fun k D hk => glExt_conservative (Pres.scoped_of_WF hP) hE (hQ.2 k D hk)⟩

/-! ### The reflective extension -/

theorem glRefl_isModel_iff {V : Type u} [Inhabited V] {M : Model V} {P : Pres} (hP : P.WF)
    (k : Nat) (C : List (Judgement × List Deriv)) : M.IsModel (glRefl P k C) ↔ M.IsModel P :=
  glExt_isModel_iff (Pres.scoped_of_WF hP) (fun _ h => glReflAx_justified h)

theorem glRefl_derivable_iff {P : Pres} (hP : P.WF) (k : Nat) (C : List (Judgement × List Deriv))
    {J : Judgement} : Derivable (glRefl P k C) J ↔ Derivable P J :=
  glExt_derivable_iff (Pres.scoped_of_WF hP) (fun _ h => glReflAx_justified h)

theorem glRefl_WF {P : Pres} (hP : P.WF) (k : Nat) (C : List (Judgement × List Deriv)) :
    (glRefl P k C).WF :=
  glExt_WF hP (fun _ h => glReflAx_justified h)

theorem glRefl_incl_WF {P : Pres} (hP : P.WF) (k : Nat) (C : List (Judgement × List Deriv)) :
    gmWF P (glRefl P k C) (gmIdM P) :=
  gmIncl_WF hP _

theorem glRefl_retract_WF {P : Pres} (hP : P.WF) (k : Nat) (C : List (Judgement × List Deriv)) :
    gmWF (glRefl P k C) P (gmIdM (glRefl P k C)) :=
  glExt_retract_WF hP (fun _ h => glReflAx_justified h)

/-- A common budget for finitely many derivable judgements. -/
theorem glProv_all {P : Pres} :
    ∀ {Js : List Judgement}, (∀ J ∈ Js, Derivable P J) → ∃ k, ∀ J ∈ Js, glProv P k J
  | [], _ => ⟨0, by simp⟩
  | J :: Js, h => by
    obtain ⟨k1, hk1⟩ := glProv_complete (h J (by simp))
    obtain ⟨k2, hk2⟩ := glProv_all (Js := Js) (fun J' hJ' => h J' (by simp [hJ']))
    refine ⟨max k1 k2, fun J' hJ' => ?_⟩
    rcases List.mem_cons.1 hJ' with e | hJ'
    · subst e
      exact hk1.mono (Nat.le_max_left _ _)
    · exact (hk2 J' hJ').mono (Nat.le_max_right _ _)

/-- **Reflection adopts what is proved**: an equation whose conditions and
itself are derivable is adopted at some budget, with some certificates. -/
theorem glRefl_adopts {P : Pres} {J : Judgement} {D : Decl} (hD : glAxOf J = some D)
    (h : ∀ J' ∈ glObl J, Derivable P J') :
    ∃ k ds, D ∈ glRefl P k [(J, ds)] := by
  obtain ⟨k, hk⟩ := glProv_all h
  obtain ⟨ds, hds⟩ := glAccAll_complete hk
  refine ⟨k, ds, List.mem_append_right _ ?_⟩
  simp [glReflAx, glAdopt, hds, hD]

/-! ## The tower -/

/-- **The reflective tower**: level `n + 1` adopts the equations that level
`n`'s checker accepted within `ks n` steps, among the candidates `Cs n`. -/
def glTower (P : Pres) (ks : Nat → Nat) (Cs : Nat → List (Judgement × List Deriv)) : Nat → Pres
  | 0 => P
  | n + 1 => glRefl (glTower P ks Cs n) (ks n) (Cs n)

section Tower

variable {P : Pres} {ks : Nat → Nat} {Cs : Nat → List (Judgement × List Deriv)}

theorem glTower_WF (hP : P.WF) : ∀ n, (glTower P ks Cs n).WF
  | 0 => hP
  | n + 1 => glRefl_WF (glTower_WF hP n) _ _

/-- **Every level derives exactly what `P` derives.** -/
theorem glTower_derivable_iff (hP : P.WF) {J : Judgement} :
    ∀ n, Derivable (glTower P ks Cs n) J ↔ Derivable P J
  | 0 => Iff.rfl
  | n + 1 => (glRefl_derivable_iff (glTower_WF hP n) _ _).trans (glTower_derivable_iff hP n)

/-- **Every level has exactly the models of `P`.** -/
theorem glTower_isModel_iff {V : Type u} [Inhabited V] {M : Model V} (hP : P.WF) :
    ∀ n, M.IsModel (glTower P ks Cs n) ↔ M.IsModel P
  | 0 => Iff.rfl
  | n + 1 => (glRefl_isModel_iff (glTower_WF hP n) _ _).trans (glTower_isModel_iff hP n)

/-- Each level extends the ones below it. -/
theorem glTower_prefix {m n : Nat} (h : m ≤ n) : ∃ E, glTower P ks Cs n = glTower P ks Cs m ++ E := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨[], by simp⟩
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · obtain ⟨E, hE⟩ := ih (by omega)
      exact ⟨E ++ glReflAx (glTower P ks Cs n) (ks n) (Cs n), by
        simp only [glTower, glRefl, hE, List.append_assoc]⟩
    · obtain rfl : m = n + 1 := by omega
      exact ⟨[], by simp⟩

/-- **The inclusion of a lower level into a higher one is a well-formed
morphism.** -/
theorem glTower_incl_WF (hP : P.WF) {m n : Nat} (h : m ≤ n) :
    gmWF (glTower P ks Cs m) (glTower P ks Cs n) (gmIdM (glTower P ks Cs m)) := by
  obtain ⟨E, hE⟩ := glTower_prefix (ks := ks) (Cs := Cs) h
  rw [hE]
  exact gmIncl_WF (glTower_WF hP m) E

/-- **The retraction of any level onto any other is a well-formed morphism**
(in particular of a higher level onto a lower one): its obligations are
derivable at level `n`, hence in `P`, hence at level `m`. -/
theorem glTower_retract_WF (hP : P.WF) (m n : Nat) :
    gmWF (glTower P ks Cs n) (glTower P ks Cs m) (gmIdM (glTower P ks Cs n)) := by
  have hQ := gmIdM_WF (glTower_WF (ks := ks) (Cs := Cs) hP n)
  refine ⟨hQ.1, fun k D hk => ?_⟩
  have h1 := (glTower_derivable_iff hP n).1 (hQ.2 k D hk)
  exact (glTower_derivable_iff hP m).2 h1

/-- Every judgement derivable at any level holds in every model of `P`. -/
theorem glTower_holds {V : Type u} [Inhabited V] {M : Model V} (hP : P.WF) (hM : M.IsModel P)
    {n : Nat} {J : Judgement} (h : Derivable (glTower P ks Cs n) J) : M.Holds J :=
  Model.sound_of_WF hP hM ((glTower_derivable_iff hP n).1 h)

end Tower

end Gat
end TreeCalculus

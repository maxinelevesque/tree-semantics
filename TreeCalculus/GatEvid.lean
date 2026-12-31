/-
# Realizers that are evidence: the modest realized model of a PER model

`GatPerReal` turned a PER model on trees into a realized model (`GrModel`) in
which a tree realizes `x = y` when it *is* the pair `fork x y`: the realizer
carries the two values, and that they are related stays a Lean proposition.
This module builds, from the same data, the realized model in which **a tree
realizes `x = y` when it is an element of the common class of `x` and `y`**:

  `w ⊩ x = y`  iff  `x ~ w` and `w ~ y` in the PER of the sort.

This is the equality predicate of a PER read as an object of the realizability
topos (a modest set): there, the realizers of `x = y` are exactly the elements
of the class that `x` and `y` share. A realizer is now *about the equation*,
not about its two sides: it does not determine `x` and `y`, only their class
(`ghR_E_resp`), and any two realizers of one equation are equal in the PER
(`ghR_E_unique`). What this gives on the PERs of the type theory (the common
boolean for `Bool`, pairs of evidence for `Σ`, programs from evidence to
evidence for `Π`, codes with the same meaning for `U`) is proved in
`GatEvidTT`.

**The model** (`ghR P M opE`). Same operations as `M`. Symmetry is realized by
the identity `idT` and transitivity by the first projection `fstT`: an element
of the class of `x` and `y` is one of the class of `y` and `x`, and of that of
`x` and `z` when `y ~ z`. An operation applies its constructor expression to
the realizers of its arguments (projected from the nested pair), so it sends
evidence of `η = η'` to evidence of `f η = f η'`; an axiom `Δ ⊢ l = r : A`
evaluates `l` at the evidence of the environment, which is evidence of
`l = r` because `l` is a term of `Δ` (here the well-formedness of the
presentation is used: the model satisfies `Δ ⊢ l : A`, so `l` respects the
equality of environments); sort symbols and sort axioms keep the realizer
(`fork sndT sndT`), since related arguments give one PER. Forgetting the
realizers gives `M` back exactly (`ghR_toModel`).

**What a derivation becomes.** By `GrModel.realize_sound`, every derivation `d`
that the checker accepts is sent by `realize` to one tree; for
`Γ ⊢ t = u : A` it maps the environment `ρ`, read as evidence of `ρ = ρ` (the
nested pair `ghEnvT ρ`), to a tree `w` with `⟦t⟧ρ ~ w ~ ⟦u⟧ρ`
(`ghR_realize_tmEq`), and for `Γ ⊢ t : A` it maps `ρ` to evidence of
`⟦t⟧ρ = ⟦t⟧ρ'` for every `ρ'` related to `ρ` (`ghR_realize_tm`).

* `ghProjs`, `ghProjs_runs`, `ghEnvT`, `ghEnvT_proj`   projections of a realizer of an
                                  environment, and environments as their own evidence
* `ghArgsRel_symm`, `ghArgsRel_trans`   entrywise symmetry and transitivity
* `ghDeclR`, **`ghR`**            the realized model: `E S as x y w` iff
                                  `M.rel S as x w ∧ M.rel S as w y`
* `ghR_E`, `ghR_sE`, `ghR_ev`     its equality and evaluation
* **`ghR_toModel`**               `M.IsModel P → (ghR P M opE).toModel = M`
* `ghR_argsE`, `ghEnvT_argsE`     a realizer of `xs = ys` is a nested pair of entries in the
                                  common classes, and conversely
* **`ghR_isRModel`**              `P.WF → M.IsModel P → (∀ f as, M.op f as = (opE f).den as) →
                                  (ghR P M opE).IsRModel P`
* **`ghR_realize_tm`**, **`ghR_realize_tmEq`**   what the realizer of a checked derivation
                                  computes from the evidence `ghEnvT ρ`
* `ghR_E_resp`, `ghR_E_unique`    realizers depend on the classes only, and are unique up to
                                  the PER
* `ghR_of_gkR`, `ghR_to_gkR`      the comparison with `gkR`: the first component of a `gkR`
                                  realizer is a `ghR` realizer; a `ghR` realizer does not
                                  give a `gkR` one (it does not determine the two values)

Not proved here (`GatFib*` later gives a fibred, proof-relevant reading with
non-identity transports, for a theory of families). The realizers are elements of the PER, so for a sort whose
PER is equality of values (booleans, codes up to meaning) they carry exactly
the common value, and nothing more: up to the PER, no realizer here carries
information that is not recoverable from the class of the two sides (the
tree itself may differ outside the PER's domain). Given the two endpoints a
`ghR` realizer converts to the `gkR` pair (`ghR_to_gkR`), so the two notions
establish the same equations. That is what equality
evidence is for a modest set; richer evidence (proof-relevant equality,
transports that are not the identity) is not built; `GatEvidTT` says what
stands in its way in `GrModel`. `realize` is the Lean function of `GatRealSound`, not
compiled to a tree. Realizers of sort judgements and sort equations are the
transports `fork sndT sndT`, which carry nothing. Operations must be
constructor expressions in their arguments, as in `GatPerReal`.
-/
import TreeCalculus.GatPerReal
import TreeCalculus.GatMorphExt

namespace TreeCalculus
namespace Gat

open Tree

/-! ## Projections, and environments as their own evidence -/

/-- The programs projecting `m` consecutive entries of a nested pair, from the
`k`-th. -/
def ghProjs (k : Nat) : Nat → List Tree
  | 0 => []
  | m + 1 => grProjT k :: ghProjs (k + 1) m

theorem ghProjs_runs {z : Tree} : ∀ (ws : List Tree) (k : Nat),
    (∀ i, i < ws.length → Eval (grProjT (k + i)) z (ws.getD i default)) →
    gkRuns z (ghProjs k ws.length) ws
  | [], _, _ => trivial
  | w :: ws, k, hs => by
    have h0 := hs 0 (by simp only [List.length_cons]; omega)
    rw [Nat.add_zero, List.getD_cons_zero] at h0
    have h1 : ∀ i, i < ws.length → Eval (grProjT (k + 1 + i)) z (ws.getD i default) := by
      intro i hi
      have h := hs (i + 1) (by simp only [List.length_cons]; omega)
      rw [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by omega] at h
      exact h
    exact gkRuns_cons h0 (ghProjs_runs ws (k + 1) h1)

/-- A list as a nested pair `fork w₀ (fork w₁ … △)`: an environment read as
evidence of its own equality. -/
def ghEnvT : List Tree → Tree
  | [] => .leaf
  | w :: ws => .fork w (ghEnvT ws)

theorem ghEnvT_proj : ∀ (ws : List Tree) (i : Nat), i < ws.length →
    Eval (grProjT i) (ghEnvT ws) (ws.getD i default)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | w :: ws, 0, _ => by
    rw [List.getD_cons_zero]
    exact fstT_eval w (ghEnvT ws)
  | w :: ws, i + 1, h => by
    rw [List.getD_cons_succ]
    exact compT_eval (sndT_eval _ _)
      (ghEnvT_proj ws i (by simp only [List.length_cons] at h; omega))

/-! ## Entrywise symmetry and transitivity -/

section
variable {P : Pres} {M : Model Tree}

theorem ghArgsRel_symm (hM : M.IsModel P) {η : List Tree} :
    ∀ (Δ : Ctx) (xs ys : List Tree), M.argsRel Δ η xs ys → M.argsRel Δ η ys xs
  | [], xs, ys, h => by
    cases xs with
    | nil =>
      cases ys with
      | nil => simp
      | cons => simp [Model.argsRel] at h
    | cons => cases ys <;> simp [Model.argsRel] at h
  | A :: Δ, xs, ys, h => by
    cases xs with
    | nil => cases ys <;> simp [Model.argsRel] at h
    | cons x xs =>
      cases ys with
      | nil => simp [Model.argsRel] at h
      | cons y ys =>
        rw [Model.argsRel_cons_cons] at h ⊢
        exact ⟨hM.symm _ _ _ _ h.1, ghArgsRel_symm hM Δ xs ys h.2⟩

theorem ghArgsRel_trans (hM : M.IsModel P) {η : List Tree} :
    ∀ (Δ : Ctx) (xs ys zs : List Tree), M.argsRel Δ η xs ys → M.argsRel Δ η ys zs →
      M.argsRel Δ η xs zs
  | [], xs, ys, zs, h1, h2 => by
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        cases zs with
        | nil => simp
        | cons => simp [Model.argsRel] at h2
      | cons => simp [Model.argsRel] at h1
    | cons => cases ys <;> simp [Model.argsRel] at h1
  | A :: Δ, xs, ys, zs, h1, h2 => by
    cases xs with
    | nil => cases ys <;> simp [Model.argsRel] at h1
    | cons x xs =>
      cases ys with
      | nil => simp [Model.argsRel] at h1
      | cons y ys =>
        cases zs with
        | nil => simp [Model.argsRel] at h2
        | cons z zs =>
          rw [Model.argsRel_cons_cons] at h1 h2 ⊢
          exact ⟨hM.trans _ _ _ _ _ h1.1 h2.1, ghArgsRel_trans hM Δ xs ys zs h1.2 h2.2⟩

end

/-! ## The model -/

/-- The realizer of a declaration: an operation applies its constructor
expression to the projected realizers of its arguments; an axiom evaluates its
left side at them; a sort symbol or sort axiom keeps the realizer. -/
def ghDeclR (opE : Nat → GkCE) (k : Nat) : Option Decl → Tree
  | some (.op Δ _) => (opE k).prog (ghProjs 0 Δ.length)
  | some (.ax _ l _ _) => gkTmP opE grProjT l
  | _ => .fork sndT sndT

/-- **The modest realized model of a PER model.** `w` realizes `x = y` in the
sort `S as` when it is in the class of both: `x ~ w` and `w ~ y`. -/
def ghR (P : Pres) (M : Model Tree) (opE : Nat → GkCE) : GrModel Tree where
  E S as x y w := M.rel S as x w ∧ M.rel S as w y
  op := M.op
  symR _ := idT
  transR _ := fstT
  declR k := ghDeclR opE k P[k]?

section
variable {P : Pres} {M : Model Tree} {opE : Nat → GkCE}

theorem ghR_E (S : Nat) (as : List Tree) (x y w : Tree) :
    (ghR P M opE).E S as x y w ↔ M.rel S as x w ∧ M.rel S as w y := Iff.rfl

theorem ghR_ev (ρ : List Tree) (t : Tm) : (ghR P M opE).toModel.ev ρ t = M.ev ρ t :=
  Model.grEv_congr (M := (ghR P M opE).toModel) (N := M) rfl ρ t

theorem ghR_evL (ρ : List Tree) (ts : List Tm) : (ghR P M opE).toModel.evL ρ ts = M.evL ρ ts :=
  Model.grEvL_congr (M := (ghR P M opE).toModel) (N := M) rfl ρ ts

theorem ghR_sE (A : Srt) (ρ : List Tree) (x y w : Tree) :
    (ghR P M opE).sE A ρ x y w ↔ M.srel A ρ x w ∧ M.srel A ρ w y := by
  show (ghR P M opE).E A.sym ((ghR P M opE).toModel.evL ρ A.args) x y w ↔ _
  rw [ghR_evL]
  exact Iff.rfl

/-- **Forgetting the realizers gives the model back**: two values are related
exactly when their common class is inhabited. -/
theorem ghR_toModel (hM : M.IsModel P) : (ghR P M opE).toModel = M := by
  cases M with
  | mk rel op =>
    show Model.mk (fun S as x y => ∃ w, rel S as x w ∧ rel S as w y) op = Model.mk rel op
    congr 1
    funext S as x y
    exact propext ⟨fun ⟨_, h1, h2⟩ => hM.trans _ _ _ _ _ h1 h2,
      fun h => ⟨x, hM.trans _ _ _ _ _ h (hM.symm _ _ _ _ h), h⟩⟩

/-- **A realizer of `xs = ys` is a nested pair of evidence**: its entries `ws`
are projected by `grProjT`, and each lies in the class of its two sides. -/
theorem ghR_argsE {η : List Tree} : ∀ {Δ : Ctx} {xs ys : List Tree} {r : Tree},
    (ghR P M opE).argsE Δ η xs ys r → ∃ ws : List Tree, ws.length = Δ.length ∧
      (∀ i, i < Δ.length → Eval (grProjT i) r (ws.getD i default)) ∧
      M.argsRel Δ η xs ws ∧ M.argsRel Δ η ws ys
  | [], xs, ys, r, h => by
    rw [GrModel.argsE_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by simp, by simp⟩
  | A :: Δ, _, _, _, h => by
    rw [GrModel.argsE_cons] at h
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h⟩ := h
    obtain ⟨ws, hl, hp, h1, h2⟩ := ghR_argsE h
    rw [ghR_sE] at ha
    refine ⟨a :: ws, by simp [hl], fun i hi => ?_, ?_, ?_⟩
    · cases i with
      | zero =>
        rw [List.getD_cons_zero]
        exact fstT_eval a r
      | succ i =>
        rw [List.getD_cons_succ]
        exact compT_eval (sndT_eval _ _) (hp i (by simp only [List.length_cons] at hi; omega))
    · rw [Model.argsRel_cons_cons]
      exact ⟨ha.1, h1⟩
    · rw [Model.argsRel_cons_cons]
      exact ⟨ha.2, h2⟩

/-- Conversely, a list `ws` in the classes of `xs` and `ys`, entrywise, is
evidence of `xs = ys` as the nested pair `ghEnvT ws`. -/
theorem ghEnvT_argsE {η : List Tree} : ∀ {Δ : Ctx} {xs ws ys : List Tree},
    M.argsRel Δ η xs ws → M.argsRel Δ η ws ys → (ghR P M opE).argsE Δ η xs ys (ghEnvT ws)
  | [], xs, ws, ys, h1, h2 => by
    cases xs with
    | nil =>
      cases ws with
      | nil =>
        cases ys with
        | nil => simp
        | cons => simp [Model.argsRel] at h2
      | cons => simp [Model.argsRel] at h1
    | cons => cases ws <;> simp [Model.argsRel] at h1
  | A :: Δ, x :: xs, w :: ws, y :: ys, h1, h2 => by
    rw [Model.argsRel_cons_cons] at h1 h2
    show (ghR P M opE).argsE (A :: Δ) η (x :: xs) (y :: ys) (.fork w (ghEnvT ws))
    rw [GrModel.argsE_cons_cons, ghR_sE]
    exact ⟨⟨h1.1, h2.1⟩, ghEnvT_argsE h1.2 h2.2⟩
  | _ :: _, [], _, _, h1, _ => by simp [Model.argsRel] at h1
  | _ :: _, _ :: _, [], _, h1, _ => by simp [Model.argsRel] at h1
  | _ :: _, _ :: _, _ :: _, [], _, h2 => by simp [Model.argsRel] at h2

end

/-- **The modest realized model is a realized model of `P`**, when `M` is a
model of the well-formed presentation `P` whose operations are the
constructor expressions `opE`. -/
theorem ghR_isRModel {P : Pres} {M : Model Tree} {opE : Nat → GkCE} (hP : P.WF)
    (hM : M.IsModel P) (hop : ∀ f as, M.op f as = (opE f).den as) :
    (ghR P M opE).IsRModel P where
  symm := by
    intro S as x y a h
    rw [ghR_E] at h
    exact ⟨a, idT_eval a, (ghR_E S as y x a).2 ⟨hM.symm _ _ _ _ h.2, hM.symm _ _ _ _ h.1⟩⟩
  trans := by
    intro S as x y z a b h1 h2
    rw [ghR_E] at h1 h2
    exact ⟨a, fstT_eval a b, (ghR_E S as x z a).2
      ⟨h1.1, hM.trans _ _ _ _ _ h1.2 (hM.trans _ _ _ _ _ h2.1 h2.2)⟩⟩
  decl := by
    intro k D hk
    have hPs : P.scoped = true := Pres.scoped_of_WF hP
    have hD := Pres.scoped_get hPs hk
    have hdecl := hM.decl k D hk
    have hR : (ghR P M opE).declR k = ghDeclR opE k (some D) := by
      show ghDeclR opE k P[k]? = _
      rw [hk]
    cases D with
    | sort Δ =>
      have hR' : (ghR P M opE).declR k = .fork sndT sndT := hR.trans rfl
      simp only [GrModel.DeclR, hR', grFst_fork, grSnd_fork]
      constructor
      · intro η η' r hr x y a ha
        obtain ⟨ws, -, -, h1, h2⟩ := ghR_argsE hr
        have hη := hdecl η η' (ghArgsRel_trans hM Δ η ws η' h1 h2)
        rw [ghR_E] at ha
        exact ⟨a, sndT_eval _ _, (ghR_E k η' x y a).2 ⟨(hη x a).1 ha.1, (hη a y).1 ha.2⟩⟩
      · intro η η' r hr x y a ha
        obtain ⟨ws, -, -, h1, h2⟩ := ghR_argsE hr
        have hη := hdecl η η' (ghArgsRel_trans hM Δ η ws η' h1 h2)
        rw [ghR_E] at ha
        exact ⟨a, sndT_eval _ _, (ghR_E k η x y a).2 ⟨(hη x a).2 ha.1, (hη a y).2 ha.2⟩⟩
    | op Δ B =>
      have hR' : (ghR P M opE).declR k = (opE k).prog (ghProjs 0 Δ.length) := hR.trans rfl
      simp only [GrModel.DeclR, hR']
      intro η η' r hr
      obtain ⟨ws, hl, hp, h1, h2⟩ := ghR_argsE hr
      have hruns : gkRuns r (ghProjs 0 Δ.length) ws := by
        rw [← hl]
        exact ghProjs_runs ws 0 (fun i hi => by rw [Nat.zero_add]; exact hp i (by omega))
      refine ⟨M.op k ws, ?_, ?_⟩
      · rw [hop]
        exact GkCE.prog_spec hruns _
      · rw [ghR_sE]
        have e1 : M.srel B η (M.op k η) (M.op k ws) := hdecl η ws h1
        have e2 : M.srel B η (M.op k η) (M.op k η') :=
          hdecl η η' (ghArgsRel_trans hM Δ η ws η' h1 h2)
        exact ⟨e1, hM.trans _ _ _ _ _ (hM.symm _ _ _ _ e1) e2⟩
    | ax Δ l rr A =>
      have hR' : (ghR P M opE).declR k = gkTmP opE grProjT l := hR.trans rfl
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      simp only [GrModel.DeclR, hR']
      intro η e he
      obtain ⟨ws, -, hp, h1, h2⟩ := ghR_argsE he
      have hWF : Derivable (P.take k) (.tm Δ l A) := by
        have h := hP k _ hk
        simp only [Decl.WF] at h
        exact h.2.2.1
      have hHl : M.Holds (.tm Δ l A) := Model.sound_of_WF hP hM (gm_derivable_take k hWF)
      simp only [Model.Holds] at hHl
      have el : M.srel A η (M.ev η l) (M.ev ws l) := hHl η ws h1
      have er : M.srel A η (M.ev η l) (M.ev η rr) := hdecl η (ghArgsRel_trans hM Δ η ws η h1 h2)
      refine ⟨M.ev ws l, gkTmP_spec M opE hop grProjT ws Δ.length e hp l hD.1.1.2, ?_⟩
      rw [ghR_sE, ghR_ev, ghR_ev]
      exact ⟨el, hM.trans _ _ _ _ _ (hM.symm _ _ _ _ el) er⟩
    | sortAx Δ A B =>
      have hR' : (ghR P M opE).declR k = .fork sndT sndT := hR.trans rfl
      simp only [GrModel.DeclR, hR', grFst_fork, grSnd_fork]
      constructor
      · intro η e he x y a ha
        obtain ⟨ws, -, -, h1, h2⟩ := ghR_argsE he
        have hη := hdecl η (ghArgsRel_trans hM Δ η ws η h1 h2)
        rw [ghR_sE] at ha
        refine ⟨a, sndT_eval _ _, ?_⟩
        rw [ghR_sE]
        exact ⟨(hη x a).1 ha.1, (hη a y).1 ha.2⟩
      · intro η e he x y a ha
        obtain ⟨ws, -, -, h1, h2⟩ := ghR_argsE he
        have hη := hdecl η (ghArgsRel_trans hM Δ η ws η h1 h2)
        rw [ghR_sE] at ha
        refine ⟨a, sndT_eval _ _, ?_⟩
        rw [ghR_sE]
        exact ⟨(hη x a).2 ha.1, (hη a y).2 ha.2⟩

/-! ## What a derivation computes -/

section
variable {P : Pres} {M : Model Tree} {opE : Nat → GkCE}

/-- **A typing derivation computes evidence.** If the checker accepts `d` as
a derivation of `Γ ⊢ t : A`, then `realize P (Γ ⊢ t : A) d`, applied to the
environment `ρ` read as evidence (`ghEnvT ρ`), returns `w` in the class of
`⟦t⟧ρ` and of `⟦t⟧ρ'`, for any `ρ'` related to `ρ`. -/
theorem ghR_realize_tm (hP : P.WF) (hM : M.IsModel P) (hop : ∀ f as, M.op f as = (opE f).den as)
    {Γ : Ctx} {t : Tm} {A : Srt} {d : Deriv} (h : check P (.tm Γ t A) d = true)
    {ρ ρ' : List Tree} (hρ : M.envRel Γ ρ ρ') :
    ∃ w, Eval ((ghR P M opE).realize P (.tm Γ t A) d) (ghEnvT ρ) w ∧
      M.srel A ρ (M.ev ρ t) w ∧ M.srel A ρ w (M.ev ρ' t) := by
  have H := GrModel.realize_sound (Pres.scoped_of_WF hP) (ghR_isRModel hP hM hop) d h
  simp only [GrModel.RHolds] at H
  have hl : M.argsRel Γ ρ ρ ρ :=
    ghArgsRel_trans hM Γ ρ ρ' ρ hρ (ghArgsRel_symm hM Γ ρ ρ' hρ)
  obtain ⟨b, hb, hE⟩ := H ρ ρ' _ (ghEnvT_argsE (P := P) (opE := opE) hl hρ)
  rw [ghR_sE, ghR_ev, ghR_ev] at hE
  exact ⟨b, hb, hE⟩

/-- **An equational derivation computes evidence.** If the checker accepts
`d` as a derivation of `Γ ⊢ t = u : A`, then `realize P (Γ ⊢ t = u : A) d`,
applied to `ghEnvT ρ` for an environment `ρ` of `Γ`, returns `w` in the
common class of `⟦t⟧ρ` and `⟦u⟧ρ`. -/
theorem ghR_realize_tmEq (hP : P.WF) (hM : M.IsModel P) (hop : ∀ f as, M.op f as = (opE f).den as)
    {Γ : Ctx} {t u : Tm} {A : Srt} {d : Deriv} (h : check P (.tmEq Γ t u A) d = true)
    {ρ : List Tree} (hρ : M.envRel Γ ρ ρ) :
    ∃ w, Eval ((ghR P M opE).realize P (.tmEq Γ t u A) d) (ghEnvT ρ) w ∧
      M.srel A ρ (M.ev ρ t) w ∧ M.srel A ρ w (M.ev ρ u) := by
  have H := GrModel.realize_sound (Pres.scoped_of_WF hP) (ghR_isRModel hP hM hop) d h
  simp only [GrModel.RHolds] at H
  obtain ⟨b, hb, hE⟩ := H ρ _ (ghEnvT_argsE (P := P) (opE := opE) hρ hρ)
  rw [ghR_sE, ghR_ev, ghR_ev] at hE
  exact ⟨b, hb, hE⟩

/-! ## Realizers are about classes, not values -/

/-- **A realizer depends only on the classes of the two sides**: replacing
`x`, `y` by related values does not change which trees realize `x = y`. -/
theorem ghR_E_resp (hM : M.IsModel P) {S : Nat} {as : List Tree} {x x' y y' w : Tree}
    (hx : M.rel S as x x') (hy : M.rel S as y y') :
    (ghR P M opE).E S as x y w ↔ (ghR P M opE).E S as x' y' w := by
  rw [ghR_E, ghR_E]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hM.trans _ _ _ _ _ (hM.symm _ _ _ _ hx) h1, hM.trans _ _ _ _ _ h2 hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hM.trans _ _ _ _ _ hx h1, hM.trans _ _ _ _ _ h2 (hM.symm _ _ _ _ hy)⟩

/-- Two realizers of one equation are equal in the PER. -/
theorem ghR_E_unique (hM : M.IsModel P) {S : Nat} {as : List Tree} {x y w w' : Tree}
    (h : (ghR P M opE).E S as x y w) (h' : (ghR P M opE).E S as x y w') : M.rel S as w w' := by
  rw [ghR_E] at h h'
  exact hM.trans _ _ _ _ _ (hM.symm _ _ _ _ h.1) h'.1

/-- **From `gkR` to `ghR`**: the first component of a realizer of `gkR` (the
pair of the two values) is a realizer of `ghR`, computed by `fstT`. -/
theorem ghR_of_gkR (hM : M.IsModel P) {S : Nat} {as : List Tree} {x y a : Tree}
    (h : (gkR P M opE).E S as x y a) : Eval fstT a x ∧ (ghR P M opE).E S as x y x := by
  obtain ⟨hr, rfl⟩ := (gkR_E S as x y a).1 h
  exact ⟨fstT_eval _ _, (ghR_E S as x y x).2 ⟨hM.trans _ _ _ _ _ hr (hM.symm _ _ _ _ hr), hr⟩⟩

/-- From `ghR` to `gkR` one needs the two values themselves: the realizer
`fork x y` of `gkR` is not a function of the evidence. -/
theorem ghR_to_gkR (hM : M.IsModel P) {S : Nat} {as : List Tree} {x y w : Tree}
    (h : (ghR P M opE).E S as x y w) : (gkR P M opE).E S as x y (.fork x y) := by
  rw [ghR_E] at h
  exact (gkR_E S as x y _).2 ⟨hM.trans _ _ _ _ _ h.1 h.2, rfl⟩

end

end Gat
end TreeCalculus

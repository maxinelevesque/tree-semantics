/-
# Generalized algebraic theories: Σ_F along an extension by equations

The restriction Δ_F of models along a morphism `F : P → Q` (`gmModel`, with
its action on homomorphisms in `GatMigHom`) has a left adjoint Σ_F in
functorial data migration: the free model of `Q` on a model of `P`. In
general it needs term models. This module constructs it for one class of
morphisms, the inclusion `P ⊆ P ++ E` of a simply sorted presentation into an
extension by equations, where the free model is a quotient, and proves the
adjunction.

**The class.** `ggSimple Q`: every sort symbol has no arguments, every sort
expression in a declaration is a sort symbol of `Q` applied to no arguments,
and there are no sort axioms (monoids, groups and rings are simply sorted, as
are many-sorted theories without dependent sorts). `ggEqExt P E`: every declaration of `E` is an equation `Δ ⊢ l = r : A`
whose two sides are terms of `P`, `Δ ⊢ l : A` and `Δ ⊢ r : A` being derivable
in `P`; so `E` adds neither sorts nor operations.

**The construction.** Models here interpret each sort by a partial
equivalence relation, so a quotient needs no new carrier: `Σ_F M`
(`ggSigmaModel`) has the carrier and the operations of `M`, and interprets
each sort by the least family of relations (`ggQuot`) that contains the
equality of `M` on the sorts of `Q`, is symmetric and transitive, is a
congruence for every operation, and contains every instance of every axiom of
`Q` at related arguments. It is a model of `Q` by construction
(`ggSigma_isModel`), and its elements are those of `M`: related elements were
already elements of `M` (`ggQuot_dom`), because the axioms of `E` are
equations between terms of `P`, whose values at elements are elements.

**The adjunction.** For a model `M` of `P` and a model `N` of `Q`, a function
`h` is a homomorphism `Σ_F M → N` of models of `Q` exactly when it is a
homomorphism `M → Δ_F N` of models of `P` (`ggSigma_adjunction`, with
`Δ_F N = gmModel (gmIdM P) N`, the restriction along the inclusion). So the
two hom-sets are equal as sets of functions, the bijection is the identity on
underlying functions, and naturality holds trivially; the unit `M → Δ_F Σ_F M`
is the identity function (`ggSigma_unit`), and every homomorphism
`M → Δ_F N` factors through it uniquely (`ggSigma_universal`). The work is in
the direction `M → Δ_F N` ⟹ `Σ_F M → N` (`ggQuot_hom`): by induction on the
closure, using that `N` satisfies the new equations and the fundamental lemma
of `GatMigHom` (a homomorphism commutes with the values of typed terms) at
the axiom instances.

* `ggSimpleSrt`, `ggSimpleDecl`, **`ggSimple`**, **`ggEqExt`**   the class of extensions
* `ggEqExt_get`, `ggEqExt_sort`, `ggEqExt_op`, `ggEqExt_ax`   symbols of `P ++ E` are symbols of `P`;
                                  its axioms have sides typed in `P`
* `ggArgsRel_of_get`, `ggEnv_simple`, `ggSrel_nil`, `ggIsModel_prefix`   bookkeeping
* **`ggQuot`**, **`ggSigmaModel`**   `Σ_F M`: the same carrier and operations, the generated
                                  congruence as equality
* **`ggSigma_isModel`**           `Σ_F M` is a model of `Q`
* `ggQuot_dom`                    the elements of `Σ_F M` are the elements of `M`
* **`ggQuot_hom`**                a homomorphism `M → N` of models of `P` maps related elements of
                                  `Σ_F M` to equal elements of `N`, for `N` a model of `Q`
* `ggSigma_adj`, `ggIsHom_incl_iff`
* **`ggSigma_adjunction`**        **`ggIsHom (P ++ E) (Σ_F M) N h ↔ ggIsHom P M (Δ_F N) h`**
* `ggSigma_unit`, **`ggSigma_universal`**   the unit is the identity, and the universal property

Not proved here. Σ_F for other morphisms: extensions that add sorts or
operations (which need terms over the model, i.e. free models of `P`), sort
axioms, dependent sorts (where identifying arguments identifies sorts, so the
closure would have to transport between sorts), and morphisms other than
inclusions. Π_F. Σ_F for models in sets: the quotient there changes the
carrier (a `Quot` type), which `SetModel V`, with one fixed universe, does not
accommodate without a change of universe; it is not done. The adjunction is
stated as an equality of hom-sets (an `↔` for each function), not packaged as
an adjunction of categories.
-/
import TreeCalculus.GatMigHom

namespace TreeCalculus
namespace Gat

universe u v

/-! ## Simply sorted presentations and extensions by equations -/

/-- A sort expression that is a sort symbol of `P` with no arguments,
applied to no arguments. -/
def ggSimpleSrt (P : Pres) (A : Srt) : Bool :=
  A.args.isEmpty && (match P[A.sym]? with
    | some (.sort []) => true
    | _ => false)

/-- A declaration of a simply sorted presentation. -/
def ggSimpleDecl (P : Pres) : Decl → Bool
  | .sort Δ => Δ.isEmpty
  | .op Δ B => Δ.all (ggSimpleSrt P) && ggSimpleSrt P B
  | .ax Δ _ _ A => Δ.all (ggSimpleSrt P) && ggSimpleSrt P A
  | .sortAx _ _ _ => false

/-- **A simply sorted presentation**: sort symbols take no arguments, every
sort expression in a declaration is one of them, and there are no sort
axioms. -/
def ggSimple (P : Pres) : Bool := P.all (ggSimpleDecl P)

/-- **An extension by equations**: every declaration of `E` is an equation
whose two sides are terms of `P`. -/
def ggEqExt (P E : Pres) : Prop :=
  ∀ D ∈ E, ∃ Δ l r A, D = .ax Δ l r A ∧ Derivable P (.tm Δ l A) ∧ Derivable P (.tm Δ r A)

theorem ggSimple_get {P : Pres} (h : ggSimple P = true) {k : Nat} {D : Decl}
    (hk : P[k]? = some D) : ggSimpleDecl P D = true :=
  List.all_eq_true.1 h D (List.mem_of_getElem? hk)

theorem ggSimpleSrt_args {P : Pres} {A : Srt} (h : ggSimpleSrt P A = true) : A.args = [] := by
  simp only [ggSimpleSrt, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1

theorem ggSimpleSrt_sort {P : Pres} {A : Srt} (h : ggSimpleSrt P A = true) :
    P[A.sym]? = some (.sort []) := by
  simp only [ggSimpleSrt, Bool.and_eq_true] at h
  have h2 := h.2
  split at h2
  · next hS => exact hS
  · exact absurd h2 (by simp)

theorem ggSimpleSrt_mem {P : Pres} {Δ : Ctx} (h : Δ.all (ggSimpleSrt P) = true) {i : Nat}
    {A : Srt} (hA : Δ[i]? = some A) : ggSimpleSrt P A = true :=
  List.all_eq_true.1 h A (List.mem_of_getElem? hA)

theorem ggEqExt_get {P E : Pres} (hE : ggEqExt P E) {k : Nat} {D : Decl}
    (h : (P ++ E)[k]? = some D) :
    P[k]? = some D ∨
      ∃ Δ l r A, D = .ax Δ l r A ∧ Derivable P (.tm Δ l A) ∧ Derivable P (.tm Δ r A) := by
  rcases Nat.lt_or_ge k P.length with hk | hk
  · left
    rwa [List.getElem?_append_left hk] at h
  · right
    rw [List.getElem?_append_right hk] at h
    exact hE D (List.mem_of_getElem? h)

theorem ggEqExt_sort {P E : Pres} (hE : ggEqExt P E) {k : Nat} {Δ : Ctx}
    (h : (P ++ E)[k]? = some (.sort Δ)) : P[k]? = some (.sort Δ) := by
  rcases ggEqExt_get hE h with h1 | ⟨_, _, _, _, e, _⟩
  · exact h1
  · cases e

theorem ggEqExt_op {P E : Pres} (hE : ggEqExt P E) {k : Nat} {Δ : Ctx} {B : Srt}
    (h : (P ++ E)[k]? = some (.op Δ B)) : P[k]? = some (.op Δ B) := by
  rcases ggEqExt_get hE h with h1 | ⟨_, _, _, _, e, _⟩
  · exact h1
  · cases e

/-- The axioms of an extension by equations of a well-formed `P` have sides
typed in `P`. -/
theorem ggEqExt_ax {P E : Pres} (hP : P.WF) (hE : ggEqExt P E) {k : Nat} {Δ : Ctx} {l r : Tm}
    {A : Srt} (h : (P ++ E)[k]? = some (.ax Δ l r A)) :
    Derivable P (.tm Δ l A) ∧ Derivable P (.tm Δ r A) := by
  rcases ggEqExt_get hE h with h1 | ⟨_, _, _, _, e, h2, h3⟩
  · have hw := hP k _ h1
    exact ⟨gm_derivable_take k hw.2.2.1, gm_derivable_take k hw.2.2.2⟩
  · cases e
    exact ⟨h2, h3⟩

section
variable {V : Type u} [Inhabited V]

theorem ggSrel_nil (M : Model V) (A : Srt) (h : A.args = []) (ρ : List V) :
    M.srel A ρ = M.rel A.sym [] := by
  simp [Model.srel, h]

/-- Related lists, entry by entry. -/
theorem ggArgsRel_of_get (M : Model V) (η : List V) : ∀ (Δ : Ctx) (xs ys : List V),
    xs.length = Δ.length → ys.length = Δ.length →
    (∀ i A, Δ[i]? = some A → M.srel A η (xs.getD i default) (ys.getD i default)) →
    M.argsRel Δ η xs ys
  | [], [], [], _, _, _ => by simp
  | [], _ :: _, _, hx, _, _ => by simp at hx
  | [], [], _ :: _, _, hy, _ => by simp at hy
  | _ :: _, [], _, hx, _, _ => by simp at hx
  | _ :: _, _ :: _, [], _, hy, _ => by simp at hy
  | A :: Δ, x :: xs, y :: ys, hx, hy, h => by
    rw [Model.argsRel_cons_cons]
    refine ⟨by simpa using h 0 A rfl, ?_⟩
    apply ggArgsRel_of_get M η Δ xs ys (by simpa using hx) (by simpa using hy)
    intro i B hB
    simpa using h (i + 1) B (by simpa using hB)

/-- Environments of a context of simple sorts, entry by entry. -/
theorem ggEnv_simple (M : Model V) {Q : Pres} {Δ : Ctx} (hΔ : Δ.all (ggSimpleSrt Q) = true)
    {η ρ ρ' : List V} (hl : ρ.length = Δ.length) (hl' : ρ'.length = Δ.length)
    (h : ∀ i A, Δ[i]? = some A → M.rel A.sym [] (ρ.getD i default) (ρ'.getD i default)) :
    M.argsRel Δ η ρ ρ' :=
  ggArgsRel_of_get M η Δ ρ ρ' hl hl' fun i A hA => by
    rw [ggSrel_nil M A (ggSimpleSrt_args (ggSimpleSrt_mem hΔ hA))]
    exact h i A hA

/-- A model of an extension is a model of the presentation it extends. -/
theorem ggIsModel_prefix {M : Model V} {P E : Pres} (h : M.IsModel (P ++ E)) : M.IsModel P :=
  ⟨h.symm, h.trans, fun k D hk => h.decl k D (gm_get_append E hk)⟩

/-! ## The free model: a quotient -/

/-- **The congruence generated in `M` by the declarations of `Q`**: the least
family of relations, one for each sort symbol, containing the equality of `M`
on the sorts of `Q`, symmetric and transitive, closed under every operation of
`Q`, and containing every instance of every axiom of `Q` at related
arguments. -/
inductive ggQuot (Q : Pres) (M : Model V) : Nat → V → V → Prop
  | base {S : Nat} {x y : V} : Q[S]? = some (.sort []) → M.rel S [] x y → ggQuot Q M S x y
  | symm {S : Nat} {x y : V} : ggQuot Q M S x y → ggQuot Q M S y x
  | trans {S : Nat} {x y z : V} : ggQuot Q M S x y → ggQuot Q M S y z → ggQuot Q M S x z
  | cong {f : Nat} {Δ : Ctx} {B : Srt} {ρ ρ' : List V} : Q[f]? = some (.op Δ B) →
      ρ.length = Δ.length → ρ'.length = Δ.length →
      (∀ i A, Δ[i]? = some A → ggQuot Q M A.sym (ρ.getD i default) (ρ'.getD i default)) →
      ggQuot Q M B.sym (M.op f ρ) (M.op f ρ')
  | ax {k : Nat} {Δ : Ctx} {l r : Tm} {A : Srt} {ρ : List V} : Q[k]? = some (.ax Δ l r A) →
      ρ.length = Δ.length →
      (∀ i A', Δ[i]? = some A' → ggQuot Q M A'.sym (ρ.getD i default) (ρ.getD i default)) →
      ggQuot Q M A.sym (M.ev ρ l) (M.ev ρ r)

/-- **`Σ_F M`**: the carrier and operations of `M`, with `ggQuot` as the
equality of every sort (sorts take no arguments, so the argument values are
ignored). -/
def ggSigmaModel (Q : Pres) (M : Model V) : Model V where
  rel S _ x y := ggQuot Q M S x y
  op := M.op

mutual
theorem ggSigma_ev (Q : Pres) (M : Model V) (ρ : List V) : ∀ t : Tm,
    (ggSigmaModel Q M).ev ρ t = M.ev ρ t
  | .var i => by simp
  | .op f ts => by
    simp only [Model.ev_op]
    exact congrArg (M.op f) (ggSigma_evL Q M ρ ts)
theorem ggSigma_evL (Q : Pres) (M : Model V) (ρ : List V) : ∀ ts : List Tm,
    (ggSigmaModel Q M).evL ρ ts = M.evL ρ ts
  | [] => by simp
  | t :: ts => by
    simp only [Model.evL_cons]
    rw [ggSigma_ev Q M ρ t, ggSigma_evL Q M ρ ts]
end

/-- **`Σ_F M` is a model of `Q`**, for every `M`, when `Q` is simply sorted
(of that, the proof uses only that `Q` has no sort axioms). -/
theorem ggSigma_isModel {Q : Pres} {M : Model V} (hQ : ggSimple Q = true) :
    (ggSigmaModel Q M).IsModel Q where
  symm := fun _ _ _ _ h => ggQuot.symm h
  trans := fun _ _ _ _ _ h1 h2 => ggQuot.trans h1 h2
  decl := by
    intro k D hk
    cases D with
    | sort Δ =>
      intro ρ ρ' _ x y
      exact Iff.rfl
    | op Δ B =>
      intro ρ ρ' hρ
      have hl := Model.argsRel_length _ hρ
      exact ggQuot.cong hk hl.1 hl.2 (fun i A hA => Model.argsRel_get _ hρ hA)
    | ax Δ l r A =>
      intro ρ hρ
      show ggQuot Q M A.sym ((ggSigmaModel Q M).ev ρ l) ((ggSigmaModel Q M).ev ρ r)
      rw [ggSigma_ev, ggSigma_ev]
      exact ggQuot.ax hk (Model.argsRel_length _ hρ).1 (fun i A' hA => Model.argsRel_get _ hρ hA)
    | sortAx Δ A B =>
      have := ggSimple_get hQ hk
      simp [ggSimpleDecl] at this

/-- **The elements of `Σ_F M` are the elements of `M`**: elements related by
the generated congruence are elements of `M` of that sort. -/
theorem ggQuot_dom {P E : Pres} {M : Model V} (hP : P.WF) (hE : ggEqExt P E)
    (hs : ggSimple (P ++ E) = true) (hM : M.IsModel P) {S : Nat} {x y : V}
    (hq : ggQuot (P ++ E) M S x y) : M.rel S [] x x ∧ M.rel S [] y y := by
  induction hq with
  | base _ hxy =>
    exact ⟨hM.trans _ _ _ _ _ hxy (hM.symm _ _ _ _ hxy),
      hM.trans _ _ _ _ _ (hM.symm _ _ _ _ hxy) hxy⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | @cong f Δ B ρ ρ' hf hl hl' _ ih =>
    have hfP := ggEqExt_op hE hf
    have hD := ggSimple_get hs hf
    simp only [ggSimpleDecl, Bool.and_eq_true] at hD
    have hρ : M.envRel Δ ρ ρ := ggEnv_simple M hD.1 hl hl (fun i A hA => (ih i A hA).1)
    have hρ' : M.envRel Δ ρ' ρ' := ggEnv_simple M hD.1 hl' hl' (fun i A hA => (ih i A hA).2)
    have e1 := hM.decl f _ hfP ρ ρ hρ
    have e2 := hM.decl f _ hfP ρ' ρ' hρ'
    rw [ggSrel_nil M B (ggSimpleSrt_args hD.2)] at e1 e2
    exact ⟨e1, e2⟩
  | @ax k Δ l r A ρ hk hl _ ih =>
    have hD := ggSimple_get hs hk
    simp only [ggSimpleDecl, Bool.and_eq_true] at hD
    have hρ : M.envRel Δ ρ ρ := ggEnv_simple M hD.1 hl hl (fun i A hA => (ih i A hA).1)
    obtain ⟨hlT, hrT⟩ := ggEqExt_ax hP hE hk
    have H1 := Model.sound_of_WF hP hM hlT
    have H2 := Model.sound_of_WF hP hM hrT
    simp only [Model.Holds] at H1 H2
    have e1 := H1 ρ ρ hρ
    have e2 := H2 ρ ρ hρ
    rw [ggSrel_nil M A (ggSimpleSrt_args hD.2)] at e1 e2
    exact ⟨e1, e2⟩

end

/-! ## The adjunction -/

section
variable {V : Type u} {W : Type v} [Inhabited V] [Inhabited W]
variable {P E : Pres} {M : Model V} {N : Model W} {h : V → W}

/-- **The hard direction**: a homomorphism `M → N` of models of `P`, into a
model `N` of `P ++ E`, maps elements related in `Σ_F M` to equal elements of
`N`. -/
theorem ggQuot_hom (hP : P.WF) (hE : ggEqExt P E) (hs : ggSimple (P ++ E) = true)
    (hM : M.IsModel P) (hN : N.IsModel (P ++ E)) (hh : ggIsHom P M N h) {S : Nat} {x y : V}
    (hq : ggQuot (P ++ E) M S x y) : N.rel S [] (h x) (h y) := by
  have hNP : N.IsModel P := ggIsModel_prefix hN
  induction hq with
  | base hS hxy =>
    exact hh.sort _ [] (ggEqExt_sort hE hS) [] (by simp [Model.envRel]) _ _ hxy
  | symm _ ih => exact hN.symm _ _ _ _ ih
  | trans _ _ ih1 ih2 => exact hN.trans _ _ _ _ _ ih1 ih2
  | @cong f Δ B ρ ρ' hf hl hl' hent ih =>
    have hfP := ggEqExt_op hE hf
    have hD := ggSimple_get hs hf
    simp only [ggSimpleDecl, Bool.and_eq_true] at hD
    have hB := ggSimpleSrt_args hD.2
    have hρ : M.envRel Δ ρ ρ :=
      ggEnv_simple M hD.1 hl hl (fun i A hA => (ggQuot_dom hP hE hs hM (hent i A hA)).1)
    have hρ' : M.envRel Δ ρ' ρ' :=
      ggEnv_simple M hD.1 hl' hl' (fun i A hA => (ggQuot_dom hP hE hs hM (hent i A hA)).2)
    have hNρ : N.envRel Δ (ρ.map h) (ρ'.map h) :=
      ggEnv_simple N hD.1 (by simp [hl]) (by simp [hl']) (fun i A hA => by
        have hi : i < ρ.length := by rw [hl]; exact lt_of_getElem?_some hA
        have hi' : i < ρ'.length := by rw [hl']; exact lt_of_getElem?_some hA
        rw [gm_getD_map h ρ i hi default default, gm_getD_map h ρ' i hi' default default]
        exact ih i A hA)
    have e1 := hh.op f Δ B hfP ρ hρ
    have e2 := hh.op f Δ B hfP ρ' hρ'
    have e3 := hN.decl f _ hf (ρ.map h) (ρ'.map h) hNρ
    rw [ggSrel_nil N B hB] at e1 e2 e3
    exact hN.trans _ _ _ _ _ e1 (hN.trans _ _ _ _ _ e3 (hN.symm _ _ _ _ e2))
  | @ax k Δ l r A ρ hk hl hent ih =>
    have hD := ggSimple_get hs hk
    simp only [ggSimpleDecl, Bool.and_eq_true] at hD
    have hA := ggSimpleSrt_args hD.2
    have hρ : M.envRel Δ ρ ρ :=
      ggEnv_simple M hD.1 hl hl (fun i A' hA' => (ggQuot_dom hP hE hs hM (hent i A' hA')).1)
    have hNρ : N.envRel Δ (ρ.map h) (ρ.map h) :=
      ggEnv_simple N hD.1 (by simp [hl]) (by simp [hl]) (fun i A' hA' => by
        have hi : i < ρ.length := by rw [hl]; exact lt_of_getElem?_some hA'
        rw [gm_getD_map h ρ i hi default default]
        exact ih i A' hA')
    obtain ⟨hlT, hrT⟩ := ggEqExt_ax hP hE hk
    have e1 := ggHom_tm hP hM hNP hh hlT ρ hρ
    have e2 := ggHom_tm hP hM hNP hh hrT ρ hρ
    have e3 := hN.decl k _ hk (ρ.map h) hNρ
    rw [ggSrel_nil N A hA] at e1 e2 e3
    exact hN.trans _ _ _ _ _ e1 (hN.trans _ _ _ _ _ e3 (hN.symm _ _ _ _ e2))

/-- The adjunction with `N` read as a model of `P` directly. -/
theorem ggSigma_adj (hP : P.WF) (hE : ggEqExt P E) (hs : ggSimple (P ++ E) = true)
    (hM : M.IsModel P) (hN : N.IsModel (P ++ E)) :
    ggIsHom (P ++ E) (ggSigmaModel (P ++ E) M) N h ↔ ggIsHom P M N h := by
  constructor
  · intro hh
    refine ⟨?_, ?_⟩
    · intro S Δ hS ρ hρ x y hxy
      have hSQ := gm_get_append E hS
      have hD := ggSimple_get hs hSQ
      simp only [ggSimpleDecl, List.isEmpty_iff] at hD
      subst hD
      cases ρ with
      | nil => exact hh.sort S [] hSQ [] (by simp [Model.envRel]) x y (ggQuot.base hSQ hxy)
      | cons _ _ => simp [Model.envRel, Model.argsRel] at hρ
    · intro f Δ B hf ρ hρ
      have hfQ := gm_get_append E hf
      have hD := ggSimple_get hs hfQ
      simp only [ggSimpleDecl, Bool.and_eq_true] at hD
      have hl := (M.argsRel_length hρ).1
      have hρS : (ggSigmaModel (P ++ E) M).envRel Δ ρ ρ :=
        ggEnv_simple _ hD.1 hl hl (fun i A hA => by
          have hAs := ggSimpleSrt_mem hD.1 hA
          have e := M.argsRel_get hρ hA
          rw [ggSrel_nil M A (ggSimpleSrt_args hAs)] at e
          exact ggQuot.base (ggSimpleSrt_sort hAs) e)
      exact hh.op f Δ B hfQ ρ hρS
  · intro hh
    refine ⟨?_, ?_⟩
    · intro S Δ hS ρ hρ x y hxy
      have hD := ggSimple_get hs hS
      simp only [ggSimpleDecl, List.isEmpty_iff] at hD
      subst hD
      cases ρ with
      | nil => exact ggQuot_hom hP hE hs hM hN hh hxy
      | cons _ _ => simp [Model.envRel, Model.argsRel] at hρ
    · intro f Δ B hf ρ hρ
      have hfP := ggEqExt_op hE hf
      have hD := ggSimple_get hs hf
      simp only [ggSimpleDecl, Bool.and_eq_true] at hD
      have hl := (Model.argsRel_length _ hρ).1
      have hρM : M.envRel Δ ρ ρ := ggEnv_simple M hD.1 hl hl
        (fun i A hA => (ggQuot_dom hP hE hs hM (Model.argsRel_get _ hρ hA)).1)
      exact hh.op f Δ B hfP ρ hρM

omit [Inhabited W] in
/-- The identity substitution evaluates to the environment. -/
theorem ggIds_evC (N : Model W) (vs : List W) : (gmIds vs.length).map (N.gmEvC vs) = vs := by
  apply List.ext_getElem
  · simp [gmIds]
  · intro j h1 h2
    simp [gmIds, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Restriction along the inclusion `gmIdM P` does not change the symbols of
`P` at arguments of the right length. -/
theorem ggIsHom_incl_iff (hP : P.WF) : ggIsHom P M (gmModel (gmIdM P) N) h ↔ ggIsHom P M N h := by
  have eRel : ∀ {S : Nat} {Δ : Ctx} (vs : List W), P[S]? = some (.sort Δ) → vs.length = Δ.length →
      (gmModel (gmIdM P) N).rel S vs = N.rel S vs := by
    intro S Δ vs hS hl
    simp only [gmModel, gm_id_sortImg hS]
    rw [← hl, ggIds_evC]
  have eOp : ∀ {f : Nat} {Δ : Ctx} {B : Srt} (vs : List W), P[f]? = some (.op Δ B) → vs.length = Δ.length →
      (gmModel (gmIdM P) N).op f vs = N.op f vs := by
    intro f Δ B vs hf hl
    simp only [gmModel, gm_id_opImg hf, Model.gmEvC_op]
    rw [← hl, ggIds_evC]
  have eSrel : ∀ {f : Nat} {Δ : Ctx} {B : Srt} (vs : List W), P[f]? = some (.op Δ B) →
      (gmModel (gmIdM P) N).srel B vs = N.srel B vs := by
    intro f Δ B vs hf
    have har := gm_arity_of_WF hP f _ hf
    simp only [gmArityDecl, Bool.and_eq_true] at har
    rw [gm_srel, gm_id_srt P B har.2]
  constructor
  · intro hh
    refine ⟨?_, ?_⟩
    · intro S Δ hS ρ hρ x y hxy
      have := hh.sort S Δ hS ρ hρ x y hxy
      rwa [eRel _ hS (by simp [(M.argsRel_length hρ).1])] at this
    · intro f Δ B hf ρ hρ
      have := hh.op f Δ B hf ρ hρ
      rwa [eSrel _ hf, eOp _ hf (by simp [(M.argsRel_length hρ).1])] at this
  · intro hh
    refine ⟨?_, ?_⟩
    · intro S Δ hS ρ hρ x y hxy
      rw [eRel _ hS (by simp [(M.argsRel_length hρ).1])]
      exact hh.sort S Δ hS ρ hρ x y hxy
    · intro f Δ B hf ρ hρ
      rw [eSrel _ hf, eOp _ hf (by simp [(M.argsRel_length hρ).1])]
      exact hh.op f Δ B hf ρ hρ

/-- **The adjunction Σ_F ⊣ Δ_F** along the inclusion `P ⊆ P ++ E` of a
well-formed presentation into a simply sorted extension by equations: for a
model `M` of `P` and a model `N` of `P ++ E`, the homomorphisms
`Σ_F M → N` and `M → Δ_F N` are the same functions. -/
theorem ggSigma_adjunction (hP : P.WF) (hE : ggEqExt P E) (hs : ggSimple (P ++ E) = true)
    (hM : M.IsModel P) (hN : N.IsModel (P ++ E)) :
    ggIsHom (P ++ E) (ggSigmaModel (P ++ E) M) N h ↔ ggIsHom P M (gmModel (gmIdM P) N) h :=
  (ggSigma_adj hP hE hs hM hN).trans (ggIsHom_incl_iff hP).symm

end

section
variable {V : Type u} {W : Type v} [Inhabited V] [Inhabited W]
variable {P E : Pres} {M : Model V}

/-- **The unit** `M → Δ_F Σ_F M` is the identity function. -/
theorem ggSigma_unit (hP : P.WF) (hE : ggEqExt P E) (hs : ggSimple (P ++ E) = true)
    (hM : M.IsModel P) :
    ggIsHom P M (gmModel (gmIdM P) (ggSigmaModel (P ++ E) M)) id :=
  (ggSigma_adjunction hP hE hs hM (ggSigma_isModel hs)).1 (ggIsHom_id (ggSigma_isModel hs))

/-- **The universal property**: every homomorphism `h : M → Δ_F N` factors
uniquely through the unit as a homomorphism `Σ_F M → N` of models of
`P ++ E`. (The unit is the identity function, so the factorization is `h`
itself and uniqueness is immediate; the content is `ggSigma_adjunction`.) -/
theorem ggSigma_universal {N : Model W} {h : V → W} (hP : P.WF) (hE : ggEqExt P E)
    (hs : ggSimple (P ++ E) = true) (hM : M.IsModel P) (hN : N.IsModel (P ++ E))
    (hh : ggIsHom P M (gmModel (gmIdM P) N) h) :
    ∃ g : V → W, (ggIsHom (P ++ E) (ggSigmaModel (P ++ E) M) N g ∧ g ∘ id = h) ∧
      ∀ g' : V → W, ggIsHom (P ++ E) (ggSigmaModel (P ++ E) M) N g' ∧ g' ∘ id = h → g' = g :=
  ⟨h, ⟨(ggSigma_adjunction hP hE hs hM hN).2 hh, rfl⟩, fun _ hg' => hg'.2⟩

end

end Gat
end TreeCalculus

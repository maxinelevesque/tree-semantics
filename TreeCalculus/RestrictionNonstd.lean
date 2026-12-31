/-
# A non-standard tree object: the tree model is not initial

The open question is whether a syntactic category of first-order programs is
initial among restriction categories with a tree object and iteration. The
tree model of `TreeCalculus.RestrictionTrees`, whose equality of programs is
Kleene equality of evaluation relations, is the obvious candidate. This module
shows that with the axioms of `TreeCalculus.Restriction` (a cartesian
restriction category, a tree object, least solutions of well-formed programs)
it is not initial.

The witness is a second model: all partial maps on the normal finite tree
expressions with one additional leaf symbol `om`, standing for the infinite
chain of stems, with `st om = om` (`ntK`, `NTMap`); so besides `om` the carrier
also contains trees with `om` beneath forks. The constructors are still jointly bijective, so this is a
tree object, and least solutions exist by the generic construction. The
programs `idProg` (`f x = x`) and `copyProg` (copy a tree by structural
recursion) have the same least solution in the tree model, the identity of
`D`; in the non-standard model the copy diverges on `om` and the identity does
not. So no map of endomorphisms of `D` that preserves least solutions goes from
the tree model to the non-standard one, and in particular no functor of
models does.

* `NT`, `NT.st`, `NT.Normal`, `ntK`, `NTMap`   trees with an infinite stem chain
* `nt_hasLeastSolutions`                  the non-standard model has the iteration axiom
* `idProg`, `copyBody`, `copyProg`        two programs, Kleene equal on finite trees
* `tree_copy_eq_id`                       equal least solutions in the tree model
* `copy_om_undefined`, `nt_copy_ne_id`    different least solutions in the non-standard model
* `LeastSolMap`                           maps of endomorphisms preserving least solutions
* **`tree_not_initial`**                  there is none from the tree model to the non-standard one

Not proved here: that every functor of models restricts to a `LeastSolMap`
(this is immediate for a functor that preserves `D` strictly, but functors are
not formalized); and anything positive about initiality. Induction axioms
that rule out `om` are studied in `TreeCalculus.RestrictionInduction`: under
them `copy` and `id` agree in every model, and for concrete models they are
equivalent to initiality; for abstract models they do not suffice, by an
argument given there outside Lean.
-/
import TreeCalculus.RestrictionTrees

namespace TreeCalculus
namespace Restriction
namespace Par

universe u v u' v'

open Tree RCat CartRCat TreeCat

/-! ## Trees with an infinite stem chain -/

/-- Finite trees with one more leaf `om`, which stands for the infinite chain
`stem (stem (stem ⋯))`: the stem of `om` is `om`. -/
inductive NT where
  | leaf : NT
  | om : NT
  | stem : NT → NT
  | fork : NT → NT → NT

namespace NT

/-- The stem constructor of the carrier: `st om = om`. -/
def st : NT → NT
  | .om => .om
  | t => .stem t

theorem st_of_ne {t : NT} (h : t ≠ .om) : st t = .stem t := by
  cases t with
  | om => exact absurd rfl h
  | _ => rfl

theorem eq_om_of_st {t : NT} (h : st t = .om) : t = .om := by
  cases t with
  | om => rfl
  | _ => cases h

/-- Normal elements: `stem om` is not normal, since it is written `om`. -/
inductive Normal : NT → Prop where
  | leaf : Normal .leaf
  | om : Normal .om
  | stem {t : NT} : Normal t → t ≠ .om → Normal (.stem t)
  | fork {a b : NT} : Normal a → Normal b → Normal (.fork a b)

theorem normal_st {t : NT} (h : Normal t) : Normal (st t) := by
  by_cases ht : t = .om
  · subst ht
    exact .om
  · rw [st_of_ne ht]
    exact .stem h ht

end NT

/-- The carrier of normal `NT`s. The constructors are jointly bijective onto it,
so it carries a tree object, but it is not the initial algebra: `om` is not
built from `leaf` by finitely many constructors. -/
abbrev ntK : Carrier where
  N := NT
  lf := .leaf
  st := NT.st
  fk := .fork
  D := NT.Normal
  fk_inj h := by cases h; exact ⟨rfl, rfl⟩
  lf_ne_fk _ _ h := by cases h
  D_lf := .leaf
  D_st h := NT.normal_st h
  D_fk ha hb := .fork ha hb
  D_cases {d} h := by
    cases h with
    | leaf => exact .inl rfl
    | om => exact .inr (.inl ⟨.om, .om, rfl⟩)
    | stem ht hne => exact .inr (.inl ⟨_, ht, (NT.st_of_ne hne).symm⟩)
    | fork ha hb => exact .inr (.inr ⟨_, _, ha, hb, rfl⟩)
  st_inj {u u'} _ _ h := by
    by_cases hu : u = .om
    · subst hu
      exact (NT.eq_om_of_st h.symm).symm
    · by_cases hu' : u' = .om
      · subst hu'
        exact NT.eq_om_of_st h
      · rw [NT.st_of_ne hu, NT.st_of_ne hu'] at h
        cases h
        rfl
  st_ne_lf {u} _ h := by
    by_cases hu : u = .om
    · subst hu
      cases h
    · rw [NT.st_of_ne hu] at h
      cases h
  st_ne_fk {u} _ _ _ h := by
    by_cases hu : u = .om
    · subst hu
      cases h
    · rw [NT.st_of_ne hu] at h
      cases h

/-- All partial maps on the non-standard trees. -/
abbrev NTMap : Type := Obj (Tracking.all ntK)

/-- **The non-standard model satisfies the iteration axiom.** -/
theorem nt_hasLeastSolutions : HasLeastSolutions NTMap :=
  hasLeastSolutions fun _ _ _ => trivial

/-! ## Two programs that are Kleene equal on finite trees -/

/-- The identity, as a program. -/
def idProg : List FO := [.var 0]

/-- The identity by structural recursion: copy a tree node by node. -/
def copyBody : FO :=
  .case (.var 0) .leaf (.stem (.call 0 (.var 0))) (.fork (.call 0 (.var 1)) (.call 0 (.var 0)))

def copyProg : List FO := [copyBody]

theorem idProg_wf : WFP idProg := by
  intro f body h
  match f, h with
  | 0, h => cases h; exact Nat.zero_lt_one

theorem copyProg_wf : WFP copyProg := by
  intro f body h
  match f, h with
  | 0, h =>
    cases h
    simp [WFE, copyBody, copyProg]

theorem copy_run_tree : ∀ a : Tree, Run copyProg [a] copyBody a
  | .leaf => Run.caseLeaf (Run.var rfl) Run.leaf
  | .stem u => Run.caseStem (Run.var rfl) (Run.stem (Run.call (Run.var rfl) rfl (copy_run_tree u)))
  | .fork u v => Run.caseFork (Run.var rfl)
      (Run.fork (Run.call (Run.var rfl) rfl (copy_run_tree u))
        (Run.call (Run.var rfl) rfl (copy_run_tree v)))

/-- In the tree model the least solutions of `copyProg` and `idProg` agree:
both are the identity of `D`. -/
theorem tree_copy_eq_id {φ ψ : Nat → PMap treeT .tree .tree}
    (hφ : IsLeastSol (C := TreeMap) copyProg φ) (hψ : IsLeastSol (C := TreeMap) idProg ψ) :
    φ 0 = ψ 0 := by
  refine PMap.ext fun a r => ?_
  rw [tree_leastSol_iff copyProg_wf hφ 0 a r, tree_leastSol_iff idProg_wf hψ 0 a r]
  constructor
  · rintro ⟨body, hb, h⟩
    cases hb
    rw [h.det (copy_run_tree a)]
    exact ⟨_, rfl, Run.var rfl⟩
  · rintro ⟨body, hb, h⟩
    cases hb
    cases h with
    | var hv =>
      cases hv
      exact ⟨_, rfl, copy_run_tree a⟩

/-- On `om`, every run of `copy` would contain a shorter run of `copy` on `om`. -/
theorem copy_om_aux {env : List ntK.N} {e : FO} {r : ntK.N} (h : RunC ntK copyProg env e r)
    (henv : env[0]? = some NT.om) :
    e ≠ copyBody ∧ e ≠ .stem (.call 0 (.var 0)) ∧ e ≠ .call 0 (.var 0) := by
  induction h with
  | var _ => exact ⟨nofun, nofun, nofun⟩
  | leaf => exact ⟨nofun, nofun, nofun⟩
  | stem _ ih =>
    refine ⟨nofun, fun he => ?_, nofun⟩
    cases he
    exact (ih henv).2.2 rfl
  | fork _ _ _ _ => exact ⟨nofun, nofun, nofun⟩
  | caseLeaf hs _ _ _ =>
    refine ⟨fun he => ?_, nofun, nofun⟩
    cases he
    cases hs with
    | var hv =>
      rw [henv] at hv
      cases hv
  | caseStem hs _ _ _ ih1 =>
    refine ⟨fun he => ?_, nofun, nofun⟩
    cases he
    cases hs with
    | var hv =>
      rw [henv] at hv
      have hu := NT.eq_om_of_st (Option.some.inj hv).symm
      subst hu
      exact (ih1 rfl).2.1 rfl
  | caseFork hs _ _ _ _ _ =>
    refine ⟨fun he => ?_, nofun, nofun⟩
    cases he
    cases hs with
    | var hv =>
      rw [henv] at hv
      cases hv
  | call ha hP _ _ ihb =>
    refine ⟨nofun, nofun, fun he => ?_⟩
    cases he
    cases ha with
    | var hv =>
      rw [henv] at hv
      cases hv
      cases hP
      exact (ihb rfl).1 rfl

theorem copy_om_undefined (r : NT) : ¬ RunC ntK copyProg [NT.om] copyBody r :=
  fun h => (copy_om_aux h rfl).1 rfl

/-- In the non-standard model the least solutions differ at `om`: the identity
is defined there, the copy is not. -/
theorem nt_copy_ne_id {φ ψ : Nat → PMap (Tracking.all ntK) .tree .tree}
    (hφ : IsLeastSol (C := NTMap) copyProg φ) (hψ : IsLeastSol (C := NTMap) idProg ψ) :
    φ 0 ≠ ψ 0 := by
  intro heq
  have h1 : (ψ 0).rel NT.om NT.om :=
    (IsLeastSol.rel_iff idProg_wf (fun _ => trivial) hψ 0 _ _).mpr
      ⟨NT.Normal.om, _, rfl, RunC.var rfl⟩
  rw [← heq] at h1
  obtain ⟨_, body, hb, hrun⟩ := (IsLeastSol.rel_iff copyProg_wf (fun _ => trivial) hφ 0 _ _).mp h1
  cases hb
  exact copy_om_undefined _ hrun

/-- A map on endomorphisms of the tree object that preserves least solutions of
well-formed programs. Every functor between models that preserves the tree
object and least solutions restricts to one. The two categories may live in
different universes. -/
structure LeastSolMap (C : Type u) [RCat.{u, v} C] [CartRCat C] [TreeCat C]
    (C' : Type u') [RCat.{u', v'} C'] [CartRCat C'] [TreeCat C'] where
  map : Hom (D : C) D → Hom (D : C') D
  preserves : ∀ P : List FO, WFP P → ∀ φ : Nat → Hom (D : C) D,
    IsLeastSol P φ → IsLeastSol P (fun f => map (φ f))

/-- **The tree model is not initial among models with least solutions.**
Kleene equality of programs is not a consequence of the axioms: `copyProg` and
`idProg` have equal least solutions in the tree model and different ones in
the non-standard model, which also has all least solutions. So there is no
map from the tree model to the non-standard model preserving least solutions.
The non-standard model fails the induction axioms of
`TreeCalculus.RestrictionInduction`, under which this pair is no longer
separated (`TreeCat.copy_eq_id`). -/
theorem tree_not_initial (F : LeastSolMap TreeMap NTMap) : False := by
  obtain ⟨φ, hφ⟩ := tree_hasLeastSolutions copyProg copyProg_wf
  obtain ⟨ψ, hψ⟩ := tree_hasLeastSolutions idProg idProg_wf
  exact nt_copy_ne_id (F.preserves _ copyProg_wf φ hφ) (F.preserves _ idProg_wf ψ hψ)
    (congrArg F.map (tree_copy_eq_id hφ hψ))

end Par
end Restriction
end TreeCalculus

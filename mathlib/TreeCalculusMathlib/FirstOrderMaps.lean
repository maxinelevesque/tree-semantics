import TreeCalculusMathlib.Category

namespace TreeCalculus.Tree
open Expr

/-- A unary partial map, specified extensionally by its single-valued graph. -/
structure UnaryPartialMap where
  graph : Tree → Tree → Prop
  singleValued : ∀ {x y z}, graph x y → graph x z → y = z

namespace UnaryPartialMap

def identity : UnaryPartialMap := ⟨Eq, fun h k => h.symm.trans k⟩

/-- First `f`, then `g`; divergence of either prevents an output. -/
def compose (g f : UnaryPartialMap) : UnaryPartialMap where
  graph x z := ∃ y, f.graph x y ∧ g.graph y z
  singleValued := by
    rintro x z z' ⟨y, hy, hz⟩ ⟨y', hy', hz'⟩
    cases f.singleValued hy hy'
    exact g.singleValued hz hz'

def TreeComputable (f : UnaryPartialMap) : Prop :=
  ∃ t, ∀ x y, f.graph x y ↔ Eval t x y

def FirstOrderDefinable (f : UnaryPartialMap) : Prop :=
  ∃ (P : List FO) (main : FO), WFP P ∧ P[1]? = some main ∧
    ∀ x y, f.graph x y ↔ Run P [x] main y

/-- Equality of classes of unary partial maps, with exact graphs in both directions. -/
theorem treeComputable_iff_firstOrderDefinable (f : UnaryPartialMap) :
    TreeComputable f ↔ FirstOrderDefinable f := exact_correspondence f.graph

/-- Literal equality of the predicates defining the two unary classes. -/
theorem treeComputable_eq_firstOrderDefinable : TreeComputable = FirstOrderDefinable :=
  funext fun f => propext (treeComputable_iff_firstOrderDefinable f)

theorem compT_eval_iff (g f x z : Tree) :
    Eval (compT g f) x z ↔ ∃ y, Eval f x y ∧ Eval g y z := by
  constructor
  · intro h
    have hh := lam_spec_conv (e := .app (.const g) (.app (.const f) (.var none))) h
    cases hh with
    | app hg hf hgz =>
      cases hg
      cases hf with
      | app hf hx hfy =>
        cases hf
        cases hx
        exact ⟨_, hfy, hgz⟩
  · rintro ⟨_y, hf, hg⟩
    exact compT_eval hf hg

theorem treeComputable_identity : TreeComputable identity :=
  ⟨idT, fun x _y => ⟨fun h => h ▸ idT_eval x, fun h => (h.det (idT_eval x)).symm⟩⟩

theorem treeComputable_compose {g f : UnaryPartialMap}
    (hg : TreeComputable g) (hf : TreeComputable f) : TreeComputable (compose g f) := by
  obtain ⟨tg, htg⟩ := hg
  obtain ⟨tf, htf⟩ := hf
  refine ⟨compT tg tf, fun x z => ?_⟩
  exact ⟨fun ⟨y, hy, hz⟩ => compT_eval ((htf x y).mp hy) ((htg y z).mp hz),
    fun h => let ⟨y, hy, hz⟩ := (compT_eval_iff tg tf x z).mp h
      ⟨y, (htf x y).mpr hy, (htg y z).mpr hz⟩⟩

theorem firstOrderDefinable_identity : FirstOrderDefinable identity :=
  (treeComputable_iff_firstOrderDefinable _).mp treeComputable_identity

theorem firstOrderDefinable_compose {g f : UnaryPartialMap}
    (hg : FirstOrderDefinable g) (hf : FirstOrderDefinable f) :
    FirstOrderDefinable (compose g f) :=
  (treeComputable_iff_firstOrderDefinable _).mp
    (treeComputable_compose ((treeComputable_iff_firstOrderDefinable _).mpr hg)
      ((treeComputable_iff_firstOrderDefinable _).mpr hf))

/-- The two unary classes coincide and each contains identity and is closed under composition.
No initiality claim about first-order models is made. -/
theorem unary_correspondence :
    (∀ f, TreeComputable f ↔ FirstOrderDefinable f) ∧
    TreeComputable identity ∧ FirstOrderDefinable identity ∧
    (∀ g f, TreeComputable g → TreeComputable f → TreeComputable (compose g f)) ∧
    (∀ g f, FirstOrderDefinable g → FirstOrderDefinable f →
      FirstOrderDefinable (compose g f)) :=
  ⟨treeComputable_iff_firstOrderDefinable, treeComputable_identity,
    firstOrderDefinable_identity, fun _ _ => treeComputable_compose,
    fun _ _ => firstOrderDefinable_compose⟩

end UnaryPartialMap
end TreeCalculus.Tree

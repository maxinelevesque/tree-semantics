/-
# Uniform contextual LTC dispatch and normal pattern instances

**`rule_dispatch`** presents all nine contextual simulations through the
source rule name, with three dispatch events plus K/W resource volume.
**`root_value_instance`** reconstructs the normal-value substitution of an
actual strict root contraction. The rules are LTC V5 [disp],
`disp-ic.md` §3.1; the table and contextual proof are independent.

Not proved here. The residual RHS applications are not evaluated here.
This theorem substitutes normal regions, not arbitrary pending computations.
-/

import TreeCalculus.LtcNetSoundI
import TreeCalculus.LtcNetSoundK
import TreeCalculus.LtcNetSoundC
import TreeCalculus.LtcNetSoundW
import TreeCalculus.LtcNetSoundB
import TreeCalculus.LtcNetSoundBp
import TreeCalculus.LtcNetSoundTl
import TreeCalculus.LtcNetSoundTs
import TreeCalculus.LtcNetSoundTf
import TreeCalculus.LtcNetSoundCharges

namespace TreeCalculus.Ltc.Interaction

/-- Function region selected by an LTC root rule [disp]. -/
def functionValue : Rule → (Nat → Tree) → Tree
  | .i, _ => (.fork .leaf .leaf)
  | .k, σ => (.fork .leaf (.stem (σ 0)))
  | .c, σ => (.fork .leaf (.fork (σ 0) (σ 1)))
  | .w, σ => (.fork (.stem .leaf) (σ 0))
  | .b, σ => (.fork (.stem (.stem (σ 0))) (σ 1))
  | .bp, σ => (.fork (.stem (.fork (σ 0) (σ 1))) (σ 2))
  | .tl, σ => (.fork (.fork (σ 0) (σ 1)) (σ 2))
  | .ts, σ => (.fork (.fork (σ 0) (σ 1)) (σ 2))
  | .tf, σ => (.fork (.fork (σ 0) (σ 1)) (σ 2))
/-- Evaluated argument selected by an LTC root rule [disp]. -/
def argumentValue : Rule → (Nat → Tree) → Tree
  | .i, σ => (σ 0)
  | .k, σ => (σ 1)
  | .c, σ => (σ 2)
  | .w, σ => (σ 1)
  | .b, σ => (σ 2)
  | .bp, σ => (σ 3)
  | .tl, _ => .leaf
  | .ts, σ => (.stem (σ 3))
  | .tf, σ => (.fork (σ 3) (σ 4))

/-- Resource propagation beyond the three contextual dispatch interactions. -/
def resourceCost (r : Rule) (σ : Nat → Tree) : Nat :=
  (if r = .w then Ix.Region.volume (σ 1) else 0) +
  (if r = .k then Ix.Region.volume (σ 1) else 0)

/-- Every LTC root rule has its exact contextual simulation [disp]. -/
theorem rule_dispatch (r : Rule) (σ : Nat → Tree) :
    DispatchAt (functionValue r σ) (argumentValue r σ)
      (Pattern.valueSyntax σ r.rhs) (3 + resourceCost r σ) := by
  cases r with
  | i =>
    intro N a fs xs q hw ha hf hx hn hq ho
    obtain ⟨G, vs, hs, hv, hc⟩ := apply_i (σ 0) N a fs xs q hw ha hf hx hn hq ho
    exact ⟨G, vs, hs, ⟨.value hv.shape, hv.distinct, hv.external⟩, hc⟩

  | k =>
    simpa only [functionValue, argumentValue, Rule.rhs, Pattern.valueSyntax, resourceCost,
      reduceCtorEq, ite_true, ite_false, Nat.add_zero, Nat.zero_add] using
      dispatch_k (σ 0) (σ 1)
  | c =>
    simpa only [functionValue, argumentValue, Rule.rhs, Pattern.valueSyntax, resourceCost,
      reduceCtorEq, ite_true, ite_false, Nat.add_zero, Nat.zero_add] using
      dispatch_c (σ 0) (σ 1) (σ 2)
  | w =>
    simpa only [functionValue, argumentValue, Rule.rhs, Pattern.valueSyntax, resourceCost,
      reduceCtorEq, ite_true, ite_false, Nat.add_zero, Nat.zero_add] using
      dispatch_w (σ 0) (σ 1)
  | b =>
    simpa only [functionValue, argumentValue, Rule.rhs, Pattern.valueSyntax, resourceCost,
      reduceCtorEq, ite_true, ite_false, Nat.add_zero, Nat.zero_add] using
      dispatch_b (σ 0) (σ 1) (σ 2)
  | bp =>
    simpa only [functionValue, argumentValue, Rule.rhs, Pattern.valueSyntax, resourceCost,
      reduceCtorEq, ite_true, ite_false, Nat.add_zero, Nat.zero_add] using
      dispatch_bp (σ 0) (σ 1) (σ 2) (σ 3)
  | tl =>
    simpa only [functionValue, argumentValue, Rule.rhs, Pattern.valueSyntax, resourceCost,
      reduceCtorEq, ite_true, ite_false, Nat.add_zero, Nat.zero_add] using
      dispatch_tl (σ 0) (σ 1) (σ 2)
  | ts =>
    simpa only [functionValue, argumentValue, Rule.rhs, Pattern.valueSyntax, resourceCost,
      reduceCtorEq, ite_true, ite_false, Nat.add_zero, Nat.zero_add] using
      dispatch_ts (σ 0) (σ 1) (σ 2) (σ 3)
  | tf =>
    simpa only [functionValue, argumentValue, Rule.rhs, Pattern.valueSyntax, resourceCost,
      reduceCtorEq, ite_true, ite_false, Nat.add_zero, Nat.zero_add] using
      dispatch_tf (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)

/-- Operator at the outer application of a source redex. -/
def sourceOperator : Tm → Tm
  | .A f _ => f
  | .L => .L

/-- Argument at the outer application of a source redex. -/
def sourceArgument : Tm → Tm
  | .A _ x => x
  | .L => .L

/-- Every strict root contraction is a normal-value instance of its template [disp]. -/
theorem root_value_instance {src rhs : Tm} {r : Rule} {c d : Nat}
    (h : Root src rhs r c d) :
    Nf (sourceOperator src) → Nf (sourceArgument src) →
    ∃ σ : Nat → Tree,
      treeOf (sourceOperator src) = functionValue r σ ∧
      treeOf (sourceArgument src) = argumentValue r σ ∧
      rhs = r.rhs.inst (fun i => valueTerm (σ i)) ∧
      c = (if r = .w then Ix.Region.volume (σ 1) else 0) ∧
      d = (if r = .k then Ix.Region.volume (σ 1) else 0) :=
  match h with

  | .i v0 => by
    intro hf hx
    have hv0 : Nf v0 := hx
    refine ⟨(fun i => match i with  | _ => treeOf v0), rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Rule.rhs, Pattern.inst, valueTerm_treeOf hv0]
    · rfl
    · rfl
  | .k v0 v1 => by
    intro hf hx
    have hv0 : Nf v0 := nf_argument (nf_argument hf)
    have hv1 : Nf v1 := hx
    refine ⟨(fun i => match i with | 0 => treeOf v0 | _ => treeOf v1), rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Rule.rhs, Pattern.inst, valueTerm_treeOf hv0]
    · rfl
    · have he := valueTerm_size (treeOf v1)
      rw [valueTerm_treeOf hv1] at he
      exact he
  | .c v0 v1 v2 => by
    intro hf hx
    have hv0 : Nf v0 := nf_first (nf_argument hf)
    have hv1 : Nf v1 := nf_argument (nf_argument hf)
    have hv2 : Nf v2 := hx
    refine ⟨(fun i => match i with | 0 => treeOf v0 | 1 => treeOf v1 | _ => treeOf v2), rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Rule.rhs, Pattern.inst, valueTerm_treeOf hv0, valueTerm_treeOf hv1, valueTerm_treeOf hv2]
    · rfl
    · rfl
  | .w v0 v1 => by
    intro hf hx
    have hv0 : Nf v0 := nf_argument hf
    have hv1 : Nf v1 := hx
    refine ⟨(fun i => match i with | 0 => treeOf v0 | _ => treeOf v1), rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Rule.rhs, Pattern.inst, valueTerm_treeOf hv0, valueTerm_treeOf hv1]
    · have he := valueTerm_size (treeOf v1)
      rw [valueTerm_treeOf hv1] at he
      exact he
    · rfl
  | .b v0 v1 v2 => by
    intro hf hx
    have hv0 : Nf v0 := nf_argument (nf_argument (nf_first hf))
    have hv1 : Nf v1 := nf_argument hf
    have hv2 : Nf v2 := hx
    refine ⟨(fun i => match i with | 0 => treeOf v0 | 1 => treeOf v1 | _ => treeOf v2), rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Rule.rhs, Pattern.inst, valueTerm_treeOf hv0, valueTerm_treeOf hv1, valueTerm_treeOf hv2]
    · rfl
    · rfl
  | .bp v0 v1 v2 v3 => by
    intro hf hx
    have hv0 : Nf v0 := nf_first (nf_argument (nf_first hf))
    have hv1 : Nf v1 := nf_argument (nf_argument (nf_first hf))
    have hv2 : Nf v2 := nf_argument hf
    have hv3 : Nf v3 := hx
    refine ⟨(fun i => match i with | 0 => treeOf v0 | 1 => treeOf v1 | 2 => treeOf v2 | _ => treeOf v3), rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Rule.rhs, Pattern.inst, valueTerm_treeOf hv0, valueTerm_treeOf hv1, valueTerm_treeOf hv2, valueTerm_treeOf hv3]
    · rfl
    · rfl
  | .tl v0 v1 v2 => by
    intro hf hx
    have hv0 : Nf v0 := nf_first (nf_first hf)
    have hv1 : Nf v1 := nf_argument (nf_first hf)
    have hv2 : Nf v2 := nf_argument hf
    refine ⟨(fun i => match i with | 0 => treeOf v0 | 1 => treeOf v1 | _ => treeOf v2), rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Rule.rhs, Pattern.inst, valueTerm_treeOf hv0, valueTerm_treeOf hv1, valueTerm_treeOf hv2]
    · rfl
    · rfl
  | .ts v0 v1 v2 v3 => by
    intro hf hx
    have hv0 : Nf v0 := nf_first (nf_first hf)
    have hv1 : Nf v1 := nf_argument (nf_first hf)
    have hv2 : Nf v2 := nf_argument hf
    have hv3 : Nf v3 := nf_argument hx
    refine ⟨(fun i => match i with | 0 => treeOf v0 | 1 => treeOf v1 | 2 => treeOf v2 | _ => treeOf v3), rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Rule.rhs, Pattern.inst, valueTerm_treeOf hv0, valueTerm_treeOf hv1, valueTerm_treeOf hv2, valueTerm_treeOf hv3]
    · rfl
    · rfl
  | .tf v0 v1 v2 v3 v4 => by
    intro hf hx
    have hv0 : Nf v0 := nf_first (nf_first hf)
    have hv1 : Nf v1 := nf_argument (nf_first hf)
    have hv2 : Nf v2 := nf_argument hf
    have hv3 : Nf v3 := nf_first hx
    have hv4 : Nf v4 := nf_argument hx
    refine ⟨(fun i => match i with | 0 => treeOf v0 | 1 => treeOf v1 | 2 => treeOf v2 | 3 => treeOf v3 | _ => treeOf v4), rfl, rfl, ?_, ?_, ?_⟩
    · simp only [Rule.rhs, Pattern.inst, valueTerm_treeOf hv0, valueTerm_treeOf hv1, valueTerm_treeOf hv2, valueTerm_treeOf hv3, valueTerm_treeOf hv4]
    · rfl
    · rfl

end TreeCalculus.Ltc.Interaction

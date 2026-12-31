/-
# Canonical local acceptance of every finite rule instance

**`rpu14SchemaNode_accept`** proves actual local-check acceptance of a
constructed rule node from its exact variable count and literal smaller
children. Every required premise label is checked against the same stored
assignment used by the conclusion, and the complete framing is reconstructed.

Not proved here. Global canonical certificate generation for every original
accepted source and its full compiler/resource derivation is still required.
-/
import TreeCalculus.ReflPolyUniformCertNode

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14SchemaNode_accept (schema : Rpu14Schema) (tag : Nat) (values children : List Tree)
    (hv : values.length=schema.arity) (hc : children.length=schema.premises.length)
    (hn : ∀ child, child∈children → ∃ payload, child=fork rpu14ProofMarker payload)
    (hl : ∀ (j : Nat) (p : Rpu14Pattern), schema.premises[j]?=some p →
      rpu14CertLabel ((children[j]?).getD leaf)=p.value (fun i => (values[i]?).getD leaf))
    (parameter : Tree) :
    (rpu14Schema_pred tag schema).value
      (fork (rpu14Schema_node schema tag values children) parameter)=true := by
  unfold rpu14Schema_pred
  apply (rpu14PredAll_true _ _).mpr
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · simp only [Rpu14CertPred.value,decide_eq_true_eq]
    simp only [Rpu14CertTerm.value,rpu14FrameTerm_value,List.map_cons,List.map_nil,
      List.map_map,rpu14FrameTermAt_value,rpu14CertNodeTerm,
      rpu14CertPayloadTerm,rpu14CertFieldsTerm,rpu14CertChildrenTerm,rptProj]
    rw [←hv,←hc]
    have hfields := rpu14Frame_tabulate (values.map rpu14FieldCode)
    simp only [List.length_map] at hfields
    simp only [Function.comp_def,rpu14FrameTermAt_value,Rpu14CertTerm.value,
      rpu14Schema_node,rpu14FrameList,rpu14FrameAt,rptProj]
    change rpu14Schema_node schema tag values children=
      fork rpu14ProofMarker (rpu14FrameList [
        rpu14FieldCode (schema.conclusion.value (fun i => (values[i]?).getD leaf)),num tag,
        rpu14FrameList ((List.range values.length).map (fun i => rpu14FrameAt i (rpu14FrameList (values.map rpu14FieldCode)))),
        rpu14FrameList ((List.range children.length).map (fun i => rpu14FrameAt i (rpu14FrameList children)))])
    rw [hfields,rpu14Frame_tabulate]
    rfl
  · simp only [Rpu14CertPred.value,decide_eq_true_eq,rpu14CertConclusion_value,
      rpu14CertNodeTerm,Rpu14CertTerm.value,rptProj,rpu14SchemaNode_label,rpu14SchemaNode_pattern]
  · apply (rpu14PredAll_true _ _).mpr
    intro q hq
    obtain ⟨⟨p,j⟩,hm,rfl⟩ := List.mem_map.mp hq
    have hj : schema.premises[j]?=some p := List.mk_mem_zipIdx_iff_getElem?.mp hm
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply (rpu14CertIsNode_true _ _).mpr
      rw [rpu14CertChild_value,rpu14SchemaNode_child]
      have hjl : j<children.length := by
        have hh := (List.getElem?_eq_some_iff.mp hj).1
        omega
      have hget : children[j]?=some children[j] := List.getElem?_eq_getElem hjl
      rw [hget]
      exact hn _ (List.getElem_mem hjl)
    · simp only [Rpu14CertPred.value,decide_eq_true_eq,rpu14CertConclusion_value,
        rpu14CertChild_value,rpu14SchemaNode_child,rpu14SchemaNode_pattern]
      exact hl j p hj

end Tree
end TreeCalculus

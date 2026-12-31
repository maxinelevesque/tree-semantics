/-
# Canonical serialized rule-node fields

**`rpu14SchemaNode_label`**, **`rpu14SchemaNode_assignment`** and
**`rpu14SchemaNode_child`** recover the exact conclusion, every variable
and every literal child of a constructed rule node. **`rpu14Frame_tabulate`**
reconstructs every complete field/child list from its charged indexed fields.
These equalities are the canonical-generation side of the local checker.

Not proved here. Global canonical derivation generation for source checking
and compilation remains necessary before every accepted source has a descriptor.
-/
import TreeCalculus.ReflPolyUniformCertSchemaSound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem rpu14SchemaNode_label (schema : Rpu14Schema) (tag : Nat) (values children : List Tree) :
    rpu14CertLabel (rpu14Schema_node schema tag values children)=
      schema.conclusion.value (fun i => (values[i]?).getD leaf) := by
  change rpu14DecodeValue (rpu14FieldCode (schema.conclusion.value (fun i => (values[i]?).getD leaf)))=_
  exact rpu14DecodeValue_field _

theorem rpu14SchemaNode_assignment (schema : Rpu14Schema) (tag : Nat) (values children : List Tree) (i : Nat) :
    rpu14CertAssignment (rpu14Schema_node schema tag values children) i=(values[i]?).getD leaf := by
  change rpu14DecodeValue (rpu14FrameAt i (rpu14FrameList (values.map rpu14FieldCode)))=_
  rw [rpu14FrameAt_list,List.getElem?_map]
  cases hi : values[i]? with
  | none => rfl
  | some t => exact rpu14DecodeValue_field t

theorem rpu14SchemaNode_child (schema : Rpu14Schema) (tag : Nat) (values children : List Tree) (i : Nat) :
    rpu14CertChild (rpu14Schema_node schema tag values children) i=(children[i]?).getD leaf := by
  change rpu14FrameAt i (rpu14FrameList children)=_
  exact rpu14FrameAt_list children i

theorem rpu14SchemaNode_pattern (schema : Rpu14Schema) (tag : Nat) (values children : List Tree)
    (p : Rpu14Pattern) (parameter : Tree) :
    p.term.value (fork (rpu14Schema_node schema tag values children) parameter)=
      p.value (fun i => (values[i]?).getD leaf) := by
  rw [rpu14Pattern_term]
  congr 1
  funext i
  exact rpu14SchemaNode_assignment schema tag values children i

theorem rpu14Frame_tabulate (xs : List Tree) :
    (List.range xs.length).map (fun i => rpu14FrameAt i (rpu14FrameList xs))=xs := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range]
  · intro i hleft hright
    simp only [List.getElem_map,List.getElem_range,rpu14FrameAt_list,
      List.getElem?_eq_getElem hright,Option.getD_some]

end Tree
end TreeCalculus

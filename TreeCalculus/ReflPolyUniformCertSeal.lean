/-
# Computable assembly of accepted source-only certificate trees

**`rpu14CertSeal`** constructs the literal parent certificate from stored
variables and child certificate trees. Its proof connects exact child claims
to the finite schema's premises and derives both canonical acceptance and the
literal parent label. Proof fields are absent from the emitted tree.

Not proved here. The source-analysis/compiler generators still must select
their finite schemas and build this data for every accepted original source.
-/
import TreeCalculus.ReflPolyUniformCertGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

structure Rpu14CertProof (rules : List Rpu14Schema) (claim : Tree) where
  code : Tree
  node : ∃ payload, code=fork rpu14ProofMarker payload
  good : rpu14CertificateGood rules code
  label : rpu14CertLabel code=claim

def rpu14CertPack {rules : List Rpu14Schema} {claim : Tree} (p : Rpu14CertProof rules claim) :
    Σ c : Tree, Rpu14CertProof rules c := ⟨claim,p⟩

def rpu14CertSeal {rules : List Rpu14Schema} {schema : Rpu14Schema} {tag : Nat}
    (hrule : rules[tag]?=some schema) (values : List Tree) (hv : values.length=schema.arity)
    (children : List (Σ claim : Tree, Rpu14CertProof rules claim))
    (hm : children.map Sigma.fst=schema.premises.map (Rpu14Pattern.value (fun i => (values[i]?).getD leaf))) :
    Rpu14CertProof rules (schema.conclusion.value (fun i => (values[i]?).getD leaf)) where
  code := rpu14Schema_node schema tag values (children.map (fun p => p.2.code))
  node := ⟨_,rfl⟩
  label := rpu14SchemaNode_label schema tag values _
  good := by
    have hlen := congrArg List.length hm
    simp only [List.length_map] at hlen
    apply rpu14SchemaNode_good hrule values (children.map (fun p => p.2.code)) hv
      (by simpa only [List.length_map] using hlen)
    · intro child hc
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
      exact p.2.good
    · intro child hc
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
      exact p.2.node
    · intro j p hp
      have hj : j<children.length := by
        have hh := (List.getElem?_eq_some_iff.mp hp).1
        omega
      have hget : children[j]?=some children[j] := List.getElem?_eq_getElem hj
      have hc := congrArg (fun xs => xs[j]?) hm
      simp only [List.getElem?_map,hget,hp,Option.map_some,Option.some.injEq] at hc
      rw [List.getElem?_map,hget]
      exact children[j].2.label.trans hc

end Tree
end TreeCalculus

/-
# Compositional canonical certificate generation

**`rpu14SchemaNode_good`** builds an accepted complete serialized certificate
from one finite rule instance and already accepted literal child certificates.
Quoted data and all framing are proved neutral throughout the global traversal;
no code-dependent validity test or execution trace is supplied as a premise.

Not proved here. The concrete source/peak/compiler derivation generators
must instantiate this construction for every originally accepted source.
-/
import TreeCalculus.ReflPolyUniformCertNodeAccept

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14CertificateGood (rules : List Rpu14Schema) (t : Tree) : Prop :=
  ∀ parameter, rpu14CertAllValue (rpu14Schemas_pred rules) parameter t=true

theorem rpu14Schema_neutral (rules : List Rpu14Schema) (t parameter : Tree)
    (hn : ¬∃ payload, t=fork rpu14ProofMarker payload) :
    (rpu14Schemas_pred rules).value (fork t parameter)=true := by
  have hfalse : (rpu14CertIsNode rpu14CertNodeTerm).value (fork t parameter)=false := by
    cases he : (rpu14CertIsNode rpu14CertNodeTerm).value (fork t parameter) with
    | false => rfl
    | true => exact False.elim (hn ((rpu14CertIsNode_true _ _).mp he))
  change (!(rpu14CertIsNode rpu14CertNodeTerm).value (fork t parameter) || _)=true
  rw [hfalse]
  rfl

theorem rpu14CertificateGood_leaf (rules : List Rpu14Schema) : rpu14CertificateGood rules leaf := by
  intro parameter
  exact rpu14Schema_neutral rules leaf parameter (by rintro ⟨_,h⟩;cases h)

theorem rpu14CertificateGood_stem {rules : List Rpu14Schema} {t : Tree}
    (h : rpu14CertificateGood rules t) : rpu14CertificateGood rules (stem t) := by
  intro parameter
  change (rpu14CertAllValue _ parameter t && _)=true
  rw [h parameter,rpu14Schema_neutral rules (stem t) parameter (by rintro ⟨_,he⟩;cases he)]
  rfl

theorem rpu14CertificateGood_fork {rules : List Rpu14Schema} {a b : Tree}
    (ha : rpu14CertificateGood rules a) (hb : rpu14CertificateGood rules b)
    (hl : ∀ parameter, (rpu14Schemas_pred rules).value (fork (fork a b) parameter)=true) :
    rpu14CertificateGood rules (fork a b) := by
  intro parameter
  change ((rpu14CertAllValue _ parameter a && rpu14CertAllValue _ parameter b) && _)=true
  rw [ha parameter,hb parameter,hl parameter]
  rfl

theorem rpu14CertificateGood_neutral {rules : List Rpu14Schema} {t : Tree}
    (h : rpu14MarkerFree t) : rpu14CertificateGood rules t := by
  induction t with
  | leaf => exact rpu14CertificateGood_leaf rules
  | stem t ih => exact rpu14CertificateGood_stem (ih h)
  | fork a b iha ihb =>
    apply rpu14CertificateGood_fork (iha h.2.1) (ihb h.2.2)
    intro parameter
    apply rpu14Schema_neutral
    rintro ⟨payload,he⟩
    exact h.1 (Tree.fork.inj he).1

theorem rpu14CertificateGood_num (rules : List Rpu14Schema) (n : Nat) :
    rpu14CertificateGood rules (num n) := by
  induction n with
  | zero => exact rpu14CertificateGood_leaf rules
  | succ n ih => exact rpu14CertificateGood_stem ih

theorem rpu14CertificateGood_field (rules : List Rpu14Schema) (t : Tree) :
    rpu14CertificateGood rules (rpu14FieldCode t) :=
  rpu14CertificateGood_neutral (rpu14Field_markerFree t)

theorem rpu14CertificateGood_frame (rules : List Rpu14Schema) (xs : List Tree)
    (h : ∀ x, x∈xs → rpu14CertificateGood rules x) : rpu14CertificateGood rules (rpu14FrameList xs) := by
  induction xs with
  | nil => exact rpu14CertificateGood_leaf rules
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have hxs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hf : rpu14CertificateGood rules (fork leaf x) := by
      apply rpu14CertificateGood_fork (rpu14CertificateGood_leaf rules) hx
      intro parameter
      apply rpu14Schema_neutral
      rintro ⟨payload,he⟩
      cases (Tree.fork.inj he).1
    apply rpu14CertificateGood_fork hf hxs
    intro parameter
    apply rpu14Schema_neutral
    rintro ⟨payload,he⟩
    cases (Tree.fork.inj he).1

theorem rpu14SchemaNode_good {rules : List Rpu14Schema} {schema : Rpu14Schema} {tag : Nat}
    (hrule : rules[tag]?=some schema) (values children : List Tree)
    (hv : values.length=schema.arity) (hc : children.length=schema.premises.length)
    (hgood : ∀ child, child∈children → rpu14CertificateGood rules child)
    (hn : ∀ child, child∈children → ∃ payload, child=fork rpu14ProofMarker payload)
    (hl : ∀ (j : Nat) (p : Rpu14Pattern), schema.premises[j]?=some p →
      rpu14CertLabel ((children[j]?).getD leaf)=p.value (fun i => (values[i]?).getD leaf)) :
    rpu14CertificateGood rules (rpu14Schema_node schema tag values children) := by
  have hfields : rpu14CertificateGood rules (rpu14FrameList (values.map rpu14FieldCode)) := by
    apply rpu14CertificateGood_frame
    intro word hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    exact rpu14CertificateGood_field rules v
  have hchildren := rpu14CertificateGood_frame rules children hgood
  have hpayload : rpu14CertificateGood rules (rpu14FrameList [
      rpu14FieldCode (schema.conclusion.value (fun i => (values[i]?).getD leaf)),num tag,
      rpu14FrameList (values.map rpu14FieldCode),rpu14FrameList children]) := by
    apply rpu14CertificateGood_frame
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact rpu14CertificateGood_field rules _
    · exact rpu14CertificateGood_num rules tag
    · exact hfields
    · exact hchildren
  apply rpu14CertificateGood_fork (rpu14CertificateGood_stem (rpu14CertificateGood_leaf rules)) hpayload
  intro parameter
  have hlocal := rpu14SchemaNode_accept schema tag values children hv hc hn hl parameter
  have hm : (schema,tag)∈rules.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hrule
  have hany : (rpu14PredAny (rules.zipIdx.map (fun rs => rpu14Schema_pred rs.2 rs.1))).value
      (fork (rpu14Schema_node schema tag values children) parameter)=true :=
    (rpu14PredAny_true _ _).mpr ⟨_,List.mem_map.mpr ⟨(schema,tag),hm,rfl⟩,hlocal⟩
  change (_ || (rpu14PredAny (rules.zipIdx.map (fun rs => rpu14Schema_pred rs.2 rs.1))).value
    (fork (rpu14Schema_node schema tag values children) parameter))=true
  rw [hany,Bool.or_true]

end Tree
end TreeCalculus

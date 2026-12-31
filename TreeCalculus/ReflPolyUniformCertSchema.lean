/-
# Literal finite Horn-rule schemas for source-only certificates

**`rpu14Schema_node`** serializes a rule instance with all variable fields
escaped and all child proofs literal subtrees. **`rpu14Schema_pred`** compiles
the complete finite local check: exact framing, rule tag, conclusion, child
count, child proof markers and every required child conclusion. The global
checker uses this finite predicate; no host judgment is called at runtime.

Not proved here. Soundness and canonical generation for the concrete
resource/compilation rules still must instantiate these schemas.
-/
import TreeCalculus.ReflPolyUniformCertAllCheck

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

inductive Rpu14Pattern where
  | var : Nat → Rpu14Pattern
  | leaf : Rpu14Pattern
  | stem : Rpu14Pattern → Rpu14Pattern
  | fork : Rpu14Pattern → Rpu14Pattern → Rpu14Pattern

def Rpu14Pattern.value (ρ : Nat → Tree) : Rpu14Pattern → Tree
  | .var i => ρ i
  | .leaf => Tree.leaf
  | .stem e => Tree.stem (e.value ρ)
  | .fork a b => Tree.fork (a.value ρ) (b.value ρ)

structure Rpu14Schema where
  arity : Nat
  conclusion : Rpu14Pattern
  premises : List Rpu14Pattern

def rpu14FrameList : List Tree → Tree
  | [] => leaf
  | a::as => fork (fork leaf a) (rpu14FrameList as)

def rpu14FrameAt : Nat → Tree → Tree
  | 0,t => rptProj .snd (rptProj .fst t)
  | i+1,t => rpu14FrameAt i (rptProj .snd t)

theorem rpu14FrameAt_list (xs : List Tree) : ∀ i,
    rpu14FrameAt i (rpu14FrameList xs)=(xs[i]?).getD leaf := by
  induction xs with
  | nil =>
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  | cons a xs ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

def rpu14FrameTerm : List Rpu14CertTerm → Rpu14CertTerm
  | [] => .literal leaf
  | t::ts => .fork (.fork (.literal leaf) t) (rpu14FrameTerm ts)

def rpu14FrameTermAt : Nat → Rpu14CertTerm → Rpu14CertTerm
  | 0,t => .proj .snd (.proj .fst t)
  | i+1,t => rpu14FrameTermAt i (.proj .snd t)

theorem rpu14FrameTerm_value (ts : List Rpu14CertTerm) (n : Tree) :
    (rpu14FrameTerm ts).value n=rpu14FrameList (ts.map (Rpu14CertTerm.value n)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [rpu14FrameTerm,Rpu14CertTerm.value,List.map_cons,rpu14FrameList,ih]

theorem rpu14FrameTermAt_value (i : Nat) (t : Rpu14CertTerm) (n : Tree) :
    (rpu14FrameTermAt i t).value n=rpu14FrameAt i (t.value n) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih => exact ih (.proj .snd t)

def rpu14CertNodeTerm : Rpu14CertTerm := .proj .fst .input

def rpu14CertPayloadTerm : Rpu14CertTerm := .proj .snd rpu14CertNodeTerm

def rpu14CertConclusionTerm (node : Rpu14CertTerm) : Rpu14CertTerm :=
  .decode (rpu14FrameTermAt 0 (.proj .snd node))

def rpu14CertFieldsTerm : Rpu14CertTerm := rpu14FrameTermAt 2 rpu14CertPayloadTerm

def rpu14CertChildrenTerm : Rpu14CertTerm := rpu14FrameTermAt 3 rpu14CertPayloadTerm

def rpu14CertVariableTerm (i : Nat) : Rpu14CertTerm :=
  .decode (rpu14FrameTermAt i rpu14CertFieldsTerm)

def Rpu14Pattern.term : Rpu14Pattern → Rpu14CertTerm
  | .var i => rpu14CertVariableTerm i
  | .leaf => .literal Tree.leaf
  | .stem e => .stem e.term
  | .fork a b => .fork a.term b.term

def rpu14CertIsNode (t : Rpu14CertTerm) : Rpu14CertPred :=
  .conj (.equal t (.fork (.proj .fst t) (.proj .snd t)))
    (.equal (.proj .fst t) (.literal rpu14ProofMarker))

def rpu14PredAll : List Rpu14CertPred → Rpu14CertPred
  | [] => .equal (.literal leaf) (.literal leaf)
  | p::ps => .conj p (rpu14PredAll ps)

def rpu14PredAny : List Rpu14CertPred → Rpu14CertPred
  | [] => .neg (.equal (.literal leaf) (.literal leaf))
  | p::ps => .disj p (rpu14PredAny ps)

def rpu14Schema_node (schema : Rpu14Schema) (tag : Nat) (values children : List Tree) : Tree :=
  fork rpu14ProofMarker (rpu14FrameList [
    rpu14FieldCode (schema.conclusion.value (fun i => (values[i]?).getD leaf)),
    num tag,rpu14FrameList (values.map rpu14FieldCode),rpu14FrameList children])

def rpu14Schema_pred (tag : Nat) (schema : Rpu14Schema) : Rpu14CertPred :=
  let fields := (List.range schema.arity).map (fun i => rpu14FrameTermAt i rpu14CertFieldsTerm)
  let children := (List.range schema.premises.length).map (fun i => rpu14FrameTermAt i rpu14CertChildrenTerm)
  rpu14PredAll [
    .equal rpu14CertNodeTerm (.fork (.literal rpu14ProofMarker) (rpu14FrameTerm [
      rpu14FrameTermAt 0 rpu14CertPayloadTerm,.literal (num tag),
      rpu14FrameTerm fields,rpu14FrameTerm children])),
    .equal (rpu14CertConclusionTerm rpu14CertNodeTerm) schema.conclusion.term,
    rpu14PredAll (schema.premises.zipIdx.map (fun pr =>
      .conj (rpu14CertIsNode (rpu14FrameTermAt pr.2 rpu14CertChildrenTerm))
        (.equal (rpu14CertConclusionTerm (rpu14FrameTermAt pr.2 rpu14CertChildrenTerm)) pr.1.term)))]

def rpu14Schemas_pred (rules : List Rpu14Schema) : Rpu14CertPred :=
  .disj (.neg (rpu14CertIsNode rpu14CertNodeTerm))
    (rpu14PredAny ((rules.zipIdx).map (fun rs => rpu14Schema_pred rs.2 rs.1)))

def Rpu14Schema.Sound (schema : Rpu14Schema) (S : Tree → Prop) : Prop :=
  ∀ ρ, (∀ p, p∈schema.premises → S (p.value ρ)) → S (schema.conclusion.value ρ)

end Tree
end TreeCalculus

/-
# A suspension extension of the eager tree interaction table

`lazySig` adds a binary suspended application `P` and a unary normalizer `N`.
**`lazyTable`** contains the literal signature image of the eager table.
Application, both dispatchers, duplication, and normalization force `P` by
starting one application and retaining their continuation. Erasure instead
propagates two erasers, without creating an application. Duplication therefore
forces before copying; this is a rule choice, not an at-most-once theorem.

This is an independent extension using direct dispatcher auxiliaries. [disp]
The forcing/erasure distinction has a precedent in `disp-ic.md` §2.4; no code
from that ROM is used. `lazyTable_wellFormed`, `lazyTable_deterministic`,
`lazyTable_portChecked`, and `lazyTable_covers` check the finite table.

Not proved here. This table retains eager S dispatch, which creates active
applications. No claim of full call-by-need semantics, lazy completeness,
at-most-once evaluation, or soundness of suspended compilation is made here.
-/
import TreeCalculus.IxTreeReach
import TreeCalculus.IxPolarMap

namespace TreeCalculus.Ix.Lazy

/-- Old eager kinds, suspended application, and recursive result normalization. -/
inductive Kind where
  | old : TC.Kind → Kind
  | P | N
  deriving DecidableEq, Repr

/-- P has function/argument auxiliaries; N has one result auxiliary. -/
def lazySig : Signature where
  Kind := Kind
  arity := fun | .old k => TC.treeSig.arity k | .P => 2 | .N => 1
  kindDecEq := inferInstance

local instance : DecidableEq lazySig.Kind := lazySig.kindDecEq

/-- The eager signature embeds without changing ports or names. -/
def eagerEmbedding : Polar.Embedding TC.treeSig lazySig where
  kind := Kind.old
  arity _ := rfl
  injective _ _ h := Kind.old.inj h

/-- Sources at producer principals and consumer outputs; P's children are sinks. -/
def lazyPolarity : Polar.Assignment lazySig where
  principal := fun | .old k => TC.producer k | .P => true | .N => false
  auxiliary := fun | .old k => TC.treePolarity.auxiliary k
                   | .P => fun _ => false | .N => fun _ => true

/-- Demand a suspended application, then resume the same consumer. The old
consumer's auxiliary boundary is retained in its original order. -/
def forceRule (c : Kind) : Rule lazySig :=
  let k := lazySig.arity c
  ⟨c, .P, ⟨[.old .A, c],
    [(.boundary k, .cell 0 0), (.boundary (k + 1), .cell 0 1),
     (.cell 0 2, .cell 1 0)] ++
      (List.range k).map (fun i => (.boundary i, .cell 1 (i + 1))), 0⟩, []⟩

/-- Erase P's stored syntax, creating no application or normalizer. -/
def ruleEP : Rule lazySig :=
  ⟨.old .E, .P, ⟨[.old .E, .old .E],
    [(.boundary 0, .cell 0 0), (.boundary 1, .cell 1 0)], 0⟩, []⟩

/-- Normalizing a leaf returns a leaf. -/
def ruleNL : Rule lazySig :=
  ⟨.N, .old .L, ⟨[.old .L], [(.boundary 0, .cell 0 0)], 0⟩, []⟩

/-- Normalizing a stem recursively demands its child. -/
def ruleNS : Rule lazySig :=
  ⟨.N, .old .S, ⟨[.N, .old .S],
    [(.boundary 0, .cell 1 0), (.boundary 1, .cell 0 0),
     (.cell 0 1, .cell 1 1)], 0⟩, []⟩

/-- Normalizing a fork recursively demands both children. -/
def ruleNF : Rule lazySig :=
  ⟨.N, .old .F, ⟨[.N, .N, .old .F],
    [(.boundary 0, .cell 2 0), (.boundary 1, .cell 0 0),
     (.boundary 2, .cell 1 0), (.cell 0 1, .cell 2 1),
     (.cell 1 1, .cell 2 2)], 0⟩, []⟩

/-- Nine additional interactions; the old fifteen are never replaced. -/
def extraRules : Table lazySig :=
  [forceRule (.old .A), forceRule (.old .T), forceRule (.old .Sel),
   forceRule (.old .D), ruleEP, forceRule .N, ruleNL, ruleNS, ruleNF]

/-- The eager image plus suspension demand, erasure, and root normalization. -/
def lazyTable : Table lazySig := eagerEmbedding.toMorphism.table TC.eagerTable ++ extraRules

/-- Every boundary and created cell slot occurs exactly once. -/
theorem lazyTable_wellFormed : WellFormed lazyTable := by decide

/-- Each unordered kind pair has at most one rule. -/
theorem lazyTable_deterministic : Deterministic lazyTable := by decide

/-- Every principal and RHS wire respects port polarity. -/
theorem lazyTable_portChecked : Polar.TableChecked lazyPolarity lazyTable := by decide

/-- There are no self-rules requiring nontrivial name symmetry. -/
theorem lazyTable_selfSymmetric : SelfSymmetric lazyTable := by decide

/-- Every eager rule occurs literally in the extended table. -/
theorem eager_image (r : Rule TC.treeSig) (hr : r ∈ TC.eagerTable) :
    eagerEmbedding.toMorphism.rule r ∈ lazyTable :=
  List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- Coverage of all six sink kinds against all four source kinds. -/
theorem lazyTable_covers : Polar.Covers lazyPolarity lazyTable := by
  intro c p hc hp
  cases c with
  | old c =>
    cases p with
    | old p =>
      have hc' : TC.consumer c = true := by
        change TC.producer c = false at hc
        simp [TC.consumer, hc]
      obtain ⟨r, hr, hl, hright⟩ := TC.eagerTable_covered c p hc' hp
      exact ⟨eagerEmbedding.toMorphism.rule r, eager_image r hr,
        congrArg Kind.old hl, congrArg Kind.old hright⟩
    | P =>
      cases c <;> simp_all [lazyPolarity, TC.producer]
      all_goals first
        | exact ⟨forceRule (.old .A), by decide, rfl, rfl⟩
        | exact ⟨forceRule (.old .T), by decide, rfl, rfl⟩
        | exact ⟨forceRule (.old .Sel), by decide, rfl, rfl⟩
        | exact ⟨forceRule (.old .D), by decide, rfl, rfl⟩
        | exact ⟨ruleEP, by decide, rfl, rfl⟩
    | N => cases hp
  | P => cases hc
  | N =>
    cases p with
    | old p =>
      cases p <;> simp_all [lazyPolarity, TC.producer]
      all_goals first
        | exact ⟨ruleNL, by decide, rfl, rfl⟩
        | exact ⟨ruleNS, by decide, rfl, rfl⟩
        | exact ⟨ruleNF, by decide, rfl, rfl⟩
    | P => exact ⟨forceRule .N, by decide, rfl, rfl⟩
    | N => cases hp

/-- No extra interaction is added between two eager-image kinds. -/
theorem eager_restriction : eagerEmbedding.Restriction TC.eagerTable lazyTable := by
  intro r hr α β hl hright
  rcases List.mem_append.mp hr with hi | he
  · obtain ⟨r₀, hr₀, er⟩ := List.mem_map.mp hi
    exact ⟨r₀, hr₀, er⟩
  · simp only [extraRules, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [forceRule, ruleEP, ruleNL, ruleNS, ruleNF, eagerEmbedding] at hl hright

/-- Eager runs are lazy-table runs at exactly the same interaction count. -/
theorem eager_steps {A B : Net TC.treeSig} {n : Nat} (h : Steps TC.eagerTable A n B) :
    Steps lazyTable (eagerEmbedding.toMorphism.net A) n (eagerEmbedding.toMorphism.net B) :=
  eagerEmbedding.steps_map eager_image h

/-- Every lazy-table run starting in the eager image reflects exactly. -/
theorem eager_steps_reflect {A : Net TC.treeSig} {B : Net lazySig} {n : Nat}
    (h : Steps lazyTable (eagerEmbedding.toMorphism.net A) n B) :
    ∃ C, Steps TC.eagerTable A n C ∧ B = eagerEmbedding.toMorphism.net C :=
  eagerEmbedding.steps_reflect_of_restriction eager_restriction h

/-- Polarized well-formed nets have no uncovered active pairs. -/
theorem normal_iff_no_activePair {N : Net lazySig} {ι : Nat → Bool}
    (hw : WF N) (hp : Polar.Invariant lazyPolarity ι N) :
    Normal lazyTable N ↔ ¬ ∃ a b, ActivePair N a b :=
  Polar.normal_iff_no_activePair lazyTable_covers hw hp

/-- The extended table has the substrate's strong one-step confluence. -/
theorem lazy_strong_confluence {N A B : Net lazySig} (hw : WF N)
    (ha : Step lazyTable N A) (hb : Step lazyTable N B) :
    A = B ∨ ∃ C, Step lazyTable A C ∧ Step lazyTable B C :=
  Ix.strong_confluence lazyTable_wellFormed lazyTable_deterministic hw ha hb

end TreeCalculus.Ix.Lazy

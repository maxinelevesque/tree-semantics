/-
# A checked table with distinct lazy dispatchers and suspended S branches

`Need.needSig` retains the whole frozen lazy signature and adds distinct
A/T/Sel/D/N consumers. **`Need.needTable`** retains every old rule literally;
its new dispatchers reuse the old non-S rule schemes through an arity-preserving
map. **`Need.ruleS`** creates two P branches, one D sharing their argument,
and the final A. A new D meeting P starts one new A and retains one D at its
result; it never copies the suspended application syntax.

`needTable_wellFormed`, `needTable_deterministic`, `needTable_portChecked`,
and `needTable_covers` check all 44 interactions. **`Need.eager_steps`** keeps
the literal eager embedding and its exact interaction counts. [disp] The
force-before-copy rule has a precedent in `disp-ic.md` §2.4; the present table
uses our own direct dispatcher auxiliaries and no pair/unpair representation.

Not proved here. The finite checks and rule equations are not a soundness
proof for call by need. Evaluation simulation for the new-dispatcher compiler
on nested suspended regions and comparison with strict evaluation remain open.
No family-optimality or sharing-cost comparison is claimed.
-/
import TreeCalculus.IxLazy
import TreeCalculus.IxLazyDemand

namespace TreeCalculus.Ix.Lazy.Need

local instance : DecidableEq lazySig.Kind := lazySig.kindDecEq

/-- Old lazy kinds remain distinct from all five new demand consumers. -/
inductive Kind where
  | old : Lazy.Kind → Kind
  | A | T | Sel | D | N
  deriving DecidableEq, Repr

/-- The new dispatcher auxiliaries have the same orders as their old versions. -/
def needSig : Signature where
  Kind := Kind
  arity := fun | .old k => lazySig.arity k
               | .A => 2 | .T => 3 | .Sel => 4 | .D => 2 | .N => 1
  kindDecEq := inferInstance

local instance : DecidableEq needSig.Kind := needSig.kindDecEq

/-- A literal conservative copy of the frozen lazy signature. -/
def oldEmbedding : Polar.Embedding lazySig needSig where
  kind := Kind.old
  arity _ := rfl
  injective _ _ h := Kind.old.inj h

/-- Reuse the frozen rule schemes with new consumers and the same producers. -/
def dispatchTranslation : Polar.Morphism lazySig needSig where
  kind := fun
    | .old .A => .A | .old .T => .T | .old .Sel => .Sel | .old .D => .D
    | .N => .N
    | k => .old k
  arity := by
    intro k
    cases k with
    | old k => cases k <;> rfl
    | P => rfl
    | N => rfl

/-- Keep all existing port colors and give new consumers their result colors. -/
def needPolarity : Polar.Assignment needSig where
  principal := fun | .old k => lazyPolarity.principal k | _ => false
  auxiliary := fun
    | .old k => lazyPolarity.auxiliary k
    | .A => fun i => decide (i = 1)
    | .T => fun i => decide (i = 2)
    | .Sel => fun i => decide (i = 3)
    | .D => fun _ => true
    | .N => fun _ => true

/-- S stores both branch applications instead of starting them eagerly.
Boundary order: y,z,result,x. P₁ stores x z₀; P₂ stores y z₁. -/
def ruleS : Rule needSig :=
  ⟨.T, .old (.old .S), ⟨[.D, .old .P, .old .P, .A],
    [(.boundary 0, .cell 2 1), (.boundary 1, .cell 0 0),
     (.boundary 2, .cell 3 2), (.boundary 3, .cell 1 1),
     (.cell 0 1, .cell 1 2), (.cell 0 2, .cell 2 2),
     (.cell 1 0, .cell 3 0), (.cell 2 0, .cell 3 1)], 0⟩, []⟩

/-- E is shared with the old subsystem; its four rules already occur there.
The eager S scheme is replaced only in the new-dispatcher subsystem. -/
def reusableRules : Table lazySig :=
  Lazy.eagerEmbedding.toMorphism.table
    [TC.ruleAL, TC.ruleAS, TC.ruleAF, TC.ruleTL, TC.ruleTF,
     TC.ruleSelL, TC.ruleSelS, TC.ruleSelF, TC.ruleDL, TC.ruleDS, TC.ruleDF] ++
    [forceRule (.old .A), forceRule (.old .T), forceRule (.old .Sel),
     forceRule (.old .D), forceRule .N, ruleNL, ruleNS, ruleNF]

/-- The old 24 rules and the 20 new consumer/producer interactions. -/
def needTable : Table needSig :=
  oldEmbedding.toMorphism.table lazyTable ++
    dispatchTranslation.table reusableRules ++ [ruleS]

/-- Exact linear port coverage holds for every rule. -/
theorem needTable_wellFormed : WellFormed needTable := by decide

/-- Distinct dispatcher kinds retain one rule per unordered principal pair. -/
theorem needTable_deterministic : Deterministic needTable := by decide

/-- Principal and auxiliary colors match across every RHS wire. -/
theorem needTable_portChecked : Polar.TableChecked needPolarity needTable := by decide

/-- There are no same-kind rules requiring a nontrivial mirror. -/
theorem needTable_selfSymmetric : SelfSymmetric needTable := by decide

/-- Four producer kinds shared by the old and new consumers. -/
def producers : List Kind := [.old (.old .L), .old (.old .S), .old (.old .F), .old .P]

/-- The five new consumers, all principal sinks. -/
def consumers : List Kind := [.A, .T, .Sel, .D, .N]

/-- Coverage for the new consumer plane is a finite checked proposition. -/
theorem fresh_covered : ∀ (c : needSig.Kind), c ∈ consumers → ∀ (p : needSig.Kind), p ∈ producers →
    ∃ r ∈ needTable, r.left = c ∧ r.right = p := by
  have check : (consumers.all fun (c : needSig.Kind) => producers.all fun (p : needSig.Kind) =>
      needTable.any fun (r : Rule needSig) => decide (r.left = c ∧ r.right = p)) = true := by decide
  intro c hc p hp
  have found := List.all_eq_true.mp (List.all_eq_true.mp check c hc) p hp
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp found
  exact ⟨r, hr, of_decide_eq_true he⟩

/-- Every source principal belongs to the finite producer list. -/
theorem producer_mem {p : needSig.Kind} (hp : needPolarity.principal p = true) :
    p ∈ producers := by
  cases p with
  | old k =>
    cases k with
    | old k => cases k <;> simp_all [needPolarity, lazyPolarity, TC.producer, producers] <;> decide
    | P => decide
    | N => cases hp
  | A => cases hp
  | T => cases hp
  | Sel => cases hp
  | D => cases hp
  | N => cases hp

/-- Every original lazy rule is retained literally. -/
theorem old_image (r : Rule lazySig) (hr : r ∈ lazyTable) :
    oldEmbedding.toMorphism.rule r ∈ needTable :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

/-- Coverage of the full old and new sink/source plane. -/
theorem needTable_covers : Polar.Covers needPolarity needTable := by
  intro c p hc hp
  cases c with
  | old c =>
    cases p with
    | old p =>
      obtain ⟨r, hr, hl, hright⟩ := lazyTable_covers c p hc hp
      exact ⟨oldEmbedding.toMorphism.rule r, old_image r hr,
        congrArg Kind.old hl, congrArg Kind.old hright⟩
    | A => cases hp
    | T => cases hp
    | Sel => cases hp
    | D => cases hp
    | N => cases hp
  | A => exact fresh_covered .A (by decide) p (producer_mem hp)
  | T => exact fresh_covered .T (by decide) p (producer_mem hp)
  | Sel => exact fresh_covered .Sel (by decide) p (producer_mem hp)
  | D => exact fresh_covered .D (by decide) p (producer_mem hp)
  | N => exact fresh_covered .N (by decide) p (producer_mem hp)

/-- The new D/P body starts one application and retains one sharing D. -/
theorem force_duplicator_body :
    (dispatchTranslation.rule (forceRule (.old .D))).rhs.kinds = [.A, .D] := rfl

/-- The new S body contains the two distinct suspension occurrences. -/
theorem suspended_branches : ruleS.rhs.kinds = [.D, .old .P, .old .P, .A] := rfl

/-- Old lazy runs embed without any change in length. -/
theorem old_steps {A B : Net lazySig} {n : Nat} (h : Steps lazyTable A n B) :
    Steps needTable (oldEmbedding.toMorphism.net A) n (oldEmbedding.toMorphism.net B) :=
  oldEmbedding.steps_map old_image h

/-- In particular, all original eager runs remain literal equal-length runs. -/
theorem eager_steps {A B : Net TC.treeSig} {n : Nat} (h : Steps TC.eagerTable A n B) :
    Steps needTable (oldEmbedding.toMorphism.net (Lazy.eagerEmbedding.toMorphism.net A)) n
      (oldEmbedding.toMorphism.net (Lazy.eagerEmbedding.toMorphism.net B)) :=
  old_steps (Lazy.eager_steps h)

/-- The root-suspension graph using the new A/T/Sel/D consumers at runtime.
Its S dispatch will therefore create the two suspended branches in `ruleS`. -/
def compile (f x : Tree) : Net needSig :=
  dispatchTranslation.net (compileDemand f x)

/-- The new-dispatcher compiler preserves the checked graph and its arities. -/
theorem compile_wf (f x : Tree) : WF (compile f x) :=
  dispatchTranslation.wf (compileDemand_wf f x)

end TreeCalculus.Ix.Lazy.Need

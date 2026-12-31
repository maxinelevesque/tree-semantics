/-
# Arity-preserving signature maps and exact interaction counts

`Morphism` maps kinds preserving their auxiliary arities. It maps nets,
RHSs, rules and tables while leaving names, wires, interfaces and scalars
unchanged. **`Morphism.fire_map`** commutes with actual net surgery.
An `Embedding` additionally makes the kind map injective, so it preserves
W1's distinction between heterogeneous and canonically oriented self-pairs.
**`Embedding.step_map`** and **`Embedding.steps_map`** preserve interactions
and exact run lengths into any table containing the image rules.
**`Embedding.step_reflect`** and **`Embedding.steps_reflect`** reflect steps
and runs for the image table, and **`Embedding.normal_iff`** reflects normality.

Not proved here. A noninjective kind map need not preserve step orientation.
`Embedding.Restriction` states when a larger target table restricts to the
image, and the `_of_restriction` theorems give the corresponding reflection. This is kind relabeling, not arbitrary
renaming of agents and not a simulation of `Nets.lean`.
-/
import TreeCalculus.IxFiring

namespace TreeCalculus.Ix.Polar

/-- A kind map preserving all auxiliary arities. -/
structure Morphism (S U : Signature) where
  kind : S.Kind → U.Kind
  arity : ∀ α, U.arity (kind α) = S.arity α

/-- An injective kind map also preserves the heterogeneous-pair convention. -/
structure Embedding (S U : Signature) extends Morphism S U where
  injective : ∀ α β, kind α = kind β → α = β

namespace Morphism

variable {S U : Signature} (f : Morphism S U)

/-- Relabel live kinds; preserve every port, name and scalar. -/
def net (N : Net S) : Net U :=
  ⟨fun n => (N.agents n).map f.kind, N.wire, N.interface, N.loops⟩

/-- Arity preservation keeps exact port coverage unchanged. -/
theorem hasPort_iff (N : Net S) (p : Port) : HasPort (f.net N) p ↔ HasPort N p := by
  cases p with
  | free i => rfl
  | principal n => simp [HasPort, net]
  | auxiliary n i =>
    cases ha : N.agents n <;> simp [HasPort, net, ha, f.arity]

/-- Finite support, involution, exact coverage and name tidiness are all
preserved, including for noninjective arity-preserving kind maps. -/
theorem wf {N : Net S} (h : WF N) : WF (f.net N) := by
  constructor
  · obtain ⟨ns, hns⟩ := h.finite
    exact ⟨ns, fun n => by simpa [net] using hns n⟩
  · exact h.wiring
  · intro p
    exact (h.coverage p).trans (f.hasPort_iff N p).symm
  · intro a b ha hb hab
    exact h.tidy a b (by simpa [net] using ha) (by simpa [net] using hb) hab

/-- Rule-local ports and links do not depend on kind labels. -/
def rhs (R : Rhs S) : Rhs U := ⟨R.kinds.map f.kind, R.links, R.loops⟩

/-- Relabel both interacting kinds and every created kind. -/
def rule (r : Rule S) : Rule U := ⟨f.kind r.left, f.kind r.right, f.rhs r.rhs, r.mirror⟩

/-- The finite image table. -/
def table (T : Table S) : Table U := T.map f.rule

/-- Kind relabeling preserves the exact finite list of valid RHS ports. -/
theorem ports_rule (r : Rule S) : (f.rule r).ports = r.ports := by
  simp only [Rule.ports, rule, rhs, List.length_map, f.arity]
  congr 1
  apply congrArg (fun g => (List.range r.rhs.kinds.length).flatMap g)
  funext k
  cases hk : r.rhs.kinds[k]? <;>
    simp [List.getElem?_map, hk, f.arity]

/-- Rule linearity and coverage are unchanged by arity-preserving relabeling. -/
theorem rule_wellFormed_iff (r : Rule S) : (f.rule r).WellFormed ↔ r.WellFormed := by
  unfold Rule.WellFormed
  rw [f.ports_rule]
  rfl

/-- A checked source table maps to a checked table. -/
theorem table_wellFormed {T : Table S} (h : WellFormed T) : WellFormed (f.table T) := by
  intro r hr
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  exact (f.rule_wellFormed_iff r₀).2 (h r₀ hr₀)

private theorem initialWire_map (N : Net S) (r : Rule S) (a b : Name) :
    initialWire (f.net N) (f.rule r) a b = initialWire N r a b := by
  funext x
  cases x with
  | boundary i => rfl
  | port p => cases hc : createdPort a b p <;> rfl

private theorem joins_map (r : Rule S) (a b : Name) :
    (f.rule r).joins a b = r.joins a b := by
  simp only [Rule.joins, Rule.oldAux, rule, f.arity]

/-- **Arity-preserving kind maps commute with net surgery**, including the
number of scalar loops produced by interface elimination. -/
theorem fire_map (N : Net S) (r : Rule S) (a b : Name) :
    f.net (fire N r a b) = fire (f.net N) (f.rule r) a b := by
  apply Net.ext'
  · intro n
    by_cases hn : n = a ∨ n = b
    · simp [net, fire, hn]
    · cases hc : createdIndex a b n <;>
        simp [net, fire, hn, hc, rule, rhs, List.getElem?_map]
  · intro p
    change (fire N r a b).wire p = (fire (f.net N) (f.rule r) a b).wire p
    simp only [fire]
    rw [f.initialWire_map, f.joins_map]
  · rfl
  · change (fire N r a b).loops = (fire (f.net N) (f.rule r) a b).loops
    simp only [fire]
    rw [f.initialWire_map, f.joins_map]
    rfl

end Morphism

namespace Embedding

variable {S U : Signature} (f : Embedding S U)

/-- Injectivity retains both possible reasons a pair is oriented. -/
theorem oriented {r : Rule S} {a b : Name} (h : Oriented r a b) :
    Oriented (f.toMorphism.rule r) a b := by
  rcases h with h | h
  · exact .inl (fun e => h (f.injective _ _ e))
  · exact .inr h

/-- **One source interaction is one target interaction** in any table
containing all image rules. -/
theorem step_map {T : Table S} {V : Table U}
    (ht : ∀ r ∈ T, f.toMorphism.rule r ∈ V) {N M : Net S} (h : Step T N M) :
    Step V (f.toMorphism.net N) (f.toMorphism.net M) := by
  cases h with
  | fire hr ha hb hj ho =>
    rw [f.toMorphism.fire_map]
    exact .fire (ht _ hr) (by simp [Morphism.net, Morphism.rule, ha])
      (by simp [Morphism.net, Morphism.rule, hb]) hj (f.oriented ho)

/-- Exact-length runs transport into a table extension without extra steps. -/
theorem steps_map {T : Table S} {V : Table U}
    (ht : ∀ r ∈ T, f.toMorphism.rule r ∈ V)
    {N M : Net S} {n : Nat} (h : Steps T N n M) :
    Steps V (f.toMorphism.net N) n (f.toMorphism.net M) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (f.step_map ht hs) ih

private theorem agents_reflect {N : Net S} {n : Name} {α : S.Kind}
    (h : (f.toMorphism.net N).agents n = some (f.kind α)) : N.agents n = some α := by
  cases he : N.agents n with
  | none => simp [Morphism.net, he] at h
  | some β =>
    have eq : f.kind β = f.kind α := by simpa [Morphism.net, he] using h
    have e := f.injective _ _ eq
    subst β
    rfl

/-- **Every interaction of the image table reflects to one interaction**,
with an exactly mapped reduct. No well-formedness premise is necessary. -/
theorem step_reflect {T : Table S} {N : Net S} {M : Net U}
    (h : Step (f.toMorphism.table T) (f.toMorphism.net N) M) :
    ∃ N', Step T N N' ∧ M = f.toMorphism.net N' := by
  cases h with
  | @fire r a b hr ha hb hj ho =>
    obtain ⟨r₀, hr₀, er⟩ := List.mem_map.mp hr
    subst r
    have ho' : Oriented r₀ a b := by
      rcases ho with ho | ho
      · exact .inl (fun e => ho (congrArg f.kind e))
      · exact .inr ho
    refine ⟨fire N r₀ a b, .fire hr₀ (f.agents_reflect ha) (f.agents_reflect hb) hj ho', ?_⟩
    exact (f.toMorphism.fire_map _ _ _ _).symm

/-- Exact-length runs reflect from the image table with the same length. -/
theorem steps_reflect {T : Table S} {N : Net S} {M : Net U} {n : Nat}
    (h : Steps (f.toMorphism.table T) (f.toMorphism.net N) n M) :
    ∃ N', Steps T N n N' ∧ M = f.toMorphism.net N' := by
  generalize he : f.toMorphism.net N = A at h
  induction h generalizing N with
  | refl => exact ⟨N, .refl _, he.symm⟩
  | step hs _ ih =>
    rw [← he] at hs
    obtain ⟨B, hB, rfl⟩ := f.step_reflect hs
    obtain ⟨C, hC, eC⟩ := ih rfl
    exact ⟨C, .step hB hC, eC⟩

/-- Normality is exactly reflected for the restricted (image) table. -/
theorem normal_iff {T : Table S} {N : Net S} :
    Normal (f.toMorphism.table T) (f.toMorphism.net N) ↔ Normal T N := by
  constructor
  · intro hn M hs
    exact hn _ (f.step_map (fun r hr => List.mem_map.mpr ⟨r, hr, rfl⟩) hs)
  · intro hn M hs
    obtain ⟨N', hs', _⟩ := f.step_reflect hs
    exact hn _ hs'

/-- Every target rule between image kinds comes from a source rule (the
no-extra-rules direction). Source rules may be missing from the target, so
`Restriction T []` holds; inclusion of the image table is a separate hypothesis
where needed. Extra rules involving at least one outside kind are allowed. -/
def Restriction (T : Table S) (V : Table U) : Prop :=
  ∀ r ∈ V, ∀ α β, r.left = f.kind α → r.right = f.kind β →
    ∃ r₀ ∈ T, f.toMorphism.rule r₀ = r

/-- Reflection also works in larger tables that add no rules between image
kinds beyond the images of source rules. -/
theorem step_reflect_of_restriction {T : Table S} {V : Table U}
    (hr : f.Restriction T V) {N : Net S} {M : Net U}
    (h : Step V (f.toMorphism.net N) M) :
    ∃ N', Step T N N' ∧ M = f.toMorphism.net N' := by
  cases h with
  | @fire r a b hmem ha hb hj ho =>
    obtain ⟨α, hα, eα⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨β, hβ, eβ⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨r₀, hr₀, er⟩ := hr r hmem α β eα.symm eβ.symm
    subst r
    have ho' : Oriented r₀ a b := by
      rcases ho with ho | ho
      · exact .inl (fun e => ho (congrArg f.kind e))
      · exact .inr ho
    refine ⟨fire N r₀ a b, .fire hr₀ (f.agents_reflect ha) (f.agents_reflect hb) hj ho', ?_⟩
    exact (f.toMorphism.fire_map _ _ _ _).symm

/-- Restriction reflection preserves exact run lengths, with no added steps. -/
theorem steps_reflect_of_restriction {T : Table S} {V : Table U}
    (hr : f.Restriction T V) {N : Net S} {M : Net U} {n : Nat}
    (h : Steps V (f.toMorphism.net N) n M) :
    ∃ N', Steps T N n N' ∧ M = f.toMorphism.net N' := by
  generalize he : f.toMorphism.net N = A at h
  induction h generalizing N with
  | refl => exact ⟨N, .refl _, he.symm⟩
  | step hs _ ih =>
    rw [← he] at hs
    obtain ⟨B, hB, rfl⟩ := f.step_reflect_of_restriction hr hs
    obtain ⟨C, hC, eC⟩ := ih rfl
    exact ⟨C, .step hB hC, eC⟩

/-- Normality agrees in table extensions with exactly the image restriction. -/
theorem normal_iff_of_restriction {T : Table S} {V : Table U}
    (ht : ∀ r ∈ T, f.toMorphism.rule r ∈ V) (hr : f.Restriction T V) {N : Net S} :
    Normal V (f.toMorphism.net N) ↔ Normal T N := by
  constructor
  · intro hn M hs
    exact hn _ (f.step_map ht hs)
  · intro hn M hs
    obtain ⟨N', hs', _⟩ := f.step_reflect_of_restriction hr hs
    exact hn _ hs'

end Embedding
end TreeCalculus.Ix.Polar

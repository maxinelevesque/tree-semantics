/-
# Fresh canonical names for surviving and created textual agents

`AgentOrigin` records whether a reduct agent survives from the old syntax or
is the cell at a particular RHS index. **`residual_agentNaming`** constructs
the reduct's `AgentNaming` from an injective origin map and kind compatibility.
It proves freshness and tidiness from W1 invariants, including arbitrary
initial namings. **`residual_agents_iff`** gives exact agent-store
correspondence when the origin map also covers every surviving and created
cell. No graph well-formedness is assumed for the textual reduct.

Not proved here. The rule-specific origin maps and their compatibility and
coverage proofs are not supplied. These general naming lemmas do not assert
wire correspondence or either full one-step simulation.
-/
import TreeCalculus.IxPolarSimRedex

namespace TreeCalculus.Ix.Polar

/-- A reduct agent either survives from one old identity or is an indexed creation. -/
inductive AgentOrigin where
  | old : TextAgent → AgentOrigin
  | created : Nat → AgentOrigin
  deriving DecidableEq

/-- Name surviving agents as before and creations by their actual Ix firing. -/
def originName (ν : TextAgent → Name) (a b : Name) : AgentOrigin → Name
  | .old x => ν x
  | .created i => .made a b i

/-- Kind compatibility and survival of an origin map; this is syntax data,
with no step or wire correspondence among its assumptions. -/
def OriginCompatible (N N' : INet.Net) (ν : TextAgent → Name)
    (r : Rule netsSignature) (a b : Name) (ρ : TextAgent → AgentOrigin) : Prop :=
  ∀ x k, TextKind N' x k →
    match ρ x with
    | .old y => TextKind N y k ∧ ν y ≠ a ∧ ν y ≠ b
    | .created i => r.rhs.kinds[i]? = some k

private theorem origin_agent_present {N N' : INet.Net} {M : Net netsSignature}
    (hm : WF M) (ν : AgentNaming N)
    (ha : ∀ c k, M.agents c = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = c)
    {r : Rule netsSignature} {a b : Name} (hap : (M.agents a).isSome)
    {ρ : TextAgent → AgentOrigin} (hc : OriginCompatible N N' ν.name r a b ρ)
    {x : TextAgent} {k : NetsKind} (hx : TextKind N' x k) :
    (fire M r a b).agents (originName ν.name a b (ρ x)) = some k := by
  have hcx := hc x k hx
  cases he : ρ x with
  | old y =>
    obtain ⟨hy, hya, hyb⟩ := (show TextKind N y k ∧ ν.name y ≠ a ∧ ν.name y ≠ b from
      by simpa [he] using hcx)
    have hyM : M.agents (ν.name y) = some k := (ha _ _).2 ⟨y, hy, rfl⟩
    have hyp : (M.agents (ν.name y)).isSome := by rw [hyM]; rfl
    simpa only [he, originName] using (fire_agents_old hm hap hyp hya hyb).trans hyM
  | created i =>
    have hki : r.rhs.kinds[i]? = some k := by simpa [he] using hcx
    simpa only [he, originName] using (fire_agents_created M r a b i).trans hki

/-- An injective compatible origin map gives an actual reduct naming.
Freshness separates every old name from every canonical creation, and W1
`fire_tidy` supplies ancestry tidiness for all those names together. -/
def residual_agentNaming {N N' : INet.Net} {M : Net netsSignature}
    (hm : WF M) (ν : AgentNaming N)
    (ha : ∀ c k, M.agents c = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = c)
    {r : Rule netsSignature} {a b : Name}
    (hap : (M.agents a).isSome) (hbp : (M.agents b).isSome)
    (ρ : TextAgent → AgentOrigin) (hc : OriginCompatible N N' ν.name r a b ρ)
    (hi : ∀ x y k l, TextKind N' x k → TextKind N' y l → ρ x = ρ y → x = y) :
    AgentNaming N' where
  name := fun x => originName ν.name a b (ρ x)
  injective := by
    intro x y k l hx hy hxy
    apply hi x y k l hx hy
    have hcx := hc x k hx
    have hcy := hc y l hy
    cases hex : ρ x with
    | old u =>
      have hxu : TextKind N u k := (show TextKind N u k ∧ ν.name u ≠ a ∧ ν.name u ≠ b from
        by simpa [hex] using hcx).1
      cases hey : ρ y with
      | old v =>
        have hyv : TextKind N v l := (show TextKind N v l ∧ ν.name v ≠ a ∧ ν.name v ≠ b from
          by simpa [hey] using hcy).1
        have huv : u = v := ν.injective u v k l hxu hyv
          (by simpa only [hex, hey, originName] using hxy)
        exact congrArg AgentOrigin.old huv
      | created j =>
        have huM : M.agents (ν.name u) = some k := (ha _ _).2 ⟨u, hxu, rfl⟩
        have heq : ν.name u = .made a b j := by simpa only [hex, hey, originName] using hxy
        rw [heq, hm.fresh hap j] at huM
        cases huM
    | created i =>
      cases hey : ρ y with
      | old v =>
        have hyv : TextKind N v l := (show TextKind N v l ∧ ν.name v ≠ a ∧ ν.name v ≠ b from
          by simpa [hey] using hcy).1
        have hvM : M.agents (ν.name v) = some l := (ha _ _).2 ⟨v, hyv, rfl⟩
        have heq : .made a b i = ν.name v := by simpa only [hex, hey, originName] using hxy
        rw [← heq, hm.fresh hap i] at hvM
        cases hvM
      | created j =>
        have heq : Name.made a b i = .made a b j := by
          simpa only [hex, hey, originName] using hxy
        exact congrArg AgentOrigin.created (Name.made.inj heq).2.2
  tidy := by
    intro x y k l hx hy hxy
    have hxM := origin_agent_present hm ν ha hap hc hx
    have hyM := origin_agent_present hm ν ha hap hc hy
    have hxp : ((fire M r a b).agents (originName ν.name a b (ρ x))).isSome := by rw [hxM]; rfl
    have hyp : ((fire M r a b).agents (originName ν.name a b (ρ y))).isSome := by rw [hyM]; rfl
    exact fire_tidy hm hap hbp _ _ hxp hyp hxy

/-- Exact store correspondence follows from compatibility and coverage of
both old survivors and indexed creations. Injectivity is needed for naming,
but not for this store equality. -/
theorem residual_agents_iff {N N' : INet.Net} {M : Net netsSignature}
    (hm : WF M) (ν : AgentNaming N)
    (ha : ∀ c k, M.agents c = some k ↔ ∃ x, TextKind N x k ∧ ν.name x = c)
    {r : Rule netsSignature} {a b : Name} (hap : (M.agents a).isSome)
    (ρ : TextAgent → AgentOrigin) (hc : OriginCompatible N N' ν.name r a b ρ)
    (hold : ∀ y k, TextKind N y k → ν.name y ≠ a → ν.name y ≠ b →
      ∃ x, TextKind N' x k ∧ ρ x = .old y)
    (hnew : ∀ i k, r.rhs.kinds[i]? = some k → ∃ x, TextKind N' x k ∧ ρ x = .created i)
    (c : Name) (k : NetsKind) :
    (fire M r a b).agents c = some k ↔
      ∃ x, TextKind N' x k ∧ originName ν.name a b (ρ x) = c := by
  constructor
  · intro he
    have hep : ((fire M r a b).agents c).isSome := by rw [he]; rfl
    rcases fire_present_cases hep with ⟨hca, hcb, hcp⟩ | ⟨i, rfl, hki⟩
    · have heold : M.agents c = some k := (fire_agents_old hm hap hcp hca hcb).symm.trans he
      obtain ⟨y, hy, ey⟩ := (ha c k).1 heold
      obtain ⟨x, hx, hρ⟩ := hold y k hy (ey ▸ hca) (ey ▸ hcb)
      exact ⟨x, hx, by simpa [hρ, originName] using ey⟩
    · have hki' : r.rhs.kinds[i]? = some k := (fire_agents_created M r a b i).symm.trans he
      obtain ⟨x, hx, hρ⟩ := hnew i k hki'
      exact ⟨x, hx, by simp [hρ, originName]⟩
  · rintro ⟨x, hx, rfl⟩
    exact origin_agent_present hm ν ha hap hc hx

end TreeCalculus.Ix.Polar

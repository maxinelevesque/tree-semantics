/-
# An explicit supply of tidy names for all textual agents

**`canonicalNaming`** names every textual consumer and constructor occurrence
injectively, without a finite enumeration or a global counter. Internal codes
use positive event indices; an outer index-zero marker ensures no assigned
name can be an ancestor of another assigned name. These are initial names,
not the canonical creation names produced by a subsequent Ix interaction.

Not proved here. A net representative or a simulation under these names is
not constructed. Reducts must allow different namings: canonical Ix creation
names need not equal this initial encoding of textual child paths.
-/
import TreeCalculus.IxPolarSimName

namespace TreeCalculus.Ix.Polar

private def pathCode : List Bool → Name
  | [] => .base 0
  | false :: bs => .made (.base 0) (pathCode bs) 1
  | true :: bs => .made (.base 1) (pathCode bs) 1

private theorem pathCode_injective : ∀ a b : List Bool, pathCode a = pathCode b → a = b
  | [], [], _ => rfl
  | [], false :: _, h => by cases h
  | [], true :: _, h => by cases h
  | false :: _, [], h => by cases h
  | true :: _, [], h => by cases h
  | false :: as, false :: bs, h => by
    exact congrArg (List.cons false) (pathCode_injective as bs (Name.made.inj h).2.1)
  | true :: as, true :: bs, h => by
    exact congrArg (List.cons true) (pathCode_injective as bs (Name.made.inj h).2.1)
  | false :: _, true :: _, h => by cases (Name.made.inj h).1
  | true :: _, false :: _, h => by cases (Name.made.inj h).1

private def rootCode : TextRoot → Name
  | .dup n => .made (.base 0) (pathCode n) 2
  | .era n => .made (.base 1) (pathCode n) 2
  | .output i => .made (.base 2) (.base i) 2

private theorem rootCode_injective (a b : TextRoot) (h : rootCode a = rootCode b) : a = b := by
  cases a <;> cases b <;> simp only [rootCode, Name.made.injEq, Name.base.injEq] at h <;> try omega
  · exact congrArg TextRoot.dup (pathCode_injective _ _ h.2.1)
  · exact congrArg TextRoot.era (pathCode_injective _ _ h.2.1)
  · exact congrArg TextRoot.output h.2.1

private def agentCode : TextAgent → Name
  | .dup n => .made (.base 0) (pathCode n) 3
  | .era n => .made (.base 1) (pathCode n) 3
  | .cons r pos => .made (rootCode r) (pathCode pos) 4

private theorem agentCode_injective (a b : TextAgent) (h : agentCode a = agentCode b) : a = b := by
  cases a <;> cases b <;> simp only [agentCode, Name.made.injEq, Name.base.injEq] at h <;> try omega
  · exact congrArg TextAgent.dup (pathCode_injective _ _ h.2.1)
  · exact congrArg TextAgent.era (pathCode_injective _ _ h.2.1)
  · have hr := rootCode_injective _ _ h.1
    have hp := pathCode_injective _ _ h.2.1
    cases hr
    cases hp
    rfl

private def cleanCode : Name → Prop
  | .base _ => True
  | .made a b k => k ≠ 0 ∧ cleanCode a ∧ cleanCode b

private theorem pathCode_clean (bs : List Bool) : cleanCode (pathCode bs) := by
  induction bs with
  | nil => trivial
  | cons b bs ih => cases b <;> exact ⟨by decide, trivial, ih⟩

private theorem rootCode_clean (r : TextRoot) : cleanCode (rootCode r) := by
  cases r with
  | dup n => exact ⟨by decide, trivial, pathCode_clean n⟩
  | era n => exact ⟨by decide, trivial, pathCode_clean n⟩
  | output i => exact ⟨by decide, trivial, trivial⟩

private theorem agentCode_clean (a : TextAgent) : cleanCode (agentCode a) := by
  cases a with
  | dup n => exact ⟨by decide, trivial, pathCode_clean n⟩
  | era n => exact ⟨by decide, trivial, pathCode_clean n⟩
  | cons r pos => exact ⟨by decide, rootCode_clean r, pathCode_clean pos⟩

private theorem cleanCode_ancestor {a b : Name} (hb : cleanCode b) (hm : a ∈ b.ancestors) :
    cleanCode a := by
  induction b with
  | base i =>
    have he : a = .base i := by simpa [Name.ancestors] using hm
    simpa [he] using hb
  | made x y k ihx ihy =>
    rcases List.mem_cons.mp hm with he | hm
    · exact he ▸ hb
    · rcases List.mem_append.mp hm with hm | hm
      · exact ihx hb.2.1 hm
      · exact ihy hb.2.2 hm

/-- An initial name whose index-zero outer marker is absent from all code interiors. -/
def initialTextName (a : TextAgent) : Name := .made (agentCode a) (.base 0) 0

/-- This initial encoding is injective even on textual agents that are not live. -/
theorem initialTextName_injective (a b : TextAgent) (h : initialTextName a = initialTextName b) :
    a = b := agentCode_injective a b (Name.made.inj h).1

/-- No encoded textual-agent name properly contains another such name. -/
theorem initialTextName_tidy (a b : TextAgent)
    (h : initialTextName a ∈ (initialTextName b).ancestors) :
    initialTextName a = initialTextName b := by
  rcases List.mem_cons.mp h with he | hi
  · exact he
  · have hc : cleanCode (initialTextName a) := by
      rcases List.mem_append.mp hi with hi | hi
      · exact cleanCode_ancestor (agentCode_clean b) hi
      · exact cleanCode_ancestor (b := .base 0) trivial hi
    exact False.elim (hc.1 rfl)

/-- A concrete naming exists for every textual net; it uses no fragment hypotheses. -/
def canonicalNaming (N : INet.Net) : AgentNaming N where
  name := initialTextName
  injective := fun a b _ _ _ _ he => initialTextName_injective a b he
  tidy := fun a b _ _ _ _ he => initialTextName_tidy a b he

end TreeCalculus.Ix.Polar

/-
# Finite compatibility extracted from the very exchanges that change the agent

The three Boolean coordinates are the sender's semantic task and the two
receiver observations, before and after the paid presentation change. Both
receipts concern the same source payload. The second program actually runs
the first translation, installs the new state, and uses its stored code.

Not proved here: three independent strategic agents, modal FairBot
cooperation, arbitrary covers, sheaf cohomology, classifying topoi, or external communication
adapters. This is exact finite task compatibility, not equilibrium.
-/
import TreeCalculus.GatNetworkPushChange

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Independent protected task: the source value and both observations agree. -/
def gnpCompatible (source before after : Bool) : Prop := source = before ∧ before = after

def gnpSamePayloadInput (source : Bool) (beforeHistory afterHistory : Tree) : Tree :=
  .fork (gnpPrivateInput source beforeHistory) (gnpPrivateInput source afterHistory)

/-- These are the actual compiled exchanges, not stipulated local tables. -/
def gnpExtract (source before after : Bool) (beforeHistory afterHistory : Tree) : Prop :=
  Tree.Eval (gnpExchange false) (gnpPrivateInput source beforeHistory) (gnpAnswer before) ∧
  Tree.Eval gnpEvolveAndNext (gnpSamePayloadInput source beforeHistory afterHistory) (gnpAnswer after)

theorem gnpExtract_iff (source before after : Bool) (beforeHistory afterHistory : Tree) :
    gnpExtract source before after beforeHistory afterHistory ↔ gnpCompatible source before after := by
  obtain ⟨m, hm, _⟩ := gnpExchange_funding false source beforeHistory
  obtain ⟨u, k, n, _, _, hn⟩ := gnpEvolveAndNext_exec source source beforeHistory afterHistory
  constructor
  · rintro ⟨hb, ha⟩
    have hbs : before = source := gnpAnswer_injective (Tree.Eval.det hb hm.eval)
    have has : after = source := gnpAnswer_injective (Tree.Eval.det ha hn.eval)
    exact ⟨hbs.symm, hbs.trans has.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hm.eval, hn.eval⟩

/-- Both alternatives occur; the compatible family is not constant/vacuous. -/
theorem gnpCompatible_exact (a b c : Bool) :
    gnpCompatible a b c ↔
      (a = false ∧ b = false ∧ c = false) ∨ (a = true ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> simp [gnpCompatible]

theorem gnpExtract_positive (source : Bool) (beforeHistory afterHistory : Tree) :
    gnpExtract source source source beforeHistory afterHistory :=
  (gnpExtract_iff _ _ _ _ _).2 ⟨rfl, rfl⟩

theorem gnpPaid_observation_exact {code input : Tree} {source : Bool} {n : Nat}
    (h : Tree.EvalC code input (gnpAnswer source) n) (observed : Bool) (budget : Nat) :
    r15NetPaid code input (gnpAnswer observed) budget ↔ source = observed ∧ n ≤ budget := by
  constructor
  · rintro ⟨m, hm, hk⟩
    obtain ⟨hv, ht⟩ := Tree.EvalC.det hm h
    exact ⟨(gnpAnswer_injective hv).symm, by omega⟩
  · rintro ⟨rfl, hk⟩
    exact ⟨n, h, hk⟩

/-- Exact compatibility and funding boundaries for these same two runs.
The supplied source and histories determine the witnesses; the theorem does
not identify installation tokens with execution allowance. -/
theorem gnpPaid_compatibility (source : Bool) (beforeHistory afterHistory : Tree) :
    ∃ m n,
      Tree.EvalC (gnpExchange false) (gnpPrivateInput source beforeHistory) (gnpAnswer source) m ∧
      Tree.EvalC gnpEvolveAndNext (gnpSamePayloadInput source beforeHistory afterHistory)
        (gnpAnswer source) n ∧
      ∀ before after oldBudget newBudget,
        (r15NetPaid (gnpExchange false) (gnpPrivateInput source beforeHistory)
          (gnpAnswer before) oldBudget ∧
         r15NetPaid gnpEvolveAndNext (gnpSamePayloadInput source beforeHistory afterHistory)
          (gnpAnswer after) newBudget) ↔
        gnpCompatible source before after ∧ m ≤ oldBudget ∧ n ≤ newBudget := by
  obtain ⟨m, hm, _⟩ := gnpExchange_funding false source beforeHistory
  obtain ⟨u, k, n, _, _, hn⟩ := gnpEvolveAndNext_exec source source beforeHistory afterHistory
  refine ⟨m, _, hm, hn, ?_⟩
  intro before after oldBudget newBudget
  unfold gnpSamePayloadInput
  rw [gnpPaid_observation_exact hm, gnpPaid_observation_exact hn]
  constructor
  · rintro ⟨⟨hb, hm⟩, ha, hn⟩
    exact ⟨⟨hb, hb.symm.trans ha⟩, hm, hn⟩
  · rintro ⟨⟨hb, hba⟩, hm, hn⟩
    exact ⟨⟨hb, hm⟩, hb.trans hba, hn⟩

/-- A control changes the executable final observation, retaining the same
translation, physical message, admitted update and installed-code execution. -/
def gnpFlipRows : List (Tree × Tree) :=
  [(gnpAnswer false, gnpAnswer true), (gnpAnswer true, gnpAnswer false)]

def gnpFlippedAfter : Tree := gfbComp (r15NetTableCode gnpFlipRows) gnpEvolveAndNext

theorem gnpFlippedAfter_exec (source : Bool) (beforeHistory afterHistory : Tree) :
    ∃ n, Tree.EvalC gnpFlippedAfter (gnpSamePayloadInput source beforeHistory afterHistory)
      (gnpAnswer (!source)) n := by
  obtain ⟨u, k, n, _, _, hn⟩ := gnpEvolveAndNext_exec source source beforeHistory afterHistory
  have ht := r15NetTable_evalC gnpFlipRows (gnpAnswer source)
  have hv : r15NetLookup gnpFlipRows (gnpAnswer source) = gnpAnswer (!source) := by
    cases source <;> rfl
  rw [hv] at ht
  exact ⟨_, r15NetCompose_cost hn ht⟩

/-- The old finite specification no longer describes the altered executable
observation. The native checker is not replaced by a stipulated relation. -/
theorem gnpFlipped_incompatible (source before after : Bool)
    (beforeHistory afterHistory : Tree) (hc : gnpCompatible source before after) :
    ¬ (Tree.Eval (gnpExchange false) (gnpPrivateInput source beforeHistory) (gnpAnswer before) ∧
       Tree.Eval gnpFlippedAfter (gnpSamePayloadInput source beforeHistory afterHistory) (gnpAnswer after)) := by
  rintro ⟨_, ha⟩
  obtain ⟨n, hn⟩ := gnpFlippedAfter_exec source beforeHistory afterHistory
  have he : after = !source := gnpAnswer_injective (Tree.Eval.det ha hn.eval)
  have hs : source = !source := (hc.1.trans hc.2).trans he
  cases source <;> cases hs

end Gat
end TreeCalculus

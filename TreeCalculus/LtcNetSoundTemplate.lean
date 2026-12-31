/-
# Value-substituted LTC rule circuits

`Pattern.valueSyntax` substitutes constructor values as atomic circuit leaves.
**`DispatchAt`** specifies a contextual dispatcher run ending at such a
circuit, with exact support replacement and interaction count.
**`DispatchAt.eval`** composes it with a circuit plan to obtain `ApplyAt`.
The source patterns are LTC V5 [disp], `disp-ic.md` §3.1.

Not proved here. This interface alone supplies no dispatch simulation or
source evaluation plan. It does not substitute pending computations for
pattern variables: variables denote already evaluated constructor regions.
-/
import TreeCalculus.LtcNetSoundNormal
import TreeCalculus.IxRegionLayout

namespace TreeCalculus.Ltc.Interaction

open Ix

/-- Substitute normal values as atomic leaves of a source pattern [disp]. -/
def Pattern.valueSyntax (σ : Nat → Tree) : Pattern → Ix.TC.Tm
  | .node => .value .leaf
  | .var i => .value (σ i)
  | .app f x => .app (valueSyntax σ f) (valueSyntax σ x)

/-- Contextual source dispatch [disp], before evaluating its returned circuit. -/
def DispatchAt (f x : Tree) (m : Ix.TC.Tm) (n : Nat) : Prop :=
  ∀ (N : Net signature) (a : Name) (fs xs : List Name) (q : Port),
    WF N → N.agents a = some .app →
    ValueRegion N (.principal a) f fs → ValueRegion N (.auxiliary a 0) x xs →
    (a :: (fs ++ xs)).Nodup → N.wire q = some (.auxiliary a 1) →
    (∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) →
    ∃ G vs, Steps table N n G ∧ Ix.Region.Circuit constructors application G q m vs ∧
      Ix.Region.LocalChange N G (a :: (fs ++ xs)) vs

/-- Execute the residual source circuit after a contextual dispatch [disp]. -/
theorem DispatchAt.eval {f x : Tree} {m : Ix.TC.Tm} {n k : Nat} {v : Tree}
    (h : DispatchAt f x m n) (he : Ix.Region.Plan application table m v k) :
    Ix.Region.ApplyAt application table f x v (n + k) := by
  intro N a fs xs q hw ha hf hx hn hq ho
  obtain ⟨M, ms, hs, hm, hc⟩ := h N a fs xs q hw ha hf hx hn hq ho
  obtain ⟨G, vs, ht, hv, hd⟩ := Ix.Region.eval_circuit_local table_wellFormed
    he M q ms (hs.wf table_wellFormed hw) hm
  exact ⟨G, vs, hs.trans ht, hv, hc.trans hd hw⟩

/-- A port outside a support is outside any two names in that support. -/
theorem outside_pair {p : Port} {a b : Name} {ns : List Name}
    (h : ∀ c ∈ ns, p.owner ≠ some c) (ha : a ∈ ns) (hb : b ∈ ns) :
    ¬ (p.owner = some a ∨ p.owner = some b) :=
  not_or.mpr ⟨h a ha, h b hb⟩

end TreeCalculus.Ltc.Interaction

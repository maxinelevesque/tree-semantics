/-
# Pending-copy comonoid observations in arbitrary finishing contexts

`PendingTriple` records a producing prefix, two wired duplicators, three
selected output ports, and a finishing continuation after both copies. The
downstream input is a port of the upstream duplicator, not a tree. It records
actual reductions and wiring, never a desired observation or cost equality.

**`PendingTriple.observation`** derives all three read-backs and the exact
count for every finishing schedule from any well-formed valid starting net.
**`context_coassociativity`** compares two such contexts with equal prefix plus
suffix overhead, using the explicit associativity output cycle. The overhead
premise is necessary when unrelated surrounding computations are permitted.
**`pending_cocommutativity`** similarly proves the two-output swap after any
producing prefix. A designated port must really carry the relevant wire;
normal forms cannot satisfy these conclusions through absent outputs.

Not proved here. Termination of unrelated context agents is not inferred
from producing one tree: a finishing continuation is explicit. Arbitrary
backward movement of shortcuts across producing prefixes, an eager-table
instance, and a contextual-equivalence congruence for all contexts remain open.
-/
import TreeCalculus.NetsComonoidRoute

namespace TreeCalculus.INet.Comonoid

/-- Raw nested-copy interface: two downstream outputs, then the upstream survivor. -/
def nestedOutput (m n : Name) (side : Bool) (i : Fin 3) : W :=
  if i.val = 0 then W.port n false else if i.val = 1 then W.port n true else W.port m (!side)

/-- Evidence that a general net exposes two nested copies and its remaining context finishes. -/
structure PendingTriple (N : Net) (t : Tree) (side : Bool) where
  stage : Net
  prefixLength : Nat
  producingRun : Steps N prefixLength stage
  upstream : Name
  downstream : Name
  different : downstream ≠ upstream
  upstreamInput : stage.dup upstream = some (W.ofTree t)
  downstreamInput : stage.dup downstream = some (W.port upstream side)
  outputs : Fin 3 → Nat
  outputWires : ∀ i, stage.out[outputs i]? = some (nestedOutput upstream downstream side i)
  suffixLength : Nat
  finish : Net
  suffix : Steps (supply (supply stage upstream (W.ofTree t)) downstream (W.ofTree t)) suffixLength finish
  normal : Normal finish

/-- A concrete witness: the standard pending two-copy net has no surrounding overhead. -/
def triple_pending (t : Tree) (side : Bool) : PendingTriple (tripleNet t side) t side where
  stage := tripleNet t side
  prefixLength := 0
  producingRun := .refl _
  upstream := [false]
  downstream := [true]
  different := by decide
  upstreamInput := by simp [tripleNet]
  downstreamInput := by simp [tripleNet]
  outputs := Fin.val
  outputWires := by
    intro i
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with hi | hi | hi <;> simp [tripleNet, nestedOutput, hi]
  suffixLength := 0
  finish := done [W.ofTree t, W.ofTree t, W.ofTree t]
  suffix := by rw [triple_supplies]; exact .refl _
  normal := done_normal _

/-- A producing witness fixes all three designated outputs and the total finishing cost. -/
theorem PendingTriple.observation {N G : Net} {t : Tree} {side : Bool} {k : Nat}
    (C : PendingTriple N t side) (hN : WF N) (hV : Valid N)
    (hg : Steps N k G) (hG : Normal G) :
    k = C.prefixLength + 2 * Tree.size t + C.suffixLength ∧
      ∀ i, G.out[C.outputs i]? = some (W.ofTree t) := by
  have hP := C.producingRun.wf hN
  have hPV := C.producingRun.valid hV
  have h₁ := copy_run t C.stage C.upstream C.upstreamInput
    (hPV.fresh hP (by simp [C.upstreamInput]))
  have hn : (supply C.stage C.upstream (W.ofTree t)).dup C.downstream = some (W.ofTree t) := by
    simp [INet.supply, C.different, C.downstreamInput, W.subst]
  have h₂ := copy_run t _ C.downstream hn
    ((h₁.valid hPV).fresh (h₁.wf hP) (by simp [hn]))
  have hall := ((C.producingRun.trans h₁).trans h₂).trans C.suffix
  obtain ⟨hk, rfl⟩ := hall.unique hN C.normal hg hG
  refine ⟨by omega, fun i => ?_⟩
  apply Steps.output_tree C.suffix
  simp only [INet.supply, List.getElem?_map, C.outputWires, Option.map_some]
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hi with hi | hi | hi <;>
    simp [nestedOutput, hi, W.subst, C.different, W.subst_ofTree]

/-- Coassociativity for any two finishing contexts with equal surrounding overhead. -/
theorem context_coassociativity {N M F G : Net} {t : Tree} {k l : Nat}
    (C : PendingTriple N t false) (D : PendingTriple M t true)
    (hN : WF N) (hV : Valid N) (hM : WF M) (hW : Valid M)
    (overhead : C.prefixLength + C.suffixLength = D.prefixLength + D.suffixLength)
    (hf : Steps N k F) (hF : Normal F) (hg : Steps M l G) (hG : Normal G) :
    ObsEq associativityOutputs C.outputs D.outputs F k G l := by
  obtain ⟨hk, houts⟩ := C.observation hN hV hf hF
  obtain ⟨hl, houtt⟩ := D.observation hM hW hg hG
  exact ⟨by omega, fun i => ⟨t, houts i, houtt (associativityOutputs.forward i)⟩⟩

/-- After any producing prefix, swapping the copy's two designated outputs preserves observations. -/
theorem pending_cocommutativity {N P F G H : Net} {p c k l : Nat} {n : Name} (t : Tree)
    (hN : WF N) (hV : Valid N) (hp : Steps N p P)
    (hn : P.dup n = some (W.ofTree t)) (oa : Fin 2 → Nat)
    (hout : ∀ i, P.out[oa i]? = some (W.port n (decide (i.val = 1))))
    (hf : Steps (supply P n (W.ofTree t)) c F) (hF : Normal F)
    (hg : Steps N k G) (hG : Normal G) (hh : Steps N l H) (hH : Normal H) :
    ObsEq swapOutputs oa oa G k H l := by
  obtain ⟨hk, rfl⟩ := pending_copy_finish t hN hV hp hn hf hF hg hG
  obtain ⟨hl, rfl⟩ := pending_copy_finish t hN hV hp hn hf hF hh hH
  exact ⟨hk.trans hl.symm, fun i => ⟨t,
    pending_copy_output t hp (hout i) hf,
    pending_copy_output t hp (hout (swapOutputs.forward i)) hf⟩⟩

end TreeCalculus.INet.Comonoid

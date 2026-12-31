/-
# Compiled K and W families with fully explicit source charges

**`k_sound`** compiles K applied to arbitrary normal payload and argument
with cost `volume payload + 2 * volume argument + 4`.
**`w_leaf_sound`** compiles W with a leaf as its body, returning a fork of
two copies of any normal argument in `2 * volume argument + 7` interactions.
Both families instantiate the general strict soundness theorem, including
readback and complete absence of garbage. The rules are LTC V5 [disp],
`disp-ic.md` §3.1.

Not proved here. These examples identify total interaction counts, not the
individual labelled copy/erase totals of arbitrary reduction orders.
-/
import TreeCalculus.LtcNetSoundStrict

namespace TreeCalculus.Ltc.Interaction

/-- Normal values have no source contraction, resource volume or surcharge [disp]. -/
theorem value_charges (v : Tree) : StrictCharges (valueTerm v) (valueTerm v) 0 0 0 0 := by
  induction v with
  | leaf => exact .node
  | stem a ih => exact .stem .node ih
  | fork a b iha ihb => exact .fork (.stem .node iha) ihb

/-- An explicit charged strict derivation for K [disp]. -/
theorem k_charges (q x : Tree) :
    StrictCharges (.A (valueTerm (.fork .leaf (.stem q))) (valueTerm x))
      (valueTerm q) 1 0 (Ix.Region.volume x) 2 := by
  have h := StrictCharges.contract (value_charges (.fork .leaf (.stem q)))
    (value_charges x) (Root.k (valueTerm q) (valueTerm x)) (value_charges q)
  simpa only [valueTerm_size, Nat.zero_add, Nat.add_zero, Rule.rhs, Pattern.netApps] using h

/-- K's raw compiled family, with exact total interactions and no garbage [disp]. -/
theorem k_sound (q x : Tree) :
    ∃ G, Ix.Steps table (compile (.A (valueTerm (.fork .leaf (.stem q))) (valueTerm x)))
        (Ix.Region.volume q + 2 * Ix.Region.volume x + 4) G ∧
      Output G q ∧ Ix.Normal table G ∧
      readback G (Ix.Region.depth q + 1) (.free 0) = some (valueTerm q) := by
  have h := (k_charges q x).sound
  have hp := size_pos (valueTerm q)
  have hx := size_pos (valueTerm x)
  have count : size (.A (valueTerm (.fork .leaf (.stem q))) (valueTerm x)) - 1 + 2 + 0 +
      Ix.Region.volume x = Ix.Region.volume q + 2 * Ix.Region.volume x + 4 := by
    simp only [size, valueTerm_size, Ix.Region.volume, Ix.TC.treeSize] at hp hx ⊢
    omega
  simpa only [count, treeOf_valueTerm] using h

/-- W with a leaf body builds a fork of its two argument copies [disp]. -/
theorem w_leaf_charges (x : Tree) :
    StrictCharges (.A (valueTerm (.fork (.stem .leaf) .leaf)) (valueTerm x))
      (valueTerm (.fork x x)) 1 (Ix.Region.volume x) 0 4 := by
  have rhs := StrictCharges.fork (StrictCharges.stem .node (value_charges x))
    (value_charges x)
  have h := StrictCharges.contract (value_charges (.fork (.stem .leaf) .leaf))
    (value_charges x) (Root.w .L (valueTerm x)) rhs
  simpa only [valueTerm, valueTerm_size, Nat.zero_add, Nat.add_zero, Rule.rhs,
    Pattern.netApps] using h

/-- A compiled W family exercises copying and recursive RHS construction [disp]. -/
theorem w_leaf_sound (x : Tree) :
    ∃ G, Ix.Steps table (compile (.A (valueTerm (.fork (.stem .leaf) .leaf)) (valueTerm x)))
        (2 * Ix.Region.volume x + 7) G ∧
      Output G (.fork x x) ∧ Ix.Normal table G ∧
      readback G (Ix.Region.depth (.fork x x) + 1) (.free 0) =
        some (valueTerm (.fork x x)) := by
  have h := (w_leaf_charges x).sound
  have count : size (.A (valueTerm (.fork (.stem .leaf) .leaf)) (valueTerm x)) - 1 + 4 +
      Ix.Region.volume x + 0 = 2 * Ix.Region.volume x + 7 := by
    simp only [size, valueTerm_size, Ix.Region.volume, Ix.TC.treeSize]
    omega
  simpa only [count, treeOf_valueTerm] using h

end TreeCalculus.Ltc.Interaction

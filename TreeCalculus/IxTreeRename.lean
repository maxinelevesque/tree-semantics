/-
# Readback is independent of agent names

`renamePort` transports principal and auxiliary ownership along any name map
and fixes free ports. **`readback_rename`** proves equality of fuel-bounded
readback whenever the observed stores and wires commute with this transport.
The proof uses no name ordering, ancestry, or base-name representation.

Not proved here. This is readback equivariance, not equivariance of reduction
or a graph-isomorphism semantics for arbitrary interaction tables.
-/
import TreeCalculus.IxTreeRegion

namespace TreeCalculus.Ix.TC

/-- Transport ownership and retain the external interface numbering. -/
def renamePort (ρ : Name → Name) : Port → Port
  | .principal a => .principal (ρ a)
  | .auxiliary a i => .auxiliary (ρ a) i
  | .free i => .free i

/-- Structural readback depends only on observed constructors and adjacency.
An injective name map is a common instance; injectivity is not needed once
the pointwise store and wire correspondence has been supplied. -/
theorem readback_rename (ρ : Name → Name) (N M : Net treeSig)
    (ha : ∀ a, M.agents (ρ a) = N.agents a)
    (hw : ∀ p, M.wire (renamePort ρ p) = (N.wire p).map (renamePort ρ))
    (fuel : Nat) (q : Port) :
    readback M fuel (renamePort ρ q) = readback N fuel q := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    simp only [readback]
    rw [hw q]
    cases hp : N.wire q with
    | none => rfl
    | some p =>
      cases p with
      | free i => rfl
      | auxiliary a i => rfl
      | principal a =>
        have i₀ := ih (.auxiliary a 0)
        have i₁ := ih (.auxiliary a 1)
        simp only [renamePort] at i₀ i₁
        simp only [Option.map_some, renamePort]
        rw [ha a]
        cases hk : N.agents a with
        | none => rfl
        | some k => cases k <;> simp only [i₀, i₁] <;> rfl

end TreeCalculus.Ix.TC

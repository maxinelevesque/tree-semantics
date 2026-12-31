/-
# Stored support versus paid reconstruction multiplicity

Every supplied object proof is reconstructed by MP over the same source.
Its frontier therefore has finite stored support, but support entries may
be used repeatedly. A native MP tree has the exact conserved weight
`size + 5 = sum (leaf.size + 5)`. Allocation into copies of an actual
source frontier quantifies the amplification. Deleting one paid source
leaf gives strict descent only when the remaining allocation exists.

Not proved here. Neither nonduplicating allocation nor a uniform bound on
the number of copies is inferred from finite support. The literal S/R2
counterroutes in Paid show why reuse must be charged. The allocation
criterion is structural resource data, not an assumed diagonal or proof
size inequality. No grade-preserving antecedent extraction is claimed
for arbitrary MP. This module is an unbuilt continuation.
-/
import TreeCalculus.GatBarePushSupplied

namespace TreeCalculus
namespace Gat

/-- A cut through only actual native MP nodes. Stopping at a subproof
leaves it opaque, including all quotation and template internals. -/
inductive gbpFrontier : Tree → List Tree → Prop where
  | stop (p : Tree) : gbpFrontier p [p]
  | mp {p q : Tree} {ps qs : List Tree} : gbpFrontier p ps →
      gbpFrontier q qs → gbpFrontier (gpwPMP p q) (ps ++ qs)

def gbpLeafMass (ps : List Tree) : Nat := (ps.map (fun p => p.size + 5)).sum

theorem gbpLeafMass_cons (p : Tree) (ps : List Tree) :
    gbpLeafMass (p :: ps) = p.size + 5 + gbpLeafMass ps := rfl

theorem gbpLeafMass_append (ps qs : List Tree) :
    gbpLeafMass (ps ++ qs) = gbpLeafMass ps + gbpLeafMass qs := by
  simp only [gbpLeafMass, List.map_append, List.sum_append]

/-- Exact original checker cost. The +5 accounts for the root/leaf
convention of a binary MP tree and is not a graph-storage estimate. -/
theorem gbpFrontier_mass {p : Tree} {ps : List Tree}
    (h : gbpFrontier p ps) : gbpLeafMass ps = p.size + 5 := by
  induction h with
  | stop p => simp only [gbpLeafMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  | mp h1 h2 ih1 ih2 =>
    rw [gbpLeafMass_append, ih1, ih2]
    simp only [gpwPMP, Tree.size]
    omega

theorem gbpFrontier_at {p l : Tree} {ps : List Tree}
    (h : gbpFrontier p ps) (hl : l ∈ ps) : gbpAt l p := by
  revert hl
  induction h with
  | stop p =>
    intro hl
    have he : l = p := by simpa only [List.mem_singleton] using hl
    subst l
    exact .refl _
  | mp h1 h2 ih1 ih2 =>
    intro hl
    rcases List.mem_append.1 hl with h | h
    · exact .left (ih1 h)
    · exact .right (ih2 h)

/-- Reconstructed premises have a finite stored dependency cover in the
original certificate, even though frontier multiplicities can be large. -/
theorem gbpRebuild_frontier {t p s : Tree} (h : gbpRebuild t p s) :
    ∃ ps, gbpFrontier p ps ∧ ∀ l, l ∈ ps → gbpAt l t := by
  induction h with
  | @source p s ha hp =>
    refine ⟨[p], .stop p, ?_⟩
    intro l hl
    have he : l = p := by simpa only [List.mem_singleton] using hl
    subst l
    exact ha
  | mp hp hq ihp ihq =>
    obtain ⟨ps, hps, hs1⟩ := ihp
    obtain ⟨qs, hqs, hs2⟩ := ihq
    refine ⟨ps ++ qs, .mp hps hqs, ?_⟩
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hs1 l hl
    · exact hs2 l hl

/-- The support table has exactly source.size entries. This bounds
distinct stored support, not the number of reconstructed occurrences. -/
theorem gbpRebuild_finite_support {t p s : Tree} (h : gbpRebuild t p s) :
    ∃ (ps table : List Tree), gbpFrontier p ps ∧ table.length = t.size ∧
      (∀ l, l ∈ ps → l ∈ table) ∧ gbpLeafMass ps = p.size + 5 := by
  obtain ⟨ps, hp, hs⟩ := gbpRebuild_frontier h
  exact ⟨ps, gbpSubterms t, hp, gbpSubterms_length t,
    fun l hl => gbpAt_subterm (hs l hl), gbpFrontier_mass hp⟩

/-- An explicit injective allocation of leaf occurrences. Equal stored
trees at different positions remain distinct available resource entries.
The `pre`/`post` constructor permits arbitrary order, without silently
allowing one stored occurrence to pay for two reconstructed occurrences. -/
inductive gbpAllocate : List Tree → List Tree → Prop where
  | nil (available : List Tree) : gbpAllocate [] available
  | take {p : Tree} {ps pre post : List Tree} :
      gbpAllocate ps (pre ++ post) → gbpAllocate (p :: ps) (pre ++ p :: post)

theorem gbpAllocate_mass {ps qs : List Tree} (h : gbpAllocate ps qs) :
    gbpLeafMass ps ≤ gbpLeafMass qs := by
  induction h with
  | nil qs => simp only [gbpLeafMass, List.map_nil, List.sum_nil]; omega
  | @take p ps pre post h ih =>
    rw [gbpLeafMass_cons, gbpLeafMass_append, gbpLeafMass_cons]
    rw [gbpLeafMass_append] at ih
    omega

def gbpCopies : Nat → List Tree → List Tree
  | 0, _ => []
  | n + 1, ps => ps ++ gbpCopies n ps

theorem gbpCopies_mass (n : Nat) (ps : List Tree) :
    gbpLeafMass (gbpCopies n ps) = n * gbpLeafMass ps := by
  induction n with
  | zero => simp only [gbpCopies, gbpLeafMass, List.map_nil, List.sum_nil, Nat.zero_mul]
  | succ n ih =>
    rw [gbpCopies, gbpLeafMass_append, ih, Nat.succ_mul]
    omega

/-- Quantitative extraction with an explicit support-amplification factor.
The factor is an allocation witness, not a guessed normalization bound. -/
theorem gbpAllocated_grade {p t : Tree} {ps ts : List Tree} {copies : Nat}
    (hp : gbpFrontier p ps) (ht : gbpFrontier t ts)
    (ha : gbpAllocate ps (gbpCopies copies ts)) :
    p.size + 5 ≤ copies * (t.size + 5) := by
  have hm := gbpAllocate_mass ha
  rw [gbpFrontier_mass hp, gbpCopies_mass, gbpFrontier_mass ht] at hm
  exact hm

/-- If the premise reconstruction is allocated from the source with one
axiom occurrence removed, its own proof grade strictly decreases by that
axiom's paid mass. This is valid for arbitrary reconstructed MP shapes. -/
theorem gbpAllocated_premise_paid {p t a : Tree} {ps pre post : List Tree}
    (hp : gbpFrontier p ps) (ht : gbpFrontier t (pre ++ a :: post))
    (ha : gbpAllocate ps (pre ++ post)) :
    p.size + a.size + 5 ≤ t.size ∧ p.size < t.size := by
  have hm := gbpAllocate_mass ha
  rw [gbpFrontier_mass hp, gbpLeafMass_append] at hm
  have htw := gbpFrontier_mass ht
  rw [gbpLeafMass_append, gbpLeafMass_cons] at htw
  omega

/-- Native premise acceptance plus the independently supplied allocation
data yields an actual grade-decreasing antecedent extraction theorem.
This criterion concerns source occurrences and can be checked without
assuming anything about the original bot's answer. -/
theorem gbpRebuild_paid_extraction {t p s a : Tree} {ps pre post : List Tree}
    (h : gbpRebuild t p s) (hp : gbpFrontier p ps)
    (ht : gbpFrontier t (pre ++ a :: post))
    (ha : gbpAllocate ps (pre ++ post)) :
    gpwChk gpbAx .leaf p = some (s, p.size) ∧
      p.size + a.size + 5 ≤ t.size ∧ p.size < t.size := by
  obtain ⟨hb, hs⟩ := gbpAllocated_premise_paid hp ht ha
  exact ⟨gbpRebuild_checked h, hb, hs⟩

end Gat
end TreeCalculus

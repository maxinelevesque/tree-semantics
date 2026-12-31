/-
# Whole-net collisions of single-redex firings

**`SingleRedexCollision T r s`** exhibits two well-formed single-redex
sources, firing the specified table rules, which are nonisomorphic and have
isomorphic reducts. It measures failure of whole-net predecessor uniqueness.
`SingleRedexCollision.symm` exchanges the witnesses;
**`NetRenaming.singleRedex_sameKinds`** preserves the unique unordered
active-pair kind pair and proves distinctness when those kinds differ.

This is not Salikhmetov's clash. Our comparison follows all wiring
substitutions, fixes free labels, and counts scalar loops. Separate inverse
insertions can collide while admitting a common predecessor, so a collision
does not by itself obstruct a backward diamond. The block-swap argument is
described at the definition; `unary_collision` is its checked instance.

Not proved here. Salikhmetov's textual clash (arXiv:1806.07275v4, Definition 3:
nonempty equation multisets before indirection), its graph correspondence,
Propositions 6 and 7, and reversible iff strongly upward confluent are planned
for W3. Decidability of the existential collision predicate, the general
block-swap construction, and zero-arity classification are not proved.
-/
import TreeCalculus.IxRevClash
import TreeCalculus.IxRevIso
import TreeCalculus.IxFiring

namespace TreeCalculus.Ix.Rev

/-- A specified enabled firing is the source's only unordered active pair. -/
structure SingleRedex {S : Signature} (T : Table S) (r : Rule S)
    (N : Net S) (a b : Name) : Prop where
  member : r ∈ T
  left : N.agents a = some r.left
  right : N.agents b = some r.right
  joined : N.wire (.principal a) = some (.principal b)
  oriented : Oriented r a b
  only : ∀ c d, ActivePair N c d →
    (c = a ∧ d = b) ∨ (c = b ∧ d = a)

theorem SingleRedex.active {S : Signature} {T : Table S} {r : Rule S}
    {N : Net S} {a b : Name} (h : SingleRedex T r N a b) : ActivePair N a b :=
  ⟨by simp [h.left], by simp [h.right], h.joined⟩

theorem SingleRedex.step {S : Signature} {T : Table S} {r : Rule S}
    {N : Net S} {a b : Name} (h : SingleRedex T r N a b) : Step T N (fire N r a b) :=
  .fire h.member h.left h.right h.joined h.oriented

/-- Two well-formed single-redex nets are non-isomorphic but have isomorphic
reducts after firing the specified rules. This measures failure of whole-net
predecessor uniqueness modulo `NetIso`, which fixes free labels and counts loops.
It is not Salikhmetov's clash (Definition 3: nonempty equation contributions
before indirection), and does not by itself obstruct a backward diamond.

For a well-formed positive-boundary rule whose exposed body has no active pair
(for example, under `BoundaryPrincipals`), place its pair on interface block 1 and its
body on block 2, then swap the blocks. Each source has one redex; the fixed free
labels distinguish them, and both reduce to two body copies. Inserting both
pairs supplies a common predecessor. `unary_collision` is the checked instance
of the collision; this general block-swap construction is not formalized here. -/
def SingleRedexCollision {S : Signature} (T : Table S) (r s : Rule S) : Prop :=
  ∃ (N M : Net S) (a b c d : Name),
    WF N ∧ WF M ∧ SingleRedex T r N a b ∧ SingleRedex T s M c d ∧
    ¬ NetIso N M ∧ NetIso (fire N r a b) (fire M s c d)

theorem SingleRedexCollision.symm {S : Signature} {T : Table S} {r s : Rule S}
    (h : SingleRedexCollision T r s) : SingleRedexCollision T s r := by
  obtain ⟨N, M, a, b, c, d, hn, hm, hr, hs, hd, he⟩ := h
  exact ⟨M, N, c, d, a, b, hm, hn, hs, hr, fun e => hd e.symm, he.symm⟩

/-- The unique unordered redex's kind pair is invariant under isomorphism. -/
theorem NetRenaming.singleRedex_sameKinds {S : Signature} {T : Table S}
    {r s : Rule S} {N M : Net S} {a b c d : Name}
    (e : NetRenaming N M) (hr : SingleRedex T r N a b)
    (hs : SingleRedex T s M c d) : SameKinds r s := by
  have ha := (e.kinds a hr.active.left).trans hr.left
  have hb := (e.kinds b hr.active.right).trans hr.right
  rcases hs.only _ _ (e.active hr.active) with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rw [hc, hs.left] at ha
    rw [hd, hs.right] at hb
    exact .inl ⟨(Option.some.inj ha).symm, (Option.some.inj hb).symm⟩
  · rw [hc, hs.right] at ha
    rw [hd, hs.left] at hb
    exact .inr ⟨(Option.some.inj ha).symm, (Option.some.inj hb).symm⟩

theorem singleRedex_not_iso {S : Signature} {T : Table S} {r s : Rule S}
    {N M : Net S} {a b c d : Name} (hr : SingleRedex T r N a b)
    (hs : SingleRedex T s M c d) (h : ¬ SameKinds r s) : ¬ NetIso N M := by
  rintro ⟨e⟩
  exact h (e.singleRedex_sameKinds hr hs)

end TreeCalculus.Ix.Rev

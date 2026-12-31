/-
# A precise weak/strong S boundary

The accepted Pk1Pca axiom only preserves a defined right-hand computation.
`popStrongS` states reflection as a separate contract. Totality suffices to
derive it, by application determinism; it still does not give equivalence
to ordinary K1. This keeps the total-algebra obstruction independent of
silently strengthening the weak interface.

Not proved here. An actual lambda/beta quotient is not constructed. Neither
the tree-convertibility quotient nor the generic theorem below is such a
construction. No reflection theorem for an arbitrary partial weak PCA follows.
-/
import TreeCalculusMathlib.PcaOraclePushAssembly

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popStrongS (P : Pk1Pca) : Prop :=
  ∀ a b, ∃ sa sab, P.app P.s a sa ∧ P.app sa b sab ∧
    ∀ c r, P.app sab c r ↔
      ∃ ac bc, P.app a c ac ∧ P.app b c bc ∧ P.app ac bc r

theorem popTotal_strong (P : Pk1Pca) (ht : ∀ a b : P.A, ∃ r, P.app a b r) :
    popStrongS P := by
  intro a b
  obtain ⟨sa, sab, hsa, hsab, hs⟩ := P.s_ax a b
  refine ⟨sa, sab, hsa, hsab, fun c r => ⟨?_, ?_⟩⟩
  · intro hr
    obtain ⟨ac, hac⟩ := ht a c
    obtain ⟨bc, hbc⟩ := ht b c
    obtain ⟨out, hout⟩ := ht ac bc
    have he : r = out := P.det hr (hs c ac bc out hac hbc hout)
    exact ⟨ac, bc, hac, hbc, he.symm ▸ hout⟩
  · rintro ⟨ac, bc, hac, hbc, hr⟩
    exact hs c ac bc r hac hbc hr

theorem popTotal_strong_obstruction (P : Pk1Pca)
    (ht : ∀ a b : P.A, ∃ r, P.app a b r) :
    popStrongS P ∧ ¬ Pk1Equiv P pk1K1 :=
  ⟨popTotal_strong P ht, pk1_total_not_equiv P ht⟩

end TreeCalculus.Bridge

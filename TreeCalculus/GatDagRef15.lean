/-
# A priced, executable shared-prefix packet

UNCOMPILED round-15 source checkpoint. The packet is a strict subgrammar of
the reviewed fixed-shape DAG calculus. Both references must name its sole
prefix (zero). Its claimed endpoints are stored and checked, never assumed.
The prefix is stored once even though reuse applies and necessitates it.

Not proved here: arbitrary earlier-reference DAGs, compilation of every
recursive grc14Dag opcode, an original-checker near-equal refusal theorem,
or allocation/peak-space bounds. This module is native and imports no external communication library.
-/
import TreeCalculus.GatRefusalCheapDagLob
import TreeCalculus.GatRefusalCheapSharp
import TreeCalculus.GatSearchUpperBound

namespace TreeCalculus
namespace Gat

/-- A packet stores its two endpoints, both witnesses, grade, and two refs. -/
def r15RefPacket (kN lam psi p q r₀ r₁ : Tree) : Tree :=
  .fork kN (.fork lam (.fork psi (.fork p (.fork q (.fork r₀ r₁)))))

/-- Exact raw storage, including endpoint metadata and the reference trees. -/
theorem r15RefPacket_size (kN lam psi p q r₀ r₁ : Tree) :
    (r15RefPacket kN lam psi p q r₀ r₁).size =
      p.size + q.size + kN.size + lam.size + psi.size + r₀.size + r₁.size + 6 := by
  simp only [r15RefPacket, Tree.size]
  omega

/-- Coefficient ONE on the actual original prefix's physical size. -/
theorem r15RefPacket_grade (kN lam psi p q : Tree) :
    (r15RefPacket kN lam psi p q .leaf .leaf).size =
      p.size + (q.size + kN.size + lam.size + psi.size + 8) := by
  rw [r15RefPacket_size]
  simp only [Tree.size]
  omega

/-- The same coefficient-one equality at the original closed-checker grade. -/
theorem r15RefPacket_originalGrade {Ax kN lam psi p q : Tree} {c : Nat}
    (hp : GpwChkR Ax .leaf p lam c) :
    (r15RefPacket kN lam psi p q .leaf .leaf).size =
      c + (q.size + kN.size + lam.size + psi.size + 8) := by
  rw [r15RefPacket_grade, gpwR_size hp rfl]

/-- Executable bounded old checks; no candidate enumeration or truth oracle. -/
def r15RefPacketB (Ax : Tree) : Tree → Bool
  | .fork kN (.fork lam (.fork psi (.fork p (.fork q (.fork .leaf .leaf))))) =>
      gpwAccB Ax kN p lam &&
        gpwAccB Ax (gpwSizeB q) q (gpwImp lam (gpwImp (gpwQ kN lam) psi))
  | _ => false

/-- The exact accepted grammar. The grade is derived from the stored p. -/
theorem r15RefPacket_iff (Ax kN lam psi p q : Tree) :
    r15RefPacketB Ax (r15RefPacket kN lam psi p q .leaf .leaf) = true ↔
      (∃ c, GpwChkR Ax .leaf p lam c) ∧
      (∃ c, GpwChkR Ax .leaf q (gpwImp lam (gpwImp (gpwQ kN lam) psi)) c) ∧
      p.size ≤ gpwVal kN := by
  simp only [r15RefPacketB, r15RefPacket, Bool.and_eq_true]
  constructor
  · rintro ⟨hp, hq⟩
    obtain ⟨cp, hp, hk⟩ := gpwAccB_iff.1 hp
    obtain ⟨cq, hq, _⟩ := gpwAccB_iff.1 hq
    exact ⟨⟨cp, hp⟩, ⟨cq, hq⟩, by rw [← gpwR_size hp rfl]; exact hk⟩
  · rintro ⟨⟨cp, hp⟩, ⟨cq, hq⟩, hk⟩
    constructor
    · exact gpwAccB_iff.2 ⟨cp, hp, by rw [gpwR_size hp rfl]; exact hk⟩
    · exact gpwAccB_iff.2 ⟨cq, hq, by rw [gpwSizeB_val, gpwR_size hq rfl]; exact Nat.le_refl _⟩

/-- Concrete transformer into the reviewed baseline, retaining the prefix once. -/
def r15RefExtend (kN p q : Tree) : grc14Dag := .reuse kN (.old p) (.old q)

theorem r15RefExtend_size (kN p q : Tree) :
    grc14DagSize (r15RefExtend kN p q) = p.size + q.size + kN.size + 7 := by
  simp only [r15RefExtend, grc14DagSize_reuse, grc14DagSize_old]

theorem r15RefPacket_sound {Ax kN lam psi p q : Tree}
    (h : r15RefPacketB Ax (r15RefPacket kN lam psi p q .leaf .leaf) = true) :
    grc14DagR Ax (r15RefExtend kN p q) psi := by
  obtain ⟨⟨cp, hp⟩, ⟨cq, hq⟩, hk⟩ := (r15RefPacket_iff _ _ _ _ _ _).1 h
  exact .reuse (.old hp) (.old hq) hk

theorem r15RefPacket_true {Ax kN lam psi p q : Tree}
    (hAx : grc14DagAxTrue Ax)
    (h : r15RefPacketB Ax (r15RefPacket kN lam psi p q .leaf .leaf) = true) :
    grc14DagTrue Ax psi := grc14DagSound hAx (r15RefPacket_sound h)

theorem r15RefPacket_serialized {Ax kN lam psi p q : Tree}
    (h : r15RefPacketB Ax (r15RefPacket kN lam psi p q .leaf .leaf) = true) :
    grc14DagTreeCheck Ax (grc14DagCode (r15RefExtend kN p q)) = some psi :=
  grc14DagTreeCheck_complete (r15RefPacket_sound h)

/-- A wrong endpoint fails for the same witnesses, by deterministic checking. -/
theorem r15RefPacket_wrongEndpoint {Ax kN lam psi psi' p q : Tree}
    (h : r15RefPacketB Ax (r15RefPacket kN lam psi p q .leaf .leaf) = true)
    (hne : psi' ≠ psi) :
    r15RefPacketB Ax (r15RefPacket kN lam psi' p q .leaf .leaf) = false := by
  cases he : r15RefPacketB Ax (r15RefPacket kN lam psi' p q .leaf .leaf) with
  | false => rfl
  | true =>
    have h₁ := grc14DagInfer_complete (r15RefPacket_sound h)
    have h₂ := grc14DagInfer_complete (r15RefPacket_sound he)
    have hs : psi' = psi := Option.some.inj (h₂.symm.trans h₁)
    exact False.elim (hne hs)

theorem r15RefPacket_badRef₀ (Ax kN lam psi p q u : Tree) :
    r15RefPacketB Ax (r15RefPacket kN lam psi p q (.stem u) .leaf) = false := rfl

theorem r15RefPacket_badRef₁ (Ax kN lam psi p q u : Tree) :
    r15RefPacketB Ax (r15RefPacket kN lam psi p q .leaf (.fork u u)) = false := rfl

theorem r15RefPacket_malformed (Ax : Tree) :
    r15RefPacketB Ax .leaf = false ∧ r15RefPacketB Ax (.stem .leaf) = false := ⟨rfl, rfl⟩

/-- Search-free refusal: no certificate can make Ax0 accept bottom here. -/
theorem r15RefPacket_refusesBottom (kN lam p q : Tree) :
    r15RefPacketB gpwAx0 (r15RefPacket kN lam .leaf p q .leaf .leaf) = false := by
  cases h : r15RefPacketB gpwAx0 (r15RefPacket kN lam .leaf p q .leaf .leaf) with
  | false => rfl
  | true => exact False.elim (r15RefPacket_true grc14DagAx0_true h)

/-- The old literal use pattern charges its prefix twice; the new encoding
charges it once. This comparison concerns this construction, not all proofs. -/
theorem r15RefDuplication_comparison (kN p q : Tree) :
    (gpwPMP (gpwPMP q p) (gpwPNec kN p)).size =
      grc14DagSize (r15RefExtend kN p q) + p.size + 10 := by
  rw [r15RefExtend_size]
  simp only [gpwPMP, gpwPNec, Tree.size]
  omega

end Gat
end TreeCalculus

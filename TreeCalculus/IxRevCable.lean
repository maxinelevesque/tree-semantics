/-
# Eliminating free cables transports an embedded body

**`relocate_glue`** moves one covered body port to the free end of an
outside cable, without changing the body or creating a scalar loop.
**`sim_cables`** iterates this over a duplicate-free list of body ports.
These are algebraic lemmas for free-interface realization constructions.

Not proved here. Interaction-net specialization and body-clash realization
are in `IxRevOpenFire` and `IxRevBodyRealize`.
-/
import TreeCalculus.IxWireMap

namespace TreeCalculus.Ix.Rev

/-- Move one point of an embedding to a fresh point. -/
def movePoint {P Q : Type} [DecidableEq P] (e : P → Q) (b : P) (z : Q) : P → Q :=
  fun p => if p = b then z else e p

theorem movePoint_injective {P Q : Type} [DecidableEq P] (e : P → Q)
    (inj : ∀ p q, e p = e q → p = q) (b : P) (z : Q)
    (fresh : ∀ p, z ≠ e p) :
    ∀ p q, movePoint e b z p = movePoint e b z q → p = q := by
  intro p q he
  by_cases hp : p = b <;> by_cases hq : q = b
  · exact hp.trans hq.symm
  · exact False.elim (fresh q (by simpa [movePoint, hp, hq] using he))
  · exact False.elim (fresh p (by simpa [movePoint, hp, hq] using he.symm))
  · exact inj p q (by simpa [movePoint, hp, hq] using he)

/-- Joining an outside cable to a covered body port relocates that port. -/
theorem relocate_glue {P Q : Type} [DecidableEq P] [DecidableEq Q]
    {w : Wire P} (hw : Wire.Valid w) {v : Wire Q} (hv : Wire.Valid v)
    (e : P → Q) (inj : ∀ p q, e p = e q → p = q) (sim : Wire.Sim e w v)
    {b c : P} (wb : w b = some c) {x z : Q} (cable : v x = some z)
    (xfresh : ∀ p, x ≠ e p) (zfresh : ∀ p, z ≠ e p) :
    Wire.Sim (movePoint e b z) w (Wire.glue v x (e b)).1 ∧
      (Wire.glue v x (e b)).2 = 0 := by
  have cb : c ≠ b := fun h => hw.no_fixed (h ▸ wb)
  have bc : b ≠ c := Ne.symm cb
  have hy : v (e b) = some (e c) := by rw [sim, wb]; rfl
  have zx : z ≠ x := fun h => hv.no_fixed (h ▸ cable)
  have hz := hv.reverse cable
  have wc := hw.reverse wb
  have ecx : e c ≠ x := Ne.symm (xfresh c)
  have ecb : e c ≠ e b := fun h => cb (inj c b h)
  have zc : z ≠ e c := zfresh c
  constructor
  · intro p
    by_cases pb : p = b
    · subst p
      simp [movePoint, Wire.glue, xfresh b, cable, hy, zfresh b, wb, cb, zx]
    · by_cases pc : p = c
      · subst p
        simp [movePoint, Wire.glue, xfresh b, cable, hy, zfresh b, cb, wc, ecx,
          ecb, Ne.symm zc]
      · have epb : e p ≠ e b := fun h => pb (inj p b h)
        have epc : e p ≠ e c := fun h => pc (inj p c h)
        have epx : e p ≠ x := Ne.symm (xfresh p)
        have epz : e p ≠ z := Ne.symm (zfresh p)
        have maps : (w p).map (movePoint e b z) = (w p).map e := by
          cases hp : w p with
          | none => rfl
          | some u =>
            have ub : u ≠ b := by
              intro he
              subst u
              have eq := (hw.reverse hp).symm.trans wb
              exact pc (Option.some.inj eq)
            simp [movePoint, ub]
        simp [movePoint, pb, Wire.glue, xfresh b, cable, hy, zfresh b,
          epx, epb, epz, epc, sim p, maps]
  · simp [Wire.glue, xfresh b, cable, hy, zfresh b]

/-- Independent cables can all be eliminated without any scalar loop. -/
theorem sim_cables {P Q : Type} [DecidableEq P] [DecidableEq Q]
    {w : Wire P} (hw : Wire.Valid w) {v : Wire Q} (hv : Wire.Valid v)
    (e : P → Q) (inj : ∀ p q, e p = e q → p = q) (sim : Wire.Sim e w v)
    (bs : List P) (nodup : bs.Nodup) (x z : P → Q)
    (xi : ∀ p ∈ bs, ∀ q ∈ bs, x p = x q → p = q)
    (zi : ∀ p ∈ bs, ∀ q ∈ bs, z p = z q → p = q)
    (xz : ∀ p ∈ bs, ∀ q ∈ bs, x p ≠ z q)
    (xf : ∀ p ∈ bs, ∀ q, x p ≠ e q)
    (zf : ∀ p ∈ bs, ∀ q, z p ≠ e q)
    (cables : ∀ p ∈ bs, v (x p) = some (z p))
    (covered : ∀ p ∈ bs, (w p).isSome) :
    Wire.Sim (fun p => if p ∈ bs then z p else e p) w
      (Wire.compose v (bs.map (fun p => (x p, e p)))).1 ∧
      (Wire.compose v (bs.map (fun p => (x p, e p)))).2 = 0 := by
  induction bs generalizing e v with
  | nil =>
    simp only [List.not_mem_nil, List.map_nil, Wire.compose]
    exact ⟨sim, True.intro⟩
  | cons b bs ih =>
    have hn := List.nodup_cons.mp nodup
    have mem (p : P) (h : p ∈ bs) : p ∈ b :: bs := List.mem_cons_of_mem b h
    obtain ⟨c, wc⟩ : ∃ c, w b = some c := Option.isSome_iff_exists.mp (covered b (by simp))
    have one := relocate_glue hw hv e inj sim wc (cables b (by simp))
      (xf b (by simp)) (zf b (by simp))
    let e' := movePoint e b (z b)
    have old (p : P) (hp : p ∈ bs) : e' p = e p := by
      have ne : p ≠ b := fun h => hn.1 (h ▸ hp)
      simp [e', movePoint, ne]
    have next := ih (Wire.glue_valid hv _ _) e'
      (movePoint_injective e inj b (z b) (zf b (by simp))) one.1 hn.2
      (fun p hp q hq => xi p (mem p hp) q (mem q hq))
      (fun p hp q hq => zi p (mem p hp) q (mem q hq))
      (fun p hp q hq => xz p (mem p hp) q (mem q hq))
      (by
        intro p hp q
        by_cases hq : q = b
        · simpa [e', movePoint, hq] using xz p (mem p hp) b (by simp)
        · simpa [e', movePoint, hq] using xf p (mem p hp) q)
      (by
        intro p hp q
        by_cases hq : q = b
        · intro he
          have eq : z p = z b := by simpa [e', movePoint, hq] using he
          exact hn.1 ((zi p (mem p hp) b (by simp) eq) ▸ hp)
        · simpa [e', movePoint, hq] using zf p (mem p hp) q)
      (by
        intro p hp
        apply Wire.glue_preserves hv (cables p (mem p hp))
        · intro he
          exact hn.1 ((xi p (mem p hp) b (by simp) he) ▸ hp)
        · exact xf p (mem p hp) b
        · exact Ne.symm (xz b (by simp) p (mem p hp))
        · exact zf p (mem p hp) b)
      (fun p hp => covered p (mem p hp))
    have joins : bs.map (fun p => (x p, e' p)) = bs.map (fun p => (x p, e p)) := by
      apply List.map_congr_left
      intro p hp
      rw [old p hp]
    rw [joins] at next
    have final : (fun p => if p ∈ bs then z p else e' p) =
        (fun p => if p ∈ b :: bs then z p else e p) := by
      funext p
      by_cases pb : p = b <;> by_cases pm : p ∈ bs <;> simp [e', movePoint, pb, pm]
    rw [final] at next
    exact ⟨next.1, by simp only [List.map_cons, Wire.compose, one.2, next.2, Nat.zero_add]⟩

end TreeCalculus.Ix.Rev

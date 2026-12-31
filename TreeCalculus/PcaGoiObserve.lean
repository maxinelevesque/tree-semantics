/-
# A sufficient effective observation for the closed GoI retract

**`ClosedPointProbe`** specifies a total partial-recursive stage test
on valid term codes for one fixed graph edge: acceptance is sound, and
every present edge is eventually accepted. **`closedToK1_decidable_of_probes`**
constructs a Boolean decoder by racing probes at the two separating
Boolean edges proved in `PcaGoiGraph`. **`closedCodeDecoder_of_pointProbes`**
therefore reduces the all-representative Curry-numeral decoder to these
positive graph observations. Equality of denotations is not tested.

Prior work. The semantics is Abramsky--Haghverdi--Scott (2002),
Theorem 3.7 and section 5. The passage from Boolean decoding to the
canonical numeral comparison uses Longley's K1 initiality, already
formalized in `PcaCanonicalNuDec`. The finite-probe reduction and the
partial-recursive race are proved here from the committed definitions.

Not proved here. No `ClosedPointProbe` is constructed for the GoI term
semantics. The remaining semantic obligation is an effective, sound and
complete finite-stage search for positive graph membership, uniform in
the input term code, at two fixed separating edges. The current trace
interface describes finite successful paths but supplies no uniform
term-code evaluator for them. Semantic equality need not be semidecidable
for this route; its semidecidability is not decided. Neither an
unconditional closed-algebra retract nor a full-carrier retract is
claimed, and full realizability toposes remain out of scope.
-/
import TreeCalculus.PcaGoiGraph

namespace TreeCalculus.Goi

/-- A bounded positive graph search at one fixed edge. Every stage
terminates on valid term codes; zero means the edge has been witnessed.
Nonzero outputs do not assert absence, and no stage monotonicity is needed. -/
structure ClosedPointProbe (x y : Nat) where
  program : PRec
  value : Nat → CombTerm → Nat
  computes : ∀ stage t, program.Ev [stage, t.code] (value stage t)
  sound : ∀ stage t, value stage t = 0 → t.denote.rel x y
  complete : ∀ t, t.denote.rel x y → ∃ stage, value stage t = 0

namespace PointProbe

/-- Stop a stage search once either positive observation has succeeded. -/
def stop (p q : PRec) : PRec := PRec.c3 PRec.ifzP p .zero q

noncomputable section

/-- At the first successful stage, choose true if its probe succeeds,
and otherwise choose false. Both stage tests are total on valid codes. -/
def decoder (p q : PRec) : PRec :=
  PRec.c3 PRec.ifzP (PRec.c2 p (.mu (stop p q)) (.proj 0))
    (Tree.constP pk1K1.k) (Tree.constP pk1K1.ffE)

/-- A total stage test which eventually returns zero has a defined
minimization. No bound or monotonicity of its stage values is assumed. -/
theorem search {c : PRec} (t : CombTerm) (v : Nat → Nat)
    (hv : ∀ stage, c.Ev [stage, t.code] (v stage))
    (hz : ∃ stage, v stage = 0) :
    ∃ stage, (PRec.mu c).Ev [t.code] stage ∧ v stage = 0 := by
  obtain ⟨n, hn⟩ := hz
  obtain ⟨m, hm, hmin⟩ := exists_least (fun k => v k = 0) n hn
  refine ⟨m, ?_, hm⟩
  refine PRec.Ev.mu (fun k => v k - 1) ?_ ?_
  · have he := hv m
    rw [hm] at he
    exact he
  · intro k hk
    have hnz : v k ≠ 0 := hmin k hk
    have he := hv k
    have eq : v k = (v k - 1) + 1 := by omega
    rw [eq] at he
    exact he

/-- Compute the race's answer from any successful minimization result. -/
theorem decoder_ev {xT yT xF yF : Nat}
    (p : ClosedPointProbe xT yT) (q : ClosedPointProbe xF yF)
    (t : CombTerm) (stage : Nat)
    (hs : (PRec.mu (stop p.program q.program)).Ev [t.code] stage) :
    (decoder p.program q.program).Ev [t.code]
      (if p.value stage t = 0 then pk1K1.k else pk1K1.ffE) :=
  PRec.c3_ev (PRec.c2_ev hs (PRec.proj0 _ _) (p.computes stage t))
    (Tree.constP_ev _ _) (Tree.constP_ev _ _) (PRec.ifzP_ev _ _ _)

end

end PointProbe

noncomputable section

/-- Two sound and complete positive graph probes distinguish every
syntactic representative of each chosen closed Boolean. -/
theorem closedToK1_decidable_of_probes {xT yT xF yF : Nat}
    (p : ClosedPointProbe xT yT) (q : ClosedPointProbe xF yF)
    (hT : pk1GoiClosed.k.val.rel xT yT) (hnF : ¬ pk1GoiClosed.ffE.val.rel xT yT)
    (hF : pk1GoiClosed.ffE.val.rel xF yF) (hnT : ¬ pk1GoiClosed.k.val.rel xF yF) :
    pcn14Decidable closedToK1 := by
  let v := fun (stage : Nat) (t : CombTerm) =>
    if p.value stage t = 0 then 0 else q.value stage t
  have hv : ∀ (stage : Nat) (t : CombTerm),
      (PointProbe.stop p.program q.program).Ev [stage, t.code]
      (v stage t) := fun stage t =>
    PRec.c3_ev (p.computes stage t) (PRec.Ev.zero _) (q.computes stage t)
      (PRec.ifzP_ev _ _ _)
  obtain ⟨d, hd⟩ := Tree.knat_universal (PointProbe.decoder p.program q.program)
  refine ⟨d, ?_, ?_⟩
  · rintro b ⟨t, ht, rfl⟩
    obtain ⟨n, hn⟩ := p.complete t (ht.symm ▸ hT)
    have hz : v n t = 0 := by simp only [v, hn, ite_true]
    obtain ⟨stage, hs, hstop⟩ := PointProbe.search t (fun s => v s t)
      (fun s => hv s t) ⟨n, hz⟩
    have hq : q.value stage t ≠ 0 := fun h => hnT (ht ▸ q.sound stage t h)
    have hp : p.value stage t = 0 := by
      apply Classical.byContradiction
      intro hp
      exact hq (by simpa only [v, hp, ite_false] using hstop)
    have he := PointProbe.decoder_ev p q t stage hs
    simp only [hp] at he
    exact hd t.code _ he
  · rintro b ⟨t, ht, rfl⟩
    obtain ⟨n, hn⟩ := q.complete t (ht.symm ▸ hF)
    have hz : v n t = 0 := by simp only [v, hn, ite_self]
    obtain ⟨stage, hs, _⟩ := PointProbe.search t (fun s => v s t)
      (fun s => hv s t) ⟨n, hz⟩
    have hp : p.value stage t ≠ 0 := fun h => hnF (ht ▸ p.sound stage t h)
    have he := PointProbe.decoder_ev p q t stage hs
    simp only [hp] at he
    exact hd t.code _ he

/-- Effective positive graph membership at each fixed edge suffices for
the semantic numeral decoder. Only two instances of this hypothesis are used. -/
theorem closedCodeDecoder_of_pointProbes
    (h : ∀ x y, Nonempty (ClosedPointProbe x y)) : ClosedCodeDecoder := by
  obtain ⟨xT, yT, xF, yF, hT, hnF, hF, hnT⟩ := closed_boolean_probes
  obtain ⟨p⟩ := h xT yT
  obtain ⟨q⟩ := h xF yF
  have hd := closedToK1_decidable_of_probes p q hT hnF hF hnT
  exact closedCodeDecoder_iff.mpr ((numeralDecoder_iff_comparison closedToK1).mpr
    (canonicalRetractComparisons closedToK1 hd).2)

/-- The same positive graph observation obligation suffices for the
specified canonical K1 retract of the closed denotational algebra. -/
theorem closed_retract_of_pointProbes
    (h : ∀ x y, Nonempty (ClosedPointProbe x y)) :
    ApplicativeRetract pk1K1 pk1GoiClosed :=
  closed_retract_of_codeDecoder (closedCodeDecoder_of_pointProbes h)

end

end TreeCalculus.Goi

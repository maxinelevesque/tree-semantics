/-
# An obstruction to uniform production of charged resource descriptors

The compact doubling family has constant time/output degrees but unbounded
coefficients. A sound unary allowance for one of those sources is at least
its exponentially large constant output. Therefore even constructing its
resource descriptor from the compact source is not uniformly polynomial in
that compact input. This concerns descriptor production, before interpretation.

`rppNo_uniform_descriptor_producer` excludes every fixed originally checked
producer. Its specification permits any certificate, grade and peak, requiring
only the actual original resource relation and literal charged fields. The
negative theorem therefore applies in particular to canonical accepted
certificates. Fixed-source emitters remain possible, with explicit constants.

Not proved here. This does not exclude output-sensitive certificate generation,
a precharged allowance input, shared descriptors, or a uniform compiler for a
separately bounded machine fragment. No computability impossibility follows.
-/
import TreeCalculus.ReflPolyPushMachineCertificate
import TreeCalculus.ReflPolyUniformObstruction

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem rppDouble_allowance (n d C : Nat) (p : Rpu14PeakSig)
    (hr : rpu14SourceResource d C (rptProg (rpu14DoubleDefs n)) (rpu14DoubleSig n) p) :
    (rpu14DoubleOutput n).size ≤ C := by
  obtain ⟨r, m, he, _, hz⟩ := rpt_poly_time (rpu14Double_check n) (rpu14DoubleSigs_last n) leaf leaf
  have heq := he.eval.det (rpu14Double_eval n leaf leaf)
  subst r
  have hp := RptPoly.ev_le (rpu14DoubleSig n).sz 1
  have hd := (rpu14Double_degree n).2.1
  have hc := rpu14Double_c n
  rcases hr with ⟨_, _, _, _, _, hcoef, _, _, _⟩
  simp only [hd, Nat.pow_zero, Nat.mul_one] at hp
  simp only [size, hc, Nat.zero_mul, Nat.add_zero] at hz
  omega

/-- This weak production specification even permits an unchecked certificate;
the actual source resource allowance still must be emitted in unary. -/
def rppProducedDouble (n : Nat) (t : Tree) : Prop :=
  ∃ certificate d C p,
    t = rpu14VerticalInput certificate (rpu14DefsCode (rpu14DoubleDefs n)) (num n) (num C)
      (fxEntry (rptProg (rpu14DoubleDefs n)) n) leaf ∧
    rpu14SourceResource d C (rptProg (rpu14DoubleDefs n)) (rpu14DoubleSig n) p

theorem rppProducedDouble_large (n : Nat) (t : Tree) (h : rppProducedDouble n t) :
    (rpu14DoubleOutput n).size ≤ t.size := by
  obtain ⟨certificate, d, C, p, rfl, hr⟩ := h
  have hc := rppDouble_allowance n d C p hr
  have hs := rpu14Subtree_size (rpu14FrameAt_subtree 3
    (rpu14VerticalInput certificate (rpu14DefsCode (rpu14DoubleDefs n)) (num n) (num C)
      (fxEntry (rptProg (rpu14DoubleDefs n)) n) leaf))
  change (num C).size ≤ _ at hs
  rw [rpu14Num_size] at hs
  omega

theorem rppDescriptor_source_obstruction (A k : Nat) :
    ∃ n, ∀ t, rppProducedDouble n t →
      A * ((rpu14DefsCode (rpu14DoubleDefs n)).size + 1)^k < t.size := by
  obtain ⟨n, hn⟩ := rpu14Source_obstruction A k
  exact ⟨n, fun t ht => Nat.lt_of_lt_of_le hn (rppProducedDouble_large n t ht)⟩

/-- No fixed checked producer can return even this weaker charged descriptor
for every compact degree-zero source, before any interpreter is run. -/
theorem rppNo_uniform_descriptor_producer {defs : List RptDef} {sigs : List RptSig}
    (hc : rptCheck defs = some sigs) {f : Nat} {σ : RptSig} (hf : sigs[f]? = some σ) :
    ¬∀ n, ∃ t, Eval (fxEntry (rptProg defs) f)
      (fork (rpu14DefsCode (rpu14DoubleDefs n)) leaf) t ∧ rppProducedDouble n t := by
  intro hall
  obtain ⟨n, hn⟩ := rppDescriptor_source_obstruction (σ.sz.coef + σ.c) σ.sz.deg
  obtain ⟨t, ht, hprod⟩ := hall n
  have hlarge := hn t hprod
  obtain ⟨r, m, he, _, hz⟩ := rpt_poly_time hc hf (rpu14DefsCode (rpu14DoubleDefs n)) leaf
  have heq := he.eval.det ht
  subst r
  have hp := RptPoly.one_le_pow (rpu14DefsCode (rpu14DoubleDefs n)).size σ.sz.deg
  have hpoly := RptPoly.ev_le σ.sz (rpu14DefsCode (rpu14DoubleDefs n)).size
  have hcoef := Nat.mul_le_mul_left σ.c hp
  simp only [size, Nat.mul_one] at hz
  rw [Nat.add_mul] at hlarge
  omega

end Tree
end TreeCalculus

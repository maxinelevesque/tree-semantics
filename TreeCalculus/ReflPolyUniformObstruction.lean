/-
# The compact constant-degree coefficient obstruction

**`rpu14Exponential_dominates`** supplies an elementary natural-number witness
against every fixed polynomial. **`rpu14Coefficient_obstruction`** rules out
a polynomial output envelope for the compact degree-zero doubling family.
**`rpu14Source_obstruction`** and **`rpu14Compiled_obstruction`** apply this
separately to literal source tables and to actual compiled entry trees.
**`rpu14No_source_interpreter`** and **`rpu14No_compiled_interpreter`** rule
out any fixed accepted program interpreting all these compact codes, by its
own checked polynomial output bound and actual compiled-entry semantics.

Not proved here. This is the obstruction to unpadded degree-only uniformity;
it neither rejects charged unary descriptors nor supplies their interpreter.
-/
import TreeCalculus.ReflPolyUniformEncoding

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem rpu14Two_pow (m : Nat) : m+1≤2^m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => simp only [Nat.pow_succ];omega

theorem rpu14Exponential_dominates (A k : Nat) : ∃ n, A*(n+1)^k<2^n := by
  let m := A*(k+2)^k+1
  let n := (k+1)*m
  have hm : 1≤m := by dsimp [m];omega
  have hpos : 0<m^k := Nat.pow_pos (by omega)
  have hn : n+1≤(k+2)*m := by
    change (k+1)*m+1≤(k+2)*m
    calc
      (k+1)*m+1≤(k+1)*m+m := Nat.add_le_add_left hm _
      _ = (k+2)*m := by simp only [show k+2=(k+1)+1 by omega,Nat.add_mul,Nat.one_mul]
  refine ⟨n,?_⟩
  calc
    A*(n+1)^k≤A*((k+2)*m)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ = (A*(k+2)^k)*m^k := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ < m*m^k := Nat.mul_lt_mul_of_pos_right (by dsimp [m];omega) hpos
    _ = m^(k+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    _ ≤ (2^m)^(k+1) := Nat.pow_le_pow_left (by have hh:=rpu14Two_pow m;omega) _
    _ = 2^n := by rw [← Nat.pow_mul,Nat.mul_comm m (k+1)]

theorem rpu14Coefficient_obstruction (A k : Nat) :
    ∃ n, A*(n+1)^k<(rpu14DoubleOutput n).size := by
  obtain ⟨n,hn⟩ := rpu14Exponential_dominates (A+1) k
  have hsize := rpu14Double_output_size n
  have hp := RptPoly.one_le_pow n k
  refine ⟨n,?_⟩
  simp only [Nat.add_mul,Nat.one_mul] at hn
  have hpow : 2^n≤2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem rpu14Quadratic_bound (n : Nat) : n*n+54*n+9≤64*(n+1)^2 := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

theorem rpu14Source_obstruction (A k : Nat) :
    ∃ n, A*((rpu14DefsCode (rpu14DoubleDefs n)).size+1)^k<(rpu14DoubleOutput n).size := by
  obtain ⟨n,hn⟩ := rpu14Coefficient_obstruction (A*64^k) (2*k)
  refine ⟨n,Nat.lt_of_le_of_lt ?_ hn⟩
  rw [rpu14Double_source_size]
  have h := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (rpu14Quadratic_bound n) k)
  simpa only [Nat.add_assoc,Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc] using h

theorem rpu14CompiledEnvelope_bound (n : Nat) :
    rpu14CompiledEnvelope n+1≤1000000000*(n+1)^2 := by
  unfold rpu14CompiledEnvelope
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  rw [show n*(1000000*n)=1000000*(n*n) by ac_rfl]
  omega

theorem rpu14Compiled_obstruction (A k : Nat) :
    ∃ n, A*((fxEntry (rptProg (rpu14DoubleDefs n)) n).size+1)^k<
      (rpu14DoubleOutput n).size := by
  obtain ⟨n,hn⟩ := rpu14Coefficient_obstruction (A*1000000000^k) (2*k)
  refine ⟨n,Nat.lt_of_le_of_lt ?_ hn⟩
  have hsize := Nat.add_le_add_right (rpu14Double_compiled_size n) 1
  have hb := Nat.le_trans hsize (rpu14CompiledEnvelope_bound n)
  have h := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hb k)
  simpa only [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc] using h

theorem rpu14No_source_interpreter {defs : List RptDef} {sigs : List RptSig}
    (hc : rptCheck defs=some sigs) {f : Nat} {σ : RptSig} (hs : sigs[f]?=some σ) :
    ¬∀ n, Eval (fxEntry (rptProg defs) f)
      (fork (rpu14DefsCode (rpu14DoubleDefs n)) leaf) (rpu14DoubleOutput n) := by
  intro hall
  obtain ⟨n,hn⟩ := rpu14Source_obstruction (σ.sz.coef+σ.c) σ.sz.deg
  obtain ⟨r,m,he,ht,hz⟩ := rpt_poly_time hc hs (rpu14DefsCode (rpu14DoubleDefs n)) leaf
  have er := Eval.det he.eval (hall n)
  subst r
  have hp := RptPoly.one_le_pow (rpu14DefsCode (rpu14DoubleDefs n)).size σ.sz.deg
  have hpoly := RptPoly.ev_le σ.sz (rpu14DefsCode (rpu14DoubleDefs n)).size
  have hcoef := Nat.mul_le_mul_left σ.c hp
  simp only [size,Nat.mul_one] at hz
  rw [Nat.add_mul] at hn
  omega

theorem rpu14No_compiled_interpreter {defs : List RptDef} {sigs : List RptSig}
    (hc : rptCheck defs=some sigs) {f : Nat} {σ : RptSig} (hs : sigs[f]?=some σ) :
    ¬∀ n, Eval (fxEntry (rptProg defs) f)
      (fork (fxEntry (rptProg (rpu14DoubleDefs n)) n) leaf) (rpu14DoubleOutput n) := by
  intro hall
  obtain ⟨n,hn⟩ := rpu14Compiled_obstruction (σ.sz.coef+σ.c) σ.sz.deg
  obtain ⟨r,m,he,ht,hz⟩ := rpt_poly_time hc hs (fxEntry (rptProg (rpu14DoubleDefs n)) n) leaf
  have er := Eval.det he.eval (hall n)
  subst r
  have hp := RptPoly.one_le_pow (fxEntry (rptProg (rpu14DoubleDefs n)) n).size σ.sz.deg
  have hpoly := RptPoly.ev_le σ.sz (fxEntry (rptProg (rpu14DoubleDefs n)) n).size
  have hcoef := Nat.mul_le_mul_left σ.c hp
  simp only [size,Nat.mul_one] at hz
  rw [Nat.add_mul] at hn
  omega

end Tree
end TreeCalculus

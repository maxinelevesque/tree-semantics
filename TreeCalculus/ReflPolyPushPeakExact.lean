/-
A lower bound for every sound peak signature at the real clock entry.
Keep the safe suffix constant so the safe coefficient cannot absorb growth.
This is the degree of a source coverage certificate, not a physical peak.
-/
import TreeCalculus.ReflPolyPushClockLower
import TreeCalculus.ReflPolyUniformPeakGlobal

namespace TreeCalculus.Tree
set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem stems_size (n : Nat) : (rptStems n leaf).size = n + 1 := by
  induction n <;> simp_all [rptStems, size, Nat.add_assoc]

theorem rppClock_peak_floor (d : Nat) (p : Rpu14PeakSig)
    (sem : rpu14PeakSem (rptProg (rpu14ClockDefs d)) (rpu14ClockEntry d) p) :
    d+1 ≤ p.normal.deg := by
  obtain ⟨body, hb, cover⟩ := sem
  by_cases hd : p.normal.deg ≤ d
  · let C := p.normal.coef * 2^d + p.safe + 1
    let N := fork leaf (num C)
    have spec := rpu14Clock_spec d leaf C leaf
    obtain ⟨_, _, run⟩ := gcRunC_of_run spec
    have bound : (rptStems (C*N.size^d) leaf).size ≤ p.normal.ev N.size + p.safe := by
      cases run with
      | call arg hf h =>
        cases arg with
        | var he =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          rw [hb] at hf
          cases hf
          subst_vars
          simpa only [N, size, Nat.mul_one] using rpu14BoundedRun_result (cover N leaf _ _ _ h)
    rw [stems_size] at bound
    have hn : 0 < N.size := by simp [N, size]
    have pow := Nat.le_trans (Nat.pow_le_pow_right (show 0 < N.size+1 by omega) hd)
      (Nat.pow_le_pow_left (show N.size+1 ≤ 2*N.size by omega) d)
    have up := Nat.le_trans (RptPoly.ev_le p.normal N.size) (Nat.mul_le_mul_left _ pow)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at up
    have low := Nat.mul_le_mul_left (p.safe+1) (show 1 ≤ N.size^d from Nat.pow_pos hn)
    have split : C * N.size^d = (p.normal.coef * 2^d) * N.size^d + (p.safe+1) * N.size^d := by
      unfold C; rw [← Nat.add_mul, ← Nat.add_assoc]
    rw [split] at bound
    omega
  · omega

theorem rppClock_exact_peak (d : Nat) : ∃ ss ps σ p,
    rptCheck (rpu14ClockDefs d) = some ss ∧ rpu14PeakCheck (rpu14ClockDefs d) = some ps ∧
    ss[rpu14ClockEntry d]? = some σ ∧ ps[rpu14ClockEntry d]? = some p ∧
    σ.st.deg = d+1 ∧ σ.sz.deg = d+1 ∧ p.normal.deg = d+1 := by
  obtain ⟨ss, ps, σ, p, hs, hp, hf, hpf, _, ht, hz, le⟩ := rppClock_peak d
  have lo := rppClock_peak_floor d p (rpu14PeakCheck_sound hs hp _ _ hpf)
  exact ⟨ss, ps, σ, p, hs, hp, hf, hpf, ht, hz, by omega⟩

end TreeCalculus.Tree

/-
# Exact actual signature degrees of every variable-coefficient clock

**rpu14DegreeClockSeed** computes both initial degrees as one in the
literal accepted base table. **rpu14DegreeClock_exact** combines this with
the proved three-definition recurrence, obtaining actual step and size
degrees `d+1` at every generated variable-coefficient clock entry.

Not proved here. This is the generated clock's signature, not yet the
assembled certificate-checking interpreter signature. Fixed schema analysis
and both conservative normal-case multipliers remain to be composed.
-/
import TreeCalculus.ReflPolyUniformDegreeClockMore

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def rpu14DegreeClockSeedSig : RptSig :=
  ((rpc14MachineSigs rpu14ClockBaseDefs)[13]?).getD ⟨.c 0, .c 0, 0⟩

theorem rpu14DegreeClockSeed :
    (rpc14MachineSigs rpu14ClockBaseDefs)[13]? = some rpu14DegreeClockSeedSig ∧
      rpu14DegreeClockSeedSig.c = 1 ∧ rpu14DegreeClockSeedSig.st.deg = 1 ∧
        rpu14DegreeClockSeedSig.sz.deg = 1 := by
  decide +kernel

theorem rpu14DegreeClock_exact (d : Nat) :
    ∃ sigs σ, rptCheck (rpu14ClockDefs d) = some sigs ∧
      sigs[rpu14ClockEntry d]? = some σ ∧ σ.c = 1 ∧
        σ.st.deg = d + 1 ∧ σ.sz.deg = d + 1 := by
  induction d with
  | zero =>
    refine ⟨rpc14MachineSigs rpu14ClockBaseDefs, rpu14DegreeClockSeedSig,
      rpu14ClockBase_checked.1, rpu14DegreeClockSeed.1, rpu14DegreeClockSeed.2.1,
      rpu14DegreeClockSeed.2.2.1, rpu14DegreeClockSeed.2.2.2⟩
  | succ d ih =>
    obtain ⟨sigs, σ, hc, hf, hσ, ht, hz⟩ := ih
    obtain ⟨out, τ, hcheck, hlast, hτ, hτt, hτz⟩ :=
      rpu14DegreeClockMore (rpu14ClockDefs d) sigs σ hc hf hσ
    refine ⟨out, τ, hcheck, hlast, hτ, ?_, ?_⟩
    · simpa only [ht] using hτt
    · simpa only [hz] using hτz

end Tree
end TreeCalculus

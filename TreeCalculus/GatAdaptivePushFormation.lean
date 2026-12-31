/-
# Reciprocal formation from actual authorized initial seeds

Both peers are first produced by actual checked/debited native episodes.
The subsequent three-leg program consumes those exact returned states.
Initial serialized installation allowances 2 and 3 pay for all five admissions;
final allowances are both zero. No assumed successful endpoint is supplied.

Not proved here. This is local finite task formation in the explicit native
replacement grammar, not modal cooperation, equilibrium, N2/N3 compatibility,
physical token unforgeability or an infinite schedule.
-/
import TreeCalculus.GatAdaptivePushReciprocal

namespace TreeCalculus
namespace Gat

theorem gapFormation_from_seeds (context : Tree) (bit : Bool) :
    let a := gapEpisodeState (gapSeed 2) context bit
    let b := gapEpisodeState (gapSeed 3) context (!bit)
    let a' := gapEpisodeState a context (!bit)
    let b' := gapEpisodeState (gapEpisodeState b context bit) context (!bit)
    ∃ n m k,
      Tree.EvalC gapEpisode (gapEpisodeInput (gapSeed 2) (gapSignal bit) context 1)
        (.fork (gapStateCode a) (gtBool bit)) n ∧
      Tree.EvalC gapEpisode (gapEpisodeInput (gapSeed 3) (gapSignal (!bit)) context 1)
        (.fork (gapStateCode b) (gtBool (!bit))) m ∧
      Tree.EvalC (gapReciprocal3 context) (.fork (gapStateCode a) (gapStateCode b))
        (.fork (gapStateCode a') (gapStateCode b')) k ∧
      a'.allowance = 0 ∧ b'.allowance = 0 ∧ a'.epoch = 2 ∧ b'.epoch = 3 ∧
      a'.history.length = 2 ∧ b'.history.length = 3 ∧
      Tree.EvalC (gapInstalled a') r15LoopTarget (gtBool (!bit)) 2 ∧
      Tree.EvalC (gapInstalled b') r15LoopTarget (gtBool (!bit)) 2 ∧
      Tree.EvalC (gapInstalled a') .leaf r15LoopAnchor 1 ∧
      Tree.EvalC (gapInstalled b') .leaf r15LoopAnchor 1 := by
  obtain ⟨p,q,t,R,_,_,_,ha⟩ := gapEpisode_exec (gapSeed 2) context bit 0 (by decide)
  obtain ⟨p',q',t',R',_,_,_,hb⟩ := gapEpisode_exec (gapSeed 3) context (!bit) 0 (by decide)
  obtain ⟨u,v,w,_,_,_,hs,_⟩ := gapReciprocal3_run
    (gapEpisodeState (gapSeed 2) context bit) (gapEpisodeState (gapSeed 3) context (!bit))
    bit context rfl (Nat.le_refl 1) (Nat.le_refl 2)
  exact ⟨_,_,_,ha,hb,hs,rfl,rfl,rfl,rfl,rfl,rfl,
    gapAfter_task _ _ _,gapAfter_task _ _ _,gapAfter_anchor _ _ _,gapAfter_anchor _ _ _⟩

end Gat
end TreeCalculus

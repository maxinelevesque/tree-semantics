/-
Run both seed episodes inside one program. Extract just their returned states
and supply that pair to the three-leg program. No intermediate state is input.
-/
import TreeCalculus.GatAdaptivePushFormation
import TreeCalculus.GatNetworkPushChange

set_option autoImplicit false
namespace TreeCalculus.Gat

def gapSeedSession (context : Tree) :=
  gfbComp (gapReciprocal3 context)
    (gnpPairPrograms (gfbComp Tree.fstT (gfbComp gapEpisode Tree.fstT))
      (gfbComp Tree.fstT (gfbComp gapEpisode Tree.sndT)))

theorem gapSeedSession_exec (context : Tree) (bit : Bool) :
    let a := gapEpisodeState (gapSeed 2) context bit
    let b := gapEpisodeState (gapSeed 3) context (!bit)
    let a' := gapEpisodeState a context (!bit)
    let b' := gapEpisodeState (gapEpisodeState b context bit) context (!bit)
    let left := gapEpisodeInput (gapSeed 2) (gapSignal bit) context 1
    let right := gapEpisodeInput (gapSeed 3) (gapSignal (!bit)) context 1
    ∃ n m k,
      Tree.EvalC (gapSeedSession context) (.fork left right)
        (.fork (gapStateCode a') (gapStateCode b')) (n + m + k + 30) ∧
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
  intro a b a' b' left right
  obtain ⟨n, m, k, h₁, h₂, h₃, rest⟩ := gapFormation_from_seeds context bit
  have l := r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst left right) h₁)
    (Tree.gcFst (gapStateCode a) (gtBool bit))
  have r := r15NetCompose_cost (r15NetCompose_cost (Tree.gcSnd left right) h₂)
    (Tree.gcFst (gapStateCode b) (gtBool (!bit)))
  have run := r15NetCompose_cost (gnpPairPrograms_exec l r) h₃
  exact ⟨n, m, k, run.cast (by omega), h₁, h₂, h₃, rest⟩

end TreeCalculus.Gat

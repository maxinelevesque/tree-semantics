/-
A closed origin for version lookup. The initial installed record and empty
history are program constants. The caller supplies a tape and a task only.
Replaying a tape establishes local derivation, not who authored the tape.
-/
import TreeCalculus.GatFormationPushReinstallMany

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def gfpReplay (e : gfpsData) (k len j : Nat) :=
  let origin := gfp6State (k + 1 + len) e .leaf
  let build := gfbComp (gfp6Many len) (gnpPairPrograms (.fork .leaf origin) Tree.fstT)
  gfbComp (gfp6Use j) (gnpPairPrograms build Tree.sndT)

private theorem past_append (e : gfpsData) (H : Tree) (xs ys : List Bool) :
    gfp6Past e H (xs ++ ys) = gfp6Past (gfp6Last e xs) (gfp6Past e H xs) ys := by
  induction xs generalizing e H with
  | nil => rfl
  | cons x xs ih => exact ih _ _

/-- Every saved version, including intermediate ones, comes from the
prefix before its displacement. The suffix determines its stack depth. -/
theorem gfpReplay_version (e : gfpsData) (he : gfpsInvariant e)
    (xs : List Bool) (b : Bool) (ys : List Bool) (k : Nat) (J : Judgement) (d : Deriv) :
    let tape := xs ++ b :: ys
    let S := gfp6State (k + 1 + tape.length) e .leaf
    let f := gfp6Last e tape
    let R := gfp6Past e .leaf tape
    let T := gfp6State (k+1) f R
    let Q := r15NetProofPair J d
    let O := Tree.fork (gtBool (gfp6Test (gfp6Last e xs) J d)) (gfp6State k f R)
    ∃ n u t, gfp6Changes S tape T n ∧
      gfp6At (ys.length+1) T = gfpiCode 0 (gfp6Last e xs) ∧
      Tree.EvalC (gfp6Use (ys.length+1)) (.fork T Q) O u ∧
      Tree.EvalC (gfpReplay e k tape.length (ys.length+1)) (.fork (gfp6Tape tape) Q) O t ∧
      t = n + 42*tape.length + u + 27 := by
  intro tape S f R T Q O
  have hat : gfp6At (ys.length+1) T = gfpiCode 0 (gfp6Last e xs) := by
    change gfp6At ys.length (gfp6Past e .leaf (xs ++ b :: ys)) = _
    rw [past_append, gfp6Past]
    exact gfp6_shift _ (gfp6Save (gfp6Last e xs) (gfp6Past e .leaf xs)) ys 0
  obtain ⟨_, changes, run⟩ := gfp6_many e he .leaf tape (k+1)
  obtain ⟨_, use⟩ := gfp6_use (gfp6_last_valid he tape) (gfp6_last_valid he xs) hat J d
  have start := gnpPairPrograms_exec (Tree.EvalC.k S (.fork (gfp6Tape tape) Q))
    (Tree.gcFst (gfp6Tape tape) Q)
  have pair := gnpPairPrograms_exec (r15NetCompose_cost start run) (Tree.gcSnd (gfp6Tape tape) Q)
  exact ⟨_, _, _, changes, hat, use, r15NetCompose_cost pair use, by omega⟩

end TreeCalculus.Gat

/-
# Unconditional eager soundness and every reduction order

**`forkApplication_sound`** proves the formerly open fork-application
obligation using induction on strict tree evaluation. **`eager_sound`**
constructs a finishing run of `compile f x` whenever `Tree.Eval f x v`,
with normality, correct readback, exact result-region support, and zero loops.
**`eager_every_run`** bounds every prefix and extends it to that same named
result in the remaining steps; every finishing run has the same length and
result, and infinite runs are impossible. The conditional phase-a interfaces
remain available for compatibility. Reachability is exported from `IxTreeReach`.

Not proved here. Adequacy, lazy evaluation, a closed formula for interaction
cost, and normalization without a strict evaluation derivation remain separate.
-/
import TreeCalculus.IxTreeLeaf
import TreeCalculus.IxTreeStem
import TreeCalculus.IxTreeCopy
import TreeCalculus.IxTreeErase
import TreeCalculus.IxTreeApplication
import TreeCalculus.IxTreeReach

namespace TreeCalculus.Ix.TC

/-- Phase-a compatibility contract for context-general fork simulation,
now discharged unconditionally by `forkApplication_sound`. -/
def ForkApplicationSoundness : Prop :=
  ∀ (N : Net treeSig) (a : Name) (u y x v : Tree) (fs xs : List Name) (q : Port),
    WF N → N.agents a = some .A → Tree.Eval (.fork u y) x v →
    Region N (.principal a) (.fork u y) fs → Region N (.auxiliary a 0) x xs →
    (a :: (fs ++ xs)).Nodup → N.wire q = some (.auxiliary a 1) →
    (∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) →
    ∃ n G vs, Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (a :: (fs ++ xs)) vs

/-- Assemble local application soundness from the fork contract. -/
theorem localApplication_of_fork (hfork : ForkApplicationSoundness) :
    LocalApplicationSoundness := by
  intro N a f x v fs xs q hw ha he hf hx hn hq hout
  cases f with
  | leaf =>
    cases he
    obtain ⟨G, vs, hs, hr, hc⟩ := apply_leaf_local N a x fs xs q hw ha hf hx hn hq hout
    exact ⟨1, G, vs, hs, hr, hc⟩
  | stem u =>
    cases he
    obtain ⟨G, vs, hs, hr, hc⟩ := apply_stem_local N a u x fs xs q hw ha hf hx hn hq hout
    exact ⟨1, G, vs, hs, hr, hc⟩
  | fork u y => exact hfork N a u y x v fs xs q hw ha he hf hx hn hq hout

/-- Full compiled eager soundness conditional on the supplied fork
contract, with a no-garbage result and an explicit sufficient readback fuel. -/
theorem eager_sound_of_forkApplication (hfork : ForkApplicationSoundness)
    {f x v : Tree} (he : Tree.Eval f x v) :
    ∃ n G, Steps eagerTable (compile f x) n G ∧ Normal eagerTable G ∧
      Output G v ∧ readback G (treeDepth v + 1) (.free 0) = some v :=
  eager_sound_of_localApplication (localApplication_of_fork hfork) he

/-- All run orders extend to the same named result in the same total length,
conditional on a supplied fork simulation. Normality alone suffices to
identify any other finishing result; no readback premise is required for it. -/
theorem eager_every_run_of_forkApplication (hfork : ForkApplicationSoundness)
    {f x v : Tree} (he : Tree.Eval f x v) :
    ∃ n G, Steps eagerTable (compile f x) n G ∧ Output G v ∧
      (∀ k C, Steps eagerTable (compile f x) k C →
        k ≤ n ∧ Steps eagerTable C (n - k) G) ∧
      (∀ k H, Steps eagerTable (compile f x) k H → Normal eagerTable H → k = n ∧ H = G) ∧
      ¬ ∃ s : Nat → Net treeSig, s 0 = compile f x ∧
        ∀ i, Step eagerTable (s i) (s (i + 1)) := by
  obtain ⟨n, G, hs, hn, ho, _⟩ := eager_sound_of_forkApplication hfork he
  exact ⟨n, G, hs, ho, (fun _ _ hr => finishing_run_bound hs ho hr),
    (fun _ _ hr hnormal => eager_unique (compile_wf f x) hs hn hr hnormal),
    finishing_run_no_infinite hs ho⟩

/-- The complete context-general application simulation, with no extra premise. -/
theorem localApplication_sound : LocalApplicationSoundness := by
  intro N a f x v fs xs q hw ha he hf hx hn hq hout
  exact eval_apply_local he N a fs xs q hw ha hf hx hn hq hout

/-- The previously open fork-application obligation is proved unconditionally. -/
theorem forkApplication_sound : ForkApplicationSoundness := by
  intro N a u y x v fs xs q hw ha he hf hx hn hq hout
  exact eval_apply_local he N a fs xs q hw ha hf hx hn hq hout

/-- Strict tree evaluation gives a finishing eager run, correct readback,
zero scalar loops, and no agents outside the result constructor region. -/
theorem eager_sound {f x v : Tree} (he : Tree.Eval f x v) :
    ∃ n G, Steps eagerTable (compile f x) n G ∧ Normal eagerTable G ∧
      Output G v ∧ readback G (treeDepth v + 1) (.free 0) = some v :=
  eager_sound_of_forkApplication forkApplication_sound he

/-- Every prefix extends to the same result in the remaining number of steps;
all finishing lengths agree, and every infinite run is excluded. -/
theorem eager_every_run {f x v : Tree} (he : Tree.Eval f x v) :
    ∃ n G, Steps eagerTable (compile f x) n G ∧ Output G v ∧
      (∀ k C, Steps eagerTable (compile f x) k C →
        k ≤ n ∧ Steps eagerTable C (n - k) G) ∧
      (∀ k H, Steps eagerTable (compile f x) k H → Normal eagerTable H → k = n ∧ H = G) ∧
      ¬ ∃ s : Nat → Net treeSig, s 0 = compile f x ∧
        ∀ i, Step eagerTable (s i) (s (i + 1)) :=
  eager_every_run_of_forkApplication forkApplication_sound he

end TreeCalculus.Ix.TC

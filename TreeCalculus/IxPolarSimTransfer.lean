/-
# Unconditional exact run, count, copying and shortcut transfers

**`forwardSimulation`** and **`backwardSimulation`** discharge both one-step
obligations for the structural relation `R`. **`R.forward_steps`** and
**`R.backward_steps`** transfer arbitrary equal-length runs. **`count_unique`**
derives finishing-count uniqueness from general Ix equal lengths;
**`copy_tree_count`** and **`route_tree_count`** give exact copying and routing
counts for every representative. **`shortcut_run`** realizes a textual
shortcut by the ordinary `2 * size` interactions. The older explicitly
parameterized transfer lemmas remain available.

Not proved here. Literal textual normal-form equality or the literal textual
diamond is not inferred from graph equality. The shortcut is not an Ix rule,
and its soundness as an independent graph transformation is not proved.
-/
import TreeCalculus.IxPolarSimStep
import TreeCalculus.IxPolarSimRealize
import TreeCalculus.IxConfluence

namespace TreeCalculus.Ix.Polar

/-- Forward one-interaction correspondence, including the reduct. -/
def ForwardSimulation : Prop :=
  ∀ {N N' : INet.Net} {M : Net netsSignature},
    INet.Step N N' → R N M → ∃ M', Step netsTable M M' ∧ R N' M'

/-- Backward one-interaction correspondence, including the reduct. -/
def BackwardSimulation : Prop :=
  ∀ {N : INet.Net} {M M' : Net netsSignature},
    Step netsTable M M' → R N M → ∃ N', INet.Step N N' ∧ R N' M'

/-- The six constructor rules satisfy the full forward one-step simulation. -/
theorem forwardSimulation : ForwardSimulation := fun hs hr => hr.forward hs

/-- The six constructor rules satisfy the full backward one-step simulation. -/
theorem backwardSimulation : BackwardSimulation := fun hs hr => hr.backward hs

/-- A forward simulation hypothesis lifts without adding or removing interactions. -/
theorem forward_steps (sim : ForwardSimulation) {N N' : INet.Net} {k : Nat}
    {M : Net netsSignature} (hs : INet.Steps N k N') (hr : R N M) :
    ∃ M', Steps netsTable M k M' ∧ R N' M' := by
  induction hs generalizing M with
  | refl => exact ⟨M, .refl M, hr⟩
  | step hs _ ih =>
    obtain ⟨B, hB, hrB⟩ := sim hs hr
    obtain ⟨C, hC, hrC⟩ := ih hrB
    exact ⟨C, .step hB hC, hrC⟩

/-- A backward simulation hypothesis reflects exact-length Ix runs. -/
theorem backward_steps (sim : BackwardSimulation) {N : INet.Net}
    {M M' : Net netsSignature} {k : Nat} (hs : Steps netsTable M k M') (hr : R N M) :
    ∃ N', INet.Steps N k N' ∧ R N' M' := by
  induction hs generalizing N with
  | refl => exact ⟨N, .refl N, hr⟩
  | step hs _ ih =>
    obtain ⟨B, hB, hrB⟩ := sim hs hr
    obtain ⟨C, hC, hrC⟩ := ih hrB
    exact ⟨C, .step hB hC, hrC⟩

/-- On the fragment, the count part of `INet.Steps.unique` follows from
Ix equal lengths under the supplied forward simulation. -/
theorem count_unique_of_forward (sim : ForwardSimulation)
    {N F G : INet.Net} {m k : Nat} (hf : Fragment N)
    (hF : INet.Steps N m F) (hnF : INet.Normal F)
    (hG : INet.Steps N k G) (hnG : INet.Normal G) : k = m := by
  obtain ⟨M, hr⟩ := representative_exists hf
  obtain ⟨MF, hmF, hrF⟩ := forward_steps sim hF hr
  obtain ⟨MG, hmG, hrG⟩ := forward_steps sim hG hr
  exact Ix.Steps.equal_lengths netsTable_wellFormed netsTable_deterministic hr.wf
    hmF (hrF.normal_iff.mpr hnF) hmG (hrG.normal_iff.mpr hnG)

/-- The normal forms have a common representative; literal textual
normal-form equality is deliberately absent from the conclusion. -/
theorem normal_forms_of_forward (sim : ForwardSimulation)
    {N F G : INet.Net} {m k : Nat} (hf : Fragment N)
    (hF : INet.Steps N m F) (hnF : INet.Normal F)
    (hG : INet.Steps N k G) (hnG : INet.Normal G) :
    ∃ P : Net netsSignature, R F P ∧ R G P ∧ k = m := by
  obtain ⟨M, hr⟩ := representative_exists hf
  obtain ⟨MF, hmF, hrF⟩ := forward_steps sim hF hr
  obtain ⟨MG, hmG, hrG⟩ := forward_steps sim hG hr
  obtain ⟨hcount, heq⟩ := Ix.Steps.unique netsTable_wellFormed netsTable_deterministic hr.wf
    hmF (hrF.normal_iff.mpr hnF) hmG (hrG.normal_iff.mpr hnG)
  subst MG
  exact ⟨MF, hrF, hrG, hcount⟩

/-- The represented canonical copying run has exactly the existing
textual `copy_tree` length, and a represented normal endpoint. -/
theorem copy_tree_of_forward (sim : ForwardSimulation) (t : Tree) :
    ∃ M M' : Net netsSignature,
      R (INet.copyNet t) M ∧ Steps netsTable M (Tree.size t) M' ∧
      R (INet.done [INet.W.ofTree t, INet.W.ofTree t]) M' ∧ Normal netsTable M' := by
  obtain ⟨M, hr⟩ := representative_exists (copyNet_fragment t)
  obtain ⟨M', hs, hr'⟩ := forward_steps sim (INet.copy_tree t) hr
  exact ⟨M, M', hr, hs, hr', hr'.normal_iff.mpr (INet.done_normal _)⟩

/-- Every Ix finishing run from any representative of a canonical copy has `size t` interactions, by Ix equal lengths rather than textual uniqueness. -/
theorem copy_tree_count_of_forward (sim : ForwardSimulation) (t : Tree)
    {M F : Net netsSignature} {k : Nat} (hr : R (INet.copyNet t) M)
    (hs : Steps netsTable M k F) (hn : Normal netsTable F) : k = Tree.size t := by
  obtain ⟨M', hcopy, hr'⟩ := forward_steps sim (INet.copy_tree t) hr
  exact Ix.Steps.equal_lengths netsTable_wellFormed netsTable_deterministic hr.wf
    hcopy (hr'.normal_iff.mpr (INet.done_normal _)) hs hn

/-- A textual shortcut on a tree is reached by ordinary interactions, not by
one additional interaction rule; the represented run retains its exact length. -/
theorem shortcut_run_of_forward (sim : ForwardSimulation)
    {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n k : INet.Name} {i : Bool} (t : Tree)
    (hn : N.dup n = some (INet.W.ofTree t)) (hk : N.era k = some (.port n i)) :
    ∃ M', Steps netsTable M (2 * Tree.size t) M' ∧
      R (INet.short N n k (INet.W.ofTree t)) M' := by
  have hrun := INet.short_run t hn hk
    (hr.fragment.valid.fresh hr.fragment.wf (by simp [hn]))
    (hr.fragment.wf.2.below_none (by simp [hk]))
  exact forward_steps sim hrun hr

/-- Every textual run transfers to an Ix run of exactly the same length. -/
theorem R.forward_steps {N N' : INet.Net} {M : Net netsSignature} {k : Nat}
    (hr : R N M) (hs : INet.Steps N k N') :
    ∃ M', Steps netsTable M k M' ∧ R N' M' := TreeCalculus.Ix.Polar.forward_steps forwardSimulation hs hr

/-- Every represented Ix run reflects to a textual run of the same length. -/
theorem R.backward_steps {N : INet.Net} {M M' : Net netsSignature} {k : Nat}
    (hr : R N M) (hs : Steps netsTable M k M') :
    ∃ N', INet.Steps N k N' ∧ R N' M' := TreeCalculus.Ix.Polar.backward_steps backwardSimulation hs hr

/-- Finishing textual runs in the fragment have equal counts, by Ix equal lengths. -/
theorem count_unique
    {N F G : INet.Net} {m k : Nat} (hf : Fragment N)
    (hF : INet.Steps N m F) (hnF : INet.Normal F)
    (hG : INet.Steps N k G) (hnG : INet.Normal G) : k = m :=
  count_unique_of_forward forwardSimulation hf hF hnF hG hnG

/-- Finishing textual endpoints have a common representative and equal counts. -/
theorem normal_forms
    {N F G : INet.Net} {m k : Nat} (hf : Fragment N)
    (hF : INet.Steps N m F) (hnF : INet.Normal F)
    (hG : INet.Steps N k G) (hnG : INet.Normal G) :
    ∃ P : Net netsSignature, R F P ∧ R G P ∧ k = m :=
  normal_forms_of_forward forwardSimulation hf hF hnF hG hnG

/-- A canonical textual copy has an Ix run of exactly `size t` interactions. -/
theorem copy_tree (t : Tree) :
    ∃ M M' : Net netsSignature,
      R (INet.copyNet t) M ∧ Steps netsTable M (Tree.size t) M' ∧
      R (INet.done [INet.W.ofTree t, INet.W.ofTree t]) M' ∧ Normal netsTable M' :=
  copy_tree_of_forward forwardSimulation t

/-- Every finishing Ix run from any copy representative has exactly `size t` steps. -/
theorem copy_tree_count (t : Tree)
    {M F : Net netsSignature} {k : Nat} (hr : R (INet.copyNet t) M)
    (hs : Steps netsTable M k F) (hn : Normal netsTable F) : k = Tree.size t :=
  copy_tree_count_of_forward forwardSimulation t hr hs hn

/-- Every represented textual tree shortcut is reached in exactly `2 * size t` ordinary steps. -/
theorem shortcut_run
    {N : INet.Net} {M : Net netsSignature} (hr : R N M)
    {n k : INet.Name} {i : Bool} (t : Tree)
    (hn : N.dup n = some (INet.W.ofTree t)) (hk : N.era k = some (.port n i)) :
    ∃ M', Steps netsTable M (2 * Tree.size t) M' ∧
      R (INet.short N n k (INet.W.ofTree t)) M' :=
  shortcut_run_of_forward forwardSimulation hr t hn hk

/-- Routing copies reach the represented one-output tree in twice its size. -/
theorem route_tree (t : Tree) {M : Net netsSignature} (hr : R (INet.routeNet t) M) :
    ∃ M', Steps netsTable M (2 * Tree.size t) M' ∧
      R (INet.done [INet.W.ofTree t]) M' ∧ Normal netsTable M' := by
  obtain ⟨M', hs, hr'⟩ := hr.forward_steps (INet.route_tree t).1
  exact ⟨M', hs, hr', hr'.normal_iff.mpr (INet.done_normal _)⟩

/-- Every finishing Ix run from any routing representative has twice the tree size. -/
theorem route_tree_count (t : Tree) {M F : Net netsSignature} {k : Nat}
    (hr : R (INet.routeNet t) M) (hs : Steps netsTable M k F)
    (hn : Normal netsTable F) : k = 2 * Tree.size t := by
  obtain ⟨M', hroute, _, hn'⟩ := route_tree t hr
  exact Ix.Steps.equal_lengths netsTable_wellFormed netsTable_deterministic hr.wf hroute hn' hs hn

end TreeCalculus.Ix.Polar

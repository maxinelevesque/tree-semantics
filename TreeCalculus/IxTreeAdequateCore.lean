/-
# Strong normalization and value agreement for eager nets

**`StronglyNormalizing`** is accessibility of reverse eager reduction.
**`finishing_stronglyNormalizing`** upgrades a finishing run from any
well-formed net to accessibility. **`stronglyNormalizing_finishes`** gives
the converse. **`output_agrees`** and **`term_output_agrees`** identify a
finishing output with any independently established strict evaluation.

Not proved here. This base module does not recover evaluation from a finishing
compiled net. The partial simulations and unconditional converse are exported
by the entry module `IxTreeAdequate`.
-/
import TreeCalculus.IxTreeTerms

namespace TreeCalculus.Ix.TC.Adequate

/-- Accessibility, with successors of eager reduction as predecessors. -/
def StronglyNormalizing (N : Net treeSig) : Prop :=
  Acc (fun M N => Step eagerTable N M) N

/-- A finishing run supplies a decreasing bound for every successor. -/
theorem finishing_stronglyNormalizing {N G : Net treeSig} {n : Nat}
    (hw : WF N) (hs : Steps eagerTable N n G) (hn : Normal eagerTable G) :
    StronglyNormalizing N := by
  induction n generalizing N with
  | zero =>
    have he := eager_bound hw hs hn (Ars.Run.refl N)
    cases he.2
    exact Acc.intro _ (fun M h => False.elim (hn M h))
  | succ n ih =>
    apply Acc.intro
    intro M h
    have residual := (eager_bound hw hs hn (Ars.Run.single h)).2
    have hm : Steps eagerTable M n G := by simpa using residual
    exact ih (h.wf eagerTable_wellFormed hw) hm

/-- Accessibility constructs a finite run to an irreducible net. -/
theorem stronglyNormalizing_finishes {N : Net treeSig} (h : StronglyNormalizing N) :
    ∃ n G, Steps eagerTable N n G ∧ Normal eagerTable G := by
  classical
  induction h with
  | intro N _ ih =>
    by_cases hn : Normal eagerTable N
    · exact ⟨0, N, .refl N, hn⟩
    · have hex : ∃ M, Step eagerTable N M := by
        apply Classical.byContradiction
        intro he
        apply hn
        intro M hs
        exact he ⟨M, hs⟩
      obtain ⟨M, hs⟩ := hex
      obtain ⟨n, G, hr, hg⟩ := ih M hs
      exact ⟨n + 1, G, .step hs hr, hg⟩

/-- On well-formed eager nets, strong and weak normalization coincide. -/
theorem stronglyNormalizing_iff_finishes {N : Net treeSig} (hw : WF N) :
    StronglyNormalizing N ↔ ∃ n G, Steps eagerTable N n G ∧ Normal eagerTable G :=
  ⟨stronglyNormalizing_finishes,
    fun ⟨_, _, hs, hn⟩ => finishing_stronglyNormalizing hw hs hn⟩

/-- A known strict application value identifies every finishing output. -/
theorem output_agrees {f x v w : Tree} {G : Net treeSig} {n : Nat}
    (he : Tree.Eval f x w) (hs : Steps eagerTable (compile f x) n G)
    (ho : Output G v) : v = w := by
  obtain ⟨_, _, hr, _, hout, _⟩ := eager_sound he
  exact (finishing_run_unique hr hout hs ho).2.2

/-- A known closed-term value identifies every finishing output. -/
theorem term_output_agrees {m : Tm} {v w : Tree} {G : Net treeSig} {n : Nat}
    (he : EvalTm m w) (hs : Steps eagerTable (compileTm m) n G)
    (ho : Output G v) : v = w := by
  obtain ⟨_, H, hr, hn, hout, _⟩ := eagerTm_sound he
  have hnet := (eager_unique (compileTm_wf m) hr hn hs (output_normal ho)).2
  have ho' : Output H v := hnet ▸ ho
  obtain ⟨_, hv, _, _⟩ := ho'
  obtain ⟨_, hw, _, _⟩ := hout
  exact hv.shape.functional hw.shape

/-- Strict application evaluation implies accessibility of the compiled net. -/
theorem eval_stronglyNormalizing {f x v : Tree} (he : Tree.Eval f x v) :
    StronglyNormalizing (compile f x) := by
  obtain ⟨_, _, hs, hn, _, _⟩ := eager_sound he
  exact finishing_stronglyNormalizing (compile_wf f x) hs hn

/-- Strict closed-term evaluation implies accessibility of the compiled net. -/
theorem evalTm_stronglyNormalizing {m : Tm} {v : Tree} (he : EvalTm m v) :
    StronglyNormalizing (compileTm m) := by
  obtain ⟨_, _, hs, hn, _, _⟩ := eagerTm_sound he
  exact finishing_stronglyNormalizing (compileTm_wf m) hs hn

/-- With no finishing run, classical successor selection gives an infinite run.
No finite-branching assumption or net-specific invariant is required. -/
theorem infinite_of_not_finishing {N : Net treeSig}
    (h : ¬ ∃ n G, Steps eagerTable N n G ∧ Normal eagerTable G) :
    ∃ s : Nat → Net treeSig, s 0 = N ∧
      ∀ i, Step eagerTable (s i) (s (i + 1)) := by
  classical
  let Reach := {M : Net treeSig // ∃ n, Steps eagerTable N n M}
  have next_exists (M : Reach) : ∃ P : Reach, Step eagerTable M.val P.val := by
    have hex : ∃ P, Step eagerTable M.val P := by
      apply Classical.byContradiction
      intro he
      obtain ⟨n, hs⟩ := M.property
      apply h
      exact ⟨n, M.val, hs, fun P hp => he ⟨P, hp⟩⟩
    obtain ⟨P, hp⟩ := hex
    obtain ⟨n, hs⟩ := M.property
    exact ⟨⟨P, n + 1, hs.trans (Ars.Run.single hp)⟩, hp⟩
  let next (M : Reach) : Reach := Classical.choose (next_exists M)
  let path : Nat → Reach := fun i => Nat.rec ⟨N, 0, .refl N⟩ (fun _ M => next M) i
  refine ⟨fun i => (path i).val, rfl, ?_⟩
  intro i
  exact Classical.choose_spec (next_exists (path i))

end TreeCalculus.Ix.TC.Adequate

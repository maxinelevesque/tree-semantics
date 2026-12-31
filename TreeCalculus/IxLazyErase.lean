/-
# Erasing a suspension of two tree values in an arbitrary eager context

**`erase_suspension_local`** erases `P(f,x)` without applying `f` to `x`,
in exactly `1 + treeSize f + treeSize x` interactions. The context may itself
contain active eager computations. `suspendAt` changes one binary constructor
into a suspended application while retaining its two stored tree regions.
The result is the image of an eager net with exactly the region and its
eraser removed; the existing `LocalChange` certificate records the frame.

`run_after_consumed_pair` moves a designated interaction to the beginning of
a run that removes its left agent, without assuming global normality.
[disp] Erasure without forcing has a precedent in `disp-ic.md` §2.4; this
proof uses this repository's independently proved eager erasure theorem.

Not proved here. The local suspension theorem requires tree-valued children
and an eager-image context. Nested suspended syntax and arbitrary lazy
contexts require a more general region and frame development.
-/
import TreeCalculus.IxLazy
import TreeCalculus.IxTreeEraseAll

namespace TreeCalculus.Ix.Lazy

/-- Move a designated pair to the front when the run removes its left agent.
The endpoint can still have unrelated redexes. -/
theorem run_after_consumed_pair {S : Signature} {T : Table S}
    (ht : WellFormed T) (hd : Deterministic T)
    {N G : Net S} {n : Nat} (hw : WF N) (hs : Steps T N n G)
    {r : Rule S} {a b : Name} (hr : r ∈ T) (he : Enabled N r a b)
    (hg : G.agents a = none) :
    ∃ m, n = m + 1 ∧ Steps T (fire N r a b) m G := by
  induction hs with
  | refl => rw [he.left] at hg; cases hg
  | @step N M G k first rest ih =>
    cases first with
    | @fire s c d hmem hl hright hj ho =>
      have hf : Enabled N s c d := ⟨hl, hright, hj, ho⟩
      by_cases hp : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
      · have eq := same_pair_reduct hd hr hmem he hf hp
        exact ⟨k, rfl, eq.symm ▸ rest⟩
      · have apart := he.active.disjoint hw.wiring hf.active hp
        have comm := disjointCommutation T N r s a b c d hw hr hmem
          (ht r hr) (ht s hmem) he hf apart
        obtain ⟨m, hm, tail⟩ := ih (fire_wf hw (ht s hmem) hl hright hj) comm.2.1 hg
        refine ⟨m + 1, by omega, ?_⟩
        exact .step (comm.1.step hmem) (comm.2.2.symm ▸ tail)

/-- Interpret one stored binary constructor as a suspended application. -/
def suspendAt (N : Net TC.treeSig) (p : Name) : Net lazySig where
  agents := fun a => if a = p then some .P else (N.agents a).map Kind.old
  wire := N.wire
  interface := N.interface
  loops := N.loops

/-- The change from F to P preserves all substrate invariants. -/
theorem suspendAt_wf {N : Net TC.treeSig} {p : Name} (hw : WF N)
    (hp : N.agents p = some .F) : WF (suspendAt N p) := by
  have support (a : Name) : ((suspendAt N p).agents a).isSome ↔ (N.agents a).isSome := by
    by_cases he : a = p
    · subst a; simp [suspendAt, hp] <;> rfl
    · cases ha : N.agents a <;> simp [suspendAt, he, ha] <;> rfl
  constructor
  · obtain ⟨ns, hns⟩ := hw.finite
    exact ⟨ns, fun a => (support a).trans (hns a)⟩
  · exact hw.wiring
  · intro q
    change (N.wire q).isSome ↔ HasPort (suspendAt N p) q
    rw [hw.coverage]
    cases q with
    | free i => rfl
    | principal a => exact (support a).symm
    | auxiliary a i =>
      by_cases he : a = p
      · subst a
        simp [HasPort, suspendAt, hp, lazySig, TC.treeSig] <;> rfl
      · cases ha : N.agents a <;>
          simp [HasPort, suspendAt, he, ha, lazySig, Option.map]
  · intro a b ha hb hab
    exact hw.tidy a b ((support a).mp ha) ((support b).mp hb) hab

/-- F and P have the same port colors, including at arbitrary auxiliary indices. -/
theorem suspendAt_color {N : Net TC.treeSig} {p : Name}
    (hp : N.agents p = some .F) (ι : Nat → Bool) (q : Port) :
    Polar.netColor lazyPolarity ι (suspendAt N p) q =
      Polar.netColor TC.treePolarity ι N q := by
  cases q with
  | free i => rfl
  | principal a =>
    by_cases he : a = p
    · subst a; simp [Polar.netColor, suspendAt, hp, lazyPolarity, TC.treePolarity,
        TC.producer, Option.map]
    · cases ha : N.agents a <;>
        simp [Polar.netColor, suspendAt, he, ha, lazyPolarity, TC.treePolarity,
          Option.map] <;> rfl
  | auxiliary a i =>
    by_cases he : a = p
    · subst a; simp [Polar.netColor, suspendAt, hp, lazyPolarity, TC.treePolarity,
        Option.map]
    · cases ha : N.agents a <;>
        simp [Polar.netColor, suspendAt, he, ha, lazyPolarity, TC.treePolarity,
          Option.map] <;> rfl

/-- Suspending one F region preserves the port-polarity invariant. -/
theorem suspendAt_polar {N : Net TC.treeSig} {p : Name} {ι : Nat → Bool}
    (hp : N.agents p = some .F) (hn : Polar.Invariant TC.treePolarity ι N) :
    Polar.Invariant lazyPolarity ι (suspendAt N p) := by
  intro q r hqr
  rw [suspendAt_color hp, suspendAt_color hp]
  exact hn q r hqr

/-- E/P performs the same surgery as erasure of a binary syntax node.
The replaced label disappears, so the reduct is entirely in the eager image. -/
theorem fire_suspension (N : Net TC.treeSig) (e p : Name) :
    fire (suspendAt N p) ruleEP e p =
      eagerEmbedding.toMorphism.net (fire N TC.ruleEF e p) := by
  rw [eagerEmbedding.toMorphism.fire_map]
  apply Net.ext'
  · intro a
    by_cases h : a = e ∨ a = p
    · simp [fire, h]
    · have hap : a ≠ p := fun he => h (.inr he)
      have hae : a ≠ e := fun he => h (.inl he)
      cases hc : createdIndex e p a <;>
        simp [fire, hc, suspendAt, hap, hae, Polar.Morphism.net,
          Polar.Morphism.rule, Polar.Morphism.rhs, eagerEmbedding, ruleEP, TC.ruleEF] <;> rfl
  · intro q
    rfl
  · rfl
  · rfl

/-- Local one-step erasure is enabled solely by ε/P, regardless of whether
the stored function can ever evaluate on its argument. -/
theorem erase_suspension_step {N : Net TC.treeSig} {e p : Name}
    (hne : e ≠ p) (he : N.agents e = some .E)
    (hj : N.wire (.principal e) = some (.principal p)) :
    Step lazyTable (suspendAt N p)
      (eagerEmbedding.toMorphism.net (fire N TC.ruleEF e p)) := by
  rw [← fire_suspension]
  exact .fire (by decide) (by simp [suspendAt, hne, he, ruleEP] <;> rfl)
    (by simp [suspendAt, ruleEP]) hj (.inl (by decide))

/-- Surgery away from the suspended node commutes with changing its label. -/
theorem fire_suspendAt_away (N : Net TC.treeSig) (r : Rule TC.treeSig)
    (a b p : Name) (hpa : p ≠ a) (hpb : p ≠ b)
    (hdecode : createdIndex a b p = none) :
    fire (suspendAt N p) (eagerEmbedding.toMorphism.rule r) a b =
      suspendAt (fire N r a b) p := by
  apply Net.ext'
  · intro c
    by_cases hcp : c = p
    · subst c
      simp [fire, suspendAt, hpa, hpb, hdecode] <;> rfl
    · by_cases hrem : c = a ∨ c = b
      · simp [fire, suspendAt, hcp, hrem, Option.map]
      · cases hc : createdIndex a b c with
        | none =>
          simp [fire, suspendAt, hcp, hc, hrem, Polar.Morphism.rule,
            Polar.Morphism.rhs, eagerEmbedding] <;> rfl
        | some i =>
          simp only [fire, suspendAt, ite_eq_right hcp, ite_eq_right hrem,
            hc, Polar.Morphism.rule, Polar.Morphism.rhs]
          exact List.getElem?_map
  · intro q
    have he := congrArg (fun M => M.wire q) (eagerEmbedding.toMorphism.fire_map N r a b)
    exact he.symm
  · rfl
  · have he := congrArg Net.loops (eagerEmbedding.toMorphism.fire_map N r a b)
    exact he.symm

/-- An eager step preserving the stored F label also preserves a suspended
version of that node. Both source and target F hypotheses are checked. -/
theorem suspend_step {N M : Net TC.treeSig} {p : Name} (hw : WF N)
    (hp : N.agents p = some .F) (hp' : M.agents p = some .F)
    (hs : Step TC.eagerTable N M) :
    Step lazyTable (suspendAt N p) (suspendAt M p) := by
  cases hs with
  | @fire r a b hr ha hb hj ho =>
    have hpa : p ≠ a := by
      intro he; subst p; simp [fire] at hp'
    have hpb : p ≠ b := by
      intro he; subst p; simp [fire] at hp'
    have hdecode := hw.createdIndex_none (b := b) (by rw [ha]; rfl) (by rw [hp]; rfl)
    rw [← fire_suspendAt_away N r a b p hpa hpb hdecode]
    exact .fire (eager_image r hr)
      (by simp [suspendAt, Ne.symm hpa, ha, Polar.Morphism.rule, eagerEmbedding,
        ] <;> rfl)
      (by simp [suspendAt, Ne.symm hpb, hb, Polar.Morphism.rule, eagerEmbedding,
        ] <;> rfl) hj (eagerEmbedding.oriented ho)

/-- A one-interaction run exposes its unique step. -/
theorem one_step {S : Signature} {T : Table S} {N M : Net S}
    (hs : Steps T N 1 M) : Step T N M := by
  cases hs with
  | step first rest => cases rest; exact first

/-- A suspended tree application is erased in syntax volume, with an exact
context frame and no hypothesis of evaluation of its stored application. -/
theorem erase_suspension_local (N : Net TC.treeSig) (e p : Name)
    (f x : Tree) (fs xs : List Name) (hw : WF N)
    (he : N.agents e = some .E) (hp : N.agents p = some .F)
    (hj : N.wire (.principal e) = some (.principal p))
    (hf : TC.RegionShape N (.auxiliary p 0) f fs)
    (hx : TC.RegionShape N (.auxiliary p 1) x xs)
    (hn : (e :: p :: (fs ++ xs)).Nodup) :
    ∃ G, Steps lazyTable (suspendAt N p)
        (1 + TC.treeSize f + TC.treeSize x) (eagerEmbedding.toMorphism.net G) ∧
      TC.LocalChange N G (e :: p :: (fs ++ xs)) [] := by
  have hne : e ≠ p := by
    intro eq
    rw [eq, hp] at he
    cases he
  have hr : TC.Region N (.principal e) (.fork f x) (p :: (fs ++ xs)) :=
    ⟨.fork hj hp hf hx, (List.nodup_cons.mp hn).2, by
      intro a ha heq
      have hae : a = e := Option.some.inj heq.symm
      exact (List.nodup_cons.mp hn).1 (hae ▸ ha)⟩
  obtain ⟨G, hs, hc⟩ := TC.erase_local N e (.fork f x) _ hw he hr hn
  have enabled : Enabled N TC.ruleEF e p := ⟨he, hp, hj, .inl (by decide)⟩
  obtain ⟨m, hm, tail⟩ := run_after_consumed_pair TC.eagerTable_wellFormed
    TC.eagerTable_deterministic hw hs (by decide) enabled
    (hc.removed e (by simp) (by simp))
  have hlen : m = TC.treeSize f + TC.treeSize x := by
    simp only [TC.treeSize] at hm
    omega
  subst m
  refine ⟨G, ?_, hc⟩
  have hrun := Ars.Run.step (erase_suspension_step hne he hj) (eager_steps tail)
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun

end TreeCalculus.Ix.Lazy

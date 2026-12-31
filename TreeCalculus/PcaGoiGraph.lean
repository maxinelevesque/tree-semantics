/-
# Positive graph observations separate the closed GoI Booleans

**`Graph.apply_mono`** proves that ordinary GoI application is monotone
in both partial-injection graphs. The proof follows finite feedback
paths and countable-copy promotion. **`closed_boolean_probes`** gives
two positive graph observations, one present only in the closed true
Boolean and one present only in the closed false Boolean. Thus equality
of arbitrary denotations is unnecessary for Boolean discrimination.

Prior work. The operations are those of Abramsky--Haghverdi--Scott
(2002), Theorem 3.7 and section 5. Graph inclusion and the finite-path
argument here are proved directly from the committed definitions.
The use of Boolean decoding for a retract is Longley's notion, as in
`PcaGoiRetract`.

Not proved here. The two separating addresses are shown to exist, but
no procedure for probing a closed term's denotation is constructed.
In particular, neither semantic equality nor positive graph membership
on term codes is asserted to be decidable or semidecidable. No
unconditional retract or full realizability-topos theorem is claimed.
-/
import TreeCalculus.PcaGoiCodeFacts

namespace TreeCalculus.Goi

namespace Graph

/-- Inclusion of partial-injection graphs, with no domain decision procedure. -/
def Le {A B : Type} (f g : Pinj.Map A B) : Prop :=
  ∀ ⦃x y⦄, f.rel x y → g.rel x y

/-- Every graph includes itself. -/
theorem refl {A B : Type} (f : Pinj.Map A B) : Le f f := by
  intro x y h
  exact h

/-- Mutual graph inclusion is extensional equality. -/
theorem antisymm {A B : Type} {f g : Pinj.Map A B} (h : Le f g) (k : Le g f) :
    f = g := Pinj.ext (fun _ _ => ⟨fun hf => h hf, fun hg => k hg⟩)

/-- Relational composition is monotone in both graphs. -/
theorem comp {A B C : Type} {f f' : Pinj.Map A B} {g g' : Pinj.Map B C}
    (hf : Le f f') (hg : Le g g') : Le (Pinj.comp f g) (Pinj.comp f' g') := by
  rintro x y ⟨z, h, k⟩
  exact ⟨z, hf h, hg k⟩

/-- Disjoint sum preserves graph inclusion. -/
theorem sum {A B C D : Type} {f f' : Pinj.Map A B} {g g' : Pinj.Map C D}
    (hf : Le f f') (hg : Le g g') : Le (Pinj.sum f g) (Pinj.sum f' g') := by
  intro x y h
  cases x <;> cases y
  · exact hf h
  · exact False.elim h
  · exact False.elim h
  · exact hg h

/-- Cartesian product preserves graph inclusion. -/
theorem prod {A B C D : Type} {f f' : Pinj.Map A B} {g g' : Pinj.Map C D}
    (hf : Le f f') (hg : Le g g') : Le (Pinj.prod f g) (Pinj.prod f' g') := by
  intro x y h
  exact ⟨hf h.1, hg h.2⟩

/-- Graph enlargement preserves paths with arbitrary endpoint indices. -/
theorem path {A B U : Type} {f g : Pinj.Map (A ⊕ U) (B ⊕ U)}
    (h : Le f g) {x y us} (hp : Pinj.Path f x y us) : Pinj.Path g x y us := by
  induction hp with
  | direct he => exact .direct (h he)
  | step he _ ih => exact .step (h he) ih

/-- Every successful finite feedback path survives enlargement of its graph. -/
theorem trace {A B U : Type} {f g : Pinj.Map (A ⊕ U) (B ⊕ U)}
    (h : Le f g) : Le (Pinj.trace f) (Pinj.trace g) := by
  rintro x y ⟨us, hp⟩
  exact ⟨us, path h hp⟩

/-- Linear GoI application uses only positive graph operations. -/
theorem app_mono {U : Type} (r : Pinj.Lca.ReflexiveData U (Pinj.Lca.bangObj U))
    {f f' g g' : Pinj.Map U U} (hf : Le f f') (hg : Le g g') :
    Le (Pinj.Lca.app r f g) (Pinj.Lca.app r f' g') :=
  trace (comp (comp (comp (refl _) hf) (refl _)) (sum (refl _) hg))

/-- Countable-copy promotion uses only positive graph operations. -/
theorem promote_mono {U : Type} (r : Pinj.Lca.ReflexiveData U (Pinj.Lca.bangObj U))
    {f g : Pinj.Map U U} (h : Le f g) :
    Le (Pinj.Lca.promote r f) (Pinj.Lca.promote r g) :=
  comp (comp (refl _) (prod (refl _) h)) (refl _)

/-- Ordinary promoted-argument application is monotone in both graphs. -/
theorem apply_mono {a a' b b' : pk1Goi.A} (ha : Le a a') (hb : Le b b') :
    Le (Pinj.Lca.natCombinatoryAlgebra.apply a b)
      (Pinj.Lca.natCombinatoryAlgebra.apply a' b') :=
  app_mono _ ha (promote_mono _ hb)

/-- The same graph monotonicity holds on the generated denotational subalgebra. -/
theorem closedApply_mono {a a' b b' : ClosedValue}
    (ha : Le a.val a'.val) (hb : Le b.val b'.val) :
    Le (closedApply a b).val (closedApply a' b').val := apply_mono ha hb

/-- Failure of graph inclusion has a positive witness in the first graph. -/
theorem missing_point {A B : Type} {f g : Pinj.Map A B} (h : ¬ Le f g) :
    ∃ x y, f.rel x y ∧ ¬ g.rel x y := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro x y hx
  exact Classical.byContradiction (fun hy => hn ⟨x, y, hx, hy⟩)

end Graph

noncomputable section

/-- The chosen closed true Boolean selects its first argument. -/
theorem closed_true_apply (a b : ClosedValue) :
    closedApply (closedApply pk1GoiClosed.k a) b = a := closedAlgebra.K_eq a b

/-- The chosen closed false Boolean selects its second argument. -/
theorem closed_false_apply (a b : ClosedValue) :
    closedApply (closedApply pk1GoiClosed.ffE a) b = b := by
  obtain ⟨i, hi, hb⟩ := pk1GoiClosed.ffE_app2 a b
  change closedApply pk1GoiClosed.ffE a = i at hi
  rw [hi]
  exact hb

/-- Nontriviality prevents identification of the two chosen closed Booleans. -/
theorem closed_bool_ne : pk1GoiClosed.k ≠ pk1GoiClosed.ffE := by
  intro h
  obtain ⟨a, b, hab⟩ := pk1GoiClosed_nontrivial
  exact hab (pk1GoiClosed.trivial_of_k_eq_ff h a b)

/-- Applying to false and true is a monotone context on closed graphs. -/
theorem closed_boolean_swap_mono {a b : ClosedValue} (h : Graph.Le a.val b.val) :
    Graph.Le (closedApply (closedApply a pk1GoiClosed.ffE) pk1GoiClosed.k).val
      (closedApply (closedApply b pk1GoiClosed.ffE) pk1GoiClosed.k).val :=
  Graph.closedApply_mono
    (a := closedApply a pk1GoiClosed.ffE) (a' := closedApply b pk1GoiClosed.ffE)
    (b := pk1GoiClosed.k) (b' := pk1GoiClosed.k)
    (Graph.closedApply_mono (a := a) (a' := b)
      (b := pk1GoiClosed.ffE) (b' := pk1GoiClosed.ffE) h (Graph.refl _)) (Graph.refl _)

/-- Neither closed Boolean graph includes the other: the context applying
its argument to false and true reverses their order. -/
theorem closed_boolean_incomparable :
    ¬ Graph.Le pk1GoiClosed.k.val pk1GoiClosed.ffE.val ∧
      ¬ Graph.Le pk1GoiClosed.ffE.val pk1GoiClosed.k.val := by
  constructor
  · intro h
    have h' := closed_boolean_swap_mono (a := pk1GoiClosed.k) (b := pk1GoiClosed.ffE) h
    have hT := congrArg Subtype.val (closed_true_apply pk1GoiClosed.ffE pk1GoiClosed.k)
    have hF := congrArg Subtype.val (closed_false_apply pk1GoiClosed.ffE pk1GoiClosed.k)
    rw [hT, hF] at h'
    exact closed_bool_ne (Subtype.ext (Graph.antisymm h h'))
  · intro h
    have h' := closed_boolean_swap_mono (a := pk1GoiClosed.ffE) (b := pk1GoiClosed.k) h
    have hF := congrArg Subtype.val (closed_false_apply pk1GoiClosed.ffE pk1GoiClosed.k)
    have hT := congrArg Subtype.val (closed_true_apply pk1GoiClosed.ffE pk1GoiClosed.k)
    rw [hF, hT] at h'
    exact closed_bool_ne (Subtype.ext (Graph.antisymm h' h))

/-- Two positive observations distinguish the actual closed Boolean maps.
The addresses are fixed natural numbers; no equality test on maps is used. -/
theorem closed_boolean_probes :
    ∃ xT yT xF yF : Nat,
      pk1GoiClosed.k.val.rel xT yT ∧ ¬ pk1GoiClosed.ffE.val.rel xT yT ∧
      pk1GoiClosed.ffE.val.rel xF yF ∧ ¬ pk1GoiClosed.k.val.rel xF yF := by
  obtain ⟨xT, yT, hT, hnF⟩ := Graph.missing_point closed_boolean_incomparable.1
  obtain ⟨xF, yF, hF, hnT⟩ := Graph.missing_point closed_boolean_incomparable.2
  exact ⟨xT, yT, xF, yF, hT, hnF, hF, hnT⟩

end

end TreeCalculus.Goi

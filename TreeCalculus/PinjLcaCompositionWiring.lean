/-
# Feedback substitution and independent bypass wires

**`cut_substitution`** replaces feedback against an executed argument by
one larger execution. **`cut_superpose`** keeps an independent operation
beside feedback. These are the trace normalizations behind the composition
combinator of AHS02 Proposition 4.2, Figure 7 (cf. its Theorem 2.5).

Not proved here. This wiring module does not itself supply an LCA, the
Int category, or a comparison with tree application.
-/
import TreeCalculus.PinjLcaFunctoriality

namespace TreeCalculus.Pinj.Lca

universe u v w z
variable {A : Type u} {X : Type v} {Y : Type w} {C : Type z}

/-- A total interface graph computes both endpoints of a sandwich. -/
theorem sandwich_graph {e : Map A X} {code : A → X}
    (he : Monoidal.Graph e code) (f : Map X X) (a b : A) :
    (sandwich e f).rel a b ↔ f.rel (code a) (code b) := by
  constructor
  · rintro ⟨q, ⟨p, hp, hf⟩, hq⟩
    have ep := (he a p).mp hp
    have eq := (he b q).mp hq
    subst p
    subst q
    exact hf
  · intro h
    exact ⟨code b, ⟨code a, (he _ _).mpr rfl, h⟩, (he _ _).mpr rfl⟩

/-- Naturality of inverse reassociation follows by taking daggers. -/
theorem unassoc_natural (x : Map X X) (y : Map Y Y) :
    comp (sum (id A) (sum x y)) (dagger (sumAssoc A X Y)) =
      comp (dagger (sumAssoc A X Y)) (sum (sum (id A) x) y) := by
  have h := congrArg dagger (Monoidal.assoc_naturality (id A) (dagger x) (dagger y))
  simpa only [dagger_comp, dagger_sum, dagger_id, dagger_dagger] using h.symm

/-- Move an external operation before a trace into its body. -/
theorem trace_pre (f : Map A A) (g : Map (A ⊕ X) (A ⊕ X)) :
    comp f (trace g) = trace (comp (sum f (id X)) g) := by
  simpa only [sum_id, comp_id] using (trace_naturality f g (id A)).symm

/-- An independent operation may be placed to the left of a trace. -/
theorem trace_right (f : Map (X ⊕ Y) (X ⊕ Y)) :
    trace (sandwich (sumAssoc A X Y) (sum (id A) f)) = sum (id A) (trace f) := by
  have hb : sandwich (sumAssoc A X Y) (sum (id A) f) =
      sandwich (sum (sumSwap A X) (id Y)) (superpose f (id A)) := by
    change sandwich (sumAssoc A X Y) (sum (id A) f) =
      sandwich (sum (sumSwap A X) (id Y))
        (sandwich (sumShuffle X A Y) (sum f (id A)))
    rw [sandwich_chain]
    apply ext
    intro a b
    rw [sandwich_graph Monoidal.graph_assoc,
      sandwich_graph (Monoidal.graph_comp
        (Monoidal.graph_sum Monoidal.graph_swap Monoidal.graph_id)
        (show Monoidal.Graph (sumShuffle X A Y) shuffleTag from sumShuffle_rel))]
    rcases a with ((a | x) | y) <;> rcases b with ((b | x') | y') <;> rfl
  rw [hb]
  unfold sandwich
  rw [dagger_sum, dagger_id, trace_naturality]
  rw [show trace (superpose f (id A)) = sum (trace f) (id A) from
    (trace_superposing f (id A)).symm]
  apply ext
  intro a b
  cases a <;> cases b <;>
    simp [comp, dagger, sumSwap, ofBijection, ofInjection, sum, id]

/-- Closing a sum of argument ports can be done one port at a time. -/
theorem cut_sum (f : Map (A ⊕ (X ⊕ Y)) (A ⊕ (X ⊕ Y)))
    (x : Map X X) (y : Map Y Y) :
    cut (cut (sandwich (sumAssoc A X Y) f) y) x = cut f (sum x y) := by
  unfold cut
  rw [trace_post, trace_vanishing_sum]
  congr 1
  unfold sandwich
  simp only [comp_assoc]
  rw [← comp_assoc (sum (id (A ⊕ X)) y), sum_comp, id_comp, comp_id,
    Monoidal.assoc_naturality (id A) x y]
  simp only [← comp_assoc, (Monoidal.assoc_inverse A X Y).2, id_comp]

/-- One execution may be substituted into another. The middle interface
is internalized, while the last interface runs the supplied argument. -/
theorem cut_substitution (f : Map (A ⊕ X) (A ⊕ X))
    (g : Map (X ⊕ Y) (X ⊕ Y)) (z : Map Y Y) :
    cut f (cut g z) =
      cut (sandwich (dagger (sumAssoc A X Y)) (sum f z)) g := by
  have hz : comp (sum (id A) (sum (id X) z))
      (sandwich (dagger (sumAssoc A X Y)) (sum f (id Y))) =
      sandwich (dagger (sumAssoc A X Y)) (sum f z) := by
    unfold sandwich
    simp only [dagger_dagger, comp_assoc]
    rw [← comp_assoc, unassoc_natural, comp_assoc,
      ← comp_assoc (sum (sum (id A) (id X)) z), sum_id, sum_comp, id_comp, comp_id]
  unfold cut
  rw [← trace_right (A := A), trace_pre, trace_vanishing_sum]
  have hf : comp (comp (dagger (sumAssoc A X Y))
      (comp (sum f (id Y))
        (sandwich (sumAssoc A X Y) (sum (id A) (comp g (sum (id X) z))))))
      (sumAssoc A X Y) =
      comp (comp (sandwich (dagger (sumAssoc A X Y)) (sum f (id Y)))
        (sum (id A) g)) (sum (id A) (sum (id X) z)) := by
    simp only [sandwich, dagger_dagger, comp_assoc, sum_comp, id_comp]
    rw [← comp_assoc (dagger (sumAssoc A X Y)),
      (Monoidal.assoc_inverse A X Y).2]
    simp only [comp_id, comp_assoc]
  rw [hf, trace_sliding, ← comp_assoc, hz]

/-- Superposing commutes with closing the selected feedback port. -/
theorem cut_superpose (f : Map (A ⊕ X) (A ⊕ X)) (g : Map C C) (x : Map X X) :
    cut (superpose f g) x = sum (cut f x) g := by
  have hb : comp (superpose f g) (sum (id (A ⊕ C)) x) =
      superpose (comp f (sum (id A) x)) g := by
    unfold superpose
    have hs : comp (dagger (sumShuffle A C X)) (sum (id (A ⊕ C)) x) =
        comp (sum (sum (id A) x) (id C)) (dagger (sumShuffle A C X)) := by
      have hg : Monoidal.Graph (dagger (sumShuffle A C X)) shuffleTag := by
        intro a b
        rw [dagger_rel, sumShuffle_rel]
        rcases a with ((a | x) | c) <;> rcases b with ((b | c) | x) <;>
          simp [shuffleTag, eq_comm]
      apply ext
      intro a b
      have hp := Monoidal.graph_post
        hg
        (sum (sum (id A) x) (id C)) a (shuffleTag b)
      rcases a with ((a | x') | c) <;> rcases b with ((b | c') | x'') <;>
        simp only [shuffleTag] at hp ⊢ <;>
        rw [hp, Monoidal.graph_pre
          hg] <;> simp [sum, id, shuffleTag]
    simp only [comp_assoc]
    rw [hs, ← comp_assoc (sum f g), sum_comp, comp_id]
  unfold cut
  rw [hb]
  exact (trace_superposing (comp f (sum (id A) x)) g).symm

end TreeCalculus.Pinj.Lca

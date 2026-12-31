/-
# Composition for GoI endomorphisms

**`combB`** connects the result port through the first function and
connects the two remaining ports by an independent bypass. **`app_B`**
proves equation 1 of AHS02 Definition 3.4, `B x y z = x (y z)`,
for arbitrary partial endomorphisms and reflexive data. The wiring is
Proposition 4.2, Figure 7; normalization uses trace substitution.

Not proved here. The general Int construction and its categorical LCA
theorem are not formalized. The algebra records and the induced ordinary
combinatory algebra are packaged separately.
-/
import TreeCalculus.PinjLcaCompositionWiring

namespace TreeCalculus.Pinj.Lca

universe u v
variable {U : Type u} {V : Type v}

/-- A crossed pair of possibly partial interface maps. -/
def crossPorts (e : Map V U) : Map (V ⊕ U) (V ⊕ U) :=
  comp (sum e (dagger e)) (sumSwap U V)

/-- A two-way interface wire conjugates the connected argument. -/
theorem cut_cross (e : Map V U) (x : Map U U) :
    cut (crossPorts e) x = sandwich e x := by
  rw [cut, crossPorts, comp_assoc, ← Monoidal.swap_naturality x (id V),
    ← comp_assoc, sum_comp, comp_id, trace_cross]
  rfl

/-- Closing an ordinary crossing is yanking against its argument. -/
theorem cut_swap (x : Map U U) : cut (sumSwap U U) x = x := by
  rw [cut, ← Monoidal.swap_naturality x (id U), trace_cross, comp_id]

/-- Swapping feedback groups exchanges their operations, including mixed types. -/
theorem transport_swap_mixed (x : Map U U) (y : Map V V) :
    transport (sumSwap U V) (sum x y) = sum y x := by
  have hd : dagger (sumSwap U V) = sumSwap V U := by
    apply ext
    intro a b
    cases a <;> cases b <;> simp [dagger, sumSwap, ofBijection, ofInjection, eq_comm]
  change sandwich (dagger (sumSwap U V)) (sum x y) = _
  rw [hd]
  apply ext
  intro a b
  rw [sandwich_graph Monoidal.graph_swap]
  cases a <;> cases b <;> rfl

/-- The four wires grouped as (result, argument of y, result of y, input of y)
are regrouped into the opened x and a crossed bypass. -/
def compositionPorts (U : Type u) :
    Map (U ⊕ (U ⊕ (U ⊕ U))) ((U ⊕ U) ⊕ (U ⊕ U)) :=
  ofBijection
    (fun a => match a with
      | .inl a => .inl (.inl a)
      | .inr (.inl z) => .inr (.inl z)
      | .inr (.inr (.inl b)) => .inl (.inr b)
      | .inr (.inr (.inr c)) => .inr (.inr c))
    (fun a => match a with
      | .inl (.inl a) => .inl a
      | .inl (.inr b) => .inr (.inr (.inl b))
      | .inr (.inl z) => .inr (.inl z)
      | .inr (.inr c) => .inr (.inr (.inr c)))
    (by intro a; rcases a with (a | (z | (b | c))) <;> rfl)
    (by intro a; rcases a with ((a | b) | (z | c)) <;> rfl)

theorem graph_compositionPorts : Monoidal.Graph (compositionPorts U)
    (fun a => match a with
      | .inl a => .inl (.inl a)
      | .inr (.inl z) => .inr (.inl z)
      | .inr (.inr (.inl b)) => .inl (.inr b)
      | .inr (.inr (.inr c)) => .inr (.inr c)) := fun _ _ => Iff.rfl

/-- Reordering the feedback groups isolates the independent bypass crossing. -/
theorem composition_inner (f : Map (U ⊕ U) (U ⊕ U)) :
    sandwich (comp (sumAssoc U (U ⊕ U) U) (sum (id U) (sumSwap (U ⊕ U) U)))
      (sandwich (compositionPorts U) (sum f (sumSwap U U))) =
    sandwich (sum (comp (dagger (sumAssoc U U U)) (sumSwap (U ⊕ U) U)) (id U))
      (superpose (sumSwap U U) f) := by
  change sandwich _ (sandwich _ _) = sandwich _
    (sandwich (sumShuffle U (U ⊕ U) U) (sum (sumSwap U U) f))
  rw [sandwich_chain, sandwich_chain]
  apply ext
  intro inp out
  rw [sandwich_graph (Monoidal.graph_comp
    (Monoidal.graph_comp Monoidal.graph_assoc
      (Monoidal.graph_sum Monoidal.graph_id Monoidal.graph_swap)) graph_compositionPorts),
    sandwich_graph (Monoidal.graph_comp
      (Monoidal.graph_sum
        (Monoidal.graph_comp Monoidal.graph_unassoc Monoidal.graph_swap) Monoidal.graph_id)
      (show Monoidal.Graph (sumShuffle U (U ⊕ U) U) shuffleTag from sumShuffle_rel))]
  rcases inp with ((a₀ | (b₀ | c₀)) | z₀) <;>
    rcases out with ((a₁ | (b₁ | c₁)) | z₁) <;>
    simp [assocTag, Monoidal.swapTag, Monoidal.unassocTag, shuffleTag,
      sum, sumSwap, ofBijection, ofInjection]

/-- The bypass crossing reduces composition wiring to ordinary substitution. -/
theorem cut_composition (f g : Map (U ⊕ U) (U ⊕ U)) (z : Map U U) :
    cut (sandwich (compositionPorts U) (sum f (sumSwap U U))) (sum z g) =
      cut f (cut g z) := by
  have hs := cut_sandwich (id U) (sumSwap (U ⊕ U) U)
    (sandwich (compositionPorts U) (sum f (sumSwap U U))) (sum g z)
  rw [sandwich_id, transport_swap_mixed] at hs
  rw [← hs, ← cut_sum, sandwich_chain, composition_inner, cut_sandwich]
  have hi : transport (id U) z = z := by simp only [transport, dagger_id, id_comp, comp_id]
  rw [hi, cut_superpose, cut_swap]
  have hx : sandwich (sumSwap (U ⊕ U) U) (sum z f) = sum f z := by
    apply ext
    intro a b
    rw [sandwich_graph Monoidal.graph_swap]
    cases a <;> cases b <;> rfl
  rw [← sandwich_chain, hx, ← cut_substitution]

/-- Encode y's two ports and then the two residual argument interfaces. -/
def compositionLayout (r : ReflexiveData U (bangObj U)) :
    Map ((U ⊕ U) ⊕ (U ⊕ U)) U :=
  comp (comp (dagger (compositionPorts U))
    (sum (id U) (sum (id U) r.tensorEmbed))) (triple r)

/-- AHS02 Proposition 4.2, Figure 7: x's opened ports beside a bypass. -/
def combB (r : ReflexiveData U (bangObj U)) : Map U U :=
  encode r (sandwich (sum (dagger (compositionLayout r)) (id U))
    (superpose (crossPorts r.tensorEmbed) (sumSwap U U)))

/-- The first application installs the function on its own pair of wires. -/
theorem app_B_first (r : ReflexiveData U (bangObj U)) (x : Map U U) :
    app r (combB r) x =
      transport (compositionLayout r) (sum (ports r x) (sumSwap U U)) := by
  rw [combB, app_encode]
  change cut (sandwich (sum (dagger (compositionLayout r)) (id U))
    (superpose (crossPorts r.tensorEmbed) (sumSwap U U))) x = _
  rw [cut_sandwich]
  have hi : transport (id U) x = x := by simp only [transport, dagger_id, id_comp, comp_id]
  rw [hi, cut_superpose, cut_cross]
  rfl

/-- Opening the residual function exposes y's two ports and the bypass. -/
theorem triple_composition (r : ReflexiveData U (bangObj U)) :
    comp (triple r) (dagger (compositionLayout r)) =
      comp (sum (id U) (sum (id U) (dagger r.tensorEmbed))) (compositionPorts U) := by
  unfold compositionLayout
  simp only [dagger_comp, dagger_dagger, dagger_sum, dagger_id]
  rw [← comp_assoc, triple_retract, id_comp]

/-- Composition, equation 1 of AHS02 Definition 3.4. -/
theorem app_B (r : ReflexiveData U (bangObj U)) (x y z : Map U U) :
    app r (app r (app r (combB r) x) y) z = app r x (app r y z) := by
  rw [app_B_first, app_twice]
  change cut (sandwich (triple r) (sandwich (dagger (compositionLayout r))
    (sum (ports r x) (sumSwap U U)))) (sum z y) = _
  rw [sandwich_chain, triple_composition, ← sandwich_chain, cut_sandwich, sandwich_id]
  have hy : transport (sum (id U) (dagger r.tensorEmbed)) (sum z y) =
      sum z (ports r y) := by
    simp only [transport, dagger_sum, dagger_id, dagger_dagger, sum_comp, id_comp, comp_id]
    rfl
  rw [hy, cut_composition, app_cut, app_cut]

end TreeCalculus.Pinj.Lca

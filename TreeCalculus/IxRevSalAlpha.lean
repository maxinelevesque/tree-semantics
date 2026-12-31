/-
# Configuration alpha equivalence and compatible representatives

**`Configuration.Alpha`** identifies equation permutations and bijective
renamings fixing every free name (a name occurring exactly once). Twice-used
names are internal wires and may be renamed. The relation is reflexive,
symmetric and transitive. **`Step.rename`** transports both interaction and
indirection using the same permutation on all configurations and fresh rule
variants. This is the compatible-representative convention needed in [Sal18,
section 2 and Definition 3]. **`AlphaStep`** and **`AlphaStronglyUpwardConfluent`**
state reduction and Definition 2's strict diamond on alpha classes.

Not proved here. The main theorem following Propositions 4–6, or the diamonds
in Propositions 1–2, are not established. Preservation of the set of free names
by a step, needed to remove the support hypothesis in `Step.alpha_target`,
is not established in this module.
-/
import TreeCalculus.IxRevSalRename

namespace TreeCalculus.Ix.Rev.Sal

namespace Configuration

/-- The total occurrence count includes interface terms. -/
def count (c : Configuration S) (n : Nat) : Nat :=
  (c.interface.flatMap Term.names).count n + (c.equations.map (Equation.count n)).sum

/-- Free wires occur once; twice-used wire names are bound/internal. -/
def Free (c : Configuration S) (n : Nat) : Prop := c.count n = 1

/-- Rename terms throughout, retaining interface order. -/
def rename (f : Nat → Nat) (c : Configuration S) : Configuration S :=
  ⟨c.interface.map (Term.rename f), c.equations.map (Equation.rename f)⟩

theorem interface_names_rename (f : Nat → Nat) (c : Configuration S) :
    ((c.rename f).interface.flatMap Term.names) =
      (c.interface.flatMap Term.names).map f := by
  simp only [rename, List.flatMap_map, List.map_flatMap]
  exact congrArg List.flatten (List.map_congr_left (fun t _ => Term.names_rename f t))

theorem count_rename (π : NamePermutation) (c : Configuration S) (n : Nat) :
    (c.rename π.toFun).count (π.toFun n) = c.count n := by
  unfold count
  rw [interface_names_rename, π.count_map]
  congr 1
  simp only [rename, List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun e _ => Equation.count_rename π e n))

theorem wf_rename (π : NamePermutation) {c : Configuration S} (h : c.WF) :
    (c.rename π.toFun).WF := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact Term.wf_rename _ _ (h.1 u hu)
  · intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact Equation.wf_rename _ _ (h.2.1 d hd)
  · intro n
    change (c.rename π.toFun).count n ≤ 2
    rw [← π.right_inv n, count_rename]
    exact h.2.2 _

@[simp] theorem rename_id (c : Configuration S) : c.rename id = c := by
  cases c with
  | mk f es =>
    change Configuration.mk (f.map (Term.rename id)) (es.map (Equation.rename id)) = _
    have hf : f.map (Term.rename id) = f :=
      (List.map_congr_left (g := id) (fun t _ => Term.rename_id t)).trans (List.map_id f)
    have he : es.map (Equation.rename id) = es :=
      (List.map_congr_left (g := id) (fun e _ => Equation.rename_id e)).trans (List.map_id es)
    rw [hf, he]

theorem rename_comp (f g : Nat → Nat) (c : Configuration S) :
    (c.rename f).rename g = c.rename (fun n => g (f n)) := by
  unfold rename
  simp only [List.map_map]
  congr 1
  · exact List.map_congr_left (fun t _ => Term.rename_comp f g t)
  · exact List.map_congr_left (fun e _ => Equation.rename_comp f g e)

theorem Equiv.refl (c : Configuration S) : c.Equiv c := ⟨rfl, .refl _⟩
theorem Equiv.symm {c d : Configuration S} (h : c.Equiv d) : d.Equiv c :=
  ⟨h.1.symm, h.2.symm⟩
theorem Equiv.trans {c d e : Configuration S} (h : c.Equiv d) (g : d.Equiv e) :
    c.Equiv e := ⟨h.1.trans g.1, h.2.trans g.2⟩

theorem Equiv.rename {c d : Configuration S} (h : c.Equiv d) (f : Nat → Nat) :
    (c.rename f).Equiv (d.rename f) :=
  ⟨congrArg (List.map (Term.rename f)) h.1, h.2.map _⟩

theorem Equiv.count {c d : Configuration S} (h : c.Equiv d) (n : Nat) :
    c.count n = d.count n := by
  unfold Configuration.count
  rw [h.1, (h.2.map (Equation.count n)).sum_nat]

/-- Alpha equivalence fixes free names, permits renaming internal names, and
forgets the order and orientation of equations. It is not indirection. -/
def Alpha (c d : Configuration S) : Prop :=
  ∃ π : NamePermutation, (∀ n, c.Free n → π.toFun n = n) ∧
    (c.rename π.toFun).Equiv d

namespace Alpha

theorem of_equiv {c d : Configuration S} (h : c.Equiv d) : c.Alpha d := by
  refine ⟨NamePermutation.refl, fun _ _ => rfl, ?_⟩
  simpa only [NamePermutation.refl, rename_id] using h

theorem refl (c : Configuration S) : c.Alpha c := of_equiv (.refl c)

/-- Alpha equivalence preserves each free external label. -/
theorem free_iff {c d : Configuration S} (h : c.Alpha d) (n : Nat) :
    c.Free n ↔ d.Free n := by
  obtain ⟨π, hf, he⟩ := h
  constructor
  · intro hn
    have hc := count_rename π c n
    rw [hf n hn] at hc
    exact (he.count n).symm.trans (hc.trans hn)
  · intro hn
    have hm : c.Free (π.invFun n) := by
      have hc := count_rename π c (π.invFun n)
      rw [π.right_inv, he.count] at hc
      exact hc.symm.trans hn
    have heq : π.invFun n = n := (hf _ hm).symm.trans (π.right_inv n)
    exact heq ▸ hm

theorem symm {c d : Configuration S} (h : c.Alpha d) : d.Alpha c := by
  obtain ⟨π, hf, he⟩ := h
  have hα : c.Alpha d := ⟨π, hf, he⟩
  refine ⟨π.symm, ?_, ?_⟩
  · intro n hn
    have hn' := (hα.free_iff n).mpr hn
    change π.invFun n = n
    exact (congrArg π.invFun (hf n hn')).symm.trans (π.left_inv n)
  · have hh := he.symm.rename π.invFun
    rw [rename_comp] at hh
    have hi : (fun n => π.invFun (π.toFun n)) = id := funext π.left_inv
    rw [hi, rename_id] at hh
    exact hh

theorem trans {c d e : Configuration S} (h : c.Alpha d) (g : d.Alpha e) :
    c.Alpha e := by
  obtain ⟨π, hf, he⟩ := h
  obtain ⟨σ, gf, ge⟩ := g
  have hα : c.Alpha d := ⟨π, hf, he⟩
  refine ⟨π.trans σ, ?_, ?_⟩
  · intro n hn
    change σ.toFun (π.toFun n) = n
    rw [hf n hn, gf n ((hα.free_iff n).mp hn)]
  · have hh := (he.rename σ.toFun).trans ge
    rw [rename_comp] at hh
    exact hh

end Alpha
end Configuration

/-- Equation presentation changes preserve endpoint well-formedness. -/
theorem Configuration.Equiv.wf {c d : Configuration S} (h : c.Equiv d)
    (hc : c.WF) : d.WF := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.1]
    exact hc.1
  · intro e he
    exact hc.2.1 e (h.2.mem_iff.mpr he)
  · intro n
    change d.count n ≤ 2
    rw [← h.count]
    exact hc.2.2 n

/-- Interaction transports through a bijection by renaming its chosen variant. -/
theorem Interaction.rename {T : List (Rule S)} {c d : Configuration S}
    (h : Interaction T c d) (π : NamePermutation) :
    Interaction T (c.rename π.toFun) (d.rename π.toFun) := by
  obtain ⟨r, hr, s, hrs, hsw, p, rest, hpf, hc, hd, hi, he, ho⟩ := h
  refine ⟨r, hr, s.rename π.toFun, hrs.rename π, Rule.wf_rename π hsw,
    p.rename π.toFun, rest.map (Equation.rename π.toFun),
    Instance.fresh_rename π hpf, Configuration.wf_rename π hc,
    Configuration.wf_rename π hd, congrArg (List.map (Term.rename π.toFun)) hi, ?_, ?_⟩
  · simpa only [Configuration.rename, List.map_cons, Instance.rename_equation] using he.map (Equation.rename π.toFun)
  · simpa only [Configuration.rename, List.map_append, Instance.rename_contribution] using ho.map (Equation.rename π.toFun)

/-- Indirection transports including substitution in the interface. -/
theorem Indirection.rename {c d : Configuration S} (h : Indirection c d)
    (π : NamePermutation) : Indirection (c.rename π.toFun) (d.rename π.toFun) := by
  obtain ⟨x, u, rest, hxu, hx, hc, hd, he, hi, ho⟩ := h
  refine ⟨π.toFun x, u.rename π.toFun, rest.map (Equation.rename π.toFun),
    ?_, ?_, Configuration.wf_rename π hc, Configuration.wf_rename π hd, ?_, ?_, ?_⟩
  · rw [Term.names_rename]
    intro hm
    obtain ⟨n, hn, he⟩ := List.mem_map.mp hm
    exact hxu (π.injective he ▸ hn)
  · rcases hx with hx | ⟨e, he, hx⟩
    · left
      rw [Configuration.interface_names_rename]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    · right
      exact ⟨e.rename π.toFun, List.mem_map.mpr ⟨e, he, rfl⟩,
        (Equation.occurs_rename π e x).mpr hx⟩
  · simpa only [Configuration.rename, List.map_cons, Equation.rename_mk, Term.rename] using
      he.map (Equation.rename π.toFun)
  · change d.interface.map (Term.rename π.toFun) = _
    rw [hi]
    simp only [Configuration.rename, List.map_map]
    exact List.map_congr_left (fun t _ => Term.rename_subst π x u t)
  · have hh := ho.map (Equation.rename π.toFun)
    simp only [List.map_map, Function.comp_def] at hh
    have heq : (fun e => Equation.rename π.toFun (Equation.subst x u e)) =
        (fun e => Equation.subst (π.toFun x) (u.rename π.toFun) (e.rename π.toFun)) :=
      funext (Equation.rename_subst π x u)
    rw [heq] at hh
    simpa only [Configuration.rename, List.map_map, Function.comp_def] using hh

/-- Both primitive steps respect a common renaming of their representatives. -/
theorem Step.rename {T : List (Rule S)} {c d : Configuration S}
    (h : Step T c d) (π : NamePermutation) :
    Step T (c.rename π.toFun) (d.rename π.toFun) := by
  rcases h with h | h
  · exact .inl (h.rename π)
  · exact .inr (h.rename π)

/-- Renaming a target gives an alpha-equivalent target whenever the
permutation fixes its free names. No freshness premise is hidden. -/
theorem Step.alpha_target {T : List (Rule S)} {c d : Configuration S}
    (h : Step T c d) (π : NamePermutation)
    (hf : ∀ n, d.Free n → π.toFun n = n) :
    Step T (c.rename π.toFun) (d.rename π.toFun) ∧ d.Alpha (d.rename π.toFun) :=
  ⟨h.rename π, π, hf, Configuration.Equiv.refl _⟩

/-- A reduction between alpha classes, expressed without choosing a quotient
implementation. Its witnesses are actual primitive reductions. -/
def AlphaStep (T : List (Rule S)) (c d : Configuration S) : Prop :=
  ∃ c' d', c.Alpha c' ∧ Step T c' d' ∧ d'.Alpha d

/-- [Sal18, Definition 2], with equality interpreted up to bound-name renaming. -/
def AlphaStronglyUpwardConfluent (T : List (Rule S)) : Prop :=
  ∀ c₁ c₂ c : Configuration S, AlphaStep T c₁ c → AlphaStep T c₂ c →
    ∃ b, AlphaStep T b c₁ ∧ AlphaStep T b c₂

/-- Alpha-class reduction is independent of all displayed representatives. -/
theorem AlphaStep.congr {T : List (Rule S)} {c c' d d' : Configuration S}
    (hc : c.Alpha c') (hd : d.Alpha d') : AlphaStep T c d ↔ AlphaStep T c' d' := by
  constructor
  · rintro ⟨a, b, ha, hs, hb⟩
    exact ⟨a, b, hc.symm.trans ha, hs, hb.trans hd⟩
  · rintro ⟨a, b, ha, hs, hb⟩
    exact ⟨a, b, hc.trans ha, hs, hb.trans hd.symm⟩

end TreeCalculus.Ix.Rev.Sal

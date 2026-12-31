/-
# Name paths certify connected contributions

**`NamePath`** connects equations by shared wire names.
**`not_nameSplit_of_paths`** proves that a multiset in which every two
equations are connected by such paths has no nonempty name-disjoint split.
This supplies a direct certificate for the connectedness test of
[Sal18, Definition 4], including paths longer than a single shared name.

Not proved here. A converse from absence of splits to existence of paths,
or a decision procedure for rule connectedness, is not established.
-/
import TreeCalculus.IxRevSalClash

namespace TreeCalculus.Ix.Rev.Sal

/-- A path through names shared by equations. Intermediate equations must
occur in the given multiset; multiplicity is not discarded from that multiset. -/
inductive NamePath (es : List (Equation K)) : Equation K → Equation K → Prop where
  | shared {e f} (n : Nat) : Equation.Occurs n e → Equation.Occurs n f → NamePath es e f
  | trans {e f g} : NamePath es e f → f ∈ es → NamePath es f g → NamePath es e g

namespace NamePath

theorem symm {es : List (Equation K)} {e f : Equation K}
    (h : NamePath es e f) : NamePath es f e := by
  induction h with
  | shared n he hf => exact .shared n hf he
  | trans _ hm _ ih₁ ih₂ => exact .trans ih₂ hm ih₁

/-- A name-disjoint partition cannot separate endpoints of a name path. -/
theorem not_across {es a b : List (Equation K)}
    (hp : es.Perm (a ++ b))
    (hd : ∀ n, (∃ e ∈ a, Equation.Occurs n e) →
      (∃ e ∈ b, Equation.Occurs n e) → False)
    {e f : Equation K} (h : NamePath es e f) : e ∈ a → f ∈ b → False := by
  induction h with
  | shared n he hf =>
    intro hea hfb
    exact hd n ⟨_, hea, he⟩ ⟨_, hfb, hf⟩
  | trans _ hm _ ih₁ ih₂ =>
    intro hea hfb
    rcases List.mem_append.mp (hp.mem_iff.mp hm) with hma | hmb
    · exact ih₂ hma hfb
    · exact ih₁ hea hmb

end NamePath

/-- A connected support graph excludes the split of Definition 4. -/
theorem not_nameSplit_of_paths {es : List (Equation K)}
    (h : ∀ e ∈ es, ∀ f ∈ es, NamePath es e f) : ¬ NameSplit es := by
  rintro ⟨a, b, hp, ha, hb, hd⟩
  obtain ⟨e, a', he⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨f, b', hf⟩ := List.exists_cons_of_ne_nil hb
  have hea : e ∈ a := he ▸ List.mem_cons_self
  have hfb : f ∈ b := hf ▸ List.mem_cons_self
  exact (h e (hp.mem_iff.mpr (List.mem_append_left _ hea))
    f (hp.mem_iff.mpr (List.mem_append_right _ hfb))).not_across hp hd hea hfb

end TreeCalculus.Ix.Rev.Sal

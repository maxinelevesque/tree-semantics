/-
# A connected proper overlap with an indirection predecessor

**`UnaryOverlap.proper_overlap`** exhibits two fresh variants of the reversible
unary wire rule whose contributions share one equation and have distinct,
nonempty remaining parts. Both sources and the common reduct are well formed.
Both rule variants are connected (Definition 4). Thus the inference in the
proper-overlap paragraph of [Sal18, Proposition 6] from a proper overlap with
nonempty remaining parts to disconnectedness needs an additional argument
when fresh rule variants are explicit. The shared equation can join an
internal name introduced by each of the two variants.

**`UnaryOverlap.indirection_diamond`** supplies the missing predecessor in
this example: it reduces to both interaction sources by indirection. This
repairs this example, and is not a counterexample to the paper's main theorem.

Not proved here. A classification of all proper overlaps, the general repair
of Proposition 6's proof, Propositions 1–2 and 4–5, or the main equivalence
are not established. The example refutes the intermediate disconnectedness
inference for explicit fresh variants, not strong upward confluence.
-/
import TreeCalculus.IxRevSalSubst
import TreeCalculus.IxRevSalClassification

namespace TreeCalculus.Ix.Rev.Sal
namespace UnaryOverlap

/-- The same unary scheme with a different internal wire name. -/
def rule₁ : Rule unarySignature := ⟨(), (), [.name 1, .name 1]⟩
def pair₀ : Instance unaryRule := ⟨[.name 1, .name 10], rfl⟩
def pair₁ : Instance rule₁ := ⟨[.name 0, .name 11], rfl⟩

def shared : Equation unarySignature.Kind := Equation.mk (.name 1) (.name 0)
def leftRest : Equation unarySignature.Kind := Equation.mk (.name 10) (.name 0)
def rightRest : Equation unarySignature.Kind := Equation.mk (.name 11) (.name 1)

def source₀ : Configuration unarySignature := ⟨[], [pair₀.equation, rightRest]⟩
def source₁ : Configuration unarySignature := ⟨[], [pair₁.equation, leftRest]⟩
def target : Configuration unarySignature := ⟨[], [shared, leftRest, rightRest]⟩

def predecessor : Configuration unarySignature :=
  ⟨[], [Equation.mk (.agent () [.name 0]) (.agent () [.name 1]), leftRest, rightRest]⟩

private theorem wf_agent (n : Nat) :
    Term.WF unarySignature (.agent () [.name n]) :=
  (Term.wf_agent ..).mpr ⟨rfl, by
    intro t ht
    have he : t = .name n := List.mem_singleton.mp ht
    subst t
    exact Term.wf_name _ _⟩

private theorem wf_mk (t u : Term S.Kind) (ht : t.WF S) (hu : u.WF S) :
    (Equation.mk t u).WF S := ⟨ht, hu⟩

private theorem count_mk (t u : Term K) (n : Nat) :
    (Equation.mk t u).count n = t.names.count n + u.names.count n := rfl

/-- Every configuration in the overlap diagram obeys linear name use. -/
theorem wellFormed : source₀.WF ∧ source₁.WF ∧ target.WF ∧ predecessor.WF := by
  have h₀ : (pair₀.equation).WF unarySignature :=
    wf_mk _ _ (wf_agent 1) (wf_agent 10)
  have h₁ : (pair₁.equation).WF unarySignature :=
    wf_mk _ _ (wf_agent 0) (wf_agent 11)
  have hl : leftRest.WF unarySignature := wf_mk _ _ (Term.wf_name _ _) (Term.wf_name _ _)
  have hr : rightRest.WF unarySignature := wf_mk _ _ (Term.wf_name _ _) (Term.wf_name _ _)
  have he : shared.WF unarySignature := wf_mk _ _ (Term.wf_name _ _) (Term.wf_name _ _)
  have hp : (Equation.mk (.agent () [.name 0]) (.agent () [.name 1])).WF unarySignature :=
    wf_mk _ _ (wf_agent 0) (wf_agent 1)
  refine ⟨⟨by simp [source₀], ?_, ?_⟩, ⟨by simp [source₁], ?_, ?_⟩,
    ⟨by simp [target], ?_, ?_⟩, ⟨by simp [predecessor], ?_, ?_⟩⟩
  · intro e he
    simp only [source₀, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h₀
    · exact hr
  · intro n
    change 0 + (pair₀.equation.count n + (rightRest.count n + 0)) ≤ 2
    rw [Instance.equation_count]
    simp only [pair₀, rightRest, List.flatMap_cons, List.flatMap_nil, Term.names,
      List.append_nil, List.singleton_append, count_mk]
    by_cases h₁ : 1 = n <;> by_cases h₁₀ : 10 = n <;> by_cases h₁₁ : 11 = n <;>
      simp [h₁, h₁₀, h₁₁] <;> omega
  · intro e he
    simp only [source₁, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact h₁
    · exact hl
  · intro n
    change 0 + (pair₁.equation.count n + (leftRest.count n + 0)) ≤ 2
    rw [Instance.equation_count]
    simp only [pair₁, leftRest, List.flatMap_cons, List.flatMap_nil, Term.names,
      List.append_nil, List.singleton_append, count_mk]
    by_cases h₀ : 0 = n <;> by_cases h₁₀ : 10 = n <;> by_cases h₁₁ : 11 = n <;>
      simp [h₀, h₁₀, h₁₁] <;> omega
  · intro e heq
    simp only [target, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl | rfl
    · exact he
    · exact hl
    · exact hr
  · intro n
    change 0 + (shared.count n + (leftRest.count n + (rightRest.count n + 0))) ≤ 2
    simp only [shared, leftRest, rightRest, count_mk, Term.names]
    by_cases h₀ : 0 = n <;> by_cases h₁ : 1 = n <;>
      by_cases h₁₀ : 10 = n <;> by_cases h₁₁ : 11 = n <;>
      simp [h₀, h₁, h₁₀, h₁₁] <;> omega
  · intro e heq
    simp only [predecessor, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl | rfl
    · exact hp
    · exact hl
    · exact hr
  · intro n
    change 0 + ((Equation.mk (.agent () [.name 0]) (.agent () [.name 1])).count n +
      (leftRest.count n + (rightRest.count n + 0))) ≤ 2
    simp only [leftRest, rightRest, count_mk, Term.names_agent, Term.names,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h₀ : 0 = n <;> by_cases h₁ : 1 = n <;>
      by_cases h₁₀ : 10 = n <;> by_cases h₁₁ : 11 = n <;>
      simp [h₀, h₁, h₁₀, h₁₁] <;> omega

private theorem variant : unaryRule.Renaming rule₁ := by
  refine ⟨fun n => n + 1, fun x y h => by change x + 1 = y + 1 at h; omega, rfl, rfl, ?_⟩
  simp [unaryRule, rule₁, Term.rename]

private theorem identityVariant : unaryRule.Renaming unaryRule := by
  refine ⟨id, fun _ _ h => h, rfl, rfl, ?_⟩
  have hi : Term.rename (K := unarySignature.Kind) id = id := funext Term.rename_id
  rw [hi, List.map_id]

private theorem rule₁_wf : rule₁.WF := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    have ht' : t = .name 1 := by simpa only [rule₁, List.mem_cons, List.not_mem_nil, or_false, or_self] using ht
    exact ht' ▸ Term.wf_name _ _
  · intro n
    rw [show rule₁.names = [1, 1] by simp [Rule.names, rule₁, Term.names]]
    by_cases hn : n = 1
    · subst n; exact .inr (by decide)
    · exact .inl (by simp [Ne.symm hn])

/-- The overlapping contributions come from fresh, connected variants of a
reversible rule; their proper overlap therefore does not imply disconnection. -/
theorem proper_overlap :
    Reversible [unaryRule] ∧ unaryRule.Connected ∧ rule₁.Connected ∧
    pair₀.Fresh ∧ pair₁.Fresh ∧
    pair₀.contribution = [shared, leftRest] ∧
    pair₁.contribution = [shared, rightRest] ∧
    shared ≠ leftRest ∧ shared ≠ rightRest ∧ leftRest ≠ rightRest := by
  refine ⟨unary_reversible, unary_connected, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, _, _, hs⟩
    apply not_nameSplit_of_common_name 1 ?_ hs
    intro e he
    have hl : p.args.length = 2 := p.length_eq
    obtain ⟨a, b, hab⟩ : ∃ a b, p.args = [a, b] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two p.args hl⟩
    simp only [Instance.contribution, rule₁, hab, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [Term.names]
  · simp [Instance.Fresh, pair₀, Rule.names, unaryRule, Term.names]
  · simp [Instance.Fresh, pair₁, Rule.names, rule₁, Term.names]
  · simp [Instance.contribution, pair₀, unaryRule, shared, leftRest]
  · simp only [Instance.contribution, pair₁, rule₁, List.zipWith_cons_cons,
      List.zipWith_nil_left, shared, rightRest]
    rw [Equation.mk_comm (.name 0) (.name 1)]
  · intro h
    have he := (Equation.mk_eq_iff ..).mp h
    cases he with
    | inl h => cases h.1
    | inr h => cases h.1
  · intro h
    have he := (Equation.mk_eq_iff ..).mp h
    cases he with
    | inl h => cases h.1
    | inr h => cases h.2
  · intro h
    have he := (Equation.mk_eq_iff ..).mp h
    cases he with
    | inl h => cases h.1
    | inr h => cases h.1

/-- The displayed proper overlap is realized by actual interaction steps. -/
theorem interactions : Interaction [unaryRule] source₀ target ∧
    Interaction [unaryRule] source₁ target := by
  refine ⟨?_, ?_⟩
  · refine ⟨unaryRule, by simp, unaryRule, identityVariant, unary_wf, pair₀,
      [rightRest], proper_overlap.2.2.2.1, wellFormed.1, wellFormed.2.2.1,
      rfl, .refl _, ?_⟩
    rw [proper_overlap.2.2.2.2.2.1]
    exact .refl _
  · refine ⟨unaryRule, by simp, rule₁, variant, rule₁_wf, pair₁,
      [leftRest], proper_overlap.2.2.2.2.1, wellFormed.2.1, wellFormed.2.2.1,
      rfl, .refl _, ?_⟩
    rw [proper_overlap.2.2.2.2.2.2.1]
    exact List.Perm.cons _ (List.Perm.swap _ _ [])

/-- The two sources remain different after alpha conversion: their active
pairs touch different fixed free labels (`10` and `11`). -/
theorem sources_not_alpha : ¬ source₀.Alpha source₁ := by
  rintro ⟨π, hf, he⟩
  have hfree : source₀.Free 10 := by
    change 0 + (pair₀.equation.count 10 + (rightRest.count 10 + 0)) = 1
    rw [Instance.equation_count]
    simp [pair₀, rightRest, count_mk, Term.names]
  have hfix : π.toFun 10 = 10 := hf 10 hfree
  have hm : pair₀.equation.rename π.toFun ∈ source₁.equations :=
    he.2.mem_iff.mp (List.mem_map.mpr
      ⟨pair₀.equation, List.mem_cons_self, rfl⟩)
  have hep : pair₀.equation.rename π.toFun =
      Equation.mk (.agent () [.name (π.toFun 1)]) (.agent () [.name 10]) := by
    simp [Instance.equation, pair₀, unaryRule, unarySignature, Term.rename, hfix]
  have heq : pair₁.equation =
      Equation.mk (.agent () [.name 0]) (.agent () [.name 11]) := by
    simp [Instance.equation, pair₁, rule₁, unarySignature]
  have hm' : pair₀.equation.rename π.toFun = pair₁.equation ∨
      pair₀.equation.rename π.toFun = leftRest := by
    simpa only [source₁, List.mem_cons, List.not_mem_nil, or_false] using hm
  rcases hm' with hm | hm
  · rw [hep, heq] at hm
    change (Equation.mk (K := Unit) (.agent () [.name (π.toFun 1)])
      (.agent () [.name 10])) = Equation.mk (.agent () [.name 0]) (.agent () [.name 11]) at hm
    rcases (Equation.mk_eq_iff ..).mp hm with ⟨_, hh⟩ | ⟨_, hh⟩ <;> cases hh
  · rw [hep] at hm
    change (Equation.mk (K := Unit) (.agent () [.name (π.toFun 1)])
      (.agent () [.name 10])) = Equation.mk (.name 10) (.name 0) at hm
    rcases (Equation.mk_eq_iff ..).mp hm with ⟨hh, _⟩ | ⟨hh, _⟩ <;> cases hh

/-- The common predecessor uses indirection on both sides. This is a
repaired diamond for the explicit-variant overlap, not a failure of confluence. -/
theorem indirection_diamond :
    Indirection predecessor source₀ ∧ Indirection predecessor source₁ := by
  have hw := wellFormed
  constructor
  · refine ⟨0, .name 10,
      [Equation.mk (.agent () [.name 0]) (.agent () [.name 1]), rightRest],
      by simp [Term.names], ?_, hw.2.2.2, hw.1, ?_, rfl, ?_⟩
    · right
      refine ⟨_, List.mem_cons_self, ?_⟩
      apply (Equation.occurs_mk ..).mpr
      left
      change 0 ∈ (Term.agent (K := Unit) () [.name 0]).names
      rw [Term.names_agent]
      simp [Term.names]
    · change [_, leftRest, rightRest].Perm (Equation.mk (.name 0) (.name 10) :: _)
      rw [show Equation.mk (.name 0) (.name 10) = leftRest from Equation.mk_comm ..]
      exact List.Perm.swap _ _ _
    · change List.Perm (α := Equation Unit)
        [Equation.mk (.agent () [.name 1]) (.agent () [.name 10]), Equation.mk (.name 11) (.name 1)]
        [Equation.subst 0 (.name 10) (Equation.mk (.agent () [.name 0]) (.agent () [.name 1])),
          Equation.subst 0 (.name 10) (Equation.mk (.name 11) (.name 1))]
      have hc : Equation.mk (K := Unit) (.agent () [.name 1]) (.agent () [.name 10]) =
          Equation.mk (.agent () [.name 10]) (.agent () [.name 1]) := Equation.mk_comm ..
      simpa [Term.subst] using
        (List.Perm.of_eq (congrArg (fun e => [e, Equation.mk (.name 11) (.name 1)]) hc))
  · refine ⟨1, .name 11,
      [Equation.mk (.agent () [.name 0]) (.agent () [.name 1]), leftRest],
      by simp [Term.names], ?_, hw.2.2.2, hw.2.1, ?_, rfl, ?_⟩
    · right
      refine ⟨_, List.mem_cons_self, ?_⟩
      apply (Equation.occurs_mk ..).mpr
      right
      change 1 ∈ (Term.agent (K := Unit) () [.name 1]).names
      rw [Term.names_agent]
      simp [Term.names]
    · change [_, leftRest, rightRest].Perm (Equation.mk (.name 1) (.name 11) :: _)
      rw [show Equation.mk (.name 1) (.name 11) = rightRest from Equation.mk_comm ..]
      exact List.perm_middle (l₁ := [_, _]) (l₂ := [])
    · change List.Perm (α := Equation Unit)
        [Equation.mk (.agent () [.name 0]) (.agent () [.name 11]), Equation.mk (.name 10) (.name 0)]
        [Equation.subst 1 (.name 11) (Equation.mk (.agent () [.name 0]) (.agent () [.name 1])),
          Equation.subst 1 (.name 11) (Equation.mk (.name 10) (.name 0))]
      simp [Term.subst]

end UnaryOverlap
end TreeCalculus.Ix.Rev.Sal

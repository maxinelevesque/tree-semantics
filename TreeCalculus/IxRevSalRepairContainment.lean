/-
# A containment peak for the strict textual reading of Proposition 6

This constructs a peak for [Sal18, Proposition 6], A. Salikhmetov,
arXiv:1806.07275v4, https://arxiv.org/html/1806.07275v4 . The scope is
Definition 2 read literally over the textual calculus: each interaction
and each indirection, including interface substitution, is one step.
Equations are symmetric, as in E. Jiresch, "Extending the Interaction Nets
Calculus by Generic Rules", LINEARITY 2012, EPTCS 101, §2.2,
arXiv:1211.4102. This premise is explicit; [Sal18] does not specify orientation.

The table contains `a[e] ⋈ b[]` and `k[x] ⋈ k[x]`.
**`Repair.Containment.reversible`** proves both literal Definition 5 clauses;
**`table_wf`** checks every rule. **`interactions`** constructs reductions
from `⟨1 | a(0)=b, 1=0⟩` and `⟨1 | k(e)=k(1)⟩` to
`⟨1 | 0=e, 1=0⟩`. The first contribution is strictly contained in the
second. **`wellFormed`** and **`fresh`** check endpoints and scheme freshness.
The companion obstruction module excludes a strict common predecessor.
`IxRevSalRepairContainmentPlus` proves that this same peak closes under
`→+` (one interaction followed by indirections), via
`⟨1 | a(2)=b, k(2)=k(1)⟩`. Thus the displayed obstruction is specific
to the strict textual reading; the peak closes when indirection is invisible.

Not proved here. This module alone constructs a peak. Whether Proposition 6
holds for nets or under `→+` remains open in this development; no failure
of arbitrary-length upward confluence is claimed. The case-2 inference
gap in the paper's proof remains even though this peak closes under `→+`.
-/
import TreeCalculus.IxRevSalRepairWire

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Containment

inductive Kind where
  | a | k | b | e
  deriving DecidableEq

def signature : Signature where
  Kind := Kind
  arity
    | .a | .k => 1
    | .b | .e => 0
  kindDecEq := inferInstance

def ground : Term signature.Kind := .agent .e []
/-- A ground-agent output, with one contributed equation and no internal name. -/
def groundRule : Rule signature := ⟨.a, .b, [ground]⟩
/-- The symmetric self-unary wire scheme. -/
def wireRule : Rule signature := ⟨.k, .k, [.name 0, .name 0]⟩
/-- The two-rule partial interaction system used in the containment example. -/
def table : List (Rule signature) := [groundRule, wireRule]

def pair₀ : Instance groundRule := ⟨[.name 0], rfl⟩
def pair₁ : Instance wireRule := ⟨[ground, .name 1], rfl⟩
def shared : Equation signature.Kind := Equation.mk (.name 0) ground
def extra : Equation signature.Kind := Equation.mk (.name 1) (.name 0)

/-- The ground-rule source, retaining the wire contribution's exclusive equation. -/
def source₀ : Configuration signature := ⟨[.name 1], [pair₀.equation, extra]⟩
/-- The wire-rule source, with no equation outside its active pair. -/
def source₁ : Configuration signature := ⟨[.name 1], [pair₁.equation]⟩
/-- The strictly contained ground contribution and the complete wire contribution. -/
def target : Configuration signature := ⟨[.name 1], [shared, extra]⟩

theorem ground_names : ground.names = [] := by
  change (Term.agent (K := Kind) .e []).names = []
  rw [Term.names_agent]
  rfl

private theorem containment_ground_wf : ground.WF signature :=
  (Term.wf_agent ..).mpr ⟨rfl, by simp⟩

private theorem containment_unary_wf (sym : Kind) (hk : signature.arity sym = 1)
    (u : Term signature.Kind) (hu : u.WF signature) :
    (Term.agent sym [u]).WF signature :=
  (Term.wf_agent ..).mpr ⟨hk.symm, by
    intro t ht
    exact (List.mem_singleton.mp ht) ▸ hu⟩

theorem groundRule_wf : groundRule.WF := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    exact (List.mem_singleton.mp ht) ▸ containment_ground_wf
  · intro n
    left
    have hn : groundRule.names = [] := by
      simp only [Rule.names, groundRule, List.flatMap_cons, List.flatMap_nil,
        ground_names, List.append_nil]
    rw [hn]
    rfl

theorem wireRule_wf : wireRule.WF := Wire.rule_wf (S := signature) .k rfl 0

/-- Singleton contributions cannot have the nonempty split of Definition 4. -/
theorem groundRule_connected : groundRule.Connected := by
  rintro ⟨p, _, _, a, b, hp, ha, hb, _⟩
  have hl := hp.length_eq
  rw [p.contribution_length groundRule_wf.1, List.length_append] at hl
  have hla := List.length_pos_iff.mpr ha
  have hlb := List.length_pos_iff.mpr hb
  change 1 = a.length + b.length at hl
  omega

theorem wireRule_connected : wireRule.Connected := by
  rintro ⟨p, _, _, hs⟩
  obtain ⟨a, b, hp⟩ : ∃ a b, p.args = [a, b] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two p.args p.length_eq⟩
  apply not_nameSplit_of_common_name 0 ?_ hs
  intro e he
  simp only [Instance.contribution, wireRule, hp, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [Term.names]

private theorem containment_pair_perm {a b c d : A} (h : List.Perm [a, b] [c, d]) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      h.mem_iff.mp (List.mem_cons_self : a ∈ [a, b])
  rcases ha with ha | ha
  · subst c
    exact .inl ⟨rfl, List.singleton_perm_singleton.mp h.cons_inv⟩
  · subst d
    exact .inr ⟨rfl, List.singleton_perm_singleton.mp
      (h.trans (List.Perm.swap a c [])).cons_inv⟩

theorem groundRule_no_clash (p q : Instance groundRule) (h : Clash p q) :
    p.equation = q.equation := by
  obtain ⟨a, hp⟩ := List.length_eq_one_iff.mp p.length_eq
  obtain ⟨b, hq⟩ := List.length_eq_one_iff.mp q.length_eq
  have he : Equation.mk a ground = Equation.mk b ground := by
    apply List.singleton_perm_singleton.mp
    simpa only [Instance.contribution, groundRule, hp, hq, List.zipWith_cons_cons,
      List.zipWith_nil_left] using h.1
  have hab := Equation.mk_right_injective he
  simp [Instance.equation, groundRule, signature, hp, hq, hab]

theorem wireRule_no_clash (p q : Instance wireRule) (h : Clash p q) :
    p.equation = q.equation := by
  obtain ⟨a, b, hp⟩ : ∃ a b, p.args = [a, b] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two p.args p.length_eq⟩
  obtain ⟨c, d, hq⟩ : ∃ c d, q.args = [c, d] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two q.args q.length_eq⟩
  have he : List.Perm [Equation.mk a (.name 0), Equation.mk b (.name 0)]
      [Equation.mk c (.name 0), Equation.mk d (.name 0)] := by
    simpa only [Instance.contribution, wireRule, hp, hq, List.zipWith_cons_cons,
      List.zipWith_nil_left] using h.1
  rcases containment_pair_perm he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' := Equation.mk_right_injective ha
    have hb' := Equation.mk_right_injective hb
    simp [Instance.equation, wireRule, signature, hp, hq, ha', hb']
  · have ha' := Equation.mk_right_injective ha
    have hb' := Equation.mk_right_injective hb
    unfold Instance.equation
    rw [hp, hq, ha', hb']
    exact Equation.mk_comm ..

/-- Cross-clashes are excluded by contribution lengths one and two. -/
theorem reversible : Reversible table := by
  constructor
  · intro r hr s hs p q _ _ hc
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact groundRule_no_clash p q hc
    · have ha := (hc.arities groundRule_wf.1 wireRule_wf.1).1
      change 1 = 2 at ha
      omega
    · have ha := (hc.arities wireRule_wf.1 groundRule_wf.1).1
      change 2 = 1 at ha
      omega
    · exact wireRule_no_clash p q hc
  · intro r hr
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact groundRule_connected
    · exact wireRule_connected

theorem table_wf : ∀ r ∈ table, r.WF := by
  intro r hr
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact groundRule_wf
  · exact wireRule_wf

theorem identity_variant (r : Rule S) : r.Renaming r := by
  refine ⟨id, fun _ _ h => h, rfl, rfl, ?_⟩
  have hi : Term.rename (K := S.Kind) id = id := funext Term.rename_id
  rw [hi, List.map_id]

theorem fresh : pair₀.Fresh ∧ pair₁.Fresh := by
  constructor <;> simp [Instance.Fresh, pair₀, pair₁, groundRule, wireRule,
    Rule.names, ground_names, Term.names]

theorem contributions : pair₀.contribution = [shared] ∧
    pair₁.contribution = [shared, extra] := by
  constructor
  · rfl
  · change [Equation.mk ground (.name 0), extra] = [shared, extra]
    rw [Equation.mk_comm ground (.name 0)]
    rfl

private theorem containment_count_mk (u v : Term K) (n : Nat) :
    (Equation.mk u v).count n = u.names.count n + v.names.count n := rfl

/-- The interface and every equation obey the signature and linear name bound. -/
theorem wellFormed : source₀.WF ∧ source₁.WF ∧ target.WF := by
  have hb : (Term.agent (K := signature.Kind) .b []).WF signature :=
    (Term.wf_agent signature .b []).mpr ⟨rfl, by intro t ht; cases ht⟩
  have hp₀ : pair₀.equation.WF signature :=
    ⟨containment_unary_wf .a rfl _ (Term.wf_name _ _), hb⟩
  have hp₁ : pair₁.equation.WF signature :=
    ⟨containment_unary_wf .k rfl _ containment_ground_wf,
      containment_unary_wf .k rfl _ (Term.wf_name _ _)⟩
  have he : extra.WF signature := ⟨Term.wf_name _ _, Term.wf_name _ _⟩
  have hs : shared.WF signature := ⟨Term.wf_name _ _, containment_ground_wf⟩
  have hf : ∀ t ∈ ([Term.name 1] : List (Term signature.Kind)), t.WF signature := by
    intro t ht
    exact (List.mem_singleton.mp ht) ▸ Term.wf_name _ _
  refine ⟨⟨hf, ?_, ?_⟩, ⟨hf, ?_, ?_⟩, ⟨hf, ?_, ?_⟩⟩
  · intro e hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hp₀
    · exact (List.mem_singleton.mp hm) ▸ he
  · intro n
    change ([Term.name 1].flatMap Term.names).count n +
      (pair₀.equation.count n + (extra.count n + 0)) ≤ 2
    rw [Instance.equation_count]
    simp only [pair₀, extra, List.flatMap_cons, List.flatMap_nil, Term.names,
      List.append_nil, containment_count_mk]
    by_cases h₀ : 0 = n <;> by_cases h₁ : 1 = n <;> simp [h₀, h₁] <;> omega
  · intro e hm
    exact (List.mem_singleton.mp hm) ▸ hp₁
  · intro n
    change ([Term.name 1].flatMap Term.names).count n +
      (pair₁.equation.count n + 0) ≤ 2
    rw [Instance.equation_count]
    simp only [pair₁, List.flatMap_cons, List.flatMap_nil, ground_names, Term.names,
      List.nil_append, List.append_nil]
    by_cases h₁ : 1 = n <;> simp [h₁] <;> omega
  · intro e hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hs
    · exact (List.mem_singleton.mp hm) ▸ he
  · intro n
    change ([Term.name 1].flatMap Term.names).count n +
      (shared.count n + (extra.count n + 0)) ≤ 2
    simp only [shared, extra, containment_count_mk, ground_names, Term.names,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h₀ : 0 = n <;> by_cases h₁ : 1 = n <;> simp [h₀, h₁] <;> omega

/-- The containment peak consists of two genuine fresh interaction reductions. -/
theorem interactions : Interaction table source₀ target ∧ Interaction table source₁ target := by
  constructor
  · refine ⟨groundRule, by simp [table], groundRule, identity_variant _,
      groundRule_wf, pair₀, [extra], fresh.1, wellFormed.1, wellFormed.2.2,
      rfl, .refl _, ?_⟩
    rw [contributions.1]
    exact .refl _
  · refine ⟨wireRule, by simp [table], wireRule, identity_variant _,
      wireRule_wf, pair₁, [], fresh.2, wellFormed.2.1, wellFormed.2.2,
      rfl, .refl _, ?_⟩
    rw [contributions.2]
    exact .refl _

end Repair.Containment
end TreeCalculus.Ix.Rev.Sal

/-
# A compound peak with an explicit fixed-free-name convention

This constructs a compound peak for [Sal18, Proposition 6], A. Salikhmetov,
arXiv:1806.07275v4, https://arxiv.org/html/1806.07275v4 . Its strict
obstruction uses Definition 2 read literally over the textual calculus,
with indirection as a step, and W3's alpha convention fixing every name
occurring once. In this example those free labels are `10` and `11`.
Equations are symmetric, as in E. Jiresch, "Extending the Interaction Nets
Calculus by Generic Rules", LINEARITY 2012, EPTCS 101, §2.2,
arXiv:1211.4102. [Sal18] does not specify equation orientation.

The sole rule is `a[f(x)] ⋈ a[f(x)]`.
**`Repair.Compound.reversible`** proves both literal Definition 5 clauses;
**`rule_wf`** checks arities and twice-used internal names.
**`interactions`** gives two fresh interactions with a common linear target,
shared equation `f(1)=f(0)`, and nonempty exclusive remainders.
**`shared_crossed`** records the crossed overlap of compound patterns.
The strict obstruction is proved in `IxRevSalRepairCounterexample`.
`IxRevSalRepairCompoundPlus` checks that `(0 1)(10 11)` maps source 0
to source 1 and that the peak closes when free labels may be renamed.
It also proves closure under `→+`, with the free labels fixed.
`IxRevSalRepairContainmentPlus` proves the containment peak's `→+` closure.

Not proved here. No convention-independent compound counterexample is
claimed. Whether Proposition 6 holds for nets or under `→+` remains open
in this development. A general aligned-overlap classification and a
sufficient replacement criterion are not proved. The case-2 inference
gap in the paper's proof remains.
-/
import TreeCalculus.IxRevSalRepairOverlap

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Compound

/-- Two different unary symbols; only the `a` self-pair has a rule. -/
inductive Kind where
  | a | f
  deriving DecidableEq

def signature : Signature := ⟨Kind, fun _ => 1, inferInstance⟩

/-- The compound pattern has one occurrence of its internal name. -/
def bud (x : Nat) : Term signature.Kind := .agent .f [.name x]

/-- A connected, symmetric unary scheme with a compound right-hand side. -/
def rule (x : Nat) : Rule signature := ⟨.a, .a, [bud x, bud x]⟩

def active (u v : Term signature.Kind) : Equation signature.Kind :=
  Equation.mk (.agent .a [u]) (.agent .a [v])

def pair₀ : Instance (rule 0) := ⟨[bud 1, .name 10], rfl⟩
def pair₁ : Instance (rule 1) := ⟨[bud 0, .name 11], rfl⟩

def shared : Equation signature.Kind := Equation.mk (bud 1) (bud 0)
def leftRest : Equation signature.Kind := Equation.mk (.name 10) (bud 0)
def rightRest : Equation signature.Kind := Equation.mk (.name 11) (bud 1)

def source₀ : Configuration signature := ⟨[], [pair₀.equation, rightRest]⟩
def source₁ : Configuration signature := ⟨[], [pair₁.equation, leftRest]⟩
def target : Configuration signature := ⟨[], [shared, leftRest, rightRest]⟩

theorem bud_names (x : Nat) : (bud x).names = [x] := by
  change (Term.agent (K := Kind) .f [.name x]).names = [x]
  rw [Term.names_agent]
  simp only [List.flatMap_cons, List.flatMap_nil, Term.names, List.append_nil]

private theorem compound_unary_wf (k : Kind) (u : Term signature.Kind)
    (hu : u.WF signature) : (Term.agent k [u]).WF signature :=
  (Term.wf_agent ..).mpr ⟨rfl, by
    intro t ht
    exact (List.mem_singleton.mp ht) ▸ hu⟩

theorem rule_wf (x : Nat) : (rule x).WF := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    have ht' : t = bud x := by
      simpa only [rule, List.mem_cons, List.not_mem_nil, or_false, or_self] using ht
    subst t
    exact compound_unary_wf .f _ (Term.wf_name _ _)
  · intro n
    have hn : (rule x).names = [x, x] := by
      simp [rule, Rule.names, bud_names]
    rw [hn]
    by_cases he : x = n
    · subst n
      exact .inr (by simp)
    · exact .inl (by simp [he])

private theorem compound_args {x : Nat} (p : Instance (rule x)) :
    ∃ u v, p.args = [u, v] :=
  ⟨_, _, List.eq_getElem_of_length_eq_two p.args p.length_eq⟩

private theorem compound_pair_perm {a b c d : A} (h : List.Perm [a, b] [c, d]) :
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

/-- Fixing the common compound pattern makes the two actual terms recoverable
up to exchanging the identical interacting agents. Freshness is unnecessary. -/
theorem no_clash (x : Nat) (p q : Instance (rule x)) (h : Clash p q) :
    p.equation = q.equation := by
  obtain ⟨a, b, hp⟩ := compound_args p
  obtain ⟨c, d, hq⟩ := compound_args q
  have he : List.Perm [Equation.mk a (bud x), Equation.mk b (bud x)]
      [Equation.mk c (bud x), Equation.mk d (bud x)] := by
    simpa only [Instance.contribution, rule, hp, hq, List.zipWith_cons_cons,
      List.zipWith_nil_left] using h.1
  rcases compound_pair_perm he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' := Equation.mk_right_injective ha
    have hb' := Equation.mk_right_injective hb
    simp [Instance.equation, rule, signature, hp, hq, ha', hb']
  · have ha' := Equation.mk_right_injective ha
    have hb' := Equation.mk_right_injective hb
    unfold Instance.equation
    rw [hp, hq, ha', hb']
    exact Equation.mk_comm ..

/-- Both contribution equations contain the introduced name, hence cannot
split into nonempty parts with disjoint name supports. -/
theorem connected (x : Nat) : (rule x).Connected := by
  rintro ⟨p, _, _, hs⟩
  obtain ⟨a, b, hp⟩ := compound_args p
  apply not_nameSplit_of_common_name x ?_ hs
  intro e he
  simp only [Instance.contribution, rule, hp, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [bud_names]

/-- The singleton table satisfies Salikhmetov's literal Definition 5. -/
theorem reversible : Reversible [rule 0] := by
  constructor
  · intro r hr s hs p q _ _ hc
    have hr' : r = rule 0 := List.mem_singleton.mp hr
    have hs' : s = rule 0 := List.mem_singleton.mp hs
    subst r
    subst s
    exact no_clash 0 p q hc
  · intro r hr
    exact (List.mem_singleton.mp hr) ▸ connected 0

/-- All displayed variants are injective renamings of the table's scheme. -/
theorem variant (x : Nat) : (rule 0).Renaming (rule x) := by
  refine ⟨fun n => n + x, fun a b h => by change a + x = b + x at h; omega,
    rfl, rfl, ?_⟩
  have hb : Term.rename (fun n => n + x) (bud 0) = bud x := by
    change Term.rename (fun n => n + x) (.agent Kind.f [.name 0]) = _
    rw [Term.rename]
    change Term.agent Kind.f [Term.rename (fun n => n + x) (.name 0)] = bud x
    rw [Term.rename, Nat.zero_add]
    rfl
  change [bud x, bud x] = [Term.rename (fun n => n + x) (bud 0),
    Term.rename (fun n => n + x) (bud 0)]
  rw [hb]

theorem fresh : pair₀.Fresh ∧ pair₁.Fresh := by
  constructor <;> simp [Instance.Fresh, pair₀, pair₁, rule, Rule.names,
    bud_names, Term.names]

theorem contributions : pair₀.contribution = [shared, leftRest] ∧
    pair₁.contribution = [shared, rightRest] := by
  constructor
  · rfl
  · change [Equation.mk (bud 0) (bud 1), rightRest] = [shared, rightRest]
    rw [Equation.mk_comm (bud 0) (bud 1)]
    rfl

/-- This is a crossed overlap of whole compound patterns, not a wire overlap. -/
theorem shared_crossed : Overlap.Crossed pair₀ pair₁ shared := by
  refine ⟨bud 0, bud 1, by simp [rule], by simp [rule],
    by simp [pair₀], by simp [pair₁], ?_⟩
  exact Equation.mk_comm ..

private theorem compound_count_mk (u v : Term K) (n : Nat) :
    (Equation.mk u v).count n = u.names.count n + v.names.count n := rfl

/-- Both interaction sources and the common target satisfy the full arity
and linear-name invariants. Labels `10` and `11` are external. -/
theorem wellFormed : source₀.WF ∧ source₁.WF ∧ target.WF := by
  have hf (x : Nat) : (bud x).WF signature :=
    compound_unary_wf .f _ (Term.wf_name _ _)
  have hp₀ : pair₀.equation.WF signature :=
    ⟨compound_unary_wf .a _ (hf 1), compound_unary_wf .a _ (Term.wf_name _ _)⟩
  have hp₁ : pair₁.equation.WF signature :=
    ⟨compound_unary_wf .a _ (hf 0), compound_unary_wf .a _ (Term.wf_name _ _)⟩
  have hl : leftRest.WF signature := ⟨Term.wf_name _ _, hf 0⟩
  have hr : rightRest.WF signature := ⟨Term.wf_name _ _, hf 1⟩
  have hs : shared.WF signature := ⟨hf 1, hf 0⟩
  refine ⟨⟨by simp [source₀], ?_, ?_⟩, ⟨by simp [source₁], ?_, ?_⟩,
    ⟨by simp [target], ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hp₀
    · exact (List.mem_singleton.mp he) ▸ hr
  · intro n
    change 0 + (pair₀.equation.count n + (rightRest.count n + 0)) ≤ 2
    rw [Instance.equation_count]
    simp only [pair₀, rightRest, List.flatMap_cons, List.flatMap_nil, bud_names,
      Term.names, List.append_nil, List.singleton_append, compound_count_mk]
    by_cases h₁ : 1 = n <;> by_cases h₁₀ : 10 = n <;> by_cases h₁₁ : 11 = n <;>
      simp [h₁, h₁₀, h₁₁] <;> omega
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hp₁
    · exact (List.mem_singleton.mp he) ▸ hl
  · intro n
    change 0 + (pair₁.equation.count n + (leftRest.count n + 0)) ≤ 2
    rw [Instance.equation_count]
    simp only [pair₁, leftRest, List.flatMap_cons, List.flatMap_nil, bud_names,
      Term.names, List.append_nil, List.singleton_append, compound_count_mk]
    by_cases h₀ : 0 = n <;> by_cases h₁₀ : 10 = n <;> by_cases h₁₁ : 11 = n <;>
      simp [h₀, h₁₀, h₁₁] <;> omega
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hs
    · rcases List.mem_cons.mp he with rfl | he
      · exact hl
      · exact (List.mem_singleton.mp he) ▸ hr
  · intro n
    change 0 + (shared.count n + (leftRest.count n + (rightRest.count n + 0))) ≤ 2
    simp only [shared, leftRest, rightRest, compound_count_mk, bud_names, Term.names]
    by_cases h₀ : 0 = n <;> by_cases h₁ : 1 = n <;>
      by_cases h₁₀ : 10 = n <;> by_cases h₁₁ : 11 = n <;>
      simp [h₀, h₁, h₁₀, h₁₁] <;> omega

/-- Two fresh instances of the same reversible rule yield the common target. -/
theorem interactions : Interaction [rule 0] source₀ target ∧
    Interaction [rule 0] source₁ target := by
  constructor
  · refine ⟨rule 0, by simp, rule 0, variant 0, rule_wf 0, pair₀,
      [rightRest], fresh.1, wellFormed.1, wellFormed.2.2, rfl, .refl _, ?_⟩
    rw [contributions.1]
    exact .refl _
  · refine ⟨rule 0, by simp, rule 1, variant 1, rule_wf 1, pair₁,
      [leftRest], fresh.2, wellFormed.2.1, wellFormed.2.2, rfl, .refl _, ?_⟩
    rw [contributions.2]
    exact List.Perm.cons _ (List.Perm.swap _ _ [])

end Repair.Compound
end TreeCalculus.Ix.Rev.Sal

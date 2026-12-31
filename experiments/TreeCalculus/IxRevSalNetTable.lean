/-
# A two-rule literal reversible table with nested patterns

**`Overlap.table`** contains `a[f(e)] ⋈ b[]` and `k[f(x)] ⋈ l[x]`.
The kinds `a,k,l,f` are unary and `b,e` nullary. **`reversible`** checks
W3's literal Definitions 3--5 of [Sal18], arXiv:1806.07275v4: every rule
is connected and no two distinct active equations have equal whole
nonempty contributions. **`table_wf`** and **`deterministic`** check the
ordinary arity, internal-name, and unordered-kind-pair conditions.
`reversible_at` holds for every chosen internal name, and the self-clash
proof does not require freshness or linearity of actual arguments.

Different total arities prevent a whole-contribution clash. Both rules
produce `f`, but the first additionally produces `e`, which the second
can meet in its context. Thus this table tests literal contribution
equality, not a stronger ban on overlapping graphical RHS occurrences.
All rule patterns are ordinary output terms, not nested LHS matching.

Not proved here. Equivalence of literal reversibility with graphical
no-overlap, or a general confluence property, is not asserted. The peak
and its quotient obstruction are supplied by companion modules.
-/
import TreeCalculus.IxRevSalNetSupport

namespace TreeCalculus.Ix.Rev.Sal.Net.Overlap

inductive Kind where
  | a | b | k | l | f | e
  deriving DecidableEq

def signature : Signature where
  Kind := Kind
  arity
    | .a | .k | .l | .f => 1
    | .b | .e => 0
  kindDecEq := inferInstance

def ground : Term signature.Kind := .agent .e []
def sprout (u : Term signature.Kind) : Term signature.Kind := .agent .f [u]

/-- A unary/nullary pair produces an `f` attached to an `e`. -/
def capRule : Rule signature := ⟨.a, .b, [sprout ground]⟩

/-- A pair of different unary agents produces one `f` with two boundary wires. -/
def stemRule (x : Nat) : Rule signature := ⟨.k, .l, [sprout (.name x), .name x]⟩

/-- Different total arities, with an overlapping produced `f` cell. -/
def table : List (Rule signature) := [capRule, stemRule 0]

theorem ground_names : ground.names = [] := by
  change (Term.agent (K := Kind) .e []).names = []
  rw [Term.names_agent]
  rfl

theorem sprout_names (u : Term signature.Kind) : (sprout u).names = u.names := by
  exact (Term.names_agent (K := signature.Kind) .f [u]).trans (by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil])

theorem ground_wf : ground.WF signature :=
  (Term.wf_agent ..).mpr ⟨rfl, by simp⟩

theorem unary_wf (sym : Kind) (hk : signature.arity sym = 1)
    (u : Term signature.Kind) (hu : u.WF signature) :
    (Term.agent sym [u]).WF signature :=
  (Term.wf_agent ..).mpr ⟨hk.symm, by
    intro t ht
    exact (List.mem_singleton.mp ht) ▸ hu⟩

theorem capRule_wf : capRule.WF := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    exact (List.mem_singleton.mp ht) ▸ unary_wf .f rfl ground ground_wf
  · intro n
    left
    simp [Rule.names, capRule, sprout_names, ground_names]

theorem stemRule_wf (x : Nat) : (stemRule x).WF := by
  refine ⟨rfl, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact unary_wf .f rfl _ (Term.wf_name _ _)
    · exact (List.mem_singleton.mp ht) ▸ Term.wf_name _ _
  · intro n
    have hn : (stemRule x).names = [x, x] := by
      simp [Rule.names, stemRule, sprout_names, Term.names]
    rw [hn]
    by_cases he : x = n
    · subst n
      exact .inr (by simp)
    · exact .inl (by simp [he])

theorem capRule_connected : capRule.Connected := by
  rintro ⟨p, _, _, a, b, hp, ha, hb, _⟩
  have hl := hp.length_eq
  rw [p.contribution_length capRule_wf.1, List.length_append] at hl
  have hla := List.length_pos_iff.mpr ha
  have hlb := List.length_pos_iff.mpr hb
  change 1 = a.length + b.length at hl
  omega

theorem stemRule_connected (x : Nat) : (stemRule x).Connected := by
  rintro ⟨p, _, _, hs⟩
  obtain ⟨a, b, hp⟩ : ∃ a b, p.args = [a, b] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two p.args p.length_eq⟩
  apply not_nameSplit_of_common_name x ?_ hs
  intro e he
  simp only [Instance.contribution, stemRule, hp, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [sprout_names, Term.names]

private theorem table_pair_perm {a b c d : A} (h : List.Perm [a, b] [c, d]) :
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

private theorem table_two_patterns {a b c d u v : Term K} (hne : u ≠ v)
    (h : List.Perm [Equation.mk a u, Equation.mk b v]
      [Equation.mk c u, Equation.mk d v]) : a = c ∧ b = d := by
  rcases table_pair_perm h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨Equation.mk_right_injective ha, Equation.mk_right_injective hb⟩
  · rcases (Equation.mk_eq_iff ..).mp ha with ⟨_, huv⟩ | ⟨hav, hud⟩
    · exact False.elim (hne huv)
    · rcases (Equation.mk_eq_iff ..).mp hb with ⟨_, hvu⟩ | ⟨hbu, hvc⟩
      · exact False.elim (hne hvu.symm)
      · exact ⟨hav.trans hvc, hbu.trans hud⟩

/-- A singleton with a fixed pattern determines its actual term. -/
theorem capRule_no_clash (p q : Instance capRule) (h : Clash p q) :
    p.equation = q.equation := by
  obtain ⟨a, hp⟩ := List.length_eq_one_iff.mp p.length_eq
  obtain ⟨b, hq⟩ := List.length_eq_one_iff.mp q.length_eq
  have he : Equation.mk a (sprout ground) = Equation.mk b (sprout ground) := by
    apply List.singleton_perm_singleton.mp
    simpa only [Instance.contribution, capRule, hp, hq, List.zipWith_cons_cons,
      List.zipWith_nil_left] using h.1
  have hab := Equation.mk_right_injective he
  simp [Instance.equation, capRule, signature, hp, hq, hab]

/-- The two unequal fixed patterns determine both actuals, even when
equation orientations and the two multiset positions are exchanged. -/
theorem stemRule_no_clash (x : Nat) (p q : Instance (stemRule x)) (h : Clash p q) :
    p.equation = q.equation := by
  obtain ⟨a, b, hp⟩ : ∃ a b, p.args = [a, b] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two p.args p.length_eq⟩
  obtain ⟨c, d, hq⟩ : ∃ c d, q.args = [c, d] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two q.args q.length_eq⟩
  have he : List.Perm [Equation.mk a (sprout (.name x)), Equation.mk b (.name x)]
      [Equation.mk c (sprout (.name x)), Equation.mk d (.name x)] := by
    simpa only [Instance.contribution, stemRule, hp, hq, List.zipWith_cons_cons,
      List.zipWith_nil_left] using h.1
  have hne : sprout (.name x) ≠ Term.name x := by intro h; cases h
  obtain ⟨ha, hb⟩ := table_two_patterns hne he
  simp [Instance.equation, hp, hq, ha, hb]

/-- Literal reversibility is unaffected by the selected internal scheme name. -/
theorem reversible_at (x : Nat) : Reversible [capRule, stemRule x] := by
  constructor
  · intro r hr s hs p q _ _ hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact capRule_no_clash p q hc
    · have ha := (hc.arities capRule_wf.1 (stemRule_wf x).1).1
      change 1 = 2 at ha
      omega
    · have ha := (hc.arities (stemRule_wf x).1 capRule_wf.1).1
      change 2 = 1 at ha
      omega
    · exact stemRule_no_clash x p q hc
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact capRule_connected
    · exact stemRule_connected x

/-- Both literal Definition 5 clauses hold for the displayed two-rule table. -/
theorem reversible : Reversible table := reversible_at 0

/-- Arity correctness and exactly twice-used internal scheme names. -/
theorem table_wf : ∀ r ∈ table, r.WF := by
  intro r hr
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact capRule_wf
  · exact stemRule_wf 0

/-- Both unordered kind pairs are different; neither rule is a self-rule. -/
theorem deterministic : Deterministic table := by
  intro r hr s hs h
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr hs
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · rfl
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · rfl

theorem sprout_contains_f (u : Term signature.Kind) : ¬ avoidsTerm Kind.f (sprout u) :=
  fun h => ((avoidsTerm_agent Kind.f Kind.f [u]).mp h).1 rfl

/-- Every rule really creates an `f`; the condition is not a hypothesis
assumed of the example's reductions. -/
theorem produces_f : Produces table Kind.f := by
  intro r hr
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨sprout ground, by simp [capRule], sprout_contains_f _⟩
  · exact ⟨sprout (.name 0), by simp [stemRule], sprout_contains_f _⟩

end TreeCalculus.Ix.Rev.Sal.Net.Overlap

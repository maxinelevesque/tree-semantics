/-
# The textual interaction calculus used by Salikhmetov

Terms, unordered equations, rule schemes, and configurations give the syntax
of [Sal18], sections 2–3 (arXiv:1806.07275v4). Equation lists represent
multisets modulo `List.Perm`; **`Configuration.Equiv`** records that convention.
**`Instance.contribution`** is precisely the section 2 division notation:
one equation between each actual auxiliary term and its rule pattern, before
any indirection. Interaction replaces a selected equation by that contribution.
Indirection substitutes a name throughout the remaining configuration,
including its interface. Steps require well-formed endpoints.

Rule names are literal scheme names. `Rule.Renaming` explicitly describes
renamed variants; reduction checks freshness separately. Comparison of contributions must
choose compatible scheme representatives, as in the paper's notation.

Not proved here. Preservation of well-formedness and independence of the chosen
fresh variant are not established in this syntax module. Configuration alpha
equivalence and step compatibility are supplied by `IxRevSalAlpha`,
`IxRevSalSubst` and `IxRevSalRepresentatives`; the upward diamond theorems
remain open. Literal configuration equality is distinct from alpha equivalence.
-/
import TreeCalculus.IxCore

namespace TreeCalculus.Ix.Rev.Sal

/-- Agent terms and wire names; arities are checked by `Term.WF`. -/
inductive Term (K : Type) where
  | name : Nat → Term K
  | agent : K → List (Term K) → Term K

namespace Term

/-- All name occurrences, retaining multiplicity. -/
def names : Term K → List Nat
  | .name n => [n]
  | .agent _ ts => ts.flatMap names

/-- Explicit constructor equation for nested term recursion. -/
theorem names_agent (k : K) (ts : List (Term K)) :
    names (.agent k ts) = ts.flatMap names := names.eq_2 k ts

/-- Arity correctness, recursively through all subterms. -/
def WF (S : Signature) : Term S.Kind → Prop
  | .name _ => True
  | .agent k ts => ts.length = S.arity k ∧ ∀ t ∈ ts, WF S t

/-- A name has no agent arity to check. -/
@[simp] theorem wf_name (S : Signature) (n : Nat) : WF S (.name n) :=
  Eq.mpr (WF.eq_1 S n) True.intro

/-- Explicit agent equation for recursive arity correctness. -/
theorem wf_agent (S : Signature) (k : S.Kind) (ts : List (Term S.Kind)) :
    WF S (.agent k ts) ↔ ts.length = S.arity k ∧ ∀ t ∈ ts, WF S t :=
  Iff.of_eq (WF.eq_2 S k ts)

/-- Capture-free name renaming (there are no binders inside terms). -/
def rename (f : Nat → Nat) : Term K → Term K
  | .name n => .name (f n)
  | .agent k ts => .agent k (ts.map (rename f))

/-- Simultaneous replacement of a wire name by a term. -/
def subst (x : Nat) (u : Term K) : Term K → Term K
  | .name n => if n = x then u else .name n
  | .agent k ts => .agent k (ts.map (subst x u))

end Term

private def equationSetoid (K : Type) : Setoid (Term K × Term K) where
  r p q := (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1)
  iseqv := ⟨fun _ => .inl ⟨rfl, rfl⟩,
    by intro p q h; rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
       · exact .inl ⟨h₁.symm, h₂.symm⟩
       · exact .inr ⟨h₂.symm, h₁.symm⟩,
    by intro p q r h g
       rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
         rcases g with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
       · exact .inl ⟨h₁.trans g₁, h₂.trans g₂⟩
       · exact .inr ⟨h₁.trans g₁, h₂.trans g₂⟩
       · exact .inr ⟨h₁.trans g₂, h₂.trans g₁⟩
       · exact .inl ⟨h₁.trans g₂, h₂.trans g₁⟩⟩

/-- An equation has no distinguished left or right side. -/
def Equation (K : Type) := Quotient (equationSetoid K)

namespace Equation

/-- Form an unordered equation. -/
def mk (t u : Term K) : Equation K := Quotient.mk _ (t, u)

/-- Equality of equations allows exactly exchange of the two terms. -/
theorem mk_eq_iff (t u v w : Term K) :
    mk t u = mk v w ↔ (t = v ∧ u = w) ∨ (t = w ∧ u = v) :=
  ⟨fun h => Quotient.exact h,
    fun h => @Quotient.sound _ (equationSetoid K) (t, u) (v, w) h⟩

theorem mk_comm (t u : Term K) : mk t u = mk u t :=
  (mk_eq_iff ..).mpr (.inr ⟨rfl, rfl⟩)

/-- Fixing one side makes equation formation injective. -/
theorem mk_right_injective {t u v : Term K} (h : mk t v = mk u v) : t = u := by
  rcases (mk_eq_iff ..).mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact h₁
  · exact h₁.trans h₂

/-- Name occurrence is independent of equation orientation. -/
def Occurs (n : Nat) : Equation K → Prop :=
  Quotient.lift (fun p => n ∈ p.1.names ∨ n ∈ p.2.names) (by
    intro p q h
    apply propext
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, h₂]
    · simp only [h₁, h₂, or_comm])

@[simp] theorem occurs_mk (n : Nat) (t u : Term K) :
    Occurs n (mk t u) ↔ n ∈ t.names ∨ n ∈ u.names := Iff.rfl

/-- Count name occurrences, independently of orientation. -/
def count (n : Nat) : Equation K → Nat :=
  Quotient.lift (fun p => p.1.names.count n + p.2.names.count n) (by
    intro p q h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, h₂]
    · simp only [h₁, h₂, Nat.add_comm])

/-- Substitute in both terms of an equation. Explicit argument order keeps
the replacement separate from the equation side in which it is substituted. -/
def subst (x : Nat) (u : Term K) : Equation K → Equation K :=
  Quotient.lift (fun p => mk (Term.subst x u p.1) (Term.subst x u p.2)) (by
    intro p q h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, h₂]
    · simp only [h₁, h₂]; exact mk_comm ..)

/-- Both terms obey the signature arities. -/
def WF (S : Signature) : Equation S.Kind → Prop :=
  Quotient.lift (fun p => Term.WF S p.1 ∧ Term.WF S p.2) (by
    intro p q h
    apply propext
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, h₂]
    · simp only [h₁, h₂, and_comm])

end Equation

/-- A scheme `α[v₁,…] ⋈ β[w₁,…]`; patterns are left then right. -/
structure Rule (S : Signature) where
  left : S.Kind
  right : S.Kind
  patterns : List (Term S.Kind)

namespace Rule

/-- [Sal18, Definition 6]: sum of the agents' auxiliary arities. -/
def arity (r : Rule S) : Nat := S.arity r.left + S.arity r.right

/-- The internal name occurrences of a rule scheme. -/
def names (r : Rule S) : List Nat := r.patterns.flatMap Term.names

/-- Correct arities and exactly two occurrences of each internal name. -/
def WF (r : Rule S) : Prop :=
  r.patterns.length = r.arity ∧
  (∀ t ∈ r.patterns, Term.WF S t) ∧
  ∀ n, r.names.count n = 0 ∨ r.names.count n = 2

/-- Same unordered pair of interacting symbols. -/
def SameKinds (r s : Rule S) : Prop :=
  (r.left = s.left ∧ r.right = s.right) ∨
  (r.left = s.right ∧ r.right = s.left)

/-- A globally injective renaming of a scheme. Contextual freshness is separate. -/
def Renaming (r s : Rule S) : Prop :=
  ∃ f : Nat → Nat, (∀ x y, f x = f y → x = y) ∧
    s.left = r.left ∧ s.right = r.right ∧
    s.patterns = r.patterns.map (Term.rename f)

end Rule

/-- An active pair using a particular literal rule representative. -/
structure Instance (r : Rule S) where
  args : List (Term S.Kind)
  length_eq : args.length = r.arity

namespace Instance

/-- The active equation, with its auxiliary lists split at the left arity. -/
def equation {r : Rule S} (p : Instance r) : Equation S.Kind :=
  Equation.mk (.agent r.left (p.args.take (S.arity r.left)))
    (.agent r.right (p.args.drop (S.arity r.left)))

/-- [Sal18, section 2, division notation]: equations before indirection. -/
def contribution {r : Rule S} (p : Instance r) : List (Equation S.Kind) :=
  List.zipWith Equation.mk p.args r.patterns

/-- The rule's internal names are fresh for the actual auxiliary terms. -/
def Fresh {r : Rule S} (p : Instance r) : Prop :=
  ∀ n ∈ r.names, n ∉ p.args.flatMap Term.names

/-- Correct agent arities and linear wire use in the active pair. -/
def WF {r : Rule S} (p : Instance r) : Prop :=
  (∀ t ∈ p.args, Term.WF S t) ∧
  ∀ n, (p.args.flatMap Term.names).count n ≤ 2

end Instance

/-- A textual configuration; the equation list is read modulo permutation. -/
structure Configuration (S : Signature) where
  interface : List (Term S.Kind)
  equations : List (Equation S.Kind)

namespace Configuration

/-- Equality of presentations of the same equation multiset. -/
def Equiv (c d : Configuration S) : Prop :=
  c.interface = d.interface ∧ c.equations.Perm d.equations

/-- Every name occurs at most twice, and all terms have correct arities. -/
def WF (c : Configuration S) : Prop :=
  (∀ t ∈ c.interface, Term.WF S t) ∧
  (∀ e ∈ c.equations, Equation.WF S e) ∧
  ∀ n, (c.interface.flatMap Term.names).count n +
    (c.equations.map (Equation.count n)).sum ≤ 2

end Configuration

/-- Interaction: an explicit contribution occurrence replaces one active pair.
Fresh scheme variants and well-formed endpoints are explicit, not inferred. -/
def Interaction (T : List (Rule S)) (c d : Configuration S) : Prop :=
  ∃ r ∈ T, ∃ s : Rule S, r.Renaming s ∧ s.WF ∧
    ∃ p : Instance s, ∃ rest : List (Equation S.Kind),
      p.Fresh ∧ c.WF ∧ d.WF ∧ c.interface = d.interface ∧
      c.equations.Perm (p.equation :: rest) ∧
      d.equations.Perm (p.contribution ++ rest)

/-- Indirection includes substitution in the interface [Sal18, section 2].
The eliminated name must have its other occurrence in the remaining terms. -/
def Indirection (c d : Configuration S) : Prop :=
  ∃ x : Nat, ∃ u : Term S.Kind, ∃ rest : List (Equation S.Kind),
    x ∉ u.names ∧
    (x ∈ c.interface.flatMap Term.names ∨ ∃ e ∈ rest, Equation.Occurs x e) ∧
    c.WF ∧ d.WF ∧
    c.equations.Perm (Equation.mk (.name x) u :: rest) ∧
    d.interface = c.interface.map (Term.subst x u) ∧
    d.equations.Perm (rest.map (Equation.subst x u))

/-- Either of the two reductions distinguished in [Sal18, section 2]. -/
def Step (T : List (Rule S)) (c d : Configuration S) : Prop :=
  Interaction T c d ∨ Indirection c d

/-- [Sal18, Definition 2]: the strict one-step upward diamond, including
coincident predecessors, on the literal relation. For the alpha-class version
see `AlphaStronglyUpwardConfluent` in `IxRevSalAlpha`. -/
def StronglyUpwardConfluent (T : List (Rule S)) : Prop :=
  ∀ c₁ c₂ c : Configuration S, Step T c₁ c → Step T c₂ c →
    ∃ b : Configuration S, Step T b c₁ ∧ Step T b c₂

end TreeCalculus.Ix.Rev.Sal

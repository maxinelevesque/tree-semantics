/-
# Linear tree calculus V5: syntax, rules and progress

An independent term-rewriting presentation of the nine LTC V5 rules [disp],
from `docs/interaction-nets/disp-ic.md` §3.1, disp commit `26e2509`.
`Tm` consists of a node and binary application; `size` counts nodes.
`Root` records a root contraction, its rule, copied volume and dropped volume.
`Step` closes root contraction under both application contexts, and `Red`
is its reflexive-transitive closure.

**`normal_iff_nf`** identifies normal forms with recursively normal values:
a node, a node with one normal argument, or a node with two normal arguments.
**`progress`** says that every term either has this form or takes a step.
**`Root.ledger`** checks that every rule burns exactly three nodes, after
accounting for K's dropped argument and W's copied argument.
`Rule.lhs_linear` and `Rule.rhs_usage` check literal pattern-variable
occurrences, and `Rule.pattern_nodes` checks the three-node skeleton.

Not proved here. Compilation, interaction-net implementations, typing and
normalization of all terms are not established. Confluence and run costs
are developed in `LtcConfluence` and `LtcSize`.
-/

namespace TreeCalculus.Ltc

/-- Closed terms of LTC V5. -/
inductive Tm where
  | L : Tm
  | A : Tm → Tm → Tm
  deriving DecidableEq, Repr

scoped infixl:70 " ∙ " => Tm.A
open _root_.TreeCalculus.Ltc.Tm

/-- Number of nodes, with application itself contributing no node. -/
def size : Tm → Nat
  | L => 1
  | f ∙ a => size f + size a

theorem size_pos (t : Tm) : 0 < size t := by
  induction t with
  | L => decide
  | A f a ihf iha => simp only [size]; omega

/-- The nine rule names. The spelling `bp` denotes B′. -/
inductive Rule where
  | i | k | c | w | b | bp | tl | ts | tf
  deriving DecidableEq, Repr

/-- The nine [disp] root rules (`disp-ic.md` §3.1, commit `26e2509`).
Only W has nonzero copied volume; only K has nonzero dropped volume. -/
inductive Root : Tm → Tm → Rule → Nat → Nat → Prop where
  | i (x) : Root (L ∙ L ∙ L ∙ x) x .i 0 0
  | k (q x) : Root (L ∙ L ∙ (L ∙ q) ∙ x) q .k 0 (size x)
  | c (q r x) : Root (L ∙ L ∙ (L ∙ q ∙ r) ∙ x) (q ∙ x ∙ r) .c 0 0
  | w (b x) : Root (L ∙ (L ∙ L) ∙ b ∙ x) (b ∙ x ∙ x) .w (size x) 0
  | b (f b x) : Root (L ∙ (L ∙ (L ∙ f)) ∙ b ∙ x) (f ∙ (b ∙ x)) .b 0 0
  | bp (f g b x) : Root (L ∙ (L ∙ (L ∙ f ∙ g)) ∙ b ∙ x)
      (f ∙ (g ∙ (b ∙ x))) .bp 0 0
  | tl (c d b) : Root (L ∙ (L ∙ c ∙ d) ∙ b ∙ L) (c ∙ d ∙ b) .tl 0 0
  | ts (c d b u) : Root (L ∙ (L ∙ c ∙ d) ∙ b ∙ (L ∙ u))
      (d ∙ c ∙ b ∙ u) .ts 0 0
  | tf (c d b u v) : Root (L ∙ (L ∙ c ∙ d) ∙ b ∙ (L ∙ u ∙ v))
      (b ∙ c ∙ d ∙ u ∙ v) .tf 0 0

/-- Uniform three-node burn at the root, in natural-number ledger form. -/
theorem Root.ledger {s t : Tm} {r : Rule} {copied dropped : Nat}
    (h : Root s t r copied dropped) :
    size s + copied = size t + dropped + 3 := by
  cases h <;> simp only [size] <;> omega

/-- Only W copies, and its copied argument has positive size. -/
theorem Root.copied_zero_iff {s t : Tm} {r : Rule} {c d : Nat}
    (h : Root s t r c d) : c = 0 ↔ r ≠ .w := by
  have hz : ∀ t, size t ≠ 0 := fun t => Nat.ne_of_gt (size_pos t)
  cases h <;> simp [hz]

/-- Only K drops, and its dropped argument has positive size. -/
theorem Root.dropped_zero_iff {s t : Tm} {r : Rule} {c d : Nat}
    (h : Root s t r c d) : d = 0 ↔ r ≠ .k := by
  have hz : ∀ t, size t ≠ 0 := fun t => Nat.ne_of_gt (size_pos t)
  cases h <;> simp [hz]

/-- One root contraction inside an arbitrary application context.
The rule label and resource volumes survive passage through the context. -/
inductive Step : Tm → Tm → Rule → Nat → Nat → Prop where
  | root {s t r c d} : Root s t r c d → Step s t r c d
  | appL {f f' r c d} (a) : Step f f' r c d → Step (f ∙ a) (f' ∙ a) r c d
  | appR (f) {a a' r c d} : Step a a' r c d → Step (f ∙ a) (f ∙ a') r c d

/-- Arbitrary finite reduction, with labels and volumes forgotten. -/
inductive Red : Tm → Tm → Prop where
  | refl (s) : Red s s
  | tail {s t u r c d} : Red s t → Step t u r c d → Red s u

theorem Red.single {s t r c d} (h : Step s t r c d) : Red s t :=
  .tail (.refl _) h

theorem Red.trans {s t u} (h : Red s t) (h' : Red t u) : Red s u := by
  induction h' with
  | refl => exact h
  | tail _ hs ih => exact .tail ih hs

theorem Red.app {f f' a a'} (hf : Red f f') (ha : Red a a') :
    Red (f ∙ a) (f' ∙ a') := by
  have hl : Red (f ∙ a) (f' ∙ a) := by
    induction hf with
    | refl => exact .refl _
    | tail _ hs ih => exact .tail ih (.appL _ hs)
  have hr : Red (f' ∙ a) (f' ∙ a') := by
    induction ha with
    | refl => exact .refl _
    | tail _ hs ih => exact .tail ih (.appR _ hs)
  exact hl.trans hr

/-- Values have zero, one or two arguments; their arguments need not be normal. -/
inductive Value : Tm → Prop where
  | leaf : Value L
  | stem (a) : Value (L ∙ a)
  | fork (a b) : Value (L ∙ a ∙ b)

/-- Recursively normal values. -/
inductive Nf : Tm → Prop where
  | leaf : Nf L
  | stem {a} : Nf a → Nf (L ∙ a)
  | fork {a b} : Nf a → Nf b → Nf (L ∙ a ∙ b)

/-- No contextual one-step reduction is possible. -/
def Normal (t : Tm) : Prop := ∀ u r c d, ¬ Step t u r c d

theorem Nf.value {t} (h : Nf t) : Value t := by
  cases h with
  | leaf => exact .leaf
  | stem _ => exact .stem _
  | fork _ _ => exact .fork _ _

/-- With normal arguments, every fully applied node dispatches a root rule. -/
theorem root_progress {a b x : Tm} (ha : Nf a) (hb : Nf b) (hx : Nf x) :
    ∃ t r c d, Root (L ∙ a ∙ b ∙ x) t r c d := by
  cases ha with
  | leaf =>
    cases hb with
    | leaf => exact ⟨_, _, _, _, .i x⟩
    | stem hq => exact ⟨_, _, _, _, .k _ x⟩
    | fork hq hr => exact ⟨_, _, _, _, .c _ _ x⟩
  | stem ha =>
    cases ha with
    | leaf => exact ⟨_, _, _, _, .w b x⟩
    | stem hf => exact ⟨_, _, _, _, .b _ b x⟩
    | fork hf hg => exact ⟨_, _, _, _, .bp _ _ b x⟩
  | fork hc hd =>
    cases hx with
    | leaf => exact ⟨_, _, _, _, .tl _ _ b⟩
    | stem hu => exact ⟨_, _, _, _, .ts _ _ b _⟩
    | fork hu hv => exact ⟨_, _, _, _, .tf _ _ b _ _⟩

/-- Progress: closed LTC V5 terms have no stuck non-value normal forms. -/
theorem progress (t : Tm) : Nf t ∨ ∃ u r c d, Step t u r c d := by
  induction t with
  | L => exact .inl .leaf
  | A f a ihf iha =>
    rcases ihf with hf | ⟨f', r, c, d, hs⟩
    · rcases iha with ha | ⟨a', r, c, d, hs⟩
      · cases hf with
        | leaf => exact .inl (.stem ha)
        | stem hb => exact .inl (.fork hb ha)
        | fork hb hc =>
          obtain ⟨u, r, c, d, hr⟩ := root_progress hb hc ha
          exact .inr ⟨u, r, c, d, .root hr⟩
      · exact .inr ⟨_, r, c, d, .appR _ hs⟩
    · exact .inr ⟨_, r, c, d, .appL _ hs⟩

theorem Nf.no_step {s t r c d} (hs : Nf s) (h : Step s t r c d) : False := by
  revert hs
  induction h with
  | root hr => intro hs; cases hr <;> cases hs
  | appL a h ih =>
    intro hs
    cases hs with
    | stem hn => exact ih .leaf
    | fork hf ha => exact ih (.stem hf)
  | appR f h ih =>
    intro hs
    cases hs with
    | stem ha => exact ih ha
    | fork hf ha => exact ih ha

/-- Normal forms are exactly nodes with at most two recursively normal arguments. -/
theorem normal_iff_nf (t : Tm) : Normal t ↔ Nf t := by
  constructor
  · intro h
    rcases progress t with hn | ⟨u, r, c, d, hs⟩
    · exact hn
    · exact False.elim (h u r c d hs)
  · intro h u r c d hs
    exact h.no_step hs

theorem Normal.red_eq {s t} (hn : Normal s) (h : Red s t) : t = s := by
  induction h with
  | refl => rfl
  | tail _ hs ih => cases ih; exact False.elim (hn _ _ _ _ hs)

/-- Rule patterns, used only to check variable occurrences independently of
sizes of the substituted terms. Holes are numbered from zero. -/
inductive Pattern where
  | node : Pattern
  | var : Nat → Pattern
  | app : Pattern → Pattern → Pattern

namespace Pattern

/-- Substitute arbitrary closed terms for the numbered pattern variables. -/
def inst (σ : Nat → Tm) : Pattern → Tm
  | node => L
  | var n => σ n
  | app f a => inst σ f ∙ inst σ a

/-- Literal occurrences of one numbered variable. -/
def count (n : Nat) : Pattern → Nat
  | node => 0
  | var m => if n = m then 1 else 0
  | app f a => count n f + count n a

/-- Literal nodes in the pattern skeleton, excluding substituted variables. -/
def nodes : Pattern → Nat
  | node => 1
  | var _ => 0
  | app f a => nodes f + nodes a

end Pattern

local infixl:70 " ⋄ " => Pattern.app

/-- Number of distinct variables in each rule, numbered consecutively. -/
def Rule.arity : Rule → Nat
  | .i => 1
  | .k => 2
  | .c => 3
  | .w => 2
  | .b => 3
  | .bp => 4
  | .tl => 3
  | .ts => 4
  | .tf => 5

/-- The left-hand patterns of the nine [disp] rules, in `Root` order. -/
def Rule.lhs : Rule → Pattern
  | .i => .node ⋄ .node ⋄ .node ⋄ .var 0
  | .k => .node ⋄ .node ⋄ (.node ⋄ .var 0) ⋄ .var 1
  | .c => .node ⋄ .node ⋄ (.node ⋄ .var 0 ⋄ .var 1) ⋄ .var 2
  | .w => .node ⋄ (.node ⋄ .node) ⋄ .var 0 ⋄ .var 1
  | .b => .node ⋄ (.node ⋄ (.node ⋄ .var 0)) ⋄ .var 1 ⋄ .var 2
  | .bp => .node ⋄ (.node ⋄ (.node ⋄ .var 0 ⋄ .var 1)) ⋄ .var 2 ⋄ .var 3
  | .tl => .node ⋄ (.node ⋄ .var 0 ⋄ .var 1) ⋄ .var 2 ⋄ .node
  | .ts => .node ⋄ (.node ⋄ .var 0 ⋄ .var 1) ⋄ .var 2 ⋄ (.node ⋄ .var 3)
  | .tf => .node ⋄ (.node ⋄ .var 0 ⋄ .var 1) ⋄ .var 2 ⋄ (.node ⋄ .var 3 ⋄ .var 4)

/-- The right-hand patterns; triage explicitly returns its unchosen arms. -/
def Rule.rhs : Rule → Pattern
  | .i => .var 0
  | .k => .var 0
  | .c => .var 0 ⋄ .var 2 ⋄ .var 1
  | .w => .var 0 ⋄ .var 1 ⋄ .var 1
  | .b => .var 0 ⋄ (.var 1 ⋄ .var 2)
  | .bp => .var 0 ⋄ (.var 1 ⋄ (.var 2 ⋄ .var 3))
  | .tl => .var 0 ⋄ .var 1 ⋄ .var 2
  | .ts => .var 1 ⋄ .var 0 ⋄ .var 2 ⋄ .var 3
  | .tf => .var 2 ⋄ .var 0 ⋄ .var 1 ⋄ .var 3 ⋄ .var 4

/-- Every pattern instantiation is precisely a root contraction, with the
same K/W volumes as `Root`. Variable 1 is x in both K and W. -/
theorem Rule.root (r : Rule) (σ : Nat → Tm) :
    Root (r.lhs.inst σ) (r.rhs.inst σ) r
      (if r = .w then size (σ 1) else 0)
      (if r = .k then size (σ 1) else 0) := by
  cases r <;> constructor

/-- Conversely, the inductive root relation introduces no extra rules. -/
theorem Root.templates {s t : Tm} {r : Rule} {c d : Nat}
    (h : Root s t r c d) :
    ∃ σ : Nat → Tm, s = r.lhs.inst σ ∧ t = r.rhs.inst σ :=
  match h with
  | .i x => ⟨fun _ => x, rfl, rfl⟩
  | .k q x => ⟨fun n => match n with | 0 => q | _ => x, rfl, rfl⟩
  | .c q r' x => ⟨fun n => match n with | 0 => q | 1 => r' | _ => x, rfl, rfl⟩
  | .w b₀ x => ⟨fun n => match n with | 0 => b₀ | _ => x, rfl, rfl⟩
  | .b f b₀ x => ⟨fun n => match n with | 0 => f | 1 => b₀ | _ => x, rfl, rfl⟩
  | .bp f g b₀ x =>
    ⟨fun n => match n with | 0 => f | 1 => g | 2 => b₀ | _ => x, rfl, rfl⟩
  | .tl c₀ d₀ b₀ => ⟨fun n => match n with | 0 => c₀ | 1 => d₀ | _ => b₀, rfl, rfl⟩
  | .ts c₀ d₀ b₀ u =>
    ⟨fun n => match n with | 0 => c₀ | 1 => d₀ | 2 => b₀ | _ => u, rfl, rfl⟩
  | .tf c₀ d₀ b₀ u v =>
    ⟨fun n => match n with | 0 => c₀ | 1 => d₀ | 2 => b₀ | 3 => u | _ => v, rfl, rfl⟩

/-- Every rule consumes exactly three literal nodes; its result contains no
literal nodes, only rearranged (or K-dropped/W-repeated) pattern variables. -/
theorem Rule.pattern_nodes (r : Rule) : r.lhs.nodes = 3 ∧ r.rhs.nodes = 0 := by
  cases r <;> exact ⟨rfl, rfl⟩

/-- All nine left-hand patterns use each declared variable exactly once. -/
theorem Rule.lhs_linear (r : Rule) (n : Nat) :
    r.lhs.count n = if n < r.arity then 1 else 0 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => cases r <;> decide
  | n + 5 =>
    have h : ∀ m, m < 5 → (n + 5 = m) = False := fun m hm => by simp; omega
    have h' : ∀ k, k ≤ 5 → (n + 5 < k) = False := fun k hk => by simp; omega
    cases r <;> simp [Rule.lhs, Rule.arity, Pattern.count, h, h']

/-- Only K drops variable 1; only W repeats variable 1. Every other declared
variable occurs exactly once in the result, and undeclared variables never occur. -/
theorem Rule.rhs_usage (r : Rule) (n : Nat) :
    r.rhs.count n =
      if n < r.arity then
        if r = .k ∧ n = 1 then 0 else if r = .w ∧ n = 1 then 2 else 1
      else 0 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => cases r <;> decide
  | n + 5 =>
    have h : ∀ m, m < 5 → (n + 5 = m) = False := fun m hm => by simp; omega
    cases r <;> simp [Rule.rhs, Rule.arity, Pattern.count, h] <;> omega

/-- The seven rules other than K and W preserve every pattern-variable count. -/
theorem Rule.linear_usage (r : Rule) (hk : r ≠ .k) (hw : r ≠ .w) (n : Nat) :
    r.rhs.count n = r.lhs.count n := by
  rw [r.rhs_usage, r.lhs_linear]
  simp [hk, hw]

end TreeCalculus.Ltc

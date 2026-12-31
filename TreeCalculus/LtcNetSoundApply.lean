/-
# Application interfaces for all nine LTC dispatches

**`apply_rule`** composes the uniform contextual dispatcher with a plan for
its value-substituted RHS. `apply_k` returns a value directly, including
complete erasure of its discarded normal argument. `apply_c`, `apply_w`,
`apply_b`, `apply_bp` and the three triage interfaces expose the same exact
`ApplyAt` contract. **`raw_local_cost`** explains F5's larger raw-pattern
costs: its constructor-building applications precede three dispatch events.
These are LTC V5 rules [disp], `disp-ic.md` §3.1.

Not proved here. The plan premises do not assert termination of arbitrary
RHS applications. `LtcNetSoundStrict` supplies them for strict derivations.
No unrestricted or lazy source reduction is simulated by these interfaces.
-/
import TreeCalculus.LtcNetSoundRules

namespace TreeCalculus.Ltc.Interaction

/-- Apply any source root rule and execute its RHS plan in context [disp]. -/
theorem apply_rule (r : Rule) (σ : Nat → Tree) {v : Tree} {n : Nat}
    (hp : Ix.Region.Plan application table (Pattern.valueSyntax σ r.rhs) v n) :
    Ix.Region.ApplyAt application table (functionValue r σ) (argumentValue r σ) v
      (3 + resourceCost r σ + n) := (rule_dispatch r σ).eval hp

/-- K returns its normal first payload and completely erases the other value [disp]. -/
theorem apply_k (q x : Tree) :
    Ix.Region.ApplyAt application table (.fork .leaf (.stem q)) x q
      (3 + Ix.Region.volume x) := (dispatch_k q x).eval (.value q)

/-- C executes its returned two-application circuit [disp]. -/
theorem apply_c (q r x : Tree) {v : Tree} {n : Nat}
    (hp : Ix.Region.Plan application table
      (.app (.app (.value q) (.value x)) (.value r)) v n) :
    Ix.Region.ApplyAt application table (.fork .leaf (.fork q r)) x v (3 + n) :=
  (dispatch_c q r x).eval hp

/-- W copies the whole normal argument before executing its RHS circuit [disp]. -/
theorem apply_w (b x : Tree) {v : Tree} {n : Nat}
    (hp : Ix.Region.Plan application table
      (.app (.app (.value b) (.value x)) (.value x)) v n) :
    Ix.Region.ApplyAt application table (.fork (.stem .leaf) b) x v
      (3 + Ix.Region.volume x + n) := (dispatch_w b x).eval hp

/-- B executes its returned composition circuit [disp]. -/
theorem apply_b (f b x : Tree) {v : Tree} {n : Nat}
    (hp : Ix.Region.Plan application table
      (.app (.value f) (.app (.value b) (.value x))) v n) :
    Ix.Region.ApplyAt application table (.fork (.stem (.stem f)) b) x v (3 + n) :=
  (dispatch_b f b x).eval hp

/-- B-prime executes its returned three-application circuit [disp]. -/
theorem apply_bp (f g b x : Tree) {v : Tree} {n : Nat}
    (hp : Ix.Region.Plan application table
      (.app (.value f) (.app (.value g) (.app (.value b) (.value x)))) v n) :
    Ix.Region.ApplyAt application table (.fork (.stem (.fork f g)) b) x v (3 + n) :=
  (dispatch_bp f g b x).eval hp

/-- Leaf triage returns all arms to its RHS application circuit [disp]. -/
theorem apply_tl (c d b : Tree) {v : Tree} {n : Nat}
    (hp : Ix.Region.Plan application table
      (.app (.app (.value c) (.value d)) (.value b)) v n) :
    Ix.Region.ApplyAt application table (.fork (.fork c d) b) .leaf v (3 + n) :=
  (dispatch_tl c d b).eval hp

/-- Stem triage returns all arms and the child [disp]. -/
theorem apply_ts (c d b u : Tree) {v : Tree} {n : Nat}
    (hp : Ix.Region.Plan application table
      (.app (.app (.app (.value d) (.value c)) (.value b)) (.value u)) v n) :
    Ix.Region.ApplyAt application table (.fork (.fork c d) b) (.stem u) v (3 + n) :=
  (dispatch_ts c d b u).eval hp

/-- Fork triage returns all arms and both children [disp]. -/
theorem apply_tf (c d b u w : Tree) {v : Tree} {n : Nat}
    (hp : Ix.Region.Plan application table
      (.app (.app (.app (.app (.value b) (.value c)) (.value d)) (.value u)) (.value w)) v n) :
    Ix.Region.ApplyAt application table (.fork (.fork c d) b) (.fork u w) v (3 + n) :=
  (dispatch_tf c d b u w).eval hp

/-- F5's raw-pattern costs include all building applications before dispatch [disp]. -/
theorem raw_local_cost (r : Rule) : localCost r = Pattern.netApps r.lhs + 2 := by
  cases r <;> decide

end TreeCalculus.Ltc.Interaction

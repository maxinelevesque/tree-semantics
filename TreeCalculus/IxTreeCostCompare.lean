/-
# Strict rule accounting and comparisons with existing evaluators

**`Charges`** records all strict rules, fork-head dispatches, triage clauses,
copied constructor volume and erased constructor volume. **`comparison_evalC`**
gives `interactions = rules + forks + triages + copies + erases`, with bounds
between one and three times the rule count plus volumes.

[disp] `EvalDisp` omits constructor builds and uses K fast paths and a skipped
S branch (see the header of `Disp.lean` and the definition of `EvalDisp` there;
`docs/interaction-nets/disp-ic.md` §2.4 describes disp's interaction-net ROM, not
these counting conventions).
**`comparison_evalDisp`** gives an exact corrected formula with an explicit
nonnegative dispatch gap. **`no_dispatch_only_formula`** refutes the uncorrected
linear-combination conjecture (design note §3.2 IN2: interactions as a fixed
linear combination of dispatches, copy volume and erase volume, with any
coefficients) already on a leaf application.

Not proved here. The arithmetic gap is not decomposed into individual skipped
branches and fast paths. Strict derivation volumes are not identified with
labelled D/E multiplicities of every run in this module. A general correction
formula for the reversible trace's volumes remains separate.
-/
import TreeCalculus.IxTreeCost
import TreeCalculus.Programs
import TreeCalculus.Disp

namespace TreeCalculus.Ix.TC.Cost

/-- Change an interaction index by a proved arithmetic equality. -/
theorem EvalNet.cast {f x v : Tree} {n k : Nat} (h : EvalNet f x v n) (e : n = k) :
    EvalNet f x v k := e ▸ h

/-- Strict counts: all rules, fork heads, triages, copied size, erased size.
The fork-head count includes K, S and each triage; triage pays one extra dispatch. -/
inductive Charges : Tree → Tree → Tree → Nat → Nat → Nat → Nat → Nat → Prop where
  | leaf (z) : Charges .leaf z (.stem z) 1 0 0 0 0
  | stem (u z) : Charges (.stem u) z (.fork u z) 1 0 0 0 0
  | k (y z) : Charges (.fork .leaf y) z y 1 1 0 0 (treeSize z)
  | s {x y z xz yz v r₁ r₂ r₃ d₁ d₂ d₃ t₁ t₂ t₃ c₁ c₂ c₃ e₁ e₂ e₃} :
      Charges x z xz r₁ d₁ t₁ c₁ e₁ → Charges y z yz r₂ d₂ t₂ c₂ e₂ →
      Charges xz yz v r₃ d₃ t₃ c₃ e₃ →
      Charges (.fork (.stem x) y) z v (r₁ + r₂ + r₃ + 1) (d₁ + d₂ + d₃ + 1)
        (t₁ + t₂ + t₃) (c₁ + c₂ + c₃ + treeSize z) (e₁ + e₂ + e₃)
  | tleaf (w x y) : Charges (.fork (.fork w x) y) .leaf w 1 1 1 0 (treeSize x + treeSize y)
  | tstem {w x y u v r d t c e} : Charges x u v r d t c e →
      Charges (.fork (.fork w x) y) (.stem u) v (r + 1) (d + 1) (t + 1)
        c (e + treeSize w + treeSize y)
  | tfork {w x y u z yu v r₁ r₂ d₁ d₂ t₁ t₂ c₁ c₂ e₁ e₂} :
      Charges y u yu r₁ d₁ t₁ c₁ e₁ → Charges yu z v r₂ d₂ t₂ c₂ e₂ →
      Charges (.fork (.fork w x) y) (.fork u z) v (r₁ + r₂ + 1) (d₁ + d₂ + 1)
        (t₁ + t₂ + 1) (c₁ + c₂) (e₁ + e₂ + treeSize w + treeSize x)

/-- The first strict count is exactly the existing all-rule evaluator count. -/
theorem Charges.evalC {f x v : Tree} {r d t c e : Nat} (h : Charges f x v r d t c e) :
    Tree.EvalC f x v r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih₁ ih₂ ih₃ => exact .s ih₁ ih₂ ih₃
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih₁ ih₂ => exact .tfork ih₁ ih₂

/-- Every fork is a rule, and every triage is a fork. -/
theorem Charges.bounds {f x v : Tree} {r d t c e : Nat} (h : Charges f x v r d t c e) :
    t ≤ d ∧ d ≤ r := by
  induction h <;> omega

/-- Strict rule accounting realizes its explicit linear combination on the net. -/
theorem Charges.net {f x v : Tree} {r d t c e : Nat} (h : Charges f x v r d t c e) :
    EvalNet f x v (r + d + t + c + e) := by
  induction h with
  | leaf z => exact (EvalNet.leaf z).cast (by omega)
  | stem u z => exact (EvalNet.stem u z).cast (by omega)
  | k y z => exact (EvalNet.k y z).cast (by omega)
  | s _ _ _ ih₁ ih₂ ih₃ => exact (EvalNet.s ih₁ ih₂ ih₃).cast (by omega)
  | tleaf w x y => exact (EvalNet.tleaf w x y).cast (by omega)
  | tstem _ ih => exact (EvalNet.tstem ih).cast (by omega)
  | tfork _ _ ih₁ ih₂ => exact (EvalNet.tfork ih₁ ih₂).cast (by omega)

/-- All strict interaction costs carry the five explicit accounting quantities. -/
theorem EvalNet.charges {f x v : Tree} {n : Nat} (h : EvalNet f x v n) :
    ∃ r d t c e, Charges f x v r d t c e ∧ n = r + d + t + c + e := by
  induction h with
  | leaf z => exact ⟨1, 0, 0, 0, 0, .leaf z, rfl⟩
  | stem u z => exact ⟨1, 0, 0, 0, 0, .stem u z, rfl⟩
  | k y z => exact ⟨1, 1, 0, 0, treeSize z, .k y z, rfl⟩
  | s _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨r₁, d₁, t₁, c₁, e₁, h₁, he₁⟩ := ih₁
    obtain ⟨r₂, d₂, t₂, c₂, e₂, h₂, he₂⟩ := ih₂
    obtain ⟨r₃, d₃, t₃, c₃, e₃, h₃, he₃⟩ := ih₃
    exact ⟨_, _, _, _, _, .s h₁ h₂ h₃, by omega⟩
  | tleaf w x y => exact ⟨1, 1, 1, 0, _, .tleaf w x y, by omega⟩
  | tstem _ ih =>
    obtain ⟨r, d, t, c, e, hc, he⟩ := ih
    exact ⟨_, _, _, _, _, .tstem hc, by omega⟩
  | tfork _ _ ih₁ ih₂ =>
    obtain ⟨r₁, d₁, t₁, c₁, e₁, h₁, he₁⟩ := ih₁
    obtain ⟨r₂, d₂, t₂, c₂, e₂, h₂, he₂⟩ := ih₂
    exact ⟨_, _, _, _, _, .tfork h₁ h₂, by omega⟩

/-- Exact linear comparison with all-rule counts and strict constructor volumes. -/
theorem comparison_evalC {f x v : Tree} {n r : Nat} (h : EvalNet f x v n)
    (hc : Tree.EvalC f x v r) :
    ∃ d t c e, Charges f x v r d t c e ∧ n = r + d + t + c + e ∧
      r + c + e ≤ n ∧ n ≤ 3 * r + c + e := by
  obtain ⟨r', d, t, c, e, ha, he⟩ := h.charges
  have hr := (ha.evalC.det hc).2
  subst r'
  have hb := ha.bounds
  exact ⟨d, t, c, e, ha, he, by omega, by omega⟩

/-- [disp] Its shortcuts never increase the strict number of fork dispatches. -/
theorem Charges.disp {f x v : Tree} {r d t c e : Nat} (h : Charges f x v r d t c e) :
    ∃ k, Tree.EvalDisp f x v k ∧ k ≤ d := by
  induction h with
  | leaf z => exact ⟨0, .leaf z, Nat.le_refl _⟩
  | stem u z => exact ⟨0, .stem u z, Nat.le_refl _⟩
  | k y z => exact ⟨1, .k y z, Nat.le_refl _⟩
  | @s x y z xz yz v r₁ r₂ r₃ d₁ d₂ d₃ t₁ t₂ t₃ c₁ c₂ c₃ e₁ e₂ e₃ h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    obtain ⟨n₁, hd₁, hn₁⟩ := ih₁
    by_cases hk : ∃ w, xz = .fork .leaf w
    · obtain ⟨w, rfl⟩ := hk
      cases h₃
      have hkc := Tree.kc_le x n₁
      exact ⟨_, .sk hd₁, by omega⟩
    · obtain ⟨n₂, hd₂, hn₂⟩ := ih₂
      obtain ⟨n₃, hd₃, hn₃⟩ := ih₃
      have hkc₁ := Tree.kc_le x n₁
      have hkc₂ := Tree.kc_le y n₂
      exact ⟨_, .s hd₁ (fun w hw => hk ⟨w, hw⟩) hd₂ hd₃, by omega⟩
  | tleaf w x y => exact ⟨1, .tleaf w x y, Nat.le_refl _⟩
  | tstem _ ih =>
    obtain ⟨n, hd, hn⟩ := ih
    exact ⟨_, .tstem hd, by omega⟩
  | tfork _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hd₁, hn₁⟩ := ih₁
    obtain ⟨n₂, hd₂, hn₂⟩ := ih₂
    exact ⟨_, .tfork hd₁ hd₂, by omega⟩

/-- [disp] Exact corrected comparison: coefficient one on disp dispatches,
plus strict rules, triages, volumes, and the nonnegative shortcut dispatch gap. -/
theorem comparison_evalDisp {f x v : Tree} {n k : Nat} (h : EvalNet f x v n)
    (hd : Tree.EvalDisp f x v k) :
    ∃ r d t c e gap, Charges f x v r d t c e ∧ d = k + gap ∧
      n = k + gap + r + t + c + e := by
  obtain ⟨r, d, t, c, e, hc, he⟩ := h.charges
  obtain ⟨k', hd', hk⟩ := hc.disp
  have heq := (hd'.det hd).2
  subst k'
  exact ⟨r, d, t, c, e, d - k, hc, by omega, by omega⟩

/-- [disp] A leaf build refutes every fixed linear combination of dispatches,
copied volume and erased volume, whatever the coefficients: one interaction, but
zero dispatches, copies and erases. -/
theorem no_dispatch_only_formula :
    ¬ ∃ a b b' : Nat, ∀ f x v n k r d t c e,
      EvalNet f x v n → Tree.EvalDisp f x v k → Charges f x v r d t c e →
      n = a * k + b * c + b' * e := by
  rintro ⟨a, b, b', h⟩
  have he := h .leaf .leaf (.stem .leaf) 1 0 1 0 0 0 0
    (.leaf .leaf) (.leaf .leaf) (.leaf .leaf)
  omega

end TreeCalculus.Ix.TC.Cost

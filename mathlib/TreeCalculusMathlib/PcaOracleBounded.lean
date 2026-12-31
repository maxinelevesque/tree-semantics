/-
# Guarded fuel evaluation and finite oracle dependence

**`pco14Evaln_bounds`** proves that every successful fuel stage checks both
the raw code and input bounds. **`pco14Evaln_mono`** preserves every returned
value when fuel increases. **`pco14Evaln_oracle_agree`** proves dependence
only on oracle arguments strictly below the displayed fuel, including
queries made after intermediate computations. **`pco14Evaln_from_table`**
replaces the full oracle by its actual finite answer table.

Not proved here. The finite-table identity is not itself a universal-
recursiveness assertion. Soundness, completeness, the effective table
evaluator, and unbounded least-stage search remain separate proof obligations.
-/
import TreeCalculusMathlib.PcaOracleCurry

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

def pco14Recode : pco14Instr → Nat
  | .zero => pco14Zero
  | .succ => pco14Succ
  | .left => pco14Left
  | .right => pco14Right
  | .oracle => pco14Oracle
  | .pair f g => pco14Pair f g
  | .comp f g => pco14Comp f g
  | .prec f g => pco14Prec f g
  | .rfind f => pco14Rfind f

/-- Every raw natural is the actual arithmetic code of its decoded instruction. -/
theorem pco14Recode_head (e : Nat) : pco14Recode (pco14Head e) = e := by
  by_cases he : e < 5
  · have ha : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl
  · have heq : (e - 5) + 5 = e := by omega
    have hhead := pco14Head_tail (e - 5)
    rw [heq] at hhead
    rw [hhead]
    have hm := Nat.mod_lt (e - 5) (by decide : 0 < 4)
    have hd := Nat.mod_add_div (e - 5) 4
    by_cases h0 : (e - 5) % 4 = 0
    · simp only [if_pos h0, pco14Recode, pco14Pair, Nat.pair_unpair]
      omega
    · by_cases h1 : (e - 5) % 4 = 1
      · simp only [if_neg h0, if_pos h1, pco14Recode, pco14Comp, Nat.pair_unpair]
        omega
      · by_cases h2 : (e - 5) % 4 = 2
        · simp only [if_neg h0, if_neg h1, if_pos h2, pco14Recode, pco14Prec,
            Nat.pair_unpair]
          omega
        · simp only [if_neg h0, if_neg h1, if_neg h2, pco14Recode, pco14Rfind]
          omega

/-- One genuine instruction step using only the supplied previous-stage evaluator. -/
def pco14Step (O : Nat → Bool) (previous : Nat → Nat → Option Nat) (e n : Nat) : Option Nat :=
  match pco14Head e with
  | .zero => some 0
  | .succ => some (n + 1)
  | .left => some n.unpair.1
  | .right => some n.unpair.2
  | .oracle => some (if O n then 1 else 0)
  | .pair f g => do
      let a ← previous f n
      let b ← previous g n
      pure (Nat.pair a b)
  | .comp f g => do
      let b ← previous g n
      previous f b
  | .prec f g =>
      match n.unpair.2 with
      | 0 => previous f n.unpair.1
      | k + 1 => do
          let i ← previous e (Nat.pair n.unpair.1 k)
          previous g (Nat.pair n.unpair.1 (Nat.pair k i))
  | .rfind f => do
      let v ← previous f (Nat.pair n.unpair.1 n.unpair.2)
      if v = 0 then some n.unpair.2
        else previous e (Nat.pair n.unpair.1 (n.unpair.2 + 1))

/-- Both code and value are guarded at every recursive call, not only at entry. -/
def pco14Evaln (O : Nat → Bool) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | k + 1, e, n =>
      if e ≤ k ∧ n ≤ k then pco14Step O (pco14Evaln O k) e n else none

theorem pco14Evaln_bounds (O : Nat → Bool) {k e n r : Nat}
    (h : pco14Evaln O k e n = some r) : e < k ∧ n < k := by
  cases k with
  | zero => cases h
  | succ k =>
    simp only [pco14Evaln] at h
    split_ifs at h with hb <;> omega

theorem pco14Step_mono (O : Nat → Bool) {a b : Nat → Nat → Option Nat}
    (hab : ∀ e n r, a e n = some r → b e n = some r) (e n r : Nat)
    (h : pco14Step O a e n = some r) : pco14Step O b e n = some r := by
  cases he : pco14Head e with
  | zero => simpa [pco14Step, he] using h
  | succ => simpa [pco14Step, he] using h
  | left => simpa [pco14Step, he] using h
  | right => simpa [pco14Step, he] using h
  | oracle => simpa [pco14Step, he] using h
  | pair f g =>
    cases hx : a f n with
    | none => simp [pco14Step, he, hx] at h
    | some x =>
      cases hy : a g n with
      | none => simp [pco14Step, he, hx, hy] at h
      | some y =>
        have hbx := hab _ _ _ hx
        have hby := hab _ _ _ hy
        simpa [pco14Step, he, hx, hy, hbx, hby] using h
  | comp f g =>
    cases hx : a g n with
    | none => simp [pco14Step, he, hx] at h
    | some x =>
      have hy : a f x = some r := by simpa [pco14Step, he, hx] using h
      simp [pco14Step, he, hab _ _ _ hx, hab _ _ _ hy]
  | prec f g =>
    cases hn : n.unpair.2 with
    | zero =>
      have hf : a f n.unpair.1 = some r := by simpa only [pco14Step, he, hn] using h
      simpa only [pco14Step, he, hn] using hab _ _ _ hf
    | succ k =>
      cases hx : a e (Nat.pair n.unpair.1 k) with
      | none => simp [pco14Step, he, hn, hx] at h
      | some x =>
        have hy : a g (Nat.pair n.unpair.1 (Nat.pair k x)) = some r := by
          simpa [pco14Step, he, hn, hx] using h
        simp [pco14Step, he, hn, hab _ _ _ hx, hab _ _ _ hy]
  | rfind f =>
    cases hx : a f n with
    | none => simp [pco14Step, he, hx] at h
    | some x =>
      have hbx := hab _ _ _ hx
      by_cases hx0 : x = 0
      · simpa [pco14Step, he, hx, hbx, hx0] using h
      · have hy : a e (Nat.pair n.unpair.1 (n.unpair.2 + 1)) = some r := by
          simpa [pco14Step, he, hx, hx0] using h
        simp [pco14Step, he, hbx, hx0, hab _ _ _ hy]

theorem pco14Evaln_mono (O : Nat → Bool) {k l : Nat} (hkl : k ≤ l) :
    ∀ e n r, pco14Evaln O k e n = some r → pco14Evaln O l e n = some r := by
  induction k generalizing l with
  | zero => intro e n r h; cases h
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      intro e n r h
      have hb := pco14Evaln_bounds O h
      have he : e ≤ l ∧ n ≤ l := by omega
      have hk : e ≤ k ∧ n ≤ k := by omega
      simp only [pco14Evaln, if_pos hk] at h
      rw [pco14Evaln, if_pos he]
      exact pco14Step_mono O (ih (by omega)) e n r h

/-- This includes every intermediate query, because each child repeats the value guard. -/
theorem pco14Evaln_oracle_agree {O O' : Nat → Bool} (k : Nat)
    (hO : ∀ q, q < k → O q = O' q) (e n : Nat) :
    pco14Evaln O k e n = pco14Evaln O' k e n := by
  revert hO
  induction k generalizing e n with
  | zero => intro _; rfl
  | succ k ih =>
    intro hO
    have hp : pco14Evaln O k = pco14Evaln O' k := by
      funext e n
      apply ih
      intro q hq
      exact hO q (by omega)
    simp only [pco14Evaln, hp]
    by_cases hb : e ≤ k ∧ n ≤ k
    · simp only [if_pos hb]
      unfold pco14Step
      cases pco14Head e <;> try rfl
      rw [hO n (by omega)]
    · simp only [if_neg hb]

def pco14OracleTable (O : Nat → Bool) (k : Nat) : List Nat :=
  (List.range k).map (fun n => if O n then 1 else 0)

def pco14TableOracle (table : List Nat) (n : Nat) : Bool :=
  table[n]?.getD 0 == 1

theorem pco14OracleTable_agree (O : Nat → Bool) (k n : Nat) (hn : n < k) :
    pco14TableOracle (pco14OracleTable O k) n = O n := by
  cases ho : O n <;>
    simp [pco14TableOracle, pco14OracleTable, List.getElem?_range hn, ho]

/-- **The actual infinite oracle is replaced by exactly its first k answers.** -/
theorem pco14Evaln_from_table (O : Nat → Bool) (k e n : Nat) :
    pco14Evaln O k e n =
      pco14Evaln (pco14TableOracle (pco14OracleTable O k)) k e n := by
  apply pco14Evaln_oracle_agree
  intro q hq
  exact (pco14OracleTable_agree O k q hq).symm

end Bridge
end TreeCalculus

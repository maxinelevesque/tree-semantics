/-
# Parsing, producing and serializing the same compiler output

The executable producer returns an actual pco15Subst index. Its exact meter
counts raw-head decodes, syntax visits/copies and raw arithmetic constructors
as separate unit operations, then adds them. This is an explicit idealized
model, not a bit-time theorem. `popSpecialize_size` exposes the unary literal
cost of the ACCEPTED pco14Curry tracker: its size depends on raw index
magnitude, not just on the substituted AST's size.

Not proved here. Arithmetic pairing/unpairing is not constant physical time;
the meter does not account for its operand bit lengths, sharing, allocation,
or peak space. No general polynomial resource equivalence is inferred.
-/
import TreeCalculusMathlib.PcaOraclePushExamples

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popParse (e : Nat) : popCode × Nat :=
  match h : pco14Head e with
  | .zero => (.zero, 1)
  | .succ => (.succ, 1)
  | .left => (.left, 1)
  | .right => (.right, 1)
  | .oracle => (.oracle, 1)
  | .pair f g =>
      let x := popParse f; let y := popParse g
      (.pair x.1 y.1, 1 + x.2 + y.2)
  | .comp f g =>
      let x := popParse f; let y := popParse g
      (.comp x.1 y.1, 1 + x.2 + y.2)
  | .prec f g =>
      let x := popParse f; let y := popParse g
      (.prec x.1 y.1, 1 + x.2 + y.2)
  | .rfind f => let x := popParse f; (.rfind x.1, 1 + x.2)
termination_by e
decreasing_by
  all_goals
    have hs := pco14Head_smaller e
    simp only [h] at hs
    omega

theorem popParse_spec (e : Nat) :
    (popParse e).1 = popDecode e ∧ (popParse e).2 = popSize (popDecode e) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    have hs := pco14Head_smaller e
    rw [popParse, popDecode]
    cases hi : pco14Head e <;> simp only [hi] at hs ⊢
    case zero => simp [popSize]
    case succ => simp [popSize]
    case left => simp [popSize]
    case right => simp [popSize]
    case oracle => simp [popSize]
    case pair f g => simp [popSize, (ih f hs.1).1, (ih f hs.1).2, (ih g hs.2).1, (ih g hs.2).2]
    case comp f g => simp [popSize, (ih f hs.1).1, (ih f hs.1).2, (ih g hs.2).1, (ih g hs.2).2]
    case prec f g => simp [popSize, (ih f hs.1).1, (ih f hs.1).2, (ih g hs.2).1, (ih g hs.2).2]
    case rfind f => simp [popSize, (ih f hs).1, (ih f hs).2]

def popSerialize : popCode → Nat × Nat
  | .zero => (pco14Zero, 1)
  | .succ => (pco14Succ, 1)
  | .left => (pco14Left, 1)
  | .right => (pco14Right, 1)
  | .oracle => (pco14Oracle, 1)
  | .pair f g =>
      let x := popSerialize f; let y := popSerialize g
      (pco14Pair x.1 y.1, 1 + x.2 + y.2)
  | .comp f g =>
      let x := popSerialize f; let y := popSerialize g
      (pco14Comp x.1 y.1, 1 + x.2 + y.2)
  | .prec f g =>
      let x := popSerialize f; let y := popSerialize g
      (pco14Prec x.1 y.1, 1 + x.2 + y.2)
  | .rfind f => let x := popSerialize f; (pco14Rfind x.1, 1 + x.2)

theorem popSerialize_spec (e : popCode) :
    (popSerialize e).1 = popEncode e ∧ (popSerialize e).2 = popSize e := by
  induction e <;> simp_all [popSerialize, popEncode, popSize]

/-- Ordinary executable production, with all intermediate code provenance. -/
def popPipeline (q e : Nat) : Nat × Nat :=
  let x := popParse q
  let y := popParse e
  let z := popBuild x.1 y.1
  let out := popSerialize z.1
  (out.1, x.2 + y.2 + z.2 + out.2)

theorem popPipeline_code (q e : Nat) : (popPipeline q e).1 = pco15Subst q e := by
  simp only [popPipeline, (popParse_spec q).1, (popParse_spec e).1,
    (popSerialize_spec _).1, popBuild_code, popSubst_encode, popEncode_decode]

theorem popPipeline_work (q e : Nat) :
    (popPipeline q e).2 = popSize (popDecode q) + 2 * popSize (popDecode e) +
      popSolid (popDecode e) + 2 * popLeaves (popDecode e) * popSize (popDecode q) := by
  simp only [popPipeline, (popParse_spec q).1, (popParse_spec q).2,
    (popParse_spec e).1, (popParse_spec e).2, (popSerialize_spec _).2,
    popBuild_code, popBuild_work, popSubst_size]
  ring

/-- Production and later execution are composed only for this SAME returned
raw code. The equality retains the query-service charge explicitly. -/
theorem popPipeline_then_run {A B : Nat → Bool} (q : Nat) (hq : popRealizes A B q)
    {e n r w : Nat} {qs : List Nat} (h : popRun A e n r w qs) (tariff : Nat → Nat) :
    ∃ v ts, popService A B (popDecode q) qs v ts ∧
      popRun B (popPipeline q e).1 n r (w + v) ts ∧
      (popPipeline q e).2 + popBill tariff (w + v) ts =
        popSize (popDecode q) + 2 * popSize (popDecode e) + popSolid (popDecode e) +
        2 * popLeaves (popDecode e) * popSize (popDecode q) + w + popBill tariff v ts := by
  obtain ⟨v, ts, hs, ht⟩ := popSubst_run q hq h
  refine ⟨v, ts, hs, by simpa only [popPipeline_code] using ht, ?_⟩
  rw [popPipeline_work]
  simp [popBill, Nat.add_assoc]

theorem popConst_size (a : Nat) : popSize (popConst a) = 2 * a + 1 := by
  induction a <;> simp [popConst, popSize, *]
  omega

def popId : popCode := .pair .left .right

@[simp] theorem popId_encode : popEncode popId = pco14Id := rfl

def popCurry (e : popCode) (a : Nat) : popCode := .comp e (.pair (popConst a) popId)

@[simp] theorem popCurry_encode (e : popCode) (a : Nat) :
    popEncode (popCurry e a) = pco14Curry (popEncode e) a := by
  simp [popCurry, popEncode, pco14Curry]

theorem popCurry_size (e : popCode) (a : Nat) :
    popSize (popCurry e a) = popSize e + 2 * a + 6 := by
  simp [popCurry, popSize, popConst_size, popId]
  omega

/-- Unary specialization really pays for the raw compiled INDEX a.
Replacing a by AST size or bit length in this formula is unjustified. -/
theorem popSpecialize_size (u q e : Nat) :
    popSize (popDecode (popSpecialize u q e)) =
      popSize (popDecode u) + 2 * pco15Subst q e + 6 := by
  have he : popSpecialize u q e = popEncode (popCurry (popDecode u) (pco15Subst q e)) := by
    simp [popSpecialize, popCompile]
  rw [he, popDecode_encode, popCurry_size]

theorem popSpecialize_size_lower (u q e : Nat) :
    2 * pco15Subst q e ≤ popSize (popDecode (popSpecialize u q e)) := by
  rw [popSpecialize_size]
  omega

/-- A separate, actual binary length; zero has length zero. -/
def popBitLength (n : Nat) : Nat :=
  if h : n = 0 then 0 else 1 + popBitLength (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem popBitLength_bound (n : Nat) : n < 2 ^ popBitLength n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; simp [popBitLength]
    · have hd : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hh := ih (n / 2) hd
      have hm := Nat.mod_lt n (by decide : 0 < 2)
      have he := Nat.mod_add_div n 2
      rw [popBitLength]
      simp only [hn, ↓reduceDIte]
      rw [Nat.add_comm 1, pow_succ]
      omega

/-- A closed separation of the three representations, with no large evaluation. -/
theorem popRepresentation_control :
    popEncode popCode.oracle = 4 ∧ popBitLength (popEncode popCode.oracle) = 3 ∧
      popSize popCode.oracle = 1 := by
  refine ⟨rfl, ?_, rfl⟩
  change popBitLength 4 = 3
  have step (m : Nat) (h : m ≠ 0) : popBitLength m = 1 + popBitLength (m / 2) := by
    rw [popBitLength]
    simp [h]
  rw [step 4 (by decide), show 4 / 2 = 2 by rfl, step 2 (by decide),
    show 2 / 2 = 1 by rfl, step 1 (by decide), show 1 / 2 = 0 by rfl]
  simp [popBitLength]

/-- Actual raw-index growth for a duplicating family, distinct from popTower_size. -/
theorem popTower_raw_recurrence (k : Nat) :
    popEncode (popTower (k + 1)) =
      pco15Subst (pco14Pair pco14Oracle pco14Oracle) (popEncode (popTower k)) := by
  simp [popTower, popSubst_encode, popDouble, popEncode]

end TreeCalculus.Bridge

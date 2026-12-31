/-
# Exact successful preparation grammar and constructed fuel

The result predicate is a mathematical specification proved backward through
EVERY actual transition. It is never a runtime callback or an assumed
adequacy/cost field. A successful boot thus exposes the actual benchmark
argument grammar and the exact allocated fuel word. All raw preparation
paths, including rejection, are bounded separately in FuelTotal.

Not proved here: external token/program layout, arbitrary-program failure
classification, or host runtime.
-/
import TreeCalculus.ReflHeapPushFuelTotal

namespace TreeCalculus
namespace Tree

theorem rhpUnaryOf_word (word : rhpUnary) : rhpUnaryOf word.length = word := by
  induction word with
  | nil => rfl
  | cons u word ih => cases u; simp only [List.length_cons, rhpUnaryOf, ih]

def rhpFuelResult : rhpFuelCfg → rhpUnary → Prop
  | .boot code coefficient arg, fuel =>
      ∃ j s, arg = r15HeapFixedArg j s ∧
        fuel = rhpUnaryOf ((code.length + coefficient.length) * (j + 2) + 1)
  | .outer coefficient arg, fuel =>
      ∃ j s, arg = r15HeapFixedArg j s ∧ fuel = rhpUnaryOf (coefficient.length * (j + 2) + 1)
  | .env coefficient env, fuel =>
      ∃ j, env = .fork (num j) .leaf ∧ fuel = rhpUnaryOf (coefficient.length * (j + 2) + 1)
  | .tail coefficient n tail, fuel =>
      ∃ j, n = num j ∧ tail = .leaf ∧ fuel = rhpUnaryOf (coefficient.length * (j + 2) + 1)
  | .scan coefficient n out, fuel =>
      ∃ j, n = num j ∧ fuel = rhpUnaryOf (coefficient.length * (j + 2) + out.length + 1)
  | .copy coefficient todo out (.next n), fuel =>
      ∃ j, n = num j ∧
        fuel = rhpUnaryOf (coefficient.length * (j + 2) + todo.length + out.length + 1)
  | .copy coefficient todo out .extraOne, fuel =>
      fuel = rhpUnaryOf (todo.length + out.length + coefficient.length + 1)
  | .copy _ todo out .extraTwo, fuel => fuel = rhpUnaryOf (todo.length + out.length + 1)
  | .done word, fuel => fuel = word
  | .failed, _ => False

theorem rhpFuelStep_result {c d : rhpFuelCfg} {a : Nat} {fuel : rhpUnary}
    (hs : rhpFuelStep c a d) (hd : rhpFuelResult d fuel) : rhpFuelResult c fuel := by
  cases c with
  | boot code coefficient arg =>
    cases code with
    | nil =>
      cases hs
      simpa only [rhpFuelResult, List.length_nil, Nat.zero_add] using hd
    | cons _ code =>
      cases hs
      simpa only [rhpFuelResult, List.length_cons, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hd
  | outer coefficient arg =>
    cases arg with
    | leaf => cases hs; cases hd
    | stem t => cases hs; cases hd
    | fork env s =>
      cases hs
      obtain ⟨j, henv, hword⟩ := hd
      exact ⟨j, s, by rw [henv]; rfl, hword⟩
  | env coefficient env =>
    cases env with
    | leaf => cases hs; cases hd
    | stem t => cases hs; cases hd
    | fork n tail =>
      cases hs
      obtain ⟨j, hn, htail, hword⟩ := hd
      exact ⟨j, by rw [hn, htail], hword⟩
  | tail coefficient n tail =>
    cases tail with
    | leaf =>
      cases hs
      obtain ⟨j, hn, hword⟩ := hd
      exact ⟨j, hn, rfl, by simpa only [List.length_nil, Nat.add_zero] using hword⟩
    | stem t => cases hs; cases hd
    | fork t u => cases hs; cases hd
  | scan coefficient n out =>
    cases n with
    | leaf =>
      cases hs
      refine ⟨0, rfl, ?_⟩
      have he : coefficient.length * (0 + 2) + out.length + 1 =
          coefficient.length + out.length + coefficient.length + 1 := by omega
      simpa only [rhpFuelResult, he] using hd
    | stem n =>
      cases hs
      obtain ⟨j, hn, hword⟩ := hd
      refine ⟨j + 1, by rw [hn]; rfl, ?_⟩
      have he : coefficient.length * ((j + 1) + 2) + out.length + 1 =
          coefficient.length * (j + 2) + coefficient.length + out.length + 1 := by
        have hj : (j + 1) + 2 = (j + 2) + 1 := by omega
        rw [hj, Nat.mul_add, Nat.mul_one]
      simpa only [he] using hword
    | fork t u => cases hs; cases hd
  | copy coefficient todo out resume =>
    cases todo with
    | nil =>
      cases resume with
      | next n =>
        cases hs
        simpa only [rhpFuelAfter, rhpFuelResult, List.length_nil, Nat.add_zero] using hd
      | extraOne =>
        cases hs
        simpa only [rhpFuelAfter, rhpFuelResult, List.length_nil, Nat.zero_add, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using hd
      | extraTwo =>
        cases hs
        dsimp only [rhpFuelResult] at hd ⊢
        rw [hd]
        simp only [List.length_nil, Nat.zero_add]
        change () :: out = () :: rhpUnaryOf out.length
        rw [rhpUnaryOf_word]
    | cons _ todo =>
      cases hs
      cases resume <;>
        simpa only [rhpFuelResult, List.length_cons, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hd
  | done word => simp [rhpFuelStep, rhpFuelNext] at hs
  | failed => simp [rhpFuelStep, rhpFuelNext] at hs

theorem rhpFuelExec_result {c d : rhpFuelCfg} {steps allocated : Nat} {fuel : rhpUnary}
    (h : rhpFuelExec c steps allocated d) : rhpFuelResult d fuel → rhpFuelResult c fuel := by
  induction h with
  | refl => exact id
  | cons hs ht ih => intro hd; exact rhpFuelStep_result hs (ih hd)

/-- Every actual successful preparation run constructs exactly the required
fuel for the actual numeral in its validated benchmark argument. -/
theorem rhpFuel_success_inverse {code fuel : rhpUnary} {arg : Tree} {steps allocated : Nat}
    (h : rhpFuelExec (.boot code [] arg) steps allocated (.done fuel)) :
    ∃ j s, arg = r15HeapFixedArg j s ∧ fuel = rhpUnaryOf (code.length * (j + 2) + 1) := by
  have hc := rhpFuelExec_result h rfl
  simpa only [rhpFuelResult, List.length_nil, Nat.add_zero] using hc

end Tree
end TreeCalculus

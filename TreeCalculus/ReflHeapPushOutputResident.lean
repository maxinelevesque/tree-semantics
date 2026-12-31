/-
# Reachable storage during linked-bit output

The output controller owns eight register words and two words per reachable
list link. A read cursor points into the retained bit list. Its suffix witness
below starts at that very list and advances by three cons cells on each read.
The layout is a representation of immutable lists, not host pointer identity.
The input wire is supplied by the preceding execution. Retired links remain
in the separate no-reclamation trace.
-/
import TreeCalculus.ReflHeapPushBinaryIO

namespace TreeCalculus
namespace Tree

def rhpOutputLayout (n : Nat) : rhpIOCfg → Prop
  | .run _ => False
  | .write xs acc => 3 * xs.length + acc.length = 3 * n
  | .bits todo acc => todo.length + acc.length = 3 * n
  | .read bs todo acc => bs.length = 3 * n ∧ todo.length + 3 * acc.length = 3 * n ∧
      ∃ seen, bs = seen ++ todo
  | .words bs todo acc => bs.length = 3 * n ∧ todo.length + acc.length = n
  | .done bs xs => bs.length = 3 * n ∧ xs.length = n
  | .bad => True

def rhpOutputResident : rhpIOCfg → Nat
  | .run _ => 0
  | .write xs acc => 8 + 2 * (xs.length + acc.length)
  | .bits todo acc => 8 + 2 * (todo.length + acc.length)
  | .read bs _ acc => 8 + 2 * (bs.length + acc.length)
  | .words bs todo acc => 8 + 2 * (bs.length + todo.length + acc.length)
  | .done bs xs => 8 + 2 * (bs.length + xs.length)
  | .bad => 8

theorem rhpOutputLayout_bound {n : Nat} {q : rhpIOCfg} (h : rhpOutputLayout n q) :
    rhpOutputResident q ≤ 8 + 8 * n := by
  cases q <;> simp only [rhpOutputLayout, rhpOutputResident] at * <;> omega

theorem rhpOutputLayout_step {n a : Nat} {q d : rhpIOCfg}
    (hl : rhpOutputLayout n q) (hs : rhpIOStep q a d) :
    rhpOutputLayout n d ∧ rhpOutputResident d ≤ rhpOutputResident q + a := by
  unfold rhpIOStep at hs
  cases q with
  | run => cases hl
  | done | bad => cases hs
  | write xs acc =>
    cases xs <;> simp only [rhpIONext, Option.some.injEq, Prod.mk.injEq] at hs <;>
      obtain ⟨rfl, rfl⟩ := hs <;>
      simp only [rhpOutputLayout, rhpOutputResident, List.length_cons, List.length_nil] at * <;> omega
  | bits todo acc =>
    cases todo with
    | nil =>
      cases hs
      simp only [rhpOutputLayout, rhpOutputResident, List.length_nil] at *
      exact ⟨⟨by omega, by omega, [], rfl⟩, by omega⟩
    | cons b bs =>
      cases hs
      simp only [rhpOutputLayout, rhpOutputResident, List.length_cons] at *
      omega
  | words bs todo acc =>
    cases todo <;> cases hs <;>
      simp only [rhpOutputLayout, rhpOutputResident, List.length_cons, List.length_nil] at * <;> omega
  | read bs todo acc =>
    obtain ⟨hlen, hcount, seen, hseen⟩ := hl
    match todo with
    | [] =>
      cases hs
      simp only [rhpOutputLayout, rhpOutputResident, List.length_nil] at *
      omega
    | [_] | [_, _] =>
      cases hs
      exact ⟨True.intro, by simp only [rhpOutputResident]; omega⟩
    | x :: y :: z :: rest =>
      simp only [rhpIONext] at hs
      cases hcode : rhpReadCode x y z with
      | none =>
        rw [hcode] at hs
        cases hs
        exact ⟨True.intro, by simp only [rhpOutputResident]; omega⟩
      | some w =>
        rw [hcode] at hs
        cases hs
        simp only [List.length_cons] at hcount
        refine ⟨⟨hlen, by simp only [List.length_cons]; omega, seen ++ [x,y,z], ?_⟩, ?_⟩
        · rw [List.append_assoc]
          exact hseen
        · simp only [rhpOutputResident, List.length_cons]
          omega

theorem rhpOutputLayout_exec {n t a : Nat} {q d : rhpIOCfg}
    (h : rhpIOExec q t a d) (hl : rhpOutputLayout n q) :
    rhpOutputLayout n d ∧ rhpOutputResident d ≤ rhpOutputResident q + a := by
  induction h with
  | refl => exact ⟨hl, Nat.le_refl _⟩
  | cons hs _ ih =>
    obtain ⟨hm, ha⟩ := rhpOutputLayout_step hl hs
    obtain ⟨hd, hb⟩ := ih hm
    exact ⟨hd, by omega⟩

/-- Both bounds apply to every prefix, including the two reversal passes.
The eight initial register words were charged at the output handoff. -/
theorem rhpOutput_prefix (xs : List r15HeapWire) {q : rhpIOCfg} {t a : Nat}
    (h : rhpIOExec (.write xs []) t a q) :
    rhpOutputLayout xs.length q ∧ rhpOutputResident q ≤ 8 + 2 * xs.length + a ∧
      rhpOutputResident q ≤ 8 + 8 * xs.length := by
  obtain ⟨hl, hb⟩ := rhpOutputLayout_exec (n := xs.length) h rfl
  exact ⟨hl, hb, rhpOutputLayout_bound hl⟩

theorem rhpOutput_final_resident (xs : List r15HeapWire) :
    rhpOutputResident (.done (rhpOutputBits xs) xs) = 8 + 8 * xs.length := by
  simp only [rhpOutputResident, rhpOutputBits_length]
  omega

end Tree
end TreeCalculus

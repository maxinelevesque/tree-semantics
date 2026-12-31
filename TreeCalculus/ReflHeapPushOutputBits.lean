/-
# Linked-bit output and readback of the emitted graph

The five wire symbols use 000, 001, 010, 011 and 100 in constructor order.
Addresses remain unary. Each bit or token cons costs two words. Each phase
change reserves eight words for control. The decoder retains the original
bit-list pointer while rebuilding the wire. No phase traverses a list in
one instruction. The recursive encoding below is only a specification.
-/
import TreeCalculus.ReflHeapPushBinaryExact

namespace TreeCalculus
namespace Tree

def rhpWireCode : r15HeapWire → Bool × Bool × Bool
  | .leafTag => (false, false, false)
  | .stemTag => (false, false, true)
  | .forkTag => (false, true, false)
  | .one => (false, true, true)
  | .zero => (true, false, false)

def rhpReadCode : Bool → Bool → Bool → Option r15HeapWire
  | false, false, false => some .leafTag
  | false, false, true => some .stemTag
  | false, true, false => some .forkTag
  | false, true, true => some .one
  | true, false, false => some .zero
  | _, _, _ => none

theorem rhpReadCode_wire (x : r15HeapWire) :
    rhpReadCode (rhpWireCode x).1 (rhpWireCode x).2.1 (rhpWireCode x).2.2 = some x := by
  cases x <;> rfl

def rhpOutputBits : List r15HeapWire → List Bool
  | [] => []
  | x :: xs =>
    let p := rhpWireCode x
    p.1 :: p.2.1 :: p.2.2 :: rhpOutputBits xs

theorem rhpOutputBits_length (xs : List r15HeapWire) :
    (rhpOutputBits xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rhpOutputBits, List.length_cons, ih]; omega

inductive rhpIOCfg where
  | run : rhpBinaryCfg → rhpIOCfg
  | write : List r15HeapWire → List Bool → rhpIOCfg
  | bits : List Bool → List Bool → rhpIOCfg
  | read : List Bool → List Bool → List r15HeapWire → rhpIOCfg
  | words : List Bool → List r15HeapWire → List r15HeapWire → rhpIOCfg
  | done : List Bool → List r15HeapWire → rhpIOCfg
  | bad

def rhpIONext : rhpIOCfg → Option (Nat × rhpIOCfg)
  | .run q =>
    match rhpBinaryNext q with
    | some (a, d) => some (a, .run d)
    | none => match q with
      | .execute (.done _ out _ _ _) => some (8, .write out [])
      | _ => none
  | .write (x :: xs) acc =>
    let p := rhpWireCode x
    some (6, .write xs (p.2.2 :: p.2.1 :: p.1 :: acc))
  | .write [] acc => some (8, .bits acc [])
  | .bits (b :: bs) acc => some (2, .bits bs (b :: acc))
  | .bits [] bs => some (8, .read bs bs [])
  | .read bs [] acc => some (8, .words bs acc [])
  | .read bs (a :: b :: c :: rest) acc =>
    match rhpReadCode a b c with
    | some x => some (2, .read bs rest (x :: acc))
    | none => some (8, .bad)
  | .read _ _ _ => some (8, .bad)
  | .words bs (x :: xs) acc => some (2, .words bs xs (x :: acc))
  | .words bs [] xs => some (8, .done bs xs)
  | .done _ _ | .bad => none

def rhpIOStep (c : rhpIOCfg) (a : Nat) (d : rhpIOCfg) := rhpIONext c = some (a, d)

inductive rhpIOExec : rhpIOCfg → Nat → Nat → rhpIOCfg → Prop where
  | refl (c) : rhpIOExec c 0 0 c
  | cons {c d e t a b} : rhpIOStep c a d → rhpIOExec d t b e →
      rhpIOExec c (t + 1) (a + b) e

theorem rhpIOExec_one {c d : rhpIOCfg} {a : Nat} (h : rhpIOStep c a d) :
    rhpIOExec c 1 a d := by simpa using rhpIOExec.cons h (rhpIOExec.refl d)

theorem rhpIOExec_trans {c d e : rhpIOCfg} {s t a b : Nat}
    (h : rhpIOExec c s a d) (g : rhpIOExec d t b e) :
    rhpIOExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpIOExec.cons hs (ih g)

def rhpIORunFor : Nat → rhpIOCfg → Nat × rhpIOCfg
  | 0, c => (0, c)
  | n + 1, c => match rhpIONext c with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpIORunFor n d
        (allocated + next.1, next.2)

theorem rhpIOExec_runFor {c d : rhpIOCfg} {steps allocated : Nat}
    (h : rhpIOExec c steps allocated d) : rhpIORunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih => unfold rhpIOStep at hs; simp only [rhpIORunFor, hs, ih]

theorem rhpIOExec_chronological {c d : rhpIOCfg} {steps allocated : Nat}
    (h : rhpIOExec c steps allocated d) :
    ∃ es : r15HeapTrace, es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.steps es = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      ∀ initial, r15HeapTrace_valid initial es ∧
        r15HeapTrace_final initial es = initial + allocated ∧
        r15HeapTrace_peak initial es = initial + allocated := by
  induction h with
  | refl => exact ⟨[], rfl, rfl, rfl, fun _ => ⟨True.intro, rfl, rfl⟩⟩
  | @cons c d e t a b hs ht ih =>
    obtain ⟨es, hn, hsteps, halloc, hflow⟩ := ih
    refine ⟨rhpBumpEvent a :: es, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hn]
    · simp only [r15HeapTrace_sum, rhpBumpEvent, hsteps]; omega
    · simp only [r15HeapTrace_sum, rhpBumpEvent, halloc]
    · intro initial
      obtain ⟨hv, hf, hp⟩ := hflow (initial + a)
      constructor
      · simpa only [r15HeapTrace_valid, rhpBumpEvent, r15HeapEvent_next,
          Nat.sub_zero] using And.intro (Nat.zero_le (initial + a)) hv
      constructor
      · simpa only [r15HeapTrace_final, rhpBumpEvent, r15HeapEvent_next,
          Nat.sub_zero, Nat.add_assoc] using hf
      · simp only [r15HeapTrace_peak, rhpBumpEvent, r15HeapEvent_next,
          Nat.sub_zero, Nat.add_zero, hp]
        have hm : initial + a ≤ initial + a + b := by omega
        simpa only [Nat.add_assoc] using Nat.max_eq_right hm

theorem rhpIOExec_counts {c d : rhpIOCfg} {s t a b : Nat}
    (h : rhpIOExec c s a d) (ht : s = t) (ha : a = b) : rhpIOExec c t b d := by
  subst t
  subst b
  exact h

theorem rhpIOExec_run {c d : rhpBinaryCfg} {t a : Nat} (h : rhpBinaryExec c t a d) :
    rhpIOExec (.run c) t a (.run d) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (by simp only [rhpIOStep, rhpIONext, rhpBinaryStep_next hs]) ih

theorem rhpIOExec_write (xs : List r15HeapWire) (acc : List Bool) :
    rhpIOExec (.write xs acc) xs.length (6 * xs.length)
      (.write [] ((rhpOutputBits xs).reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil => exact .refl _
  | cons x xs ih =>
    let p := rhpWireCode x
    have hs : rhpIOStep (.write (x :: xs) acc) 6
        (.write xs (p.2.2 :: p.2.1 :: p.1 :: acc)) := rfl
    simpa only [rhpOutputBits, p, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, Nat.mul_succ, Nat.add_comm] using rhpIOExec.cons hs (ih _)

theorem rhpIOExec_read (bs : List Bool) (xs acc : List r15HeapWire) :
    rhpIOExec (.read bs (rhpOutputBits xs) acc) xs.length (2 * xs.length)
      (.read bs [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil => exact .refl _
  | cons x xs ih =>
    have hs : rhpIOStep (.read bs (rhpOutputBits (x :: xs)) acc) 2
        (.read bs (rhpOutputBits xs) (x :: acc)) := by
      simp only [rhpIOStep, rhpOutputBits, rhpIONext, rhpReadCode_wire]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.mul_succ, Nat.add_comm] using rhpIOExec.cons hs (ih _)

theorem rhpIOExec_reverse {α : Type} (cfg : List α → List α → rhpIOCfg)
    (step : ∀ x xs acc, rhpIOStep (cfg (x :: xs) acc) 2 (cfg xs (x :: acc)))
    (xs acc : List α) :
    rhpIOExec (cfg xs acc) xs.length (2 * xs.length) (cfg [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil => exact .refl _
  | cons x xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.mul_succ, Nat.add_comm] using rhpIOExec.cons (step x xs acc) (ih _)

/-- Encode, restore order, decode and restore order again. Both returned
lists are built on this path. No externally prepared copy is supplied. -/
theorem rhpIOExec_output (D : rhpRuntime) (xs : List r15HeapWire) (H : rhpStore)
    (cap root : rhpUnary) :
    rhpIOExec (.run (.execute (.done D xs H cap root))) (6 * xs.length + 5)
      (16 * xs.length + 40) (.done (rhpOutputBits xs) xs) := by
  let bs := rhpOutputBits xs
  have h₀ : rhpIOStep (.run (.execute (.done D xs H cap root))) 8 (.write xs []) := rfl
  have h₁ := rhpIOExec_write xs []
  have h₂ : rhpIOStep (.write [] bs.reverse) 8 (.bits bs.reverse []) := rfl
  have h₃ := rhpIOExec_reverse .bits (fun _ _ _ => rfl) bs.reverse []
  have h₄ : rhpIOStep (.bits [] bs) 8 (.read bs bs []) := rfl
  have h₅ := rhpIOExec_read bs xs []
  have h₆ : rhpIOStep (.read bs [] xs.reverse) 8 (.words bs xs.reverse []) := rfl
  have h₇ := rhpIOExec_reverse (.words bs) (fun _ _ _ => rfl) xs.reverse []
  have h₈ : rhpIOStep (.words bs [] xs) 8 (.done bs xs) := rfl
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₃ h₅ h₇
  have hp := rhpIOExec.cons h₀ (rhpIOExec_trans h₁ (rhpIOExec.cons h₂
    (rhpIOExec_trans h₃ (rhpIOExec.cons h₄ (rhpIOExec_trans h₅
      (rhpIOExec.cons h₆ (rhpIOExec_trans h₇ (rhpIOExec_one h₈))))))))
  have hb : bs.length = 3 * xs.length := rhpOutputBits_length xs
  exact rhpIOExec_counts hp (by omega) (by omega)

end Tree
end TreeCalculus

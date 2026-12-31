/-
# Paid construction of source-token lists from fixed-width bit tags

The declared raw input representation is a linked list of bits, two pointer
words per input link. Tags 00/01/10 mean leaf/stem/fork; 11 and odd tails
reject. Each step inspects ONE bit, constructs at most one token/list link,
or reverses one output link. No bulk map, length, append or decoder occurs
in Next. Reverse scratch remains allocated in the no-reclamation model.

Not proved here: physical packed-byte I/O, compiler execution or host runtime.
-/
import TreeCalculus.ReflHeapPushSource

namespace TreeCalculus
namespace Tree

def rhpSourceTagBits : rhpSourceToken → List Bool
  | .leaf => [false, false]
  | .stem => [false, true]
  | .fork => [true, false]

def rhpSourceTokensBits : List rhpSourceToken → List Bool
  | [] => []
  | x :: xs => rhpSourceTagBits x ++ rhpSourceTokensBits xs

theorem rhpSourceTokensBits_append (xs ys : List rhpSourceToken) :
    rhpSourceTokensBits (xs ++ ys) = rhpSourceTokensBits xs ++ rhpSourceTokensBits ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, rhpSourceTokensBits, ih, List.append_assoc]

theorem rhpSourceTokensBits_length (xs : List rhpSourceToken) :
    (rhpSourceTokensBits xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [rhpSourceTokensBits, rhpSourceTagBits, List.length_append,
      List.length_cons, List.length_nil, ih] <;> omega

inductive rhpBitsCfg where
  | first : List Bool → List rhpSourceToken → rhpBitsCfg
  | second : Bool → List Bool → List rhpSourceToken → rhpBitsCfg
  | reverse : List rhpSourceToken → List rhpSourceToken → rhpBitsCfg
  | done : List rhpSourceToken → rhpBitsCfg
  | failed

def rhpBitsNext : rhpBitsCfg → Option (Fin 3 × rhpBitsCfg)
  | .first [] rev => some (0, .reverse rev [])
  | .first (b :: bs) rev => some (0, .second b bs rev)
  | .second _ [] _ => some (0, .failed)
  | .second false (false :: bs) rev => some (2, .first bs (.leaf :: rev))
  | .second false (true :: bs) rev => some (2, .first bs (.stem :: rev))
  | .second true (false :: bs) rev => some (2, .first bs (.fork :: rev))
  | .second true (true :: _) _ => some (0, .failed)
  | .reverse [] out => some (0, .done out)
  | .reverse (x :: xs) out => some (2, .reverse xs (x :: out))
  | .done _ => none
  | .failed => none

def rhpBitsStep (c : rhpBitsCfg) (a : Nat) (d : rhpBitsCfg) : Prop :=
  (rhpBitsNext c).map (fun q => (q.1.val, q.2)) = some (a, d)

inductive rhpBitsExec : rhpBitsCfg → Nat → Nat → rhpBitsCfg → Prop where
  | refl (c) : rhpBitsExec c 0 0 c
  | cons {c d e t a b} : rhpBitsStep c a d → rhpBitsExec d t b e →
      rhpBitsExec c (t + 1) (a + b) e

theorem rhpBitsExec_one {c d : rhpBitsCfg} {a : Nat} (h : rhpBitsStep c a d) :
    rhpBitsExec c 1 a d := by simpa using rhpBitsExec.cons h (rhpBitsExec.refl d)

theorem rhpBitsExec_trans {c d e : rhpBitsCfg} {s t a b : Nat}
    (h : rhpBitsExec c s a d) (g : rhpBitsExec d t b e) :
    rhpBitsExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpBitsExec.cons hs (ih g)

theorem rhpBitsStep_allocation {c d : rhpBitsCfg} {a : Nat} (h : rhpBitsStep c a d) : a ≤ 2 := by
  obtain ⟨q, hn, he⟩ := Option.map_eq_some_iff.1 h
  have ha : q.1.val = a := congrArg Prod.fst he
  have hb := q.1.isLt
  omega

theorem rhpBitsExec_allocation {c d : rhpBitsCfg} {t a : Nat} (h : rhpBitsExec c t a d) :
    a ≤ 2 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih => have hb := rhpBitsStep_allocation hs; omega

theorem rhpBits_tag_push (x : rhpSourceToken) (tail : List Bool) (rev : List rhpSourceToken) :
    rhpBitsExec (.first (rhpSourceTagBits x ++ tail) rev) 2 2 (.first tail (x :: rev)) := by
  have pair (a b : Bool) (t : rhpSourceToken)
      (h : rhpBitsStep (.second a (b :: tail) rev) 2 (.first tail (t :: rev))) :
      rhpBitsExec (.first (a :: b :: tail) rev) 2 2 (.first tail (t :: rev)) :=
    .cons (show rhpBitsStep (.first (a :: b :: tail) rev) 0 (.second a (b :: tail) rev) from rfl)
      (rhpBitsExec_one h)
  cases x with
  | leaf => exact pair false false .leaf rfl
  | stem => exact pair false true .stem rfl
  | fork => exact pair true false .fork rfl

theorem rhpBits_tokens_prefix (xs : List rhpSourceToken) (tail : List Bool)
    (rev : List rhpSourceToken) :
    rhpBitsExec (.first (rhpSourceTokensBits xs ++ tail) rev) (2 * xs.length) (2 * xs.length)
      (.first tail (xs.reverse ++ rev)) := by
  induction xs generalizing rev with
  | nil => simpa only [rhpSourceTokensBits, List.nil_append, List.reverse_nil,
      List.length_nil, Nat.mul_zero] using rhpBitsExec.refl (.first tail rev)
  | cons x xs ih =>
    have hp := rhpBitsExec_trans (rhpBits_tag_push x (rhpSourceTokensBits xs ++ tail) rev)
      (ih (x :: rev))
    simpa only [rhpSourceTokensBits, List.append_assoc, List.reverse_cons, List.singleton_append,
      List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using hp

theorem rhpBits_reverse_exec (rev out : List rhpSourceToken) :
    rhpBitsExec (.reverse rev out) (rev.length + 1) (2 * rev.length)
      (.done (rev.reverse ++ out)) := by
  induction rev generalizing out with
  | nil => exact rhpBitsExec_one (by rfl)
  | cons x xs ih =>
    have hp := rhpBitsExec.cons (show rhpBitsStep (.reverse (x :: xs) out) 2
      (.reverse xs (x :: out)) from rfl) (ih (x :: out))
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hp

/-- On every source-token list, BOTH construction passes are paid. -/
theorem rhpBits_complete_exec (xs : List rhpSourceToken) :
    rhpBitsExec (.first (rhpSourceTokensBits xs) []) (3 * xs.length + 2) (4 * xs.length) (.done xs) := by
  have hp := rhpBits_tokens_prefix xs [] []
  have hs : rhpBitsStep (.first [] xs.reverse) 0 (.reverse xs.reverse []) := rfl
  have h := rhpBitsExec_trans
    (rhpBitsExec_trans (by simpa only [List.append_nil] using hp) (rhpBitsExec_one hs))
    (rhpBits_reverse_exec xs.reverse [])
  have ht : 2 * xs.length + 1 + (xs.length + 1) = 3 * xs.length + 2 := by omega
  have ha : 2 * xs.length + 0 + 2 * xs.length = 4 * xs.length := by omega
  simpa only [List.length_reverse, List.reverse_reverse, List.append_nil, ht, ha] using h

def rhpBitsRunFor : Nat → rhpBitsCfg → Nat × rhpBitsCfg
  | 0, c => (0, c)
  | n + 1, c => match (rhpBitsNext c).map (fun q => (q.1.val, q.2)) with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpBitsRunFor n d
        (allocated + next.1, next.2)

theorem rhpBitsExec_runFor {c d : rhpBitsCfg} {steps allocated : Nat}
    (h : rhpBitsExec c steps allocated d) : rhpBitsRunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih => unfold rhpBitsStep at hs; simp only [rhpBitsRunFor, hs, ih]

def rhpBitsRank : rhpBitsCfg → Nat
  | .first bs rev => 3 * bs.length + 2 * rev.length + 2
  | .second _ bs rev => 3 * bs.length + 2 * rev.length + 3
  | .reverse rev _ => rev.length + 1
  | .done _ => 0
  | .failed => 0

def rhpBitsTerminal : rhpBitsCfg → Prop
  | .done _ => True
  | .failed => True
  | _ => False

theorem rhpBits_rank_decreases {c d : rhpBitsCfg} {label : Fin 3}
    (h : rhpBitsNext c = some (label, d)) : rhpBitsRank d < rhpBitsRank c := by
  cases c with
  | first bs rev =>
    cases bs <;> cases h <;> simp only [rhpBitsRank, List.length_nil, List.length_cons] <;> omega
  | second b bs rev =>
    cases bs with
    | nil => cases h; simp only [rhpBitsRank]; omega
    | cons b' bs =>
      cases b <;> cases b' <;> cases h <;>
        simp only [rhpBitsRank, List.length_cons] <;> omega
  | reverse rev out =>
    cases rev <;> cases h <;> simp only [rhpBitsRank, List.length_nil, List.length_cons] <;> omega
  | done xs => simp only [rhpBitsNext, reduceCtorEq] at h
  | failed => simp only [rhpBitsNext, reduceCtorEq] at h

theorem rhpBits_none_terminal {c : rhpBitsCfg} (h : rhpBitsNext c = none) : rhpBitsTerminal c := by
  cases c with
  | first bs rev => cases bs <;> simp [rhpBitsNext] at h
  | second b bs rev =>
    cases bs with
    | nil => simp [rhpBitsNext] at h
    | cons b' bs => cases b <;> cases b' <;> simp [rhpBitsNext] at h
  | reverse rev out => cases rev <;> simp [rhpBitsNext] at h
  | done xs => trivial
  | failed => trivial

/-- All malformed bit inputs terminate as well; the rank is proof data. -/
theorem rhpBits_total (c : rhpBitsCfg) :
    ∃ d steps allocated, rhpBitsExec c steps allocated d ∧ rhpBitsTerminal d ∧ steps ≤ rhpBitsRank c := by
  have main : ∀ n c, rhpBitsRank c = n →
      ∃ d steps allocated, rhpBitsExec c steps allocated d ∧ rhpBitsTerminal d ∧ steps ≤ n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro c hc
      cases hn : rhpBitsNext c with
      | none => exact ⟨c, 0, 0, .refl c, rhpBits_none_terminal hn, Nat.zero_le _⟩
      | some q =>
        obtain ⟨label, d⟩ := q
        have hdec : rhpBitsRank d < n := by have hd := rhpBits_rank_decreases hn; omega
        obtain ⟨e, t, a, hp, hterm, hb⟩ := ih (rhpBitsRank d) hdec d rfl
        have hs : rhpBitsStep c label.val d := by simp only [rhpBitsStep, hn, Option.map_some]
        exact ⟨e, t + 1, label.val + a, .cons hs hp, hterm, by omega⟩
  exact main (rhpBitsRank c) c rfl

theorem rhpBitsExec_chronological {c d : rhpBitsCfg} {steps allocated : Nat}
    (h : rhpBitsExec c steps allocated d) :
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

/-- One valid token is allocated before a trailing half-tag rejects. -/
theorem rhpBits_truncated_after_token :
    rhpBitsExec (.first [false, false, true] []) 4 2 .failed := by
  have h₁ : rhpBitsStep (.first [true] [.leaf]) 0 (.second true [] [.leaf]) := rfl
  have h₂ : rhpBitsStep (.second true [] [.leaf]) 0 .failed := rfl
  exact rhpBitsExec_trans (rhpBits_tag_push .leaf [true] []) (.cons h₁ (rhpBitsExec_one h₂))

end Tree
end TreeCalculus

/-
# Exact successful bit decoding and bounded malformed inputs

The input identity is proved backward through every elementary bit read and
output-list construction. All raw inputs terminate, including odd tails and
the invalid 11 tag. Spent allocation and peak come from that same execution.

Not proved here: physical packed-byte input, compiler execution or host
runtime.
-/
import TreeCalculus.ReflHeapPushInputBits

namespace TreeCalculus
namespace Tree

def rhpBitsCompletion : rhpBitsCfg → List rhpSourceToken → Prop
  | .first bs rev, xs => rhpSourceTokensBits xs = rhpSourceTokensBits rev.reverse ++ bs
  | .second b bs rev, xs => rhpSourceTokensBits xs = rhpSourceTokensBits rev.reverse ++ (b :: bs)
  | .reverse rev out, xs => xs = rev.reverse ++ out
  | .done out, xs => xs = out
  | .failed, _ => False

theorem rhpBitsStep_completion {c d : rhpBitsCfg} {a : Nat} {xs : List rhpSourceToken}
    (hs : rhpBitsStep c a d) (hd : rhpBitsCompletion d xs) : rhpBitsCompletion c xs := by
  cases c with
  | first bs rev =>
    cases bs with
    | nil =>
      cases hs
      dsimp only [rhpBitsCompletion] at hd ⊢
      rw [hd]
      simp only [List.append_nil]
    | cons b bs => cases hs; exact hd
  | second b bs rev =>
    cases bs with
    | nil => cases hs; cases hd
    | cons b' bs =>
      cases b with
      | false =>
        cases b' <;> cases hs <;>
          simpa only [rhpBitsCompletion, List.reverse_cons, rhpSourceTokensBits_append,
            rhpSourceTokensBits, rhpSourceTagBits, List.append_nil, List.append_assoc,
            List.cons_append, List.nil_append] using hd
      | true =>
        cases b' with
        | false =>
          cases hs
          simpa only [rhpBitsCompletion, List.reverse_cons, rhpSourceTokensBits_append,
            rhpSourceTokensBits, rhpSourceTagBits, List.append_nil, List.append_assoc,
            List.cons_append, List.nil_append] using hd
        | true => cases hs; cases hd
  | reverse rev out =>
    cases rev <;> cases hs <;>
      simpa only [rhpBitsCompletion, List.reverse_nil, List.nil_append,
        List.reverse_cons, List.append_assoc, List.singleton_append] using hd
  | done out => simp [rhpBitsStep, rhpBitsNext] at hs
  | failed => simp [rhpBitsStep, rhpBitsNext] at hs

theorem rhpBitsExec_completion {c d : rhpBitsCfg} {steps allocated : Nat} {xs : List rhpSourceToken}
    (h : rhpBitsExec c steps allocated d) : rhpBitsCompletion d xs → rhpBitsCompletion c xs := by
  induction h with
  | refl => exact id
  | cons hs ht ih => intro hd; exact rhpBitsStep_completion hs (ih hd)

theorem rhpBits_success_inverse {bs : List Bool} {xs : List rhpSourceToken} {steps allocated : Nat}
    (h : rhpBitsExec (.first bs []) steps allocated (.done xs)) : bs = rhpSourceTokensBits xs := by
  have hc := rhpBitsExec_completion h (show rhpBitsCompletion (.done xs) xs from rfl)
  have he : rhpSourceTokensBits xs = bs := by
    simpa only [rhpBitsCompletion, List.reverse_nil, rhpSourceTokensBits, List.nil_append] using hc
  exact he.symm

theorem rhpBits_success_length {bs : List Bool} {xs : List rhpSourceToken} {steps allocated : Nat}
    (h : rhpBitsExec (.first bs []) steps allocated (.done xs)) : 2 * xs.length = bs.length := by
  rw [rhpBits_success_inverse h, rhpSourceTokensBits_length]

def rhpBitsInitial (bs : List Bool) : Nat := 2 * bs.length + 64

/-- This total raw theorem does not hide successful token-list construction
in the input layout: the output tokens are allocated by the witnessed path. -/
theorem rhpBits_raw_resources (bs : List Bool) :
    ∃ d steps allocated, ∃ es : r15HeapTrace,
      rhpBitsExec (.first bs []) steps allocated d ∧ rhpBitsTerminal d ∧
      rhpBitsRunFor steps (.first bs []) = (allocated, d) ∧
      (match d with
       | .done xs => bs = rhpSourceTokensBits xs ∧ 2 * xs.length = bs.length
       | .failed => True
       | _ => False) ∧
      steps ≤ 3 * bs.length + 2 ∧ allocated ≤ 2 * (3 * bs.length + 2) ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpBitsInitial bs) es ∧
      r15HeapTrace_peak (rhpBitsInitial bs) es = rhpBitsInitial bs + allocated := by
  obtain ⟨d, steps, allocated, hp, hterm, hb⟩ := rhpBits_total (.first bs [])
  have ht : steps ≤ 3 * bs.length + 2 := by
    simpa only [rhpBitsRank, List.length_nil, Nat.mul_zero, Nat.add_zero] using hb
  have ha := Nat.le_trans (rhpBitsExec_allocation hp) (Nat.mul_le_mul_left 2 ht)
  obtain ⟨es, hn, hsteps, hsum, hflow⟩ := rhpBitsExec_chronological hp
  obtain ⟨hv, hf, hpeak⟩ := hflow (rhpBitsInitial bs)
  refine ⟨d, steps, allocated, es, hp, hterm, rhpBitsExec_runFor hp,
    ?_, ht, ha, hn, hsum, hv, hpeak⟩
  cases d with
  | first rest rev => cases hterm
  | second b rest rev => cases hterm
  | reverse rev out => cases hterm
  | done xs => exact ⟨rhpBits_success_inverse hp, rhpBits_success_length hp⟩
  | failed => trivial

end Tree
end TreeCalculus

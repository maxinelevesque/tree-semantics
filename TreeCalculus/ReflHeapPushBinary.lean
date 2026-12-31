/-
# The same fixed pipeline from raw linked-bit input

The controller retains explicit fixed code-token/coefficient program data
while constructing variable source-token layout from individual input bits.
It then embeds EVERY installed pipeline step: source Tree and fuel layout,
heap conversion, full K/S/T recursion, exact wire emission and paid readback.
One elementary path determines the whole chronological allocation and peak.

The input model is two-word linked BIT cells, not physical packed bytes.
Fixed program data is counted in initial storage. No variable source-token,
Tree or fuel layout is supplied at entry. Not proved here: a compiler's
execution, host runtime, or language-wide resource extraction.
-/
import TreeCalculus.ReflHeapPushInputBitsRefine
import TreeCalculus.ReflHeapPushRaw

namespace TreeCalculus
namespace Tree

inductive rhpBinaryCfg where
  | decode : rhpBitsCfg → List rhpSourceToken → rhpUnary → rhpBinaryCfg
  | execute : rhpInstalledCfg → rhpBinaryCfg
  | failed

/-- Code/boot are actual retained program-data pointers. This control step
constructs finite records; it never computes a whole code encoding or fuel. -/
def rhpBinaryControl : rhpBinaryCfg → Option (Fin 9 × rhpBinaryCfg)
  | .decode (.done xs) code boot => some (8, .execute (.readCode (.read code []) xs boot))
  | .decode .failed _ _ => some (0, .failed)
  | _ => none

inductive rhpBinaryStep : rhpBinaryCfg → Nat → rhpBinaryCfg → Prop where
  | decoder {c d code boot a} : rhpBitsStep c a d →
      rhpBinaryStep (.decode c code boot) a (.decode d code boot)
  | execution {c d a} : rhpInstalledStep c a d →
      rhpBinaryStep (.execute c) a (.execute d)
  | control {c d} {a : Fin 9} : rhpBinaryControl c = some (a, d) → rhpBinaryStep c a.val d

inductive rhpBinaryExec : rhpBinaryCfg → Nat → Nat → rhpBinaryCfg → Prop where
  | refl (c) : rhpBinaryExec c 0 0 c
  | cons {c d e t a b} : rhpBinaryStep c a d → rhpBinaryExec d t b e →
      rhpBinaryExec c (t + 1) (a + b) e

theorem rhpBinaryExec_one {c d : rhpBinaryCfg} {a : Nat} (h : rhpBinaryStep c a d) :
    rhpBinaryExec c 1 a d := by simpa using rhpBinaryExec.cons h (rhpBinaryExec.refl d)

theorem rhpBinaryExec_trans {c d e : rhpBinaryCfg} {s t a b : Nat}
    (h : rhpBinaryExec c s a d) (g : rhpBinaryExec d t b e) :
    rhpBinaryExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpBinaryExec.cons hs (ih g)

theorem rhpBinaryExec_decoder {c d : rhpBitsCfg} {t a : Nat}
    (h : rhpBitsExec c t a d) (code : List rhpSourceToken) (boot : rhpUnary) :
    rhpBinaryExec (.decode c code boot) t a (.decode d code boot) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.decoder hs) ih

theorem rhpBinaryExec_execution {c d : rhpInstalledCfg} {t a : Nat}
    (h : rhpInstalledExec c t a d) : rhpBinaryExec (.execute c) t a (.execute d) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.execution hs) ih

theorem rhpBinaryStep_allocation {c d : rhpBinaryCfg} {a : Nat} (h : rhpBinaryStep c a d) :
    a ≤ 16 := by
  cases h with
  | decoder h => have hb := rhpBitsStep_allocation h; omega
  | execution h => exact rhpInstalledStep_allocation h
  | @control c d label h => have hb := label.isLt; omega

theorem rhpBinaryExec_allocation {c d : rhpBinaryCfg} {t a : Nat} (h : rhpBinaryExec c t a d) :
    a ≤ 16 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih => have hb := rhpBinaryStep_allocation hs; omega

def rhpBinaryNext (c : rhpBinaryCfg) : Option (Nat × rhpBinaryCfg) :=
  match rhpBinaryControl c with
  | some (a, d) => some (a.val, d)
  | none => match c with
    | .decode q code boot => (rhpBitsNext q).map (fun p => (p.1.val, .decode p.2 code boot))
    | .execute q => (rhpInstalledNext q).map (fun p => (p.1, .execute p.2))
    | _ => none

theorem rhpBinaryControl_decoder_none {c d : rhpBitsCfg} {a : Nat}
    (h : rhpBitsStep c a d) (code : List rhpSourceToken) (boot : rhpUnary) :
    rhpBinaryControl (.decode c code boot) = none := by
  cases c <;> first | rfl | simp [rhpBitsStep, rhpBitsNext] at h

theorem rhpBinaryStep_next {c d : rhpBinaryCfg} {a : Nat} (h : rhpBinaryStep c a d) :
    rhpBinaryNext c = some (a, d) := by
  cases h with
  | decoder h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpBinaryNext, rhpBinaryControl_decoder_none h, hn, Option.map_some]
  | execution h =>
    simp only [rhpBinaryNext, rhpBinaryControl, rhpInstalledStep_next h, Option.map_some]
  | control h => simp only [rhpBinaryNext, h]

def rhpBinaryRunFor : Nat → rhpBinaryCfg → Nat × rhpBinaryCfg
  | 0, c => (0, c)
  | n + 1, c => match rhpBinaryNext c with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpBinaryRunFor n d
        (allocated + next.1, next.2)

theorem rhpBinaryExec_runFor {c d : rhpBinaryCfg} {steps allocated : Nat}
    (h : rhpBinaryExec c steps allocated d) : rhpBinaryRunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih => simp only [rhpBinaryRunFor, rhpBinaryStep_next hs, ih]

theorem rhpBinaryExec_chronological {c d : rhpBinaryCfg} {steps allocated : Nat}
    (h : rhpBinaryExec c steps allocated d) :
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

def rhpBinaryStart (bs : List Bool) : rhpBinaryCfg :=
  .decode (.first bs []) (rhpSourceWire r15HeapFixedCode) (rhpUnaryOf rps14MultiGroupDoubleCoefficient)

def rhpBinaryInitial (bs : List Bool) : Nat :=
  2 * bs.length + 2 * r15HeapFixedCode.size + 2 * rps14MultiGroupDoubleCoefficient + 320

def rhpBinaryWorkBound (L : Nat) : Nat := 3 * L + 3 + rhpRawInstalledWorkBound L

def rhpBinaryOutcome (bs : List Bool) : rhpBinaryCfg → Prop
  | .failed => True
  | .execute q => ∃ xs, bs = rhpSourceTokensBits xs ∧ rhpRawInstalledOutcome xs q
  | .decode _ _ _ => False

theorem rhpRawInstalledWork_mono {L K : Nat} (h : L ≤ K) :
    rhpRawInstalledWorkBound L ≤ rhpRawInstalledWorkBound K := by
  have hs : (num L).size ≤ (num K).size := by
    simp only [rps14MultiGroupDouble_num_size]
    omega
  have hR := rhpFixedReadbackWork_mono h hs
  have hF := Nat.mul_le_mul_left (rps14MultiGroupDoubleCoefficient + 3) (Nat.add_le_add_right h 3)
  dsimp only [rhpRawInstalledWorkBound, rhpRawPrepareBound, rhpFuelRawBudget]
  omega

/-- The root polynomial and the PAID wire/layout polynomial remain separate
dependencies: this theorem composes the latter, not just FixedQuant. -/
theorem rhpBinary_raw_total (bs : List Bool) :
    ∃ d steps allocated, ∃ es : r15HeapTrace,
      rhpBinaryExec (rhpBinaryStart bs) steps allocated d ∧
      rhpBinaryRunFor steps (rhpBinaryStart bs) = (allocated, d) ∧
      rhpBinaryOutcome bs d ∧ steps ≤ rhpBinaryWorkBound bs.length ∧
      allocated ≤ 16 * rhpBinaryWorkBound bs.length ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpBinaryInitial bs) es ∧
      r15HeapTrace_peak (rhpBinaryInitial bs) es = rhpBinaryInitial bs + allocated := by
  suffices h : ∃ d steps allocated, rhpBinaryExec (rhpBinaryStart bs) steps allocated d ∧
      rhpBinaryOutcome bs d ∧ steps ≤ rhpBinaryWorkBound bs.length by
    obtain ⟨d, steps, allocated, hp, hout, hb⟩ := h
    have ha := Nat.le_trans (rhpBinaryExec_allocation hp) (Nat.mul_le_mul_left 16 hb)
    obtain ⟨es, hn, hsteps, hsum, hflow⟩ := rhpBinaryExec_chronological hp
    obtain ⟨hv, hf, hpeak⟩ := hflow (rhpBinaryInitial bs)
    exact ⟨d, steps, allocated, es, hp, rhpBinaryExec_runFor hp, hout, hb, ha, hn, hsum, hv, hpeak⟩
  obtain ⟨dB, tb, ab, hB, hBT, hBB⟩ := rhpBits_total (.first bs [])
  have hb : tb ≤ 3 * bs.length + 2 := by
    simpa only [rhpBitsRank, List.length_nil, Nat.mul_zero, Nat.add_zero] using hBB
  let code := rhpSourceWire r15HeapFixedCode
  let boot := rhpUnaryOf rps14MultiGroupDoubleCoefficient
  have hbits := rhpBinaryExec_decoder hB code boot
  cases dB with
  | first rest rev => cases hBT
  | second b rest rev => cases hBT
  | reverse rev out => cases hBT
  | failed =>
    have hs : rhpBinaryStep (.decode .failed code boot) 0 .failed := .control (a := 0) (by rfl)
    have hp := rhpBinaryExec_trans hbits (rhpBinaryExec_one hs)
    refine ⟨.failed, tb + 1, ab, ?_, True.intro, ?_⟩
    · simpa only [rhpBinaryStart, code, boot, Nat.add_zero] using hp
    · dsimp only [rhpBinaryWorkBound]; omega
  | done xs =>
    have hinput := rhpBits_success_inverse hB
    have hlen := rhpBits_success_length hB
    have hsmall : xs.length ≤ bs.length := by omega
    obtain ⟨d, t, a, es, hp, hrun, hout, ht, ha, hn, hsum, hv, hpeak⟩ := rhpInstalled_raw_total xs
    have hs : rhpBinaryStep (.decode (.done xs) code boot) 8 (.execute (rhpRawInstalledStart xs)) :=
      .control (a := 8) (by rfl)
    have hall := rhpBinaryExec_trans (rhpBinaryExec_trans hbits (rhpBinaryExec_one hs))
      (rhpBinaryExec_execution hp)
    have hbound := Nat.le_trans ht (rhpRawInstalledWork_mono hsmall)
    refine ⟨.execute d, tb + 1 + t, ab + 8 + a, ?_, ⟨xs, hinput, hout⟩, ?_⟩
    · simpa only [rhpBinaryStart, code, boot, Nat.add_assoc] using hall
    · dsimp only [rhpBinaryWorkBound]; omega

/-- Concrete composition lemma: a real installed execution is lifted after
the paid two-pass token constructor, with EXACT spent totals. -/
theorem rhpBinary_after_tokens {xs : List rhpSourceToken} {d : rhpInstalledCfg} {t a : Nat}
    (h : rhpInstalledExec (rhpRawInstalledStart xs) t a d) :
    rhpBinaryExec (rhpBinaryStart (rhpSourceTokensBits xs))
      (3 * xs.length + t + 3) (4 * xs.length + 8 + a) (.execute d) := by
  let code := rhpSourceWire r15HeapFixedCode
  let boot := rhpUnaryOf rps14MultiGroupDoubleCoefficient
  have hb := rhpBinaryExec_decoder (rhpBits_complete_exec xs) code boot
  have hs : rhpBinaryStep (.decode (.done xs) code boot) 8 (.execute (rhpRawInstalledStart xs)) :=
    .control (a := 8) (by rfl)
  have hp := rhpBinaryExec_trans (rhpBinaryExec_trans hb (rhpBinaryExec_one hs))
    (rhpBinaryExec_execution h)
  rw [show 3 * xs.length + t + 3 = 3 * xs.length + 2 + 1 + t by omega]
  exact hp

def rhpBinaryFamilyInput (j : Nat) (s : Tree) : List Bool :=
  rhpSourceTokensBits (rhpSourceWire (r15HeapFixedArg j s))

theorem rhpBinaryFamilyInput_length (j : Nat) (s : Tree) :
    (rhpBinaryFamilyInput j s).length = 2 * (j + s.size + 4) := by
  simp only [rhpBinaryFamilyInput, rhpSourceTokensBits_length, rhpSourceWire_length, r15HeapFixedArg_size]

def rhpBinaryFamilyWorkBound (j : Nat) (s : Tree) : Nat :=
  3 * (r15HeapFixedArg j s).size + rhpFixedInstalledWorkBound j s + 3

/-- The valid family has an ACTUAL successful bit-input execution, beside
the SAME ordinary exponential witness. The all-raw theorem cannot replace
this benchmark path by rejection. Every variable layout phase is paid. -/
theorem rhpBinary_family_success (j : Nat) (s : Tree) :
    ∃ n r out T N steps allocated, ∃ es : r15HeapTrace,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s) (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      out = r15HeapWireGraph T.store r ∧ out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      rhpBinaryExec (rhpBinaryStart (rhpBinaryFamilyInput j s)) steps allocated
        (.execute (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
          (rhpUnaryOf T.store.length) (rhpUnaryOf r))) ∧
      rhpBinaryRunFor steps (rhpBinaryStart (rhpBinaryFamilyInput j s)) =
        (allocated, .execute (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
          (rhpUnaryOf T.store.length) (rhpUnaryOf r))) ∧
      steps ≤ rhpBinaryFamilyWorkBound j s ∧ allocated ≤ 16 * rhpBinaryFamilyWorkBound j s ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpBinaryInitial (rhpBinaryFamilyInput j s)) es ∧
      r15HeapTrace_peak (rhpBinaryInitial (rhpBinaryFamilyInput j s)) es =
        rhpBinaryInitial (rhpBinaryFamilyInput j s) + allocated ∧
      r15HeapExpand (rhpStoreVal (rhpStoreOf T.store)) (rhpUnaryOf r).length =
        some (rps14Doubled s (j + 1)) ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  obtain ⟨n, r, out, T, N, t, a, oldEs, hpipe, he, hm, hv, hc, hn, hwire, hlen,
    hp, hrun, ht, ha, hEs, hsum, hvalid, hpeak, hpeakB, hdecoded, hord, hsize⟩ :=
    rhpRaw_family_success j s
  have hall := rhpBinary_after_tokens hp
  let steps := 3 * (rhpSourceWire (r15HeapFixedArg j s)).length + t + 3
  let allocated := 4 * (rhpSourceWire (r15HeapFixedArg j s)).length + 8 + a
  have hpath : rhpBinaryExec (rhpBinaryStart (rhpBinaryFamilyInput j s)) steps allocated
      (.execute (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
        (rhpUnaryOf T.store.length) (rhpUnaryOf r))) := hall
  have hbound : steps ≤ rhpBinaryFamilyWorkBound j s := by
    dsimp only [steps, rhpBinaryFamilyWorkBound]
    rw [rhpSourceWire_length]
    omega
  have halloc := Nat.le_trans (rhpBinaryExec_allocation hpath) (Nat.mul_le_mul_left 16 hbound)
  obtain ⟨es, hEl, hEstep, hEsum, hflow⟩ := rhpBinaryExec_chronological hpath
  obtain ⟨hEv, hEf, hEp⟩ := hflow (rhpBinaryInitial (rhpBinaryFamilyInput j s))
  exact ⟨n, r, out, T, N, steps, allocated, es, hpipe, he, hm, hv, hwire, hlen,
    hpath, rhpBinaryExec_runFor hpath, hbound, halloc, hEl, hEsum, hEv, hEp, hdecoded, hord, hsize⟩

end Tree
end TreeCalculus

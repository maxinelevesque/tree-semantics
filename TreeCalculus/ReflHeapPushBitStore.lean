/-
# A store reader operating directly on the linked bits

The controller tests at most three adjacent bit links per transition. It
never builds a wire list. Its register and continuation costs are those of
the token reader. The simulation below compares every transition, including
failures on encodings of malformed token lists.
-/
import TreeCalculus.ReflHeapPushOutputBits

namespace TreeCalculus
namespace Tree

inductive rhpBitStoreCfg where
  | start : List Bool → rhpBitStoreCfg
  | unary : List Bool → rhpUnary → rhpParseResume → rhpBitStoreCfg
  | cells : rhpUnary → rhpUnary → rhpUnary → List Bool → rhpStore → rhpBitStoreCfg
  | reverse : rhpStore → rhpStore → rhpUnary → rhpUnary → rhpBitStoreCfg
  | done : rhpStore → rhpUnary → rhpUnary → rhpBitStoreCfg
  | failed : rhpBitStoreCfg

/-- Four fixed resume fields (plus a saved fork root when needed) fit in the
explicit eight-word continuation allocation. -/
def rhpBitStoreAfter : rhpParseResume → rhpUnary → List Bool → Fin 9 × rhpBitStoreCfg
  | .capacity, n, rest => (8, .unary rest [] (.root n))
  | .root capacity, r, rest => (8, .cells capacity capacity r rest [])
  | .stem capacity r remaining acc, a, rest =>
      (4, .cells remaining capacity r rest (.stem a :: acc))
  | .forkLeft capacity r remaining acc, a, rest =>
      (8, .unary rest [] (.forkRight capacity r remaining acc a))
  | .forkRight capacity r remaining acc a, b, rest =>
      (5, .cells remaining capacity r rest (.fork a b :: acc))

def rhpBitStoreNext : rhpBitStoreCfg → Option (Fin 9 × rhpBitStoreCfg)
  | .start xs => some (8, .unary xs [] .capacity)
  | .unary (false :: true :: true :: xs) out resume => some (2, .unary xs (() :: out) resume)
  | .unary (true :: false :: false :: xs) out resume => some (rhpBitStoreAfter resume out xs)
  | .unary _ _ _ => some (0, .failed)
  | .cells [] capacity r [] acc => some (0, .reverse acc [] capacity r)
  | .cells [] _ _ (_ :: _) _ => some (0, .failed)
  | .cells (_ :: remaining) capacity r (false :: false :: false :: xs) acc =>
      some (3, .cells remaining capacity r xs (.leaf :: acc))
  | .cells (_ :: remaining) capacity r (false :: false :: true :: xs) acc =>
      some (8, .unary xs [] (.stem capacity r remaining acc))
  | .cells (_ :: remaining) capacity r (false :: true :: false :: xs) acc =>
      some (8, .unary xs [] (.forkLeft capacity r remaining acc))
  | .cells (_ :: _) _ _ _ _ => some (0, .failed)
  | .reverse [] out capacity r => some (0, .done out capacity r)
  | .reverse (c :: H) out capacity r => some (2, .reverse H (c :: out) capacity r)
  | .done _ _ _ => none
  | .failed => none

/-- Used only to relate configurations. The executable reader has no
token input or encoder register. -/
def rhpBitStoreOf : rhpParseCfg → rhpBitStoreCfg
  | .start xs => .start (rhpOutputBits xs)
  | .unary xs acc k => .unary (rhpOutputBits xs) acc k
  | .cells left cap r xs acc => .cells left cap r (rhpOutputBits xs) acc
  | .reverse rev out cap r => .reverse rev out cap r
  | .done out cap r => .done out cap r
  | .failed => .failed

theorem rhpBitStoreNext_of (c : rhpParseCfg) :
    rhpBitStoreNext (rhpBitStoreOf c) =
      (rhpParseNext c).map (fun p => (p.1, rhpBitStoreOf p.2)) := by
  cases c with
  | start | failed | done => rfl
  | reverse rev => cases rev <;> rfl
  | unary xs acc k =>
    cases xs with
    | nil => rfl
    | cons x xs => cases x <;> first | rfl | cases k <;> rfl
  | cells left cap r xs acc =>
    cases left <;> cases xs with
    | nil => rfl
    | cons x xs => cases x <;> rfl

theorem rhpBitStoreNext_step {c d : rhpParseCfg} {a : Nat} (h : rhpParseStep c a d) :
    (rhpBitStoreNext (rhpBitStoreOf c)).map (fun q => (q.1.val, q.2)) =
      some (a, rhpBitStoreOf d) := by
  obtain ⟨⟨k, q⟩, hk, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  rw [rhpBitStoreNext_of, hk]
  rfl

/-- On a successful output, the only argument transferred to the new
reader is the emitted bit list. Retaining the original wire would allow
a spurious proof that never touches the bits. -/
inductive rhpStoreIOCfg where
  | io : rhpIOCfg → rhpStoreIOCfg
  | parse : rhpBitStoreCfg → rhpStoreIOCfg

def rhpStoreIONext : rhpStoreIOCfg → Option (Nat × rhpStoreIOCfg)
  | .io c => match rhpIONext c with
    | some (a, d) => some (a, .io d)
    | none => match c with
      | .done bs _ => some (8, .parse (.start bs))
      | _ => none
  | .parse c => (rhpBitStoreNext c).map (fun q => (q.1.val, .parse q.2))

def rhpStoreIOStep (c : rhpStoreIOCfg) (a : Nat) (d : rhpStoreIOCfg) := rhpStoreIONext c = some (a, d)

inductive rhpStoreIOExec : rhpStoreIOCfg → Nat → Nat → rhpStoreIOCfg → Prop where
  | refl (c) : rhpStoreIOExec c 0 0 c
  | cons {c d e t a b} : rhpStoreIOStep c a d → rhpStoreIOExec d t b e →
      rhpStoreIOExec c (t + 1) (a + b) e

theorem rhpStoreIOExec_one {c d : rhpStoreIOCfg} {a : Nat} (h : rhpStoreIOStep c a d) :
    rhpStoreIOExec c 1 a d := by simpa using rhpStoreIOExec.cons h (rhpStoreIOExec.refl d)

theorem rhpStoreIOExec_trans {c d e : rhpStoreIOCfg} {s t a b : Nat}
    (h : rhpStoreIOExec c s a d) (g : rhpStoreIOExec d t b e) :
    rhpStoreIOExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpStoreIOExec.cons hs (ih g)

def rhpStoreIORunFor : Nat → rhpStoreIOCfg → Nat × rhpStoreIOCfg
  | 0, c => (0, c)
  | n + 1, c => match rhpStoreIONext c with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpStoreIORunFor n d
        (allocated + next.1, next.2)

theorem rhpStoreIOExec_runFor {c d : rhpStoreIOCfg} {steps allocated : Nat}
    (h : rhpStoreIOExec c steps allocated d) : rhpStoreIORunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih => unfold rhpStoreIOStep at hs; simp only [rhpStoreIORunFor, hs, ih]

theorem rhpStoreIOExec_chronological {c d : rhpStoreIOCfg} {steps allocated : Nat}
    (h : rhpStoreIOExec c steps allocated d) :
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

theorem rhpStoreIOExec_io {c d : rhpIOCfg} {t a : Nat} (h : rhpIOExec c t a d) :
    rhpStoreIOExec (.io c) t a (.io d) := by
  induction h with
  | refl => exact .refl _
  | cons hs _ ih =>
    unfold rhpIOStep at hs
    exact .cons (by simp only [rhpStoreIOStep, rhpStoreIONext, hs]) ih

theorem rhpStoreIOExec_parse {c d : rhpParseCfg} {t a : Nat} (h : rhpParseExec c t a d) :
    rhpStoreIOExec (.parse (rhpBitStoreOf c)) t a (.parse (rhpBitStoreOf d)) := by
  induction h with
  | refl => exact .refl _
  | cons hs _ ih =>
    obtain ⟨⟨k, q⟩, hk, he⟩ := Option.map_eq_some_iff.1 (rhpBitStoreNext_step hs)
    cases he
    exact .cons (by rw [rhpStoreIOStep, rhpStoreIONext, hk]; rfl) ih

end Tree
end TreeCalculus

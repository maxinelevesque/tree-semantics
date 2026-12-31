/-
# Constructing benchmark fuel by actual unary allocation

A fixed instruction list contains one allocation instruction per coefficient
unit. Boot executes those instructions to build the coefficient DATA word.
The argument is inspected one constructor at a time; its numeral controls
copies of that coefficient word, followed by two extra copies and one final
successor. Thus the required fuel is produced, not supplied as a free layout.
The fixed instruction list is program code with an explicit initial size.
Next does no Nat arithmetic and never calls an evaluator or source derivation.

Not proved here: constructing external alphabet/list layouts or host runtime.
The full generic evaluator's
source-derived-fuel theorem is unchanged; this builder targets its concrete
same-program benchmark input grammar and rejects malformed shapes explicitly.
-/
import TreeCalculus.ReflHeapPushSource
import TreeCalculus.ReflHeap15Polynomial

namespace TreeCalculus
namespace Tree

inductive rhpFuelResume where
  | next : Tree → rhpFuelResume
  | extraOne
  | extraTwo

inductive rhpFuelCfg where
  | boot : rhpUnary → rhpUnary → Tree → rhpFuelCfg
  | outer : rhpUnary → Tree → rhpFuelCfg
  | env : rhpUnary → Tree → rhpFuelCfg
  | tail : rhpUnary → Tree → Tree → rhpFuelCfg
  | scan : rhpUnary → Tree → rhpUnary → rhpFuelCfg
  | copy : rhpUnary → rhpUnary → rhpUnary → rhpFuelResume → rhpFuelCfg
  | done : rhpUnary → rhpFuelCfg
  | failed : rhpFuelCfg

def rhpFuelAfter : rhpUnary → rhpUnary → rhpFuelResume → Fin 9 × rhpFuelCfg
  | coefficient, out, .next n => (0, .scan coefficient n out)
  | coefficient, out, .extraOne => (8, .copy coefficient coefficient out .extraTwo)
  | _, out, .extraTwo => (2, .done (() :: out))

def rhpFuelNext : rhpFuelCfg → Option (Fin 9 × rhpFuelCfg)
  | .boot [] coefficient arg => some (0, .outer coefficient arg)
  | .boot (_ :: code) coefficient arg => some (2, .boot code (() :: coefficient) arg)
  | .outer coefficient (.fork env _) => some (0, .env coefficient env)
  | .outer _ _ => some (0, .failed)
  | .env coefficient (.fork n tail) => some (0, .tail coefficient n tail)
  | .env _ _ => some (0, .failed)
  | .tail coefficient n .leaf => some (0, .scan coefficient n [])
  | .tail _ _ _ => some (0, .failed)
  | .scan coefficient (.stem n) out => some (8, .copy coefficient coefficient out (.next n))
  | .scan coefficient .leaf out => some (8, .copy coefficient coefficient out .extraOne)
  | .scan _ (.fork _ _) _ => some (0, .failed)
  | .copy coefficient [] out resume => some (rhpFuelAfter coefficient out resume)
  | .copy coefficient (_ :: todo) out resume => some (2, .copy coefficient todo (() :: out) resume)
  | .done _ => none
  | .failed => none

def rhpFuelStep (c : rhpFuelCfg) (a : Nat) (d : rhpFuelCfg) : Prop :=
  (rhpFuelNext c).map (fun q => (q.1.val, q.2)) = some (a, d)

inductive rhpFuelExec : rhpFuelCfg → Nat → Nat → rhpFuelCfg → Prop where
  | refl (c) : rhpFuelExec c 0 0 c
  | cons {c d e t a b} : rhpFuelStep c a d → rhpFuelExec d t b e →
      rhpFuelExec c (t + 1) (a + b) e

theorem rhpFuelExec_one {c d : rhpFuelCfg} {a : Nat} (h : rhpFuelStep c a d) :
    rhpFuelExec c 1 a d := by simpa using rhpFuelExec.cons h (rhpFuelExec.refl d)

theorem rhpFuelExec_trans {c d e : rhpFuelCfg} {s t a b : Nat}
    (h : rhpFuelExec c s a d) (g : rhpFuelExec d t b e) :
    rhpFuelExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpFuelExec.cons hs (ih g)

theorem rhpFuelStep_allocation {c d : rhpFuelCfg} {a : Nat} (h : rhpFuelStep c a d) :
    a ≤ 8 := by
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h
  have ha : q.1.val = a := congrArg Prod.fst he
  have hb := q.1.isLt
  omega

theorem rhpFuelExec_allocation {c d : rhpFuelCfg} {t a : Nat} (h : rhpFuelExec c t a d) :
    a ≤ 8 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih => have hb := rhpFuelStep_allocation hs; omega

def rhpFuelRuns (c d : rhpFuelCfg) (budget : Nat) : Prop :=
  ∃ steps allocated, rhpFuelExec c steps allocated d ∧ steps ≤ budget

theorem rhpFuelRuns_mono {c d : rhpFuelCfg} {s t : Nat}
    (h : rhpFuelRuns c d s) (hbound : s ≤ t) : rhpFuelRuns c d t := by
  obtain ⟨n, a, he, hb⟩ := h
  exact ⟨n, a, he, Nat.le_trans hb hbound⟩

theorem rhpFuelRuns_trans {c d e : rhpFuelCfg} {s t : Nat}
    (h : rhpFuelRuns c d s) (g : rhpFuelRuns d e t) : rhpFuelRuns c e (s + t) := by
  obtain ⟨n, a, he, hb⟩ := h
  obtain ⟨m, b, ge, gb⟩ := g
  exact ⟨n + m, a + b, rhpFuelExec_trans he ge, Nat.add_le_add hb gb⟩

theorem rhpFuelRuns_one {c d : rhpFuelCfg} {a : Nat} (h : rhpFuelStep c a d) :
    rhpFuelRuns c d 1 := ⟨1, a, rhpFuelExec_one h, Nat.le_refl _⟩

/-- Exact boot cost follows from executing every coefficient instruction.
The coefficient data word is allocated separately from its instruction list. -/
theorem rhpFuel_boot_exact (n m : Nat) (arg : Tree) :
    rhpFuelExec (.boot (rhpUnaryOf n) (rhpUnaryOf m) arg) (n + 1) (2 * n)
      (.outer (rhpUnaryOf (n + m)) arg) := by
  induction n generalizing m with
  | zero =>
    have hs : rhpFuelStep (.boot [] (rhpUnaryOf m) arg) 0 (.outer (rhpUnaryOf m) arg) := rfl
    simpa only [Nat.zero_add, Nat.mul_zero, rhpUnaryOf_zero] using rhpFuelExec_one hs
  | succ n ih =>
    have hs : rhpFuelStep (.boot (rhpUnaryOf (n + 1)) (rhpUnaryOf m) arg) 2
        (.boot (rhpUnaryOf n) (rhpUnaryOf (m + 1)) arg) := rfl
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add, Nat.mul_one]
      using rhpFuelExec.cons hs (ih (m + 1))

/-- The final resume allocation is the actual finite instruction label,
in addition to two words for each newly copied unary link. -/
theorem rhpFuel_copy_exact (coefficient : rhpUnary) (n m : Nat) (resume : rhpFuelResume) :
    rhpFuelExec (.copy coefficient (rhpUnaryOf n) (rhpUnaryOf m) resume) (n + 1)
      (2 * n + (rhpFuelAfter coefficient (rhpUnaryOf (n + m)) resume).1.val)
      (rhpFuelAfter coefficient (rhpUnaryOf (n + m)) resume).2 := by
  induction n generalizing m with
  | zero =>
    have hs : rhpFuelStep (.copy coefficient [] (rhpUnaryOf m) resume)
        (rhpFuelAfter coefficient (rhpUnaryOf m) resume).1.val
        (rhpFuelAfter coefficient (rhpUnaryOf m) resume).2 := by
      simp only [rhpFuelStep, rhpFuelNext, Option.map_some]
    simpa only [Nat.zero_add, Nat.mul_zero, rhpUnaryOf_zero] using rhpFuelExec_one hs
  | succ n ih =>
    have hs : rhpFuelStep (.copy coefficient (rhpUnaryOf (n + 1)) (rhpUnaryOf m) resume) 2
        (.copy coefficient (rhpUnaryOf n) (rhpUnaryOf (m + 1)) resume) := rfl
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add, Nat.mul_one]
      using rhpFuelExec.cons hs (ih (m + 1))

/-- Exact numeral-controlled execution, retaining continuation allocations
even after their use. No successful fuel layout is supplied as an assumption. -/
theorem rhpFuel_batches_exact (C j m : Nat) :
    rhpFuelExec (.scan (rhpUnaryOf C) (num j) (rhpUnaryOf m))
      (C * (j + 2) + 2 * j + 3) (2 * C * (j + 2) + 8 * j + 18)
      (.done (rhpUnaryOf (C * (j + 2) + m + 1))) := by
  induction j generalizing m with
  | zero =>
    have h0 : rhpFuelStep (.scan (rhpUnaryOf C) (num 0) (rhpUnaryOf m)) 8
        (.copy (rhpUnaryOf C) (rhpUnaryOf C) (rhpUnaryOf m) .extraOne) := rfl
    have h1 : rhpFuelExec
        (.copy (rhpUnaryOf C) (rhpUnaryOf C) (rhpUnaryOf m) .extraOne)
        (C + 1) (2 * C + 8)
        (.copy (rhpUnaryOf C) (rhpUnaryOf C) (rhpUnaryOf (C + m)) .extraTwo) :=
      rhpFuel_copy_exact (rhpUnaryOf C) C m .extraOne
    have h2 : rhpFuelExec
        (.copy (rhpUnaryOf C) (rhpUnaryOf C) (rhpUnaryOf (C + m)) .extraTwo)
        (C + 1) (2 * C + 2) (.done (rhpUnaryOf (C + (C + m) + 1))) :=
      rhpFuel_copy_exact (rhpUnaryOf C) C (C + m) .extraTwo
    have hp := rhpFuelExec_trans (rhpFuelExec_trans (rhpFuelExec_one h0) h1) h2
    have ht : 1 + (C + 1) + (C + 1) = C * (0 + 2) + 2 * 0 + 3 := by omega
    have ha : 8 + (2 * C + 8) + (2 * C + 2) = 2 * C * (0 + 2) + 8 * 0 + 18 := by omega
    have hv : C + (C + m) + 1 = C * (0 + 2) + m + 1 := by omega
    simpa only [ht, ha, hv] using hp
  | succ j ih =>
    have h0 : rhpFuelStep (.scan (rhpUnaryOf C) (num (j + 1)) (rhpUnaryOf m)) 8
        (.copy (rhpUnaryOf C) (rhpUnaryOf C) (rhpUnaryOf m) (.next (num j))) := rfl
    have h1 : rhpFuelExec
        (.copy (rhpUnaryOf C) (rhpUnaryOf C) (rhpUnaryOf m) (.next (num j)))
        (C + 1) (2 * C) (.scan (rhpUnaryOf C) (num j) (rhpUnaryOf (C + m))) :=
      rhpFuel_copy_exact (rhpUnaryOf C) C m (.next (num j))
    have hp := rhpFuelExec_trans
      (rhpFuelExec_trans (rhpFuelExec_one h0) h1) (ih (C + m))
    have hj : (j + 1) + 2 = (j + 2) + 1 := by omega
    have ht : 1 + (C + 1) + (C * (j + 2) + 2 * j + 3) =
        C * ((j + 1) + 2) + 2 * (j + 1) + 3 := by
      simp only [hj, Nat.mul_add, Nat.mul_one]
      omega
    have ha : 8 + 2 * C + (2 * C * (j + 2) + 8 * j + 18) =
        2 * C * ((j + 1) + 2) + 8 * (j + 1) + 18 := by
      simp only [hj, Nat.mul_add, Nat.mul_one]
      omega
    have hv : C * (j + 2) + (C + m) + 1 = C * ((j + 1) + 2) + m + 1 := by
      simp only [hj, Nat.mul_add, Nat.mul_one]
      omega
    simpa only [ht, ha, hv] using hp

/-- Exact whole fuel setup on the real benchmark grammar: boot, THREE
argument-shape reads, j numeral iterations, two extra copies and successor.
These counts come from the same explicit execution producing the fuel word.
-/
theorem rhpFuel_argument_exact (C j : Nat) (s : Tree) :
    rhpFuelExec (.boot (rhpUnaryOf C) [] (r15HeapFixedArg j s))
      (C * (j + 3) + 2 * j + 7) (2 * C * (j + 3) + 8 * j + 18)
      (.done (rhpUnaryOf (C * (j + 2) + 1))) := by
  have hb := rhpFuel_boot_exact C 0 (r15HeapFixedArg j s)
  have h0 : rhpFuelStep (.outer (rhpUnaryOf C) (r15HeapFixedArg j s)) 0
      (.env (rhpUnaryOf C) (encEnv [num j])) := rfl
  have h1 : rhpFuelStep (.env (rhpUnaryOf C) (encEnv [num j])) 0
      (.tail (rhpUnaryOf C) (num j) .leaf) := rfl
  have h2 : rhpFuelStep (.tail (rhpUnaryOf C) (num j) .leaf) 0
      (.scan (rhpUnaryOf C) (num j) []) := rfl
  have hbatch := rhpFuel_batches_exact C j 0
  have hp := rhpFuelExec_trans (rhpFuelExec_trans (rhpFuelExec_trans
    (rhpFuelExec_trans hb (rhpFuelExec_one h0)) (rhpFuelExec_one h1)) (rhpFuelExec_one h2))
      hbatch
  have ht : (C + 1) + 1 + 1 + 1 + (C * (j + 2) + 2 * j + 3) =
      C * (j + 3) + 2 * j + 7 := by
    simp only [Nat.mul_add]
    omega
  have ha : 2 * C + 0 + 0 + 0 + (2 * C * (j + 2) + 8 * j + 18) =
      2 * C * (j + 3) + 8 * j + 18 := by
    simp only [Nat.mul_add]
    omega
  rw [ht, ha] at hp
  simpa only [rhpUnaryOf_zero, Nat.add_zero] using hp

/-- Running each fixed instruction actually allocates the coefficient word. -/
theorem rhpFuel_boot_runs (n m : Nat) (arg : Tree) :
    rhpFuelRuns (.boot (rhpUnaryOf n) (rhpUnaryOf m) arg)
      (.outer (rhpUnaryOf (n + m)) arg) (n + 1) := by
  exact ⟨_, _, rhpFuel_boot_exact n m arg, Nat.le_refl _⟩

/-- The coefficient is copied one unary link at a time into the fuel word. -/
theorem rhpFuel_copy_runs (coefficient : rhpUnary) (n m : Nat) (resume : rhpFuelResume) :
    rhpFuelRuns (.copy coefficient (rhpUnaryOf n) (rhpUnaryOf m) resume)
      (rhpFuelAfter coefficient (rhpUnaryOf (n + m)) resume).2 (n + 1) := by
  exact ⟨_, _, rhpFuel_copy_exact coefficient n m resume, Nat.le_refl _⟩

/-- Numeral-controlled copies construct C*(j+2)+1 explicitly. The exact
execution above supplies the witness for this coarser work bound. -/
theorem rhpFuel_batches_runs (C j m : Nat) :
    rhpFuelRuns (.scan (rhpUnaryOf C) (num j) (rhpUnaryOf m))
      (.done (rhpUnaryOf (C * (j + 2) + m + 1))) ((j + 2) * (C + 3)) := by
  refine ⟨_, _, rhpFuel_batches_exact C j m, ?_⟩
  rw [Nat.mul_add (j + 2), Nat.mul_comm (j + 2) C]
  omega

def rhpFuelBudget (C j : Nat) : Nat := (j + 3) * (C + 3) + 8

/-- Input shape is inspected by three distinct constructor transitions;
there is no nested constructor match hidden in a single machine step. -/
theorem rhpFuel_argument_runs (C j : Nat) (s : Tree) :
    rhpFuelRuns (.boot (rhpUnaryOf C) [] (r15HeapFixedArg j s))
      (.done (rhpUnaryOf (C * (j + 2) + 1))) (rhpFuelBudget C j) := by
  refine ⟨_, _, rhpFuel_argument_exact C j s, ?_⟩
  unfold rhpFuelBudget
  rw [Nat.mul_add (j + 3), Nat.mul_comm (j + 3) C]
  omega

/-- Exact benchmark fuel, now an actual allocated output word. -/
theorem rhpFuel_fixed_runs (j : Nat) (s : Tree) :
    rhpFuelRuns (.boot (rhpUnaryOf rps14MultiGroupDoubleCoefficient) [] (r15HeapFixedArg j s))
      (.done (rhpUnaryOf (r15HeapFixedBudget j + 1)))
      (rhpFuelBudget rps14MultiGroupDoubleCoefficient j) := rhpFuel_argument_runs _ j s

def rhpFuelRunFor : Nat → rhpFuelCfg → Nat × rhpFuelCfg
  | 0, c => (0, c)
  | n + 1, c => match (rhpFuelNext c).map (fun q => (q.1.val, q.2)) with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpFuelRunFor n d
        (allocated + next.1, next.2)

theorem rhpFuelExec_runFor {c d : rhpFuelCfg} {steps allocated : Nat}
    (h : rhpFuelExec c steps allocated d) : rhpFuelRunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih =>
    unfold rhpFuelStep at hs
    simp only [rhpFuelRunFor, hs, ih]

theorem rhpFuelExec_chronological {c d : rhpFuelCfg} {steps allocated : Nat}
    (h : rhpFuelExec c steps allocated d) :
    ∃ es : r15HeapTrace, es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.steps es = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      (∀ e ∈ es, e.released = 0 ∧ e.retained = e.allocated ∧ e.workspace = 0) ∧
      ∀ initial, r15HeapTrace_valid initial es ∧
        r15HeapTrace_final initial es = initial + allocated ∧
        r15HeapTrace_peak initial es = initial + allocated := by
  induction h with
  | refl c =>
    exact ⟨[], rfl, rfl, rfl, by simp, fun _ => ⟨True.intro, rfl, rfl⟩⟩
  | @cons c d e t a b hs ht ih =>
    obtain ⟨es, hn, hsteps, halloc, hfields, hflow⟩ := ih
    refine ⟨rhpBumpEvent a :: es, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hn]
    · simp only [r15HeapTrace_sum, rhpBumpEvent, hsteps]; omega
    · simp only [r15HeapTrace_sum, rhpBumpEvent, halloc]
    · intro event he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨rfl, rfl, rfl⟩
      · exact hfields event he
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


end Tree
end TreeCalculus

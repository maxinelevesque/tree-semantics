/-
# Paid construction of source trees from prefix constructor tokens

The raw input is an immutable three-symbol token list. Reading visits one
symbol per step and allocates leaf/stem/fork nodes explicitly. Concrete
continuations retain each fork's left tree while its right tree is read.
There is no whole-tree decoding, append, length or Nat operation in Next.

Source-tree layout construction is therefore a paid phase, rather than a
precondition hidden in the reflective heap encoder. The input alphabet/list
layout and fixed machine program are supplied; physical byte I/O/host runtime
are separate.
-/
import TreeCalculus.ReflHeapPushSpace

namespace TreeCalculus
namespace Tree

inductive rhpSourceToken where
  | leaf | stem | fork
  deriving DecidableEq, Repr

def rhpSourceWire : Tree → List rhpSourceToken
  | .leaf => [.leaf]
  | .stem t => .stem :: rhpSourceWire t
  | .fork t u => .fork :: (rhpSourceWire t ++ rhpSourceWire u)

theorem rhpSourceWire_length (t : Tree) : (rhpSourceWire t).length = t.size := by
  induction t with
  | leaf => rfl
  | stem t ih => simp only [rhpSourceWire, List.length_cons, ih, Tree.size]
  | fork t u ih1 ih2 =>
    simp only [rhpSourceWire, List.length_cons, List.length_append, ih1, ih2, Tree.size]

inductive rhpSourceFrame where
  | stem
  | left
  | right : Tree → rhpSourceFrame

abbrev rhpSourceStack := List rhpSourceFrame

inductive rhpSourceCfg where
  | read : List rhpSourceToken → rhpSourceStack → rhpSourceCfg
  | returning : Tree → List rhpSourceToken → rhpSourceStack → rhpSourceCfg
  | done : Tree → rhpSourceCfg
  | failed : List rhpSourceToken → rhpSourceCfg

def rhpSourceNext : rhpSourceCfg → Option (Fin 9 × rhpSourceCfg)
  | .read [] _ => some (0, .failed [])
  | .read (.leaf :: xs) k => some (1, .returning .leaf xs k)
  | .read (.stem :: xs) k => some (8, .read xs (.stem :: k))
  | .read (.fork :: xs) k => some (8, .read xs (.left :: k))
  | .returning t rest (.stem :: k) => some (2, .returning (.stem t) rest k)
  | .returning t rest (.left :: k) => some (8, .read rest (.right t :: k))
  | .returning u rest (.right t :: k) => some (3, .returning (.fork t u) rest k)
  | .returning t [] [] => some (0, .done t)
  | .returning _ (_ :: rest) [] => some (0, .failed rest)
  | .done _ => none
  | .failed _ => none

def rhpSourceStep (c : rhpSourceCfg) (a : Nat) (d : rhpSourceCfg) : Prop :=
  (rhpSourceNext c).map (fun q => (q.1.val, q.2)) = some (a, d)

inductive rhpSourceExec : rhpSourceCfg → Nat → Nat → rhpSourceCfg → Prop where
  | refl (c) : rhpSourceExec c 0 0 c
  | cons {c d e t a b} : rhpSourceStep c a d → rhpSourceExec d t b e →
      rhpSourceExec c (t + 1) (a + b) e

theorem rhpSourceExec_one {c d : rhpSourceCfg} {a : Nat} (h : rhpSourceStep c a d) :
    rhpSourceExec c 1 a d := by simpa using rhpSourceExec.cons h (rhpSourceExec.refl d)

theorem rhpSourceExec_trans {c d e : rhpSourceCfg} {s t a b : Nat}
    (h : rhpSourceExec c s a d) (g : rhpSourceExec d t b e) :
    rhpSourceExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpSourceExec.cons hs (ih g)

theorem rhpSourceStep_allocation {c d : rhpSourceCfg} {a : Nat} (h : rhpSourceStep c a d) :
    a ≤ 8 := by
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h
  have ha : q.1.val = a := congrArg Prod.fst he
  have hb := q.1.isLt
  omega

theorem rhpSourceExec_allocation {c d : rhpSourceCfg} {t a : Nat} (h : rhpSourceExec c t a d) :
    a ≤ 8 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih => have hb := rhpSourceStep_allocation hs; omega

def rhpSourceRuns (c d : rhpSourceCfg) (budget : Nat) : Prop :=
  ∃ steps allocated, rhpSourceExec c steps allocated d ∧ steps ≤ budget

theorem rhpSourceRuns_mono {c d : rhpSourceCfg} {s t : Nat}
    (h : rhpSourceRuns c d s) (hbound : s ≤ t) : rhpSourceRuns c d t := by
  obtain ⟨n, a, he, hb⟩ := h
  exact ⟨n, a, he, Nat.le_trans hb hbound⟩

theorem rhpSourceRuns_trans {c d e : rhpSourceCfg} {s t : Nat}
    (h : rhpSourceRuns c d s) (g : rhpSourceRuns d e t) : rhpSourceRuns c e (s + t) := by
  obtain ⟨n, a, he, hb⟩ := h
  obtain ⟨m, b, ge, gb⟩ := g
  exact ⟨n + m, a + b, rhpSourceExec_trans he ge, Nat.add_le_add hb gb⟩

theorem rhpSourceRuns_one {c d : rhpSourceCfg} {a : Nat} (h : rhpSourceStep c a d) :
    rhpSourceRuns c d 1 := ⟨1, a, rhpSourceExec_one h, Nat.le_refl _⟩

/-- The output tree is allocated constructor by constructor and agrees with
its supplied prefix tokens. The arbitrary tail/stack theorem exposes the
real held-left-root continuation used for forks. -/
theorem rhpSource_tree_runs (t : Tree) (tail : List rhpSourceToken) (k : rhpSourceStack) :
    rhpSourceRuns (.read (rhpSourceWire t ++ tail) k) (.returning t tail k) (3 * t.size) := by
  induction t generalizing tail k with
  | leaf =>
    exact rhpSourceRuns_mono (rhpSourceRuns_one (a := 1) (by rfl)) (by simp [Tree.size])
  | stem t ih =>
    have h0 : rhpSourceStep (.read (rhpSourceWire (.stem t) ++ tail) k) 8
        (.read (rhpSourceWire t ++ tail) (.stem :: k)) := rfl
    have h1 : rhpSourceStep (.returning t tail (.stem :: k)) 2 (.returning (.stem t) tail k) := rfl
    have hp := rhpSourceRuns_trans
      (rhpSourceRuns_trans (rhpSourceRuns_one h0) (ih tail (.stem :: k))) (rhpSourceRuns_one h1)
    exact rhpSourceRuns_mono hp (by simp only [Tree.size, Nat.mul_add, Nat.mul_one]; omega)
  | fork t u ih1 ih2 =>
    have h0 : rhpSourceStep (.read (rhpSourceWire (.fork t u) ++ tail) k) 8
        (.read (rhpSourceWire t ++ (rhpSourceWire u ++ tail)) (.left :: k)) := by
      simp only [rhpSourceStep, rhpSourceWire, List.cons_append, List.append_assoc,
        rhpSourceNext, Option.map_some] <;> rfl
    have h1 : rhpSourceStep (.returning t (rhpSourceWire u ++ tail) (.left :: k)) 8
        (.read (rhpSourceWire u ++ tail) (.right t :: k)) := rfl
    have h2 : rhpSourceStep (.returning u tail (.right t :: k)) 3
        (.returning (.fork t u) tail k) := rfl
    have hp := rhpSourceRuns_trans
      (rhpSourceRuns_trans (rhpSourceRuns_trans (rhpSourceRuns_trans
        (rhpSourceRuns_one h0) (ih1 (rhpSourceWire u ++ tail) (.left :: k)))
          (rhpSourceRuns_one h1)) (ih2 tail (.right t :: k))) (rhpSourceRuns_one h2)
    exact rhpSourceRuns_mono hp (by simp only [Tree.size, Nat.mul_add, Nat.mul_one]; omega)

theorem rhpSource_complete_runs (t : Tree) :
    rhpSourceRuns (.read (rhpSourceWire t) []) (.done t) (3 * t.size + 1) := by
  have hp := rhpSource_tree_runs t [] []
  have hs : rhpSourceStep (.returning t [] []) 0 (.done t) := rfl
  simpa only [List.append_nil] using rhpSourceRuns_trans hp (rhpSourceRuns_one hs)

def rhpSourceRunFor : Nat → rhpSourceCfg → Nat × rhpSourceCfg
  | 0, c => (0, c)
  | n + 1, c => match (rhpSourceNext c).map (fun q => (q.1.val, q.2)) with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpSourceRunFor n d
        (allocated + next.1, next.2)

theorem rhpSourceExec_runFor {c d : rhpSourceCfg} {steps allocated : Nat}
    (h : rhpSourceExec c steps allocated d) : rhpSourceRunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih =>
    unfold rhpSourceStep at hs
    simp only [rhpSourceRunFor, hs, ih]

theorem rhpSourceExec_chronological {c d : rhpSourceCfg} {steps allocated : Nat}
    (h : rhpSourceExec c steps allocated d) :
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

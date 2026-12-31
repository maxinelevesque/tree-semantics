/-
# Running the two-way calculus

Everything proved about `RevCore` so far is about the relation `Run`; nothing
executes. This module gives an evaluator, proves it computes `Run` exactly, runs
programs backwards with it, and uses it to take the first cost measurements of
the constructions of the earlier modules.

**The evaluator.** `exRunC n ok P x` runs `P` on `x` and returns the output
together with the number of atoms executed; `eval` counts one plus the atoms of
the program it runs. `n` is fuel: it drops by one at every program node the
evaluator enters (an atom, a constructor, the program run by `eval`), and a loop
entered with fuel `n + 1` may iterate at most `n` times, its body getting fuel `n`
each time. `exRun` and `exCost` are its two projections. `none` means "no result
at this fuel": the evaluator does not tell a stuck run from one that ran out of
fuel.

**Backwards.** `P.rev` is computed from the syntax, so running backwards is just
running `P.rev`, and `run_rev_iff` turns soundness and completeness of the
evaluator into the same for inversion. More is true of costs: in a fragment closed
under inverses, `P.rev` undoes a run of `P` executing exactly as many atoms
(`exRunC_rev`). The loop case reads the run as a chain of body steps with costs
(`ExCh`) and reverses it.

**One atom.** `exOneRunC g gi` evaluates a one-atom calculus of `RevBasis`, given
functions computing the atom and its inverse, and is sound and complete for
`OneRun G` when they compute its graph. Instantiated with the seven-rule atom of
`RevAtom2` (`exAt2RunC`) and the atom of `RevBasis` (`exBasisRunC`). Since every
atom program `at2Atom a` is loop-free, it executes each of its atom occurrences at
most once (`exOneRunC_cost_le`), and so the compilation of an eval-free program
costs at most a constant factor: at most `157` steps of the seven-rule atom per
atom executed (`exAt2_compile_cost`), `314` for the atom of `RevBasis`.

* `exRunC`, `exRun`, `exCost`      **the evaluator, with cost**
* `exRunC_sound`, `exRun_sound`    **soundness: `exRun n ok P x = some y → Run ok P x y`**
* `exRunC_mono`, `exRun_mono`, `exRunC_unique`, `exCost_unique`   more fuel changes no
                                  result; a result and its cost do not depend on the fuel
* `exRunC_complete`, `exRun_complete`, `run_iff_exRun`   **completeness: `Run ok P x y →
                                  ∃ n, ∀ m, n ≤ m → exRun m ok P x = some y`**
* `exRun_none_iff`                no result at any fuel exactly when there is no run
* `exRun_rev_sound`, `exRun_rev_complete`, `exRun_rev`, `exRun_rev_iff`   **running
                                  backwards, executably: for `ok` closed under `Atom.rev`,
                                  `exRun n ok P x = some y → ∃ n', ∀ m, n' ≤ m →
                                  exRun m ok P.rev y = some x`**
* `ExCh`, `ExCh.reverse`, `exRunC_rev`, `exCost_rev`   **running backwards costs the same:
                                  `exRunC n ok P x = some (y, k) → ∃ N, exRunC N ok P.rev y =
                                  some (x, k)`**
* `exOneRunC`, `exOneRunC_sound`, `exOneRunC_complete`, `oneRun_iff_exOneRunC`   **an
                                  evaluator for every one-atom calculus**
* `exAt2RunC`, `exAt2Run_sound`, `exAt2Run_complete`, `exAt2Run_compile_sound`,
  `exAt2Run_compile_complete`, `exBasisRunC`   the seven-rule atom and the atom of
                                  `RevBasis`; compiled programs run their source programs
* `exOneRunC_cost_le`, `exCompile_cost`, `exAt2_compile_cost`, `exBasis_compile_cost`
                                  **compiling to one atom has linear overhead: a run
                                  executing `k` atoms becomes a run of at most `157 k`
                                  (seven-rule atom) or `314 k` (`RevBasis`) atom steps**
* `exShow`, `exShowP`             trees in `△` notation, programs in brief
* `exDemo_double`, `exDemo_halve`, `exDemo_dag`, `exDemo_uncall_stem`, `exDemo_graft`,
  `exDemo_at2`                    runs proved by evaluation: the kernel runs the
                                  evaluator (`decide`) and soundness turns the result into
                                  a `Run`

**Costs.** Measured with `exCost` (atoms executed) and `exAt2RunC`, `exBasisRunC`
(steps of the one atom) at fuel `10⁶`, by the `#eval`s at the end of this module,
whose outputs are recorded under them. These are counts on the listed inputs, not
bounds; the formulas are read off the measurements and are not proved.

| construction | input | atoms executed |
|---|---|---|
| `doubleP` | `△ⁿ△`, `n = 0, 1, 2, 3, 5, 10, 20` | `37 + 29n` |
| `doubleP.rev` (halving) | `△²ⁿ△`, same `n` | `37 + 29n`, as forwards (`exRunC_rev`) |
| `dagP` (reversal of a code) | `code P` for 8 programs, 7 to 7777 nodes | 18.4 to 22.3 per node of the code; 14346 for `doubleP` |
| `dagUncallP` | `(code doubleP, △²ⁿ△)` | `dagP` on the code, plus `doubleP.rev`, plus 3 |
| `serP` (tree to tape) | `△ᵏ△`; left combs with `k` forks | `84 + 98k`; `84 + 186k` |
| `simRtm tapeGraftM` | any tree (the machine always takes 5 steps) | 1801 |
| `serBack` (tape to tree) | the code of `u` | `serP` on `u`, plus 3 |
| `tapeProg tapeGraftM` | `△ᵏ△`; left combs with `k` forks | `2070 + 196k`; `2070 + 372k` |
| `simRtm rtmMarch` | a block of `k` ones, `k = 1..32` (`2k + 1` machine steps) | `207 + 603k`, 270 to 300 per machine step |
| `at2Compile` | `doubleP` on 4 numerals; `tapeProg tapeGraftM` on 3 trees | 28.7 to 32.7 seven-rule steps per source atom (bound: 157) |
| `oneCompile` | the same runs | 52.3 to 64.3 `RevBasis` steps per source atom (bound: 314) |

The size of the atom programs bounds their cost: `at2Atom` has `60` atom occurrences
for `swap`, `157` for `assoc` and `assocInv`, `20` for `stem` and `stemInv`, `9` for
`unit` and `unitInv`; `oneAtom` has `83`, `314`, `83`, `9`.

**Not proved here.** Lower bounds, and the cost formulas in the table: they are
measurements. How the cost of `simRtm M` grows with the number of rules of `M`
(one step runs three phases over the rule list; the two machines measured have
four and five rules). A bound on the fuel needed in terms of the cost. That `none`
means no run: the evaluator does not tell a stuck run from one that ran out of
fuel, so a `⊥` in the tables is not a proof that there is no output (for odd inputs
of `doubleP.rev`, say). Cost symmetry for one-atom calculi (`RevBasis` reverses
only loop-free one-atom programs). Kernel evaluation scales only to small runs:
the `decide` checks here take under a second each, while `dagP` on `code doubleP`
exceeds the elaborator's recursion depth. The demos print with `#eval`; they are
not proofs, except where stated as theorems.
-/
import TreeCalculus.RevDagger
import TreeCalculus.RevAtom2

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Helpers -/

/-- `exTagged t x`: `x` is a fork whose left part is `t` (`Tagged`, as a test). -/
def exTagged (t : Tree) : Tree → Bool
  | fork l _ => l == t
  | _ => false

theorem exTagged_iff {t x : Tree} : exTagged t x = true ↔ Tagged t x := by
  cases x <;> simp [exTagged, Tagged]

theorem exTagged_false {t x : Tree} : exTagged t x = false ↔ ¬ Tagged t x := by
  rw [← exTagged_iff]; simp

/-- Two trees with the same outermost constructor. -/
def exSameHead : Tree → Tree → Bool
  | leaf, leaf => true
  | stem _, stem _ => true
  | fork _ _, fork _ _ => true
  | _, _ => false

/-- The branch of `tri` taken on a left part. -/
def exBranch {α : Type} (a b c : α) : Tree → α
  | leaf => a
  | stem _ => b
  | fork _ _ => c

/-- Add `i` to the cost of a result. -/
def exAdd (i : Nat) (o : Option (Tree × Nat)) : Option (Tree × Nat) :=
  o.map fun p => (p.1, i + p.2)

theorem exAdd_eq_some {i : Nat} {o : Option (Tree × Nat)} {z : Tree} {k : Nat} :
    exAdd i o = some (z, k) ↔ ∃ j, o = some (z, j) ∧ k = i + j := by
  cases o with
  | none => simp [exAdd]
  | some p =>
    obtain ⟨y, j⟩ := p
    simp only [exAdd, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨j, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨j', ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

/-- The exit assertion of `tri`: the output must be a fork whose left part has the
outermost constructor of `t`. -/
def exTriOut (t : Tree) : Option (Tree × Nat) → Option (Tree × Nat)
  | some (fork l r, k) => if exSameHead t l then some (fork l r, k) else none
  | _ => none

/-- `on` on a fork. -/
def exOnF : Option (Tree × Nat) → Option (Tree × Nat) → Option (Tree × Nat)
  | some (u, i), some (v, j) => some (fork u v, i + j)
  | _, _ => none

/-- One atom, given the evaluator `r` used by `eval`. The cost of an atom is `1`;
`eval` costs `1` plus the cost of the program it runs. -/
def exAtomC (ok : Atom → Bool) (r : Prog → Tree → Option (Tree × Nat)) :
    Atom → Tree → Option (Tree × Nat)
  | .swap, fork u v => some (fork v u, 1)
  | .assoc, fork (fork u v) w => some (fork u (fork v w), 1)
  | .assocInv, fork u (fork v w) => some (fork (fork u v) w, 1)
  | .stem, x => some (stem x, 1)
  | .stemInv, stem x => some (x, 1)
  | .unit, x => some (fork leaf x, 1)
  | .unitInv, fork leaf x => some (x, 1)
  | .eval, fork c x =>
      match decode c with
      | some P => if P.allowed ok then exAdd 1 ((r P x).map fun p => (fork (code P.rev) p.1, p.2))
                  else none
      | none => none
  | _, _ => none

/-- The Janus loop with body `f`, from state `x`, with at most `k` iterations. -/
def exIterC (f : Tree → Option (Tree × Nat)) (d : Bool) : Nat → Tree → Option (Tree × Nat)
  | 0, _ => none
  | k + 1, x =>
    match f x with
    | some (y, i) =>
      if exTagged (endTag d) y then some (y, i)
      else if exTagged (startTag d) y then none
      else exAdd i (exIterC f d k y)
    | none => none

/-- **The evaluator, with cost.** `exRunC n ok P x = some (y, k)`: `P` maps `x` to `y`
in the fragment `ok`, executing `k` atoms. The fuel `n` drops by one at every node
entered, and a loop entered with fuel `n + 1` iterates at most `n` times. -/
def exRunC : Nat → (Atom → Bool) → Prog → Tree → Option (Tree × Nat)
  | 0, _, _, _ => none
  | n + 1, ok, .atom a, x => if ok a then exAtomC ok (exRunC n ok) a x else none
  | n + 1, ok, .seq a b, x =>
      match exRunC n ok a x with
      | some (y, i) => exAdd i (exRunC n ok b y)
      | none => none
  | n + 1, ok, .tri a b c, x =>
      match x with
      | fork t r => exTriOut t (exRunC n ok (exBranch a b c t) (fork t r))
      | _ => none
  | n + 1, ok, .on a b, x =>
      match x with
      | leaf => some (leaf, 0)
      | stem u => (exRunC n ok a u).map fun p => (stem p.1, p.2)
      | fork u v => exOnF (exRunC n ok a u) (exRunC n ok b v)
  | n + 1, ok, .loop d a, x =>
      if exTagged (startTag d) x then exIterC (exRunC n ok a) d n x else none

/-- **The evaluator.** -/
def exRun (n : Nat) (ok : Atom → Bool) (P : Prog) (x : Tree) : Option Tree :=
  (exRunC n ok P x).map Prod.fst

/-- **The cost**: the number of atom executions. -/
def exCost (n : Nat) (ok : Atom → Bool) (P : Prog) (x : Tree) : Option Nat :=
  (exRunC n ok P x).map Prod.snd

/-! ## Soundness -/

section Sound
variable {ok : Atom → Bool}

theorem exAtomC_sound {r : Prog → Tree → Option (Tree × Nat)}
    (hr : ∀ P x y k, r P x = some (y, k) → Run ok P x y) {a : Atom} (ha : ok a = true)
    {x y : Tree} {k : Nat} (h : exAtomC ok r a x = some (y, k)) : Run ok (.atom a) x y := by
  unfold exAtomC at h
  split at h <;> try simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, -⟩ := h; exact .swap _ _ ha
  · obtain ⟨rfl, -⟩ := h; exact .assoc _ _ _ ha
  · obtain ⟨rfl, -⟩ := h; exact .assocInv _ _ _ ha
  · obtain ⟨rfl, -⟩ := h; exact .stem _ ha
  · obtain ⟨rfl, -⟩ := h; exact .stemInv _ ha
  · obtain ⟨rfl, -⟩ := h; exact .unit _ ha
  · obtain ⟨rfl, -⟩ := h; exact .unitInv _ ha
  · rename_i c x
    split at h
    · rename_i P hP
      split at h
      · rename_i hA
        obtain ⟨j, hj, -⟩ := exAdd_eq_some.1 h
        cases e : r P x with
        | none => simp [e] at hj
        | some p =>
          obtain ⟨y', j'⟩ := p
          simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, -⟩ := hj
          exact .eval ha hP hA (hr _ _ _ _ e)
      · cases h
    · cases h

theorem exIterC_sound {f : Tree → Option (Tree × Nat)} {d : Bool} {a : Prog}
    (hf : ∀ x y k, f x = some (y, k) → Run ok a x y) :
    ∀ (k : Nat) (x z : Tree) (c : Nat), exIterC f d k x = some (z, c) → Iter ok d a x z
  | 0, x, z, c, h => by simp [exIterC] at h
  | k + 1, x, z, c, h => by
    simp only [exIterC] at h
    split at h
    · rename_i y i e
      have hy := hf _ _ _ e
      split at h
      · rename_i ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .done hy (exTagged_iff.1 ht)
      · rename_i ht
        split at h
        · cases h
        · rename_i hs
          obtain ⟨j, hj, -⟩ := exAdd_eq_some.1 h
          exact .step hy (fun h' => ht (exTagged_iff.2 h')) (fun h' => hs (exTagged_iff.2 h'))
            (exIterC_sound hf k y z j hj)
    · cases h

/-- **Soundness**, with cost. -/
theorem exRunC_sound : ∀ {n : Nat} {P : Prog} {x y : Tree} {k : Nat},
    exRunC n ok P x = some (y, k) → Run ok P x y
  | 0, _, _, _, _, h => by simp [exRunC] at h
  | n + 1, .atom a, x, y, k, h => by
    simp only [exRunC] at h
    split at h
    · exact exAtomC_sound (fun _ _ _ _ e => exRunC_sound e) ‹_› h
    · cases h
  | n + 1, .seq a b, x, z, k, h => by
    simp only [exRunC] at h
    split at h
    · rename_i y i e
      obtain ⟨j, hj, -⟩ := exAdd_eq_some.1 h
      exact .seq (exRunC_sound e) (exRunC_sound hj)
    · cases h
  | n + 1, .tri a b c, x, y, k, h => by
    simp only [exRunC] at h
    split at h
    · rename_i t r
      cases e : exRunC n ok (exBranch a b c t) (fork t r) with
      | none => simp [e, exTriOut] at h
      | some p =>
        obtain ⟨y', k'⟩ := p
        have hr := exRunC_sound e
        rw [e] at h
        rcases y' with _ | _ | ⟨l, r'⟩
        · simp [exTriOut] at h
        · simp [exTriOut] at h
        · simp only [exTriOut] at h
          rcases t with _ | t | ⟨t₁, t₂⟩ <;> rcases l with _ | l | ⟨l₁, l₂⟩ <;>
            simp only [exSameHead, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
              Bool.false_eq_true, ite_false, ite_true] at h <;>
            obtain ⟨rfl, -⟩ := h
          · exact .triL hr
          · exact .triS hr
          · exact .triF hr
    · cases h
  | n + 1, .on a b, x, y, k, h => by
    simp only [exRunC] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .onL
    · rename_i u
      cases e : exRunC n ok a u with
      | none => simp [e] at h
      | some p =>
        obtain ⟨u', i⟩ := p
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .onS (exRunC_sound e)
    · rename_i u v
      cases e1 : exRunC n ok a u with
      | none => simp [e1, exOnF] at h
      | some p =>
        cases e2 : exRunC n ok b v with
        | none => simp [e1, e2, exOnF] at h
        | some q =>
          obtain ⟨u', i⟩ := p
          obtain ⟨v', j⟩ := q
          simp only [e1, e2, exOnF, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .onF (exRunC_sound e1) (exRunC_sound e2)
  | n + 1, .loop d a, x, z, k, h => by
    simp only [exRunC] at h
    split at h
    · rename_i hx
      exact .loop (exTagged_iff.1 hx) (exIterC_sound (fun _ _ _ e => exRunC_sound e) n x z k h)
    · cases h

end Sound

/-! ## Monotonicity in fuel -/

section Mono
variable {ok : Atom → Bool}

theorem exMono_of_none {α β : Type} (F : Option α → Option β) (hF : F none = none)
    {o o' : Option α} (h : ∀ q, o = some q → o' = some q) {p : β} (hp : F o = some p) :
    F o' = some p := by
  cases o with
  | none => rw [hF] at hp; cases hp
  | some q => rw [h q rfl]; exact hp

theorem exOnF_none_right (o : Option (Tree × Nat)) : exOnF o none = none := by
  rcases o with _ | ⟨_, _⟩ <;> rfl

theorem exAtomC_mono {r r' : Prog → Tree → Option (Tree × Nat)}
    (hr : ∀ P x q, r P x = some q → r' P x = some q) {a : Atom} {x : Tree} {p : Tree × Nat}
    (h : exAtomC ok r a x = some p) : exAtomC ok r' a x = some p := by
  unfold exAtomC at h
  split at h
  all_goals first
    | (simp only [exAtomC]; exact h)
    | skip
  · rename_i c x
    simp only [exAtomC]
    split at h
    · rename_i P hP
      split at h
      · rename_i hA
        simp only [hA, ↓reduceIte]
        exact exMono_of_none (fun o => exAdd 1 (Option.map _ o)) rfl (hr P x) h
      · cases h
    · cases h

theorem exIterC_mono {f g : Tree → Option (Tree × Nat)}
    (hfg : ∀ x q, f x = some q → g x = some q) {d : Bool} :
    ∀ {k k' : Nat}, k ≤ k' → ∀ {x : Tree} {p : Tree × Nat},
      exIterC f d k x = some p → exIterC g d k' x = some p
  | 0, _, _, _, _, h => by simp [exIterC] at h
  | _ + 1, 0, hk, _, _, _ => absurd hk (by omega)
  | k + 1, k' + 1, hk, x, p, h => by
    simp only [exIterC] at h ⊢
    cases e : f x with
    | none => rw [e] at h; cases h
    | some q =>
      obtain ⟨y, i⟩ := q
      rw [e] at h
      rw [hfg _ _ e]
      simp only at h ⊢
      split at h
      · rename_i ht; simp only [ht, ↓reduceIte]; exact h
      · rename_i ht
        simp only [ht, Bool.false_eq_true, ↓reduceIte]
        split at h
        · cases h
        · rename_i hs
          simp only [hs, Bool.false_eq_true, ↓reduceIte]
          exact exMono_of_none (exAdd i) rfl
            (fun _ e' => exIterC_mono hfg (by omega) e') h

theorem exRunC_succ : ∀ {n : Nat} {P : Prog} {x : Tree} {p : Tree × Nat},
    exRunC n ok P x = some p → exRunC (n + 1) ok P x = some p
  | 0, _, _, _, h => by simp [exRunC] at h
  | n + 1, .atom a, x, p, h => by
    simp only [exRunC] at h ⊢
    split at h
    · rename_i ha
      simp only [ha, ↓reduceIte]
      exact exAtomC_mono (fun _ _ _ e => exRunC_succ e) h
    · cases h
  | n + 1, .seq a b, x, p, h => by
    simp only [exRunC] at h ⊢
    cases e : exRunC n ok a x with
    | none => rw [e] at h; cases h
    | some q =>
      obtain ⟨y, i⟩ := q
      rw [e] at h
      rw [exRunC_succ e]
      simp only at h ⊢
      exact exMono_of_none (exAdd i) rfl (fun _ e' => exRunC_succ e') h
  | n + 1, .tri a b c, x, p, h => by
    simp only [exRunC] at h ⊢
    split at h
    · exact exMono_of_none (exTriOut _) rfl (fun _ e => exRunC_succ e) h
    · cases h
  | n + 1, .on a b, x, p, h => by
    simp only [exRunC] at h ⊢
    split at h
    · exact h
    · exact exMono_of_none (Option.map _) rfl (fun _ e => exRunC_succ e) h
    · rename_i u v
      cases e1 : exRunC n ok a u with
      | none => rw [e1] at h; cases h
      | some q =>
        rw [e1] at h
        rw [exRunC_succ e1]
        exact exMono_of_none (exOnF (some q)) (exOnF_none_right _)
          (fun _ e => exRunC_succ e) h
  | n + 1, .loop d a, x, p, h => by
    simp only [exRunC] at h ⊢
    split at h
    · rename_i hx
      simp only [hx, ↓reduceIte]
      exact exIterC_mono (fun _ _ e => exRunC_succ e) (Nat.le_succ n) h
    · cases h

/-- **More fuel does not change a result.** -/
theorem exRunC_mono {n m : Nat} (hnm : n ≤ m) {P : Prog} {x : Tree} {p : Tree × Nat}
    (h : exRunC n ok P x = some p) : exRunC m ok P x = some p := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact exRunC_succ ih

/-- A result, and its cost, does not depend on the fuel. -/
theorem exRunC_unique {n m : Nat} {P : Prog} {x : Tree} {p q : Tree × Nat}
    (h : exRunC n ok P x = some p) (h' : exRunC m ok P x = some q) : p = q := by
  have e1 := exRunC_mono (Nat.le_max_left n m) h
  have e2 := exRunC_mono (Nat.le_max_right n m) h'
  rw [e1] at e2
  exact Option.some.inj e2

end Mono

/-! ## Completeness -/

section Complete
variable {ok : Atom → Bool}

/-- **Completeness**, with cost. -/
theorem exRunC_complete {P : Prog} {x y : Tree} (h : Run ok P x y) :
    ∃ n k, exRunC n ok P x = some (y, k) := by
  induction h using Run.rec
    (motive_2 := fun d a x z _ => ∃ n c, exIterC (exRunC n ok a) d n x = some (z, c)) with
  | swap u v h => exact ⟨1, 1, by simp [exRunC, exAtomC, h]⟩
  | assoc u v w h => exact ⟨1, 1, by simp [exRunC, exAtomC, h]⟩
  | assocInv u v w h => exact ⟨1, 1, by simp [exRunC, exAtomC, h]⟩
  | stem x h => exact ⟨1, 1, by simp [exRunC, exAtomC, h]⟩
  | stemInv x h => exact ⟨1, 1, by simp [exRunC, exAtomC, h]⟩
  | unit x h => exact ⟨1, 1, by simp [exRunC, exAtomC, h]⟩
  | unitInv x h => exact ⟨1, 1, by simp [exRunC, exAtomC, h]⟩
  | eval h hd ha _ ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, 1 + k, by simp [exRunC, exAtomC, h, hd, ha, e, exAdd]⟩
  | seq _ _ ih ih' =>
    obtain ⟨n₁, k₁, e₁⟩ := ih
    obtain ⟨n₂, k₂, e₂⟩ := ih'
    refine ⟨max n₁ n₂ + 1, k₁ + k₂, ?_⟩
    simp [exRunC, exRunC_mono (Nat.le_max_left _ _) e₁, exRunC_mono (Nat.le_max_right _ _) e₂,
      exAdd]
  | triL _ ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exRunC, exBranch, e, exTriOut, exSameHead]⟩
  | triS _ ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exRunC, exBranch, e, exTriOut, exSameHead]⟩
  | triF _ ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exRunC, exBranch, e, exTriOut, exSameHead]⟩
  | onL => exact ⟨1, 0, rfl⟩
  | onS _ ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exRunC, e]⟩
  | onF _ _ ih ih' =>
    obtain ⟨n₁, k₁, e₁⟩ := ih
    obtain ⟨n₂, k₂, e₂⟩ := ih'
    refine ⟨max n₁ n₂ + 1, k₁ + k₂, ?_⟩
    simp [exRunC, exRunC_mono (Nat.le_max_left _ _) e₁, exRunC_mono (Nat.le_max_right _ _) e₂,
      exOnF]
  | loop hx _ ih =>
    obtain ⟨n, c, e⟩ := ih
    exact ⟨n + 1, c, by simp [exRunC, exTagged_iff.2 hx, e]⟩
  | done _ ht ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exIterC, exRunC_succ e, exTagged_iff.2 ht]⟩
  | step _ hn hs _ ih ih' =>
    obtain ⟨n₁, k₁, e₁⟩ := ih
    obtain ⟨n₂, c₂, e₂⟩ := ih'
    refine ⟨max n₁ n₂ + 1, k₁ + c₂, ?_⟩
    have e₂' := exIterC_mono (g := exRunC (max n₁ n₂ + 1) ok _)
      (fun _ _ e => exRunC_mono (by omega) e) (Nat.le_max_right n₁ n₂) e₂
    simp [exIterC, exRunC_mono (by omega : n₁ ≤ max n₁ n₂ + 1) e₁, e₂', exAdd,
      exTagged_false.2 hn, exTagged_false.2 hs]

end Complete

/-! ## The evaluator: soundness, completeness, running backwards -/

section Main
variable {ok : Atom → Bool} {n m : Nat} {P : Prog} {x y : Tree}

theorem exRun_eq_some : exRun n ok P x = some y ↔ ∃ k, exRunC n ok P x = some (y, k) := by
  unfold exRun
  cases exRunC n ok P x with
  | none => simp
  | some p =>
    obtain ⟨y', k⟩ := p
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨k, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- **Soundness**: every result of the evaluator is a run. -/
theorem exRun_sound (h : exRun n ok P x = some y) : Run ok P x y :=
  let ⟨_, e⟩ := exRun_eq_some.1 h
  exRunC_sound e

/-- **Monotone in fuel.** -/
theorem exRun_mono (hnm : n ≤ m) (h : exRun n ok P x = some y) : exRun m ok P x = some y :=
  let ⟨k, e⟩ := exRun_eq_some.1 h
  exRun_eq_some.2 ⟨k, exRunC_mono hnm e⟩

/-- **Completeness**: every run is found with enough fuel, and with any more. -/
theorem exRun_complete (h : Run ok P x y) : ∃ n, ∀ m, n ≤ m → exRun m ok P x = some y :=
  let ⟨n, k, e⟩ := exRunC_complete h
  ⟨n, fun _ hm => exRun_eq_some.2 ⟨k, exRunC_mono hm e⟩⟩

/-- **The evaluator computes `Run`.** -/
theorem run_iff_exRun : Run ok P x y ↔ ∃ n, exRun n ok P x = some y :=
  ⟨fun h => let ⟨n, hn⟩ := exRun_complete h; ⟨n, hn n (Nat.le_refl n)⟩,
   fun ⟨_, h⟩ => exRun_sound h⟩

/-- No output at any fuel exactly when there is no run. -/
theorem exRun_none_iff : (∀ n, exRun n ok P x = none) ↔ ∀ y, ¬ Run ok P x y := by
  constructor
  · intro h y hr
    obtain ⟨n, hn⟩ := exRun_complete hr
    have e := hn n (Nat.le_refl n)
    rw [h n] at e
    cases e
  · intro h n
    cases e : exRun n ok P x with
    | none => rfl
    | some y => exact absurd (exRun_sound e) (h y)

/-- The cost of a run does not depend on the fuel. -/
theorem exCost_unique {k k' : Nat} (h : exCost n ok P x = some k) (h' : exCost m ok P x = some k') :
    k = k' := by
  unfold exCost at h h'
  cases e : exRunC n ok P x with
  | none => rw [e] at h; cases h
  | some p =>
    cases e' : exRunC m ok P x with
    | none => rw [e'] at h'; cases h'
    | some q =>
      rw [e] at h; rw [e'] at h'
      cases exRunC_unique e e'
      exact Option.some.inj (h.symm.trans h')

/-- There is a cost exactly when there is a result. -/
theorem exCost_isSome : (exCost n ok P x).isSome = (exRun n ok P x).isSome := by
  unfold exCost exRun
  cases exRunC n ok P x <;> rfl

/-- **Running backwards, soundly**: in a fragment closed under inverses, a result
of the evaluator on `P.rev` is an input of `P`. -/
theorem exRun_rev_sound (hok : ∀ a, ok a.rev = ok a) (h : exRun n ok P.rev y = some x) :
    Run ok P x y :=
  (run_rev_iff hok).1 (exRun_sound h)

/-- **Running backwards, completely**: every input of `P` is found by the evaluator
on `P.rev`. -/
theorem exRun_rev_complete (hok : ∀ a, ok a.rev = ok a) (h : Run ok P x y) :
    ∃ n, ∀ m, n ≤ m → exRun m ok P.rev y = some x :=
  exRun_complete (run_rev hok h)

/-- **Running backwards, executably**: whatever `P` computes, `P.rev` undoes with
enough fuel. -/
theorem exRun_rev (hok : ∀ a, ok a.rev = ok a) (h : exRun n ok P x = some y) :
    ∃ n', ∀ m, n' ≤ m → exRun m ok P.rev y = some x :=
  exRun_rev_complete hok (exRun_sound h)

/-- The evaluator on `P.rev` and on `P` find the same pairs. -/
theorem exRun_rev_iff (hok : ∀ a, ok a.rev = ok a) :
    (∃ n, exRun n ok P.rev y = some x) ↔ ∃ n, exRun n ok P x = some y := by
  rw [← run_iff_exRun, ← run_iff_exRun, run_rev_iff hok]

end Main

/-! ## Running backwards costs the same -/

/-- `exMid d y`: the state `y` carries neither tag of a loop in direction `d`
(`Mid`, as tests). -/
def exMid (d : Bool) (y : Tree) : Prop :=
  exTagged (endTag d) y = false ∧ exTagged (startTag d) y = false

/-- A chain of loop-body steps with their costs: `x → ⋯ → z`, every state after `x`
and before `z` satisfying `M`, total cost `c`. -/
inductive ExCh (f : Tree → Option (Tree × Nat)) (M : Tree → Prop) :
    Tree → Tree → Nat → Prop where
  | one {x z c} : f x = some (z, c) → ExCh f M x z c
  | cons {x y z i j} : f x = some (y, i) → M y → ExCh f M y z j → ExCh f M x z (i + j)

theorem exIterC_chain {f : Tree → Option (Tree × Nat)} {d : Bool} :
    ∀ {k : Nat} {x z : Tree} {c : Nat}, exIterC f d k x = some (z, c) →
      ExCh f (exMid d) x z c ∧ exTagged (endTag d) z = true
  | 0, _, _, _, h => by simp [exIterC] at h
  | k + 1, x, z, c, h => by
    simp only [exIterC] at h
    split at h
    · rename_i y i e
      split at h
      · rename_i ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.one e, ht⟩
      · rename_i ht
        split at h
        · cases h
        · rename_i hs
          obtain ⟨j, hj, rfl⟩ := exAdd_eq_some.1 h
          obtain ⟨hc, hz⟩ := exIterC_chain hj
          exact ⟨.cons e ⟨by simpa using ht, by simpa using hs⟩ hc, hz⟩
    · cases h

theorem ExCh.iterC {f : Tree → Option (Tree × Nat)} {d : Bool} {x z : Tree} {c : Nat}
    (h : ExCh f (exMid d) x z c) (hz : exTagged (endTag d) z = true) :
    ∃ k, exIterC f d k x = some (z, c) := by
  induction h with
  | one e => exact ⟨1, by simp [exIterC, e, hz]⟩
  | cons e hy _ ih =>
    obtain ⟨k, hk⟩ := ih hz
    exact ⟨k + 1, by simp [exIterC, e, hy.1, hy.2, hk, exAdd]⟩

theorem ExCh.mono {f g : Tree → Option (Tree × Nat)} {M M' : Tree → Prop}
    (hfg : ∀ u p, f u = some p → g u = some p) (hM : ∀ y, M y → M' y) {x z : Tree} {c : Nat}
    (h : ExCh f M x z c) : ExCh g M' x z c := by
  induction h with
  | one e => exact .one (hfg _ _ e)
  | cons e hy _ ih => exact .cons (hfg _ _ e) (hM _ hy) ih

theorem ExCh.snoc {g : Tree → Option (Tree × Nat)} {M : Tree → Prop} {z y x : Tree} {j i : Nat}
    (h : ExCh g M z y j) (hy : M y) (e : g y = some (x, i)) : ExCh g M z x (j + i) := by
  induction h with
  | one e' => exact .cons e' hy (.one e)
  | cons e' hw _ ih => rw [Nat.add_assoc]; exact .cons e' hw (ih hy e)

/-- **A chain read backwards**, costs included: if each step of `f` is undone by `G N`
for large enough `N`, with the same cost, the whole chain is undone by some `G N`. -/
theorem ExCh.reverse {f : Tree → Option (Tree × Nat)} {G : Nat → Tree → Option (Tree × Nat)}
    {M : Tree → Prop}
    (hG : ∀ {N N' : Nat} {u : Tree} {p : Tree × Nat}, N ≤ N' →
      G N u = some p → G N' u = some p)
    (hfg : ∀ {u v : Tree} {i : Nat}, f u = some (v, i) → ∃ N, G N v = some (u, i))
    {x z : Tree} {c : Nat} (h : ExCh f M x z c) : ∃ N, ExCh (G N) M z x c := by
  induction h with
  | one e =>
    obtain ⟨N, hN⟩ := hfg e
    exact ⟨N, .one hN⟩
  | cons e hy _ ih =>
    obtain ⟨N₁, h₁⟩ := ih
    obtain ⟨N₂, h₂⟩ := hfg e
    refine ⟨max N₁ N₂, ?_⟩
    rw [Nat.add_comm]
    exact (h₁.mono (fun _ _ => hG (Nat.le_max_left _ _)) fun _ h => h).snoc hy
      (hG (Nat.le_max_right _ _) h₂)

theorem exMid_not {d : Bool} {y : Tree} (h : exMid d y) : exMid (!d) y := by
  rw [exMid, startTag_not, endTag_not]
  exact ⟨h.2, h.1⟩

section RevCost
variable {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a)
include hok

/-- **Running backwards costs the same**: in a fragment closed under inverses, if
`P` maps `x` to `y` executing `k` atoms, then `P.rev` maps `y` back to `x` executing
exactly `k` atoms. -/
theorem exRunC_rev : ∀ {n : Nat} {P : Prog} {x y : Tree} {k : Nat},
    exRunC n ok P x = some (y, k) → ∃ N, exRunC N ok P.rev y = some (x, k)
  | 0, _, _, _, _, h => by simp [exRunC] at h
  | n + 1, .atom a, x, y, k, h => by
    simp only [exRunC] at h
    split at h
    · rename_i ha
      have ha' : ok a.rev = true := (hok a).trans ha
      unfold exAtomC at h
      split at h <;> try simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      iterate 7
        · obtain ⟨rfl, rfl⟩ := h
          exact ⟨1, by simp_all [exRunC, Prog.rev, Atom.rev, exAtomC]⟩
      · rename_i c x
        split at h
        · rename_i Q hQ
          split at h
          · rename_i hA
            obtain ⟨j, hj, rfl⟩ := exAdd_eq_some.1 h
            cases e : exRunC n ok Q x with
            | none => rw [e] at hj; cases hj
            | some p =>
              obtain ⟨y', j'⟩ := p
              rw [e] at hj
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hj
              obtain ⟨N, hN⟩ := exRunC_rev e
              have hA' : Q.rev.allowed ok = true := (allowed_rev hok Q).trans hA
              refine ⟨N + 1, ?_⟩
              simp only [exRunC, Prog.rev, Atom.rev, ha, ↓reduceIte, exAtomC, decode_code, hA',
                hN, Prog.rev_rev, code_decode hQ]
              rfl
          · cases h
        · cases h
    · cases h
  | n + 1, .seq a b, x, z, k, h => by
    simp only [exRunC] at h
    split at h
    · rename_i y i e
      obtain ⟨j, hj, rfl⟩ := exAdd_eq_some.1 h
      obtain ⟨N₁, h₁⟩ := exRunC_rev hj
      obtain ⟨N₂, h₂⟩ := exRunC_rev e
      refine ⟨max N₁ N₂ + 1, ?_⟩
      simp [exRunC, Prog.rev, exRunC_mono (Nat.le_max_left _ _) h₁,
        exRunC_mono (Nat.le_max_right _ _) h₂, exAdd, Nat.add_comm]
    · cases h
  | n + 1, .tri a b c, x, y, k, h => by
    simp only [exRunC] at h
    split at h
    · rename_i t r
      cases e : exRunC n ok (exBranch a b c t) (fork t r) with
      | none => simp [e, exTriOut] at h
      | some p =>
        obtain ⟨y', k'⟩ := p
        obtain ⟨N, hN⟩ := exRunC_rev e
        rw [e] at h
        rcases y' with _ | _ | ⟨l, r'⟩
        · simp [exTriOut] at h
        · simp [exTriOut] at h
        · simp only [exTriOut] at h
          refine ⟨N + 1, ?_⟩
          rcases t with _ | t | ⟨t₁, t₂⟩ <;> rcases l with _ | l | ⟨l₁, l₂⟩ <;>
            simp only [exSameHead, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
              Bool.false_eq_true, ite_false, ite_true] at h <;>
            obtain ⟨rfl, rfl⟩ := h <;>
            simp_all [exRunC, Prog.rev, exBranch, exTriOut, exSameHead]
    · cases h
  | n + 1, .on a b, x, y, k, h => by
    simp only [exRunC] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨1, rfl⟩
    · rename_i u
      cases e : exRunC n ok a u with
      | none => simp [e] at h
      | some p =>
        obtain ⟨u', i⟩ := p
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨N, hN⟩ := exRunC_rev e
        exact ⟨N + 1, by simp [exRunC, Prog.rev, hN]⟩
    · rename_i u v
      cases e1 : exRunC n ok a u with
      | none => simp [e1, exOnF] at h
      | some p =>
        cases e2 : exRunC n ok b v with
        | none => simp [e1, e2, exOnF] at h
        | some q =>
          obtain ⟨u', i⟩ := p
          obtain ⟨v', j⟩ := q
          simp only [e1, e2, exOnF, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨N₁, h₁⟩ := exRunC_rev e1
          obtain ⟨N₂, h₂⟩ := exRunC_rev e2
          refine ⟨max N₁ N₂ + 1, ?_⟩
          simp [exRunC, Prog.rev, exRunC_mono (Nat.le_max_left _ _) h₁,
            exRunC_mono (Nat.le_max_right _ _) h₂, exOnF]
  | n + 1, .loop d a, x, z, k, h => by
    simp only [exRunC] at h
    split at h
    · rename_i hx
      obtain ⟨hc, hz⟩ := exIterC_chain h
      obtain ⟨N, hN⟩ := hc.reverse (G := fun N => exRunC N ok a.rev)
        (fun hle e => exRunC_mono hle e) (fun e => exRunC_rev e)
      have hx' : exTagged (endTag (!d)) x = true := by rw [endTag_not]; exact hx
      obtain ⟨K, hK⟩ := (hN.mono (fun _ _ e => e) fun _ => exMid_not).iterC hx'
      refine ⟨max N K + 1, ?_⟩
      have hz' : exTagged (startTag (!d)) z = true := by rw [startTag_not]; exact hz
      simp only [exRunC, Prog.rev, hz', ↓reduceIte]
      exact exIterC_mono (fun _ _ e => exRunC_mono (Nat.le_max_left N K) e)
        (Nat.le_max_right N K) hK
    · cases h

/-- **Running backwards costs the same**, for the evaluator's cost. -/
theorem exCost_rev {n : Nat} {P : Prog} {x y : Tree} {k : Nat}
    (h : exRun n ok P x = some y) (hk : exCost n ok P x = some k) :
    ∃ N, ∀ m, N ≤ m → exRun m ok P.rev y = some x ∧ exCost m ok P.rev y = some k := by
  unfold exRun at h
  unfold exCost at hk
  cases e : exRunC n ok P x with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨y', k'⟩ := p
    rw [e] at h hk
    simp only [Option.map_some, Option.some.injEq] at h hk
    subst h hk
    obtain ⟨N, hN⟩ := exRunC_rev hok e
    exact ⟨N, fun m hm => by simp [exRun, exCost, exRunC_mono hm hN]⟩

end RevCost

/-! ## One-atom calculi -/

/-- **The evaluator for a one-atom calculus**, with cost (the number of steps of the
atom). `g` and `gi` compute the atom and its inverse. -/
def exOneRunC (g gi : Tree → Option Tree) : Nat → OneProg → Tree → Option (Tree × Nat)
  | 0, _, _ => none
  | _ + 1, .gen, x => (g x).map fun y => (y, 1)
  | _ + 1, .genInv, x => (gi x).map fun y => (y, 1)
  | n + 1, .seq a b, x =>
      match exOneRunC g gi n a x with
      | some (y, i) => exAdd i (exOneRunC g gi n b y)
      | none => none
  | n + 1, .tri a b c, x =>
      match x with
      | fork t r => exTriOut t (exOneRunC g gi n (exBranch a b c t) (fork t r))
      | _ => none
  | n + 1, .on a b, x =>
      match x with
      | leaf => some (leaf, 0)
      | stem u => (exOneRunC g gi n a u).map fun p => (stem p.1, p.2)
      | fork u v => exOnF (exOneRunC g gi n a u) (exOneRunC g gi n b v)
  | n + 1, .loop d a, x =>
      if exTagged (startTag d) x then exIterC (exOneRunC g gi n a) d n x else none

section One
variable {G : Tree → Tree → Prop} {g gi : Tree → Option Tree}
  (hg : ∀ x y, g x = some y ↔ G x y) (hgi : ∀ x y, gi x = some y ↔ G y x)
include hg hgi

theorem exOneRunC_sound : ∀ {n : Nat} {P : OneProg} {x y : Tree} {k : Nat},
    exOneRunC g gi n P x = some (y, k) → OneRun G P x y
  | 0, _, _, _, _, h => by simp [exOneRunC] at h
  | n + 1, .gen, x, y, k, h => by
    simp only [exOneRunC] at h
    cases e : g x with
    | none => rw [e] at h; cases h
    | some y' =>
      rw [e] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .gen ((hg _ _).1 e)
  | n + 1, .genInv, x, y, k, h => by
    simp only [exOneRunC] at h
    cases e : gi x with
    | none => rw [e] at h; cases h
    | some y' =>
      rw [e] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .genInv ((hgi _ _).1 e)
  | n + 1, .seq a b, x, z, k, h => by
    simp only [exOneRunC] at h
    split at h
    · rename_i y i e
      obtain ⟨j, hj, -⟩ := exAdd_eq_some.1 h
      exact .seq (exOneRunC_sound e) (exOneRunC_sound hj)
    · cases h
  | n + 1, .tri a b c, x, y, k, h => by
    simp only [exOneRunC] at h
    split at h
    · rename_i t r
      cases e : exOneRunC g gi n (exBranch a b c t) (fork t r) with
      | none => simp [e, exTriOut] at h
      | some p =>
        obtain ⟨y', k'⟩ := p
        have hr := exOneRunC_sound e
        rw [e] at h
        rcases y' with _ | _ | ⟨l, r'⟩
        · simp [exTriOut] at h
        · simp [exTriOut] at h
        · simp only [exTriOut] at h
          rcases t with _ | t | ⟨t₁, t₂⟩ <;> rcases l with _ | l | ⟨l₁, l₂⟩ <;>
            simp only [exSameHead, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
              Bool.false_eq_true, ite_false, ite_true] at h <;>
            obtain ⟨rfl, -⟩ := h
          · exact .triL hr
          · exact .triS hr
          · exact .triF hr
    · cases h
  | n + 1, .on a b, x, y, k, h => by
    simp only [exOneRunC] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .onL
    · rename_i u
      cases e : exOneRunC g gi n a u with
      | none => simp [e] at h
      | some p =>
        obtain ⟨u', i⟩ := p
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .onS (exOneRunC_sound e)
    · rename_i u v
      cases e1 : exOneRunC g gi n a u with
      | none => simp [e1, exOnF] at h
      | some p =>
        cases e2 : exOneRunC g gi n b v with
        | none => simp [e1, e2, exOnF] at h
        | some q =>
          obtain ⟨u', i⟩ := p
          obtain ⟨v', j⟩ := q
          simp only [e1, e2, exOnF, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .onF (exOneRunC_sound e1) (exOneRunC_sound e2)
  | n + 1, .loop d a, x, z, k, h => by
    simp only [exOneRunC] at h
    split at h
    · rename_i hx
      exact .loop (exTagged_iff.1 hx)
        (exOneIterC_sound (fun _ _ _ e => exOneRunC_sound e) n x z k h)
    · cases h
where
  exOneIterC_sound {f : Tree → Option (Tree × Nat)} {d : Bool} {a : OneProg}
      (hf : ∀ x y k, f x = some (y, k) → OneRun G a x y) :
      ∀ (k : Nat) (x z : Tree) (c : Nat), exIterC f d k x = some (z, c) → OneIter G d a x z
    | 0, x, z, c, h => by simp [exIterC] at h
    | k + 1, x, z, c, h => by
      simp only [exIterC] at h
      split at h
      · rename_i y i e
        have hy := hf _ _ _ e
        split at h
        · rename_i ht
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .done hy (exTagged_iff.1 ht)
        · rename_i ht
          split at h
          · cases h
          · rename_i hs
            obtain ⟨j, hj, -⟩ := exAdd_eq_some.1 h
            exact .step hy (fun h' => ht (exTagged_iff.2 h')) (fun h' => hs (exTagged_iff.2 h'))
              (exOneIterC_sound hf k y z j hj)
      · cases h

end One

section OneMono
variable {g gi : Tree → Option Tree}

theorem exOneRunC_succ : ∀ {n : Nat} {P : OneProg} {x : Tree} {p : Tree × Nat},
    exOneRunC g gi n P x = some p → exOneRunC g gi (n + 1) P x = some p
  | 0, _, _, _, h => by simp [exOneRunC] at h
  | n + 1, .gen, x, p, h => h
  | n + 1, .genInv, x, p, h => h
  | n + 1, .seq a b, x, p, h => by
    simp only [exOneRunC] at h ⊢
    cases e : exOneRunC g gi n a x with
    | none => rw [e] at h; cases h
    | some q =>
      obtain ⟨y, i⟩ := q
      rw [e] at h
      rw [exOneRunC_succ e]
      simp only at h ⊢
      exact exMono_of_none (exAdd i) rfl (fun _ e' => exOneRunC_succ e') h
  | n + 1, .tri a b c, x, p, h => by
    simp only [exOneRunC] at h ⊢
    split at h
    · exact exMono_of_none (exTriOut _) rfl (fun _ e => exOneRunC_succ e) h
    · cases h
  | n + 1, .on a b, x, p, h => by
    simp only [exOneRunC] at h ⊢
    split at h
    · exact h
    · exact exMono_of_none (Option.map _) rfl (fun _ e => exOneRunC_succ e) h
    · rename_i u v
      cases e1 : exOneRunC g gi n a u with
      | none => rw [e1] at h; cases h
      | some q =>
        rw [e1] at h
        rw [exOneRunC_succ e1]
        exact exMono_of_none (exOnF (some q)) (exOnF_none_right _)
          (fun _ e => exOneRunC_succ e) h
  | n + 1, .loop d a, x, p, h => by
    simp only [exOneRunC] at h ⊢
    split at h
    · rename_i hx
      simp only [hx, ↓reduceIte]
      exact exIterC_mono (fun _ _ e => exOneRunC_succ e) (Nat.le_succ n) h
    · cases h

theorem exOneRunC_mono {n m : Nat} (hnm : n ≤ m) {P : OneProg} {x : Tree} {p : Tree × Nat}
    (h : exOneRunC g gi n P x = some p) : exOneRunC g gi m P x = some p := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact exOneRunC_succ ih

end OneMono

section OneComplete
variable {G : Tree → Tree → Prop} {g gi : Tree → Option Tree}
  (hg : ∀ x y, g x = some y ↔ G x y) (hgi : ∀ x y, gi x = some y ↔ G y x)
include hg hgi

theorem exOneRunC_complete {P : OneProg} {x y : Tree} (h : OneRun G P x y) :
    ∃ n k, exOneRunC g gi n P x = some (y, k) := by
  induction h using OneRun.rec
    (motive_2 := fun d a x z _ => ∃ n c, exIterC (exOneRunC g gi n a) d n x = some (z, c)) with
  | gen h => exact ⟨1, 1, by simp [exOneRunC, (hg _ _).2 h]⟩
  | genInv h => exact ⟨1, 1, by simp [exOneRunC, (hgi _ _).2 h]⟩
  | seq _ _ ih ih' =>
    obtain ⟨n₁, k₁, e₁⟩ := ih
    obtain ⟨n₂, k₂, e₂⟩ := ih'
    refine ⟨max n₁ n₂ + 1, k₁ + k₂, ?_⟩
    simp [exOneRunC, exOneRunC_mono (Nat.le_max_left _ _) e₁,
      exOneRunC_mono (Nat.le_max_right _ _) e₂, exAdd]
  | triL _ ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exOneRunC, exBranch, e, exTriOut, exSameHead]⟩
  | triS _ ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exOneRunC, exBranch, e, exTriOut, exSameHead]⟩
  | triF _ ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exOneRunC, exBranch, e, exTriOut, exSameHead]⟩
  | onL => exact ⟨1, 0, rfl⟩
  | onS _ ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exOneRunC, e]⟩
  | onF _ _ ih ih' =>
    obtain ⟨n₁, k₁, e₁⟩ := ih
    obtain ⟨n₂, k₂, e₂⟩ := ih'
    refine ⟨max n₁ n₂ + 1, k₁ + k₂, ?_⟩
    simp [exOneRunC, exOneRunC_mono (Nat.le_max_left _ _) e₁,
      exOneRunC_mono (Nat.le_max_right _ _) e₂, exOnF]
  | loop hx _ ih =>
    obtain ⟨n, c, e⟩ := ih
    exact ⟨n + 1, c, by simp [exOneRunC, exTagged_iff.2 hx, e]⟩
  | done _ ht ih =>
    obtain ⟨n, k, e⟩ := ih
    exact ⟨n + 1, k, by simp [exIterC, exOneRunC_succ e, exTagged_iff.2 ht]⟩
  | step _ hn hs _ ih ih' =>
    obtain ⟨n₁, k₁, e₁⟩ := ih
    obtain ⟨n₂, c₂, e₂⟩ := ih'
    refine ⟨max n₁ n₂ + 1, k₁ + c₂, ?_⟩
    have e₂' := exIterC_mono (g := exOneRunC g gi (max n₁ n₂ + 1) _)
      (fun _ _ e => exOneRunC_mono (by omega) e) (Nat.le_max_right n₁ n₂) e₂
    simp [exIterC, exOneRunC_mono (by omega : n₁ ≤ max n₁ n₂ + 1) e₁, e₂', exAdd,
      exTagged_false.2 hn, exTagged_false.2 hs]

/-- **The one-atom evaluator computes `OneRun`**: soundness and completeness, with
monotonicity in fuel. -/
theorem oneRun_iff_exOneRunC {P : OneProg} {x y : Tree} :
    OneRun G P x y ↔ ∃ n k, exOneRunC g gi n P x = some (y, k) :=
  ⟨exOneRunC_complete hg hgi, fun ⟨_, _, e⟩ => exOneRunC_sound hg hgi e⟩

end OneComplete

/-! ### The seven-rule atom and the atom of `RevBasis` -/

/-- The inverse of a step `s` with a left inverse `li`: `li`, checked against `s`. -/
def exBwdOf (s : Tree → Tree) (li : Tree → Option Tree) (y : Tree) : Option Tree :=
  match li y with
  | some x => if s x = y then some x else none
  | none => none

theorem exBwdOf_iff {s : Tree → Tree} {li : Tree → Option Tree}
    (hli : ∀ x, li (s x) = some x) (y x : Tree) : exBwdOf s li y = some x ↔ s x = y := by
  constructor
  · intro h
    unfold exBwdOf at h
    split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
  · rintro rfl
    simp [exBwdOf, hli]

/-- The seven-rule atom of `RevAtom2`, forwards. -/
def exAt2Fwd (x : Tree) : Option Tree := some (at2Step x)

/-- The seven-rule atom, backwards. -/
def exAt2Bwd : Tree → Option Tree := exBwdOf at2Step fun y => some (at2StepInv y)

theorem exAt2Fwd_iff (x y : Tree) : exAt2Fwd x = some y ↔ at2G x y := by
  simp [exAt2Fwd, at2G]

theorem exAt2Bwd_iff (x y : Tree) : exAt2Bwd x = some y ↔ at2G y x :=
  exBwdOf_iff (fun x => by rw [at2StepInv_step]) x y

/-- **The evaluator for the seven-rule atom**, with cost: the number of steps of `g`
and `g⁻¹`. -/
def exAt2RunC (n : Nat) (P : OneProg) (x : Tree) : Option (Tree × Nat) :=
  exOneRunC exAt2Fwd exAt2Bwd n P x

/-- The output of `exAt2RunC`. -/
def exAt2Run (n : Nat) (P : OneProg) (x : Tree) : Option Tree :=
  (exAt2RunC n P x).map Prod.fst

/-- The cost of `exAt2RunC`: steps of the seven-rule atom and its inverse. -/
def exAt2Cost (n : Nat) (P : OneProg) (x : Tree) : Option Nat :=
  (exAt2RunC n P x).map Prod.snd

/-- The atom of `RevBasis`, backwards. -/
def exBasisBwd : Tree → Option Tree := exBwdOf basisStep basisStepInv

/-- The atom of `RevBasis`, forwards, computes its graph. -/
theorem exBasisFwd_iff (x y : Tree) : (some (basisStep x)) = some y ↔ basisG x y := by
  simp [basisG]

theorem exBasisBwd_iff (x y : Tree) : exBasisBwd x = some y ↔ basisG y x :=
  exBwdOf_iff basisStepInv_basisStep x y

/-- The evaluator for the atom of `RevBasis`, with cost. -/
def exBasisRunC (n : Nat) (P : OneProg) (x : Tree) : Option (Tree × Nat) :=
  exOneRunC (fun x => some (basisStep x)) exBasisBwd n P x

theorem exAt2Run_eq_some {n : Nat} {P : OneProg} {x y : Tree} :
    exAt2Run n P x = some y ↔ ∃ k, exAt2RunC n P x = some (y, k) := by
  unfold exAt2Run
  cases exAt2RunC n P x with
  | none => simp
  | some p =>
    obtain ⟨y', k⟩ := p
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨k, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- **Soundness for the seven-rule atom.** -/
theorem exAt2Run_sound {n : Nat} {P : OneProg} {x y : Tree} (h : exAt2Run n P x = some y) :
    OneRun at2G P x y :=
  let ⟨_, e⟩ := exAt2Run_eq_some.1 h
  exOneRunC_sound exAt2Fwd_iff exAt2Bwd_iff e

/-- **Completeness for the seven-rule atom**, monotone in fuel. -/
theorem exAt2Run_complete {P : OneProg} {x y : Tree} (h : OneRun at2G P x y) :
    ∃ n, ∀ m, n ≤ m → exAt2Run m P x = some y :=
  let ⟨n, k, e⟩ := exOneRunC_complete exAt2Fwd_iff exAt2Bwd_iff h
  ⟨n, fun _ hm => exAt2Run_eq_some.2 ⟨k, exOneRunC_mono hm e⟩⟩

/-- **The compiled program runs the source program**: for an eval-free `P`, the
seven-rule evaluator on `at2Compile P` is sound and complete for `Run ok P`. -/
theorem exAt2Run_compile_sound {ok : Atom → Bool} [SimOk ok] {P : Prog}
    (hP : P.allowed okNoEval = true) {n : Nat} {x y : Tree}
    (h : exAt2Run n (at2Compile P) x = some y) : Run ok P x y :=
  (at2_compile_iff P hP x y).1 (exAt2Run_sound h)

theorem exAt2Run_compile_complete {ok : Atom → Bool} [SimOk ok] {P : Prog}
    (hP : P.allowed okNoEval = true) {x y : Tree} (h : Run ok P x y) :
    ∃ n, ∀ m, n ≤ m → exAt2Run m (at2Compile P) x = some y :=
  exAt2Run_complete ((at2_compile_iff P hP x y).2 h)

/-! ## The cost of compiling to one atom -/

/-- The number of `gen` and `genInv` occurrences in a one-atom program. -/
def exOneAtoms : OneProg → Nat
  | .gen | .genInv => 1
  | .seq a b | .on a b => exOneAtoms a + exOneAtoms b
  | .tri a b c => exOneAtoms a + exOneAtoms b + exOneAtoms c
  | .loop _ a => exOneAtoms a

theorem exTriOut_eq_some {t : Tree} {o : Option (Tree × Nat)} {p : Tree × Nat}
    (h : exTriOut t o = some p) : o = some p := by
  unfold exTriOut at h
  split at h
  · split at h
    · exact h
    · cases h
  · cases h

theorem exTriOut_recost {t y : Tree} {k : Nat} (h : exTriOut t (some (y, k)) = some (y, k))
    (j : Nat) : exTriOut t (some (y, j)) = some (y, j) := by
  rcases y with _ | _ | ⟨l, r⟩
  · simp [exTriOut] at h
  · simp [exTriOut] at h
  · cases hs : exSameHead t l
    · simp [exTriOut, hs] at h
    · simp [exTriOut, hs]

theorem exBranch_loopFree {a b c : OneProg} (h : (OneProg.tri a b c).loopFree = true) (t : Tree) :
    (exBranch a b c t).loopFree = true := by
  simp only [OneProg.loopFree, Bool.and_eq_true] at h
  cases t
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem exBranch_oneAtoms_le (a b c : OneProg) (t : Tree) :
    exOneAtoms (exBranch a b c t) ≤ exOneAtoms (.tri a b c) := by
  cases t <;> simp only [exBranch, exOneAtoms] <;> omega

/-- **A loop-free one-atom program executes each atom occurrence at most once.** -/
theorem exOneRunC_cost_le {g gi : Tree → Option Tree} :
    ∀ {n : Nat} {P : OneProg} {x y : Tree} {k : Nat}, P.loopFree = true →
      exOneRunC g gi n P x = some (y, k) → k ≤ exOneAtoms P
  | 0, _, _, _, _, _, h => by simp [exOneRunC] at h
  | n + 1, .gen, x, y, k, _, h => by
    simp only [exOneRunC] at h
    cases e : g x with
    | none => rw [e] at h; cases h
    | some _ =>
      rw [e] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      simp [exOneAtoms, ← h.2]
  | n + 1, .genInv, x, y, k, _, h => by
    simp only [exOneRunC] at h
    cases e : gi x with
    | none => rw [e] at h; cases h
    | some _ =>
      rw [e] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      simp [exOneAtoms, ← h.2]
  | n + 1, .seq a b, x, z, k, hl, h => by
    simp only [OneProg.loopFree, Bool.and_eq_true] at hl
    simp only [exOneRunC] at h
    split at h
    · rename_i y i e
      obtain ⟨j, hj, rfl⟩ := exAdd_eq_some.1 h
      have h₁ := exOneRunC_cost_le hl.1 e
      have h₂ := exOneRunC_cost_le hl.2 hj
      simp only [exOneAtoms]
      omega
    · cases h
  | n + 1, .tri a b c, x, y, k, hl, h => by
    simp only [exOneRunC] at h
    split at h
    · rename_i t r
      exact Nat.le_trans (exOneRunC_cost_le (exBranch_loopFree hl t) (exTriOut_eq_some h))
        (exBranch_oneAtoms_le a b c t)
    · cases h
  | n + 1, .on a b, x, y, k, hl, h => by
    simp only [OneProg.loopFree, Bool.and_eq_true] at hl
    simp only [exOneRunC] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact Nat.zero_le _
    · rename_i u
      cases e : exOneRunC g gi n a u with
      | none => simp [e] at h
      | some p =>
        obtain ⟨u', i⟩ := p
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        have := exOneRunC_cost_le hl.1 e
        simp only [exOneAtoms]
        omega
    · rename_i u v
      cases e1 : exOneRunC g gi n a u with
      | none => simp [e1, exOnF] at h
      | some p =>
        cases e2 : exOneRunC g gi n b v with
        | none => simp [e1, e2, exOnF] at h
        | some q =>
          obtain ⟨u', i⟩ := p
          obtain ⟨v', j⟩ := q
          simp only [e1, e2, exOnF, Option.some.injEq, Prod.mk.injEq] at h
          have := exOneRunC_cost_le hl.1 e1
          have := exOneRunC_cost_le hl.2 e2
          simp only [exOneAtoms]
          omega
  | n + 1, .loop d a, x, z, k, hl, h => by simp [OneProg.loopFree] at hl

/-- A non-eval atom costs `1`. -/
theorem exAtomC_cost {ok : Atom → Bool} {r : Prog → Tree → Option (Tree × Nat)} {a : Atom}
    (ha : a ≠ .eval) {x y : Tree} {k : Nat} (h : exAtomC ok r a x = some (y, k)) : k = 1 := by
  unfold exAtomC at h
  split at h <;>
    first
    | exact absurd rfl ha
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm)
    | cases h

/-- A chain of one evaluator, simulated step by step by another at most `C` times as
costly. -/
theorem ExCh.map {f : Tree → Option (Tree × Nat)} {G : Nat → Tree → Option (Tree × Nat)}
    {M : Tree → Prop} {C : Nat}
    (hG : ∀ {N N' : Nat} {u : Tree} {p : Tree × Nat}, N ≤ N' →
      G N u = some p → G N' u = some p)
    (hfg : ∀ {u v : Tree} {i : Nat}, f u = some (v, i) →
      ∃ N j, G N u = some (v, j) ∧ j ≤ C * i)
    {x z : Tree} {c : Nat} (h : ExCh f M x z c) : ∃ N j, ExCh (G N) M x z j ∧ j ≤ C * c := by
  induction h with
  | one e =>
    obtain ⟨N, j, hN, hj⟩ := hfg e
    exact ⟨N, j, .one hN, hj⟩
  | cons e hy _ ih =>
    obtain ⟨N₁, j₁, h₁, hj₁⟩ := ih
    obtain ⟨N₂, j₂, h₂, hj₂⟩ := hfg e
    refine ⟨max N₁ N₂, j₂ + j₁, .cons (hG (Nat.le_max_right _ _) h₂) hy
      (h₁.mono (fun _ _ => hG (Nat.le_max_left _ _)) fun _ h => h), ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add hj₂ hj₁

/-- A compiler into a one-atom calculus: atoms by `A`, constructors to constructors. -/
def exCompile (A : Atom → OneProg) : Prog → OneProg
  | .atom a => A a
  | .seq a b => .seq (exCompile A a) (exCompile A b)
  | .tri a b c => .tri (exCompile A a) (exCompile A b) (exCompile A c)
  | .on a b => .on (exCompile A a) (exCompile A b)
  | .loop d a => .loop d (exCompile A a)

theorem at2Compile_eq (P : Prog) : at2Compile P = exCompile at2Atom P := by
  induction P with
  | atom a => rfl
  | seq a b iha ihb => simp [at2Compile, exCompile, iha, ihb]
  | tri a b c iha ihb ihc => simp [at2Compile, exCompile, iha, ihb, ihc]
  | on a b iha ihb => simp [at2Compile, exCompile, iha, ihb]
  | loop d a ih => simp [at2Compile, exCompile, ih]

theorem oneCompile_eq (P : Prog) : oneCompile P = exCompile oneAtom P := by
  induction P with
  | atom a => rfl
  | seq a b iha ihb => simp [oneCompile, exCompile, iha, ihb]
  | tri a b c iha ihb ihc => simp [oneCompile, exCompile, iha, ihb, ihc]
  | on a b iha ihb => simp [oneCompile, exCompile, iha, ihb]
  | loop d a ih => simp [oneCompile, exCompile, ih]

theorem exBranch_compile (A : Atom → OneProg) (a b c : Prog) (t : Tree) :
    exBranch (exCompile A a) (exCompile A b) (exCompile A c) t =
      exCompile A (exBranch a b c t) := by
  cases t <;> rfl

section CompileCost
variable {G : Tree → Tree → Prop} {g gi : Tree → Option Tree}
  (hg : ∀ x y, g x = some y ↔ G x y) (hgi : ∀ x y, gi x = some y ↔ G y x)
  {A : Atom → OneProg}
  (hA : ∀ a, a ≠ .eval → ∀ x y, OneRun G (A a) x y ↔ Run okNoEval (.atom a) x y)
  (hAl : ∀ a, (A a).loopFree = true) {C : Nat} (hC : ∀ a, exOneAtoms (A a) ≤ C)
include hg hgi hA hAl hC

/-- **Compiling to one atom costs at most a constant factor**: if every atom program
`A a` is loop-free with at most `C` atom occurrences, an eval-free run of cost `k` is
simulated by the compiled program with at most `C * k` steps of the one atom. -/
theorem exCompile_cost : ∀ {n : Nat} {P : Prog} {x y : Tree} {k : Nat},
    P.allowed okNoEval = true → exRunC n okNoEval P x = some (y, k) →
      ∃ N j, exOneRunC g gi N (exCompile A P) x = some (y, j) ∧ j ≤ C * k
  | 0, _, _, _, _, _, h => by simp [exRunC] at h
  | n + 1, .atom a, x, y, k, hP, h => by
    have ha : a ≠ .eval := by rintro rfl; simp [Prog.allowed, okNoEval] at hP
    have hr : Run okNoEval (.atom a) x y := exRunC_sound h
    have hk : k = 1 := by
      simp only [exRunC] at h
      split at h
      · exact exAtomC_cost ha h
      · cases h
    obtain ⟨N, j, e⟩ := exOneRunC_complete hg hgi ((hA a ha x y).2 hr)
    refine ⟨N, j, e, ?_⟩
    have h₁ := exOneRunC_cost_le (hAl a) e
    have h₂ := hC a
    subst hk
    omega
  | n + 1, .seq a b, x, z, k, hP, h => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP
    simp only [exRunC] at h
    split at h
    · rename_i y i e
      obtain ⟨j, hj, rfl⟩ := exAdd_eq_some.1 h
      obtain ⟨N₁, j₁, e₁, hj₁⟩ := exCompile_cost hP.1 e
      obtain ⟨N₂, j₂, e₂, hj₂⟩ := exCompile_cost hP.2 hj
      refine ⟨max N₁ N₂ + 1, j₁ + j₂, ?_, ?_⟩
      · simp [exOneRunC, exCompile, exOneRunC_mono (Nat.le_max_left _ _) e₁,
          exOneRunC_mono (Nat.le_max_right _ _) e₂, exAdd]
      · rw [Nat.mul_add]; exact Nat.add_le_add hj₁ hj₂
    · cases h
  | n + 1, .tri a b c, x, y, k, hP, h => by
    simp only [exRunC] at h
    split at h
    · rename_i t r
      have hB : (exBranch a b c t).allowed okNoEval = true := by
        simp only [Prog.allowed, Bool.and_eq_true] at hP
        cases t
        · exact hP.1.1
        · exact hP.1.2
        · exact hP.2
      have e := exTriOut_eq_some h
      obtain ⟨N, j, eN, hj⟩ := exCompile_cost hB e
      refine ⟨N + 1, j, ?_, hj⟩
      rw [e] at h
      have hy := exTriOut_recost h j
      simp only [exOneRunC, exCompile, exBranch_compile, eN]
      exact hy
    · cases h
  | n + 1, .on a b, x, y, k, hP, h => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP
    simp only [exRunC] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨1, 0, rfl, Nat.zero_le _⟩
    · rename_i u
      cases e : exRunC n okNoEval a u with
      | none => simp [e] at h
      | some p =>
        obtain ⟨u', i⟩ := p
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨N, j, eN, hj⟩ := exCompile_cost hP.1 e
        exact ⟨N + 1, j, by simp [exOneRunC, exCompile, eN], hj⟩
    · rename_i u v
      cases e1 : exRunC n okNoEval a u with
      | none => simp [e1, exOnF] at h
      | some p =>
        cases e2 : exRunC n okNoEval b v with
        | none => simp [e1, e2, exOnF] at h
        | some q =>
          obtain ⟨u', i⟩ := p
          obtain ⟨v', j⟩ := q
          simp only [e1, e2, exOnF, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨N₁, j₁, e₁, hj₁⟩ := exCompile_cost hP.1 e1
          obtain ⟨N₂, j₂, e₂, hj₂⟩ := exCompile_cost hP.2 e2
          refine ⟨max N₁ N₂ + 1, j₁ + j₂, ?_, ?_⟩
          · simp [exOneRunC, exCompile, exOneRunC_mono (Nat.le_max_left _ _) e₁,
              exOneRunC_mono (Nat.le_max_right _ _) e₂, exOnF]
          · rw [Nat.mul_add]; exact Nat.add_le_add hj₁ hj₂
  | n + 1, .loop d a, x, z, k, hP, h => by
    simp only [Prog.allowed] at hP
    simp only [exRunC] at h
    split at h
    · rename_i hx
      obtain ⟨hc, hz⟩ := exIterC_chain h
      obtain ⟨N, j, hN, hj⟩ := hc.map (G := fun N => exOneRunC g gi N (exCompile A a)) (C := C)
        (fun hle e => exOneRunC_mono hle e) (fun e => exCompile_cost hP e)
      obtain ⟨K, hK⟩ := hN.iterC hz
      refine ⟨max N K + 1, j, ?_, hj⟩
      simp only [exOneRunC, exCompile, hx, ↓reduceIte]
      exact exIterC_mono (fun _ _ e => exOneRunC_mono (Nat.le_max_left N K) e)
        (Nat.le_max_right N K) hK
    · cases h

end CompileCost

theorem exAt2Atom_loopFree (a : Atom) : (at2Atom a).loopFree = true := by cases a <;> rfl

theorem exAt2Atom_atoms (a : Atom) : exOneAtoms (at2Atom a) ≤ 157 := by cases a <;> decide

theorem exOneAtom_loopFree (a : Atom) : (oneAtom a).loopFree = true := by cases a <;> rfl

theorem exOneAtom_atoms (a : Atom) : exOneAtoms (oneAtom a) ≤ 314 := by cases a <;> decide

/-- **The seven-rule compilation has linear overhead**: an eval-free program that
executes `k` atoms is run by its translation `at2Compile P` with at most `157 * k` steps
of the seven-rule atom (`157` atom occurrences in `at2Atom .assoc`, the largest of the
seven programs). -/
theorem exAt2_compile_cost {n : Nat} {P : Prog} (hP : P.allowed okNoEval = true) {x y : Tree}
    {k : Nat} (h : exRunC n okNoEval P x = some (y, k)) :
    ∃ N j, exAt2RunC N (at2Compile P) x = some (y, j) ∧ j ≤ 157 * k := by
  rw [at2Compile_eq]
  exact exCompile_cost exAt2Fwd_iff exAt2Bwd_iff
    (fun a ha x y => at2_atom_iff (ok := okNoEval) a ha x y) exAt2Atom_loopFree exAt2Atom_atoms hP h

/-- The same for the atom of `RevBasis`, with factor `314`. -/
theorem exBasis_compile_cost {n : Nat} {P : Prog} (hP : P.allowed okNoEval = true) {x y : Tree}
    {k : Nat} (h : exRunC n okNoEval P x = some (y, k)) :
    ∃ N j, exBasisRunC N (oneCompile P) x = some (y, j) ∧ j ≤ 314 * k := by
  rw [oneCompile_eq]
  exact exCompile_cost (fun x y => exBasisFwd_iff x y) exBasisBwd_iff
    (fun a ha x y => basis_atom_iff (ok := okNoEval) a ha x y) exOneAtom_loopFree exOneAtom_atoms
    hP h

/-! ## Printing and sizes -/

/-- `t` as a numeral `△ⁿ△`, if it is one. -/
def exNumeral : Tree → Option Nat
  | leaf => some 0
  | stem t => (exNumeral t).map (· + 1)
  | fork _ _ => none

/-- Superscript digits. -/
def exSup (n : Nat) : String :=
  String.ofList ((Nat.toDigits 10 n).map fun c =>
    match c with
    | '0' => '⁰' | '1' => '¹' | '2' => '²' | '3' => '³' | '4' => '⁴'
    | '5' => '⁵' | '6' => '⁶' | '7' => '⁷' | '8' => '⁸' | _ => '⁹')

/-- **A tree in `△` notation**: `△` is the leaf, `△t` a stem, `(t, u)` a fork, and
the numeral `△ⁿ△` is written with a superscript once `n ≥ 3`. -/
def exShow : Tree → String
  | leaf => "△"
  | stem t =>
    match exNumeral (stem t) with
    | some n =>
      if n ≤ 2 then String.ofList (List.replicate (n + 1) '△') else "△" ++ exSup n ++ "△"
    | none => "△" ++ exShow t
  | fork a b => "(" ++ exShow a ++ ", " ++ exShow b ++ ")"

/-- A result in `△` notation, `⊥` for none. -/
def exShowO : Option Tree → String
  | some t => exShow t
  | none => "⊥"

/-- The number of nodes of a tree. -/
def exNodes : Tree → Nat
  | leaf => 1
  | stem t => exNodes t + 1
  | fork a b => exNodes a + exNodes b + 1

/-- The number of atom occurrences in a program. -/
def exAtoms : Prog → Nat
  | .atom _ => 1
  | .seq a b | .on a b => exAtoms a + exAtoms b
  | .tri a b c => exAtoms a + exAtoms b + exAtoms c
  | .loop _ a => exAtoms a

/-- A program, briefly: atoms by name, `(a; b)`, `tri(a, b, c)`, `on(a, b)`,
`loop d (a)`. -/
def exShowP : Prog → String
  | .atom .swap => "swap"
  | .atom .assoc => "assoc"
  | .atom .assocInv => "assocInv"
  | .atom .stem => "stem"
  | .atom .stemInv => "stemInv"
  | .atom .unit => "unit"
  | .atom .unitInv => "unitInv"
  | .atom .eval => "eval"
  | .seq a b => "(" ++ exShowP a ++ "; " ++ exShowP b ++ ")"
  | .tri a b c => "tri(" ++ exShowP a ++ ", " ++ exShowP b ++ ", " ++ exShowP c ++ ")"
  | .on a b => "on(" ++ exShowP a ++ ", " ++ exShowP b ++ ")"
  | .loop d a => "loop " ++ toString d ++ " (" ++ exShowP a ++ ")"

/-- Rows of strings as a left-aligned table. -/
def exTable (rows : List (List String)) : String :=
  let w : Nat → Nat := fun i => rows.foldl (fun m r => max m (r.getD i "").length) 0
  let pad : Nat → String → String := fun i c =>
    c ++ String.ofList (List.replicate (w i - c.length) ' ')
  "\n".intercalate (rows.map fun r => "  ".intercalate ((List.range r.length).map fun i =>
    if i + 1 < r.length then pad i (r.getD i "") else r.getD i ""))

/-- A number, `⊥` for none. -/
def exShowN : Option Nat → String
  | some k => toString k
  | none => "⊥"

/-- `a / b` to one decimal. -/
def exRatio : Option Nat → Option Nat → String
  | some a, some b => if b = 0 then "-" else
      let r := (a * 10 + b / 2) / b
      toString (r / 10) ++ "." ++ toString (r % 10)
  | _, _ => "-"

/-- Steps of a reversible Turing machine to its final state `1`, by a direct
simulator (used only to label the measurements). -/
def exRtmSteps (M : Rtm) : Nat → RtmCfg → Option Nat
  | 0, _ => none
  | n + 1, c =>
    if c.q = 1 then some 0 else
    match M.rules.find? (fun r => r.fires c.q c.s) with
    | some r => (exRtmSteps M n (r.apply c)).map (· + 1)
    | none => none

/-- Plenty of fuel for the demos. The evaluator recurses only as deep as the run's
derivation, so large fuel costs nothing. -/
def exFuel : Nat := 1000000

/-! ## Demos

The outputs of the `#eval`s, as printed when this module was checked, are in the
comments under them; `⊥` means no result at fuel `10⁶`. The `theorem`s and `example`s
are checked by the kernel evaluating the evaluator (`decide`), and become statements
about `Run` through soundness. -/

/-! ### Doubling, and halving by running it backwards -/

/-- `doubleP` on `△³△`, and its reversal on `△⁶△`, checked by evaluation. -/
theorem exDemo_double : Run all doubleP (tag 3) (tag 6) := exRun_sound (n := 20) (by decide)

theorem exDemo_halve : Run all doubleP.rev (tag 6) (tag 3) := exRun_sound (n := 20) (by decide)

/-- Both directions execute 124 atoms. -/
example :
    exCost 20 all doubleP (tag 3) = some 124 ∧ exCost 20 all doubleP.rev (tag 6) = some 124 := by
  decide

#eval IO.println <| exTable <|
  ["n", "doubleP △ⁿ△", "atoms", "doubleP.rev △²ⁿ△", "atoms", "doubleP.rev △²ⁿ⁺¹△"] ::
  ([0, 1, 2, 3, 5, 10, 20].map fun n =>
    [toString n, exShowO (exRun exFuel all doubleP (tag n)),
     exShowN (exCost exFuel all doubleP (tag n)),
     exShowO (exRun exFuel all doubleP.rev (tag (2 * n))),
     exShowN (exCost exFuel all doubleP.rev (tag (2 * n))),
     exShowO (exRun exFuel all doubleP.rev (tag (2 * n + 1)))])
/- Output:
n   doubleP △ⁿ△  atoms  doubleP.rev △²ⁿ△  atoms  doubleP.rev △²ⁿ⁺¹△
0   △            37     △                 37     ⊥
1   △△△          66     △△                66     ⊥
2   △⁴△          95     △△△               95     ⊥
3   △⁶△          124    △³△               124    ⊥
5   △¹⁰△         182    △⁵△               182    ⊥
10  △²⁰△         327    △¹⁰△              327    ⊥
20  △⁴⁰△         617    △²⁰△              617    ⊥
-/

/-! ### Reversal as a program: `dagP` -/

/-- `dagP` reverses the code of `stem; loop false assoc`, checked by evaluation. -/
theorem exDemo_dag :
    Run okNoEval dagP (code (.seq (.atom .stem) (.loop false (.atom .assoc))))
      (code (.seq (.loop true (.atom .assocInv)) (.atom .stemInv))) :=
  exRun_sound (n := 100) (by decide)

#eval IO.println <| exShowP (.seq (.atom .stem) (.loop false (.atom .assoc))) ++ "  ↦  " ++
  ((exRun exFuel okNoEval dagP (code (.seq (.atom .stem) (.loop false (.atom .assoc))))).bind
    decode |>.map exShowP |>.getD "⊥")
/- Output:
(stem; loop false (assoc))  ↦  (loop true (assocInv); stemInv)
-/

#eval IO.println <| exTable <|
  ["P", "atoms of P", "nodes of code P", "dagP atoms", "per node", "= code P.rev"] ::
  ([("stem", Prog.atom .stem),
    ("stem; loop false assoc", .seq (.atom .stem) (.loop false (.atom .assoc))),
    ("idP", idP), ("xchg", xchg), ("doubleP", doubleP), ("serP", serP),
    ("simRtm rtmMarch", simRtm rtmMarch), ("dagP", dagP)].map fun (nm, P) =>
    [nm, toString (exAtoms P), toString (exNodes (code P)),
     exShowN (exCost exFuel okNoEval dagP (code P)),
     exRatio (exCost exFuel okNoEval dagP (code P)) (some (exNodes (code P))),
     toString (exRun exFuel okNoEval dagP (code P) == some (code P.rev))])
/- Output:
P                       atoms of P  nodes of code P  dagP atoms  per node  = code P.rev
stem                    1           7                133         19.0      true
stem; loop false assoc  2           28               516         18.4      true
idP                     2           18               367         20.4      true
xchg                    5           47               1047        22.3      true
doubleP                 61          683              14346       21.0      true
serP                    188         2089             43610       20.9      true
simRtm rtmMarch         703         7777             161123      20.7      true
dagP                    541         6137             126728      20.6      true
-/

/-! ### Uncall: `dagUncallP` -/

/-- Uncall of `stem` on `△△`, checked by evaluation. -/
theorem exDemo_uncall_stem :
    Run all dagUncallP (fork (code (.atom .stem)) (stem leaf)) (fork (code (.atom .stem)) leaf) :=
  exRun_sound (n := 100) (by decide)

#eval IO.println <| exTable <|
  ["input", "output is (code doubleP, △ⁿ△)", "atoms"] ::
  ([2, 6, 10].map fun m =>
    let r := exRun exFuel all dagUncallP (fork (code doubleP) (tag m))
    ["(code doubleP, " ++ exShow (tag m) ++ ")",
     (match r with
      | some (fork c y) => if c == code doubleP then "yes, n = " ++ exShowN (exNumeral y) else "no"
      | _ => "⊥"),
     exShowN (exCost exFuel all dagUncallP (fork (code doubleP) (tag m)))])
/- Output:
input                 output is (code doubleP, △ⁿ△)  atoms
(code doubleP, △△△)   yes, n = 1                     14415
(code doubleP, △⁶△)   yes, n = 3                     14473
(code doubleP, △¹⁰△)  yes, n = 5                     14531
-/

/-! ### The graft machine on trees: `tapeProg tapeGraftM` -/

/-- On `(△, △)`: `(△△, △)`, checked by evaluation. -/
theorem exDemo_graft :
    Run okNoEval (tapeProg tapeGraftM) (fork leaf leaf) (fork (stem leaf) leaf) :=
  exRun_sound (n := 200) (by decide)

/-- Left combs `((△, △), △)…`. -/
def exComb : Nat → Tree
  | 0 => leaf
  | k + 1 => fork (exComb k) leaf

#eval IO.println <| exTable <|
  ["t", "nodes", "tapeProg graft t", "serP", "simRtm", "serBack", "total"] ::
  ([leaf, stem leaf, tag 3, tag 7, tag 15, fork leaf leaf, exComb 2, exComb 4, exComb 8,
    fork (fork leaf (stem leaf)) (fork leaf leaf)].map fun t =>
    let c := rtmEnc ⟨0, [], 0, tapeSyms t⟩
    let c' := rtmEnc ⟨1, [], 0, tapeSyms (tapeGraft t)⟩
    [exShow t, toString (exNodes t), exShowO (exRun exFuel okNoEval (tapeProg tapeGraftM) t),
     exShowN (exCost exFuel okNoEval serP t),
     exShowN (exCost exFuel okNoEval (simRtm tapeGraftM) c),
     exShowN (exCost exFuel okNoEval serBack c'),
     exShowN (exCost exFuel okNoEval (tapeProg tapeGraftM) t)])
/- Output:
t                                          nodes  tapeProg graft t                            serP  simRtm  serBack  total
△                                          1      △△                                          84    1801    185      2070
△△                                         2      △△△                                         182   1801    283      2266
△³△                                        4      △⁴△                                         378   1801    479      2658
△⁷△                                        8      △⁸△                                         770   1801    871      3442
△¹⁵△                                       16     △¹⁶△                                        1554  1801    1655     5010
(△, △)                                     3      (△△, △)                                     270   1801    371      2442
((△, △), △)                                5      ((△△, △), △)                                456   1801    557      2814
((((△, △), △), △), △)                      9      ((((△△, △), △), △), △)                      828   1801    929      3558
((((((((△, △), △), △), △), △), △), △), △)  17     ((((((((△△, △), △), △), △), △), △), △), △)  1572  1801    1673     5046
((△, △△), (△, △))                          8      ((△△, △△), (△, △))                          740   1801    841      3382
-/

/-! ### A machine that walks: `simRtm rtmMarch` -/

#eval IO.println <| exTable <|
  ["block of 1s", "machine steps", "simRtm atoms", "per step"] ::
  ([1, 2, 4, 8, 16, 32].map fun k =>
    let c : RtmCfg := ⟨0, [], 1, List.replicate (k - 1) 1⟩
    [toString k, exShowN (exRtmSteps rtmMarch 1000 c),
     exShowN (exCost exFuel okNoEval (simRtm rtmMarch) (rtmEnc c)),
     exRatio (exCost exFuel okNoEval (simRtm rtmMarch) (rtmEnc c)) (exRtmSteps rtmMarch 1000 c)])
/- Output:
block of 1s  machine steps  simRtm atoms  per step
1            3              810           270.0
2            5              1413          282.6
4            9              2619          291.0
8            17             5031          295.9
16           33             9855          298.6
32           65             19503         300.0
-/

/-! ### One atom: `at2Compile` and `oneCompile` -/

/-- The seven-rule translation of `doubleP` doubles `△△`, checked by evaluation. -/
theorem exDemo_at2 : OneRun at2G (at2Compile doubleP) (tag 1) (tag 2) :=
  exAt2Run_sound (n := 200) (by decide)

#eval IO.println <| exTable <|
  ["atom a", "|at2Atom a|", "|oneAtom a|"] ::
  ([Atom.swap, .assoc, .assocInv, .stem, .stemInv, .unit, .unitInv].map fun a =>
    [exShowP (.atom a), toString (exOneAtoms (at2Atom a)), toString (exOneAtoms (oneAtom a))])
/- Output:
atom a    |at2Atom a|  |oneAtom a|
swap      60           83
assoc     157          314
assocInv  157          314
stem      20           83
stemInv   20           83
unit      9            9
unitInv   9            9
-/

#eval IO.println <| exTable <|
  ["program, input", "atoms", "at2 steps", "ratio", "basis steps", "ratio"] ::
  ((([0, 1, 5, 10].map fun n => (s!"doubleP, {exShow (tag n)}", doubleP, tag n)) ++
    ([leaf, fork leaf leaf, tag 3].map fun t =>
      (s!"tapeProg graft, {exShow t}", tapeProg tapeGraftM, t))).map
    fun (nm, P, x) =>
    let k := exCost exFuel okNoEval P x
    let j := exAt2Cost exFuel (at2Compile P) x
    let b := (exBasisRunC exFuel (oneCompile P) x).map Prod.snd
    [nm, exShowN k, exShowN j, exRatio j k, exShowN b, exRatio b k])
/- Output:
program, input          atoms  at2 steps  ratio  basis steps  ratio
doubleP, △              37     1061       28.7   1934         52.3
doubleP, △△             66     2028       30.7   3656         55.4
doubleP, △⁵△            182    5880       32.3   10512        57.8
doubleP, △¹⁰△           327    10695      32.7   19082        58.4
tapeProg graft, △       2070   60861      29.4   128587       62.1
tapeProg graft, (△, △)  2442   76285      31.2   157103       64.3
tapeProg graft, △³△     2658   82973      31.2   170805       64.3
-/

end RevCore
end TreeCalculus

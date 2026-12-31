/-
# Running the nine-rule calculus

`RevTCCore` defines the reflective reversible tree calculus by its graph, `RtcApply`,
and reads its rules as a syntax-directed interpreter (`rtcStep`, `rtcRun_iff_step`).
This module makes that interpreter executable, proves it computes the calculus
exactly, and uses it to measure what the constructions of `RevTCLoop` and `RevTC`
cost, against the atom counts of `RevExec` for the earlier calculus.

**The evaluator.** `rxRunC n p x` runs the tree `p` on `x` and returns the output and
a cost. `△` runs the program on the left of its input and hands it back reversed;
`(△, q)` runs the body `q` forwards (`rxBodyF`); `(△△, q)` runs it backwards
(`rxBodyB`), with an inverse clause for each of the five body shapes: `△` removes a
stem, `△u` checks the left part is `u` and drops it, `(△, a)` runs `rtcRev a` on the
right part and needs a fork back, `(△a, b)` runs `rtcRev b` then `rtcRev a`, and
`((a, b), c)` branches on the output's left part and checks the input's. The fuel `n`
drops by one for every program run inside another, so a derivation of height `n` is
found at fuel `n`; `rxApply n p x` adds the output program `rtcRev p`.

**Cost.** The cost is the number of rule applications other than `sym`: one for each
`eval`, `stem`, `push`, `rot`, `seq` and `tri` step the interpreter takes, forwards or
backwards. `sym` is left out because a backward run is a forward derivation with `sym`
on top; counting it would charge a backward run one more for each backward-marked
program it runs. With this count, running backwards costs exactly what running forwards
does, at the same fuel (`rxRunC_rev`). The count is of rules, not of work on trees: the
backward `push` step compares the left part with `u`, which takes time in the size of
`u`, and copying a tree costs 58 whatever its size (`RxEv.copy`), because the tree
travels inside the program `(△, △x)` that `eval` runs.

* `rxBodyF`, `rxBodyB`, `rxStep`, `rxRunC`, `rxRun`, `rxCost`, `rxApply`
                                  **the evaluator, with cost**
* `rxRunC_rev`, `rxRunC_rev_iff`, `rxRunC_bwd_iff`   **running backwards, through the
                                  marker, costs the same at the same fuel:
                                  `rxRunC n p x = some (y, k) → rxRunC n (rtcRev p) y =
                                  some (x, k)`**
* `rxApply_contract`              **the contract, executably: `rxApply n p x = some (p', y,
                                  k) → rxApply n p' y = some (p, x, k)`**
* `rxRunC_sound`, `rxApply_sound` **soundness: `rxApply n p x = some (p', y, k) →
                                  RtcApply p x p' y`**
* `rxRunC_complete_runN`, `rxApply_complete_height`   **completeness at the height of a
                                  derivation: `RtcN n p x p' y → ∃ k, rxApply n p x =
                                  some (p', y, k)`**
* `rxRunC_complete`, `rxApply_complete`   **complete for all large fuel: `RtcApply p x p' y
                                  → ∃ N k, ∀ m, N ≤ m → rxApply m p x = some (p', y, k)`**
* `rxRunC_mono`, `rxApply_mono`, `rxRunC_unique`, `rxApply_unique`   more fuel changes no
                                  result; the result and its cost do not depend on the fuel
* `rtcRun_iff_rxRun`, `rtcApply_iff_rxApply`   the evaluator computes the calculus
* `rxRun_none_iff`, `rxApply_none_iff`   `none` at every fuel exactly when there is no run
* `RxEv` and its lemmas           costs computed compositionally; exact costs of the derived
                                  programs: `id` 3, `swap` 8, `assoc` and `assocInv` 13, `mk`
                                  and `unmk` 15, `xchg` 50, `copy` 58 on every tree, `on a b`
                                  `11` plus its parts, `onAll a b` 26, 41 or 48 plus its parts,
                                  `uncall` 31 plus the run it undoes
* `rxCtl`, `rx_atom_cost`, `rx_compile_cost`   **compilation has linear overhead on
                                  loop-free programs: a run of an eval-free, loop-free RevCore
                                  program executing `k` atoms becomes a run of its tree with
                                  at most `13 k + 48 c` rule applications, `c` the number of
                                  `seq`, `tri` and `on` nodes**
* `rxShowP`, `rxProg?`, `rxTree?` a printer that decompiles program trees (`[a; b]`,
                                  `rot(a)`, `tri(a, b, c)`, `push u`, `p†`, and names such
                                  as `swap`, `on(a, b)`, `loop d (A)`), and parsers for that
                                  notation and for `△` notation
* `rxDemo_swap`, `rxDemo_copy`, `rxDemo_uncopy`, `rxDemo_double`   runs proved by
                                  evaluation (`decide`), through soundness

**Costs.** Measured with `rxCost` at fuel `10⁶` by the `#eval`s at the end of this
module, whose outputs are recorded under them. These are counts on the listed inputs,
not bounds, except where a theorem is named; the formulas are read off the
measurements and are not proved. "RevCore atoms" is `exCost` of `RevExec` on the source
program.

| construction | input | rule applications | RevCore atoms |
|---|---|---|---|
| `id`, `swap`, `assoc`, `xchg`, `mk` | any (proved, `RxEv`) | 3, 8, 13, 50, 15 | |
| `copy` | any tree (proved, `RxEv.copy`) | 58 | |
| `uncall` on `(rtcDouble, △²ⁿ△)` | `n = 0, 1, 3` | `rtcDouble` on `△ⁿ△`, plus 31 (proved, `RxEv.uncall`) | |
| `rtcDouble` | `△ⁿ△`, `n = 0, 1, 2, 3, 5, 10, 20` | `2043 + 2965n` | `37 + 29n` |
| `rtcRev rtcDouble` (halving) | `△²ⁿ△`, same `n` | the same (proved, `rxRunC_rev`) | the same |
| compiled `loop false dblBody` | `s = 1, 2, 3, 6, 11, 21, 41` iterations | `2965s − 998` | `29s − 3` |
| the same, its compiled body over the `s` steps | | `506s − 53` | `29s − 3` |
| compiled loop-free programs | 7 runs (`xchg`, `dblBody`, …) | 3.5 to 18.8 per atom (proved bound: `13k + 48c`) | 0 to 29 |
| `rtcCompile (tapeProg tapeGraftM)` | 4 trees, 1 to 8 nodes | 107631 to 193571; 52 to 57 per atom | 2070 to 3382 |
| `rtcCompile (simRtm rtmMarch)` | blocks of 1, 2, 4 ones (3, 5, 9 machine steps) | 52.4 per atom; 14100 to 15300 per machine step | 810 to 2619 |

So on these runs compilation costs 3.5 to 18.8 rule applications per atom on loop-free
code (about 17 on the larger programs), and loops cost more: per iteration, the loop built from `eval` runs the compiled
body three times (count, step back, uncount: `3 × 506`) and spends `1447` on
bookkeeping (classifying the state, the call through `eval`, counting), so `2965` per
iteration against `29` atoms, about 102 to 1. The fuel needed is the depth of the
recursion through `eval`, which grows with the number of iterations: 48 for `rtcDouble`
on `△`, 264 on `△²⁰△`.

**Not proved here.** The loop costs above, or any bound on the cost of `rtcLoop d A`
in terms of the cost of `A` (only loop-free compilation is bounded, `rx_compile_cost`);
lower bounds. The cost formulas in the table: they are measurements. That a `⊥` in a
table means no run (the halving tree on odd numerals, say): `none` at one fuel does not
show that, and `rxRun_none_iff` needs every fuel. Anything about the time the evaluator
takes beyond rule applications (tree comparisons in backward `push`). The parsers and
the printer (a `partial def`) are not verified; nothing proved uses them. Kernel
evaluation scales only to small runs: the `decide` checks here take under a second
each.

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.RevTC
import TreeCalculus.RevExec

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (Prog Atom exTriOut exBranch exSameHead exShow exShowO exShowN exTable exRatio
  exNumeral exNodes exFuel exCost exRunC okNoEval all tag doubleP tapeProg tapeGraftM exComb)

/-- **A forward body step**, with sub-programs run by `r`: `△` makes a stem, `△u` a
fork `(u, x)`; `(△, a)` runs `a` on `(u, v)` from `(u, (v, w))` and puts `w` on the left;
`(△a, b)` runs `a` then `b`; `((a, b), c)` branches on the left part of a fork and checks
that the output's left part has the same outermost constructor. Each step costs one,
plus the costs of the sub-runs. -/
def rxBodyF (r : Tree → Tree → Option (Tree × Nat)) : Tree → Tree → Option (Tree × Nat)
  | leaf, x => some (stem x, 1)
  | stem u, x => some (fork u x, 1)
  | fork leaf a, x =>
    match x with
    | fork u (fork v w) => (r a (fork u v)).map fun p => (fork w p.1, p.2 + 1)
    | _ => none
  | fork (stem a) b, x =>
    match r a x with
    | some (y, i) => (r b y).map fun p => (p.1, i + p.2 + 1)
    | none => none
  | fork (fork a b) c, x =>
    match x with
    | fork t s => exTriOut t ((r (exBranch a b c t) (fork t s)).map fun p => (p.1, p.2 + 1))
    | _ => none

/-- **A backward body step**: from an output `y`, the input `x` with `rtcBody q x y`
(`rtcRun_bwd_iff`), sub-programs run backwards as `rtcRev a` by `r`. `△`: remove a stem.
`△u`: check that the left part is `u` and drop it. `(△, a)`: from `(w, y₀)`, run
`rtcRev a` on `y₀`, which must give a fork `(u, v)`, and return `(u, (v, w))`. `(△a, b)`:
run `rtcRev b`, then `rtcRev a`. `((a, b), c)`: branch on the output's left part, run
the reversed branch, and check the input's left part has the same outermost constructor.
Costs are as forwards. -/
def rxBodyB (r : Tree → Tree → Option (Tree × Nat)) : Tree → Tree → Option (Tree × Nat)
  | leaf, y =>
    match y with
    | stem x => some (x, 1)
    | _ => none
  | stem u, y =>
    match y with
    | fork u' x => if u' = u then some (x, 1) else none
    | _ => none
  | fork leaf a, y =>
    match y with
    | fork w y₀ =>
      match r (rtcRev a) y₀ with
      | some (fork u v, i) => some (fork u (fork v w), i + 1)
      | _ => none
    | _ => none
  | fork (stem a) b, z =>
    match r (rtcRev b) z with
    | some (y, j) => (r (rtcRev a) y).map fun p => (p.1, p.2 + j + 1)
    | none => none
  | fork (fork a b) c, y =>
    match y with
    | fork t s =>
      exTriOut t ((r (rtcRev (exBranch a b c t)) (fork t s)).map fun p => (p.1, p.2 + 1))
    | _ => none

/-- **One interpreter step** (`rtcStep`, executably): `△` runs the program on the left
of its input and returns it reversed; `(△, q)` runs the body `q` forwards, `(△△, q)`
backwards; nothing else runs. -/
def rxStep (r : Tree → Tree → Option (Tree × Nat)) (p x : Tree) : Option (Tree × Nat) :=
  match p, x with
  | leaf, fork c x₀ => (r c x₀).map fun q => (fork (rtcRev c) q.1, q.2 + 1)
  | leaf, _ => none
  | fork leaf q, x => rxBodyF r q x
  | fork (stem leaf) q, y => rxBodyB r q y
  | _, _ => none

/-- **The evaluator, with cost.** `rxRunC n p x = some (y, k)`: `p` maps `x` to `y`
(`RtcRun`), with `k` interpreter steps. The fuel `n` drops by one for every program
run inside another (`rxRunC_complete_runN`: a derivation of height `n` is found at
fuel `n`). -/
def rxRunC : Nat → Tree → Tree → Option (Tree × Nat)
  | 0, _, _ => none
  | n + 1, p, x => rxStep (rxRunC n) p x

/-- **The cost**: the number of rule applications other than `sym`. -/
def rxCost (n : Nat) (p x : Tree) : Option Nat := (rxRunC n p x).map Prod.snd

/-- **The evaluator.** -/
def rxRun (n : Nat) (p x : Tree) : Option Tree := (rxRunC n p x).map Prod.fst

/-! ## Running backwards costs the same -/

section Rev
variable {r : Tree → Tree → Option (Tree × Nat)}

theorem rxBodyF_rev (hr : ∀ {p x y k}, r p x = some (y, k) → r (rtcRev p) y = some (x, k))
    {q x y : Tree} {k : Nat} (h : rxBodyF r q x = some (y, k)) : rxBodyB r q y = some (x, k) := by
  rcases q with _ | u | ⟨_ | a | ⟨a, b⟩, c⟩
  · simp only [rxBodyF, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [rxBodyF, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [rxBodyB]
  · simp only [rxBodyF] at h
    split at h
    · rename_i u v w
      cases e : r c (fork u v) with
      | none => rw [e] at h; cases h
      | some p =>
        obtain ⟨y₀, i⟩ := p
        rw [e] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [rxBodyB, hr e]
    · cases h
  · simp only [rxBodyF] at h
    cases e : r a x with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨m, i⟩ := p
      rw [e] at h
      simp only at h
      cases e' : r c m with
      | none => rw [e'] at h; cases h
      | some p' =>
        obtain ⟨z, j⟩ := p'
        rw [e'] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [rxBodyB, hr e, hr e']
  · simp only [rxBodyF] at h
    split at h
    · rename_i t s
      cases e : r (exBranch a b c t) (fork t s) with
      | none => rw [e] at h; simp [exTriOut] at h
      | some p =>
        obtain ⟨y', i⟩ := p
        rw [e] at h
        have he := hr e
        rcases y' with _ | _ | ⟨l, s'⟩
        · simp [exTriOut] at h
        · simp [exTriOut] at h
        · simp only [Option.map_some, exTriOut] at h
          rcases t with _ | t | ⟨t₁, t₂⟩ <;> rcases l with _ | l | ⟨l₁, l₂⟩ <;>
            simp only [exSameHead, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
              Bool.false_eq_true, ite_false, ite_true] at h <;>
            obtain ⟨rfl, rfl⟩ := h <;>
            simp_all [rxBodyB, exBranch, exTriOut, exSameHead]
    · cases h

theorem rxBodyB_rev (hr : ∀ {p x y k}, r (rtcRev p) x = some (y, k) → r p y = some (x, k))
    {q y x : Tree} {k : Nat} (h : rxBodyB r q y = some (x, k)) : rxBodyF r q x = some (y, k) := by
  rcases q with _ | u | ⟨_ | a | ⟨a, b⟩, c⟩
  · simp only [rxBodyB] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · simp only [rxBodyB] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; subst_vars; rfl
      · cases h
    · cases h
  · simp only [rxBodyB] at h
    split at h
    · split at h
      · rename_i e
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [rxBodyF, hr e]
      · cases h
    · cases h
  · simp only [rxBodyB] at h
    cases e : r (rtcRev c) y with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨m, j⟩ := p
      rw [e] at h
      simp only at h
      cases e' : r (rtcRev a) m with
      | none => rw [e'] at h; cases h
      | some p' =>
        obtain ⟨z, i⟩ := p'
        rw [e'] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [rxBodyF, hr e, hr e']
  · simp only [rxBodyB] at h
    split at h
    · rename_i t s
      cases e : r (rtcRev (exBranch a b c t)) (fork t s) with
      | none => rw [e] at h; simp [exTriOut] at h
      | some p =>
        obtain ⟨y', i⟩ := p
        rw [e] at h
        have he := hr e
        rcases y' with _ | _ | ⟨l, s'⟩
        · simp [exTriOut] at h
        · simp [exTriOut] at h
        · simp only [Option.map_some, exTriOut] at h
          rcases t with _ | t | ⟨t₁, t₂⟩ <;> rcases l with _ | l | ⟨l₁, l₂⟩ <;>
            simp only [exSameHead, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
              Bool.false_eq_true, ite_false, ite_true] at h <;>
            obtain ⟨rfl, rfl⟩ := h <;>
            simp_all [rxBodyF, exBranch, exTriOut, exSameHead]
    · cases h

/-- One step undone by the step of the reversed program, at the same cost. -/
theorem rxStep_rev (hr : ∀ {p x y k}, r p x = some (y, k) → r (rtcRev p) y = some (x, k))
    {p x y : Tree} {k : Nat} (h : rxStep r p x = some (y, k)) :
    rxStep r (rtcRev p) y = some (x, k) := by
  have hr' : ∀ {p x y k}, r (rtcRev p) x = some (y, k) → r p y = some (x, k) := by
    intro p x y k e
    have := hr e
    rwa [rtcRev_rtcRev] at this
  rcases p with _ | t | ⟨_ | _ | _, q⟩
  · rcases x with _ | _ | ⟨c, x₀⟩
    · simp [rxStep] at h
    · simp [rxStep] at h
    · simp only [rxStep] at h
      cases e : r c x₀ with
      | none => rw [e] at h; cases h
      | some p =>
        obtain ⟨y₀, i⟩ := p
        rw [e] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [rxStep, hr e]
  · simp [rxStep] at h
  · exact rxBodyF_rev hr h
  · rename_i s
    rcases s with _ | _ | _
    · exact rxBodyB_rev hr' h
    · simp [rxStep] at h
    · simp [rxStep] at h
  · simp [rxStep] at h

end Rev

/-- **Running backwards costs the same, at the same fuel.** -/
theorem rxRunC_rev : ∀ {n : Nat} {p x y : Tree} {k : Nat},
    rxRunC n p x = some (y, k) → rxRunC n (rtcRev p) y = some (x, k)
  | 0, _, _, _, _, h => by simp [rxRunC] at h
  | n + 1, _, _, _, _, h => rxStep_rev (fun e => rxRunC_rev e) h

theorem rxRunC_rev_iff {n : Nat} {p x y : Tree} {k : Nat} :
    rxRunC n (rtcRev p) y = some (x, k) ↔ rxRunC n p x = some (y, k) :=
  ⟨fun h => by have := rxRunC_rev h; rwa [rtcRev_rtcRev] at this, rxRunC_rev⟩

/-! ## Soundness -/

section Sound
variable {r : Tree → Tree → Option (Tree × Nat)}
  (hr : ∀ {p x y k}, r p x = some (y, k) → RtcRun p x y)
include hr

theorem rxBodyF_sound {q x y : Tree} {k : Nat} (h : rxBodyF r q x = some (y, k)) :
    rtcBody RtcRun q x y := by
  rcases q with _ | u | ⟨_ | a | ⟨a, b⟩, c⟩
  · simp only [rxBodyF, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  · simp only [rxBodyF, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  · simp only [rxBodyF] at h
    split at h
    · rename_i u v w
      cases e : r c (fork u v) with
      | none => rw [e] at h; cases h
      | some p =>
        obtain ⟨y₀, i⟩ := p
        rw [e] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨u, v, w, y₀, rfl, hr e, rfl⟩
    · cases h
  · simp only [rxBodyF] at h
    cases e : r a x with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨m, i⟩ := p
      rw [e] at h
      simp only at h
      cases e' : r c m with
      | none => rw [e'] at h; cases h
      | some p' =>
        obtain ⟨z, j⟩ := p'
        rw [e'] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨m, hr e, hr e'⟩
  · simp only [rxBodyF] at h
    split at h
    · rename_i t s
      cases e : r (exBranch a b c t) (fork t s) with
      | none => rw [e] at h; simp [exTriOut] at h
      | some p =>
        obtain ⟨y', i⟩ := p
        rw [e] at h
        have he := hr e
        rcases y' with _ | _ | ⟨l, s'⟩
        · simp [exTriOut] at h
        · simp [exTriOut] at h
        · simp only [Option.map_some, exTriOut] at h
          rcases t with _ | t | ⟨t₁, t₂⟩ <;> rcases l with _ | l | ⟨l₁, l₂⟩ <;>
            simp only [exSameHead, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
              Bool.false_eq_true, ite_false, ite_true] at h <;>
            obtain ⟨rfl, rfl⟩ := h
          · exact .inl ⟨_, _, rfl, rfl, he⟩
          · exact .inr (.inl ⟨_, _, _, _, rfl, rfl, he⟩)
          · exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, he⟩)
    · cases h

theorem rxBodyB_sound {q y x : Tree} {k : Nat} (h : rxBodyB r q y = some (x, k)) :
    rtcBody RtcRun q x y := by
  have hr' : ∀ {p x y k}, r (rtcRev p) x = some (y, k) → RtcRun p y x :=
    fun e => rtcRun_rev_iff.mp (hr e)
  rcases q with _ | u | ⟨_ | a | ⟨a, b⟩, c⟩
  · simp only [rxBodyB] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · cases h
  · simp only [rxBodyB] at h
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; subst_vars; rfl
      · cases h
    · cases h
  · simp only [rxBodyB] at h
    split at h
    · split at h
      · rename_i e
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, _, _, _, rfl, hr' e, rfl⟩
      · cases h
    · cases h
  · simp only [rxBodyB] at h
    cases e : r (rtcRev c) y with
    | none => rw [e] at h; cases h
    | some p =>
      obtain ⟨m, j⟩ := p
      rw [e] at h
      simp only at h
      cases e' : r (rtcRev a) m with
      | none => rw [e'] at h; cases h
      | some p' =>
        obtain ⟨z, i⟩ := p'
        rw [e'] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨m, hr' e', hr' e⟩
  · simp only [rxBodyB] at h
    split at h
    · rename_i t s
      cases e : r (rtcRev (exBranch a b c t)) (fork t s) with
      | none => rw [e] at h; simp [exTriOut] at h
      | some p =>
        obtain ⟨y', i⟩ := p
        rw [e] at h
        have he := hr' e
        rcases y' with _ | _ | ⟨l, s'⟩
        · simp [exTriOut] at h
        · simp [exTriOut] at h
        · simp only [Option.map_some, exTriOut] at h
          rcases t with _ | t | ⟨t₁, t₂⟩ <;> rcases l with _ | l | ⟨l₁, l₂⟩ <;>
            simp only [exSameHead, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
              Bool.false_eq_true, ite_false, ite_true] at h <;>
            obtain ⟨rfl, rfl⟩ := h
          · exact .inl ⟨_, _, rfl, rfl, he⟩
          · exact .inr (.inl ⟨_, _, _, _, rfl, rfl, he⟩)
          · exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, he⟩)
    · cases h

/-- One step of the evaluator is a step of the interpreter `rtcStep`. -/
theorem rxStep_sound {p x y : Tree} {k : Nat} (h : rxStep r p x = some (y, k)) :
    RtcRun p x y := by
  rcases p with _ | t | ⟨_ | _ | _, q⟩
  · rcases x with _ | _ | ⟨c, x₀⟩
    · simp [rxStep] at h
    · simp [rxStep] at h
    · simp only [rxStep] at h
      cases e : r c x₀ with
      | none => rw [e] at h; cases h
      | some p =>
        obtain ⟨y₀, i⟩ := p
        rw [e] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact rtcRun_eval_fork_iff.mpr ⟨_, rfl, hr e⟩
  · simp [rxStep] at h
  · exact rtcRun_fwd_iff.mpr (rxBodyF_sound hr h)
  · rename_i s
    rcases s with _ | _ | _
    · exact rtcRun_bwd_iff.mpr (rxBodyB_sound hr h)
    · simp [rxStep] at h
    · simp [rxStep] at h
  · simp [rxStep] at h

end Sound

/-- **Soundness**, with cost. -/
theorem rxRunC_sound : ∀ {n : Nat} {p x y : Tree} {k : Nat},
    rxRunC n p x = some (y, k) → RtcRun p x y
  | 0, _, _, _, _, h => by simp [rxRunC] at h
  | n + 1, _, _, _, _, h => rxStep_sound (fun e => rxRunC_sound e) h

/-! ## Monotonicity in fuel -/

section Mono
variable {r r' : Tree → Tree → Option (Tree × Nat)}
  (hr : ∀ {p x q}, r p x = some q → r' p x = some q)
include hr

theorem rxBodyF_mono {q x : Tree} {o : Tree × Nat} (h : rxBodyF r q x = some o) :
    rxBodyF r' q x = some o := by
  rcases q with _ | u | ⟨_ | a | ⟨a, b⟩, c⟩
  · exact h
  · exact h
  · simp only [rxBodyF] at h ⊢
    split at h
    · exact RevCore.exMono_of_none (Option.map _) rfl (fun _ e => hr e) h
    · cases h
  · simp only [rxBodyF] at h ⊢
    cases e : r a x with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      rw [hr e]
      exact RevCore.exMono_of_none (Option.map _) rfl (fun _ e => hr e) h
  · simp only [rxBodyF] at h ⊢
    split at h
    · exact RevCore.exMono_of_none (fun o => exTriOut _ (Option.map _ o)) rfl
        (fun _ e => hr e) h
    · cases h

theorem rxBodyB_mono {q x : Tree} {o : Tree × Nat} (h : rxBodyB r q x = some o) :
    rxBodyB r' q x = some o := by
  rcases q with _ | u | ⟨_ | a | ⟨a, b⟩, c⟩
  · exact h
  · exact h
  · simp only [rxBodyB] at h ⊢
    split at h
    · rename_i w y₀
      cases e : r (rtcRev c) y₀ with
      | none => rw [e] at h; cases h
      | some p => rw [e] at h; rw [hr e]; exact h
    · cases h
  · simp only [rxBodyB] at h ⊢
    cases e : r (rtcRev c) x with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      rw [hr e]
      exact RevCore.exMono_of_none (Option.map _) rfl (fun _ e => hr e) h
  · simp only [rxBodyB] at h ⊢
    split at h
    · exact RevCore.exMono_of_none (fun o => exTriOut _ (Option.map _ o)) rfl
        (fun _ e => hr e) h
    · cases h

/-- One step is monotone in the evaluator it calls. -/
theorem rxStep_mono {p x : Tree} {o : Tree × Nat} (h : rxStep r p x = some o) :
    rxStep r' p x = some o := by
  rcases p with _ | t | ⟨_ | _ | _, q⟩
  · rcases x with _ | _ | ⟨c, x₀⟩
    · simp [rxStep] at h
    · simp [rxStep] at h
    · simp only [rxStep] at h ⊢
      exact RevCore.exMono_of_none (Option.map _) rfl (fun _ e => hr e) h
  · simp [rxStep] at h
  · exact rxBodyF_mono (r := r) (r' := r') hr h
  · rename_i s
    rcases s with _ | _ | _
    · exact rxBodyB_mono (r := r) (r' := r') hr h
    · simp [rxStep] at h
    · simp [rxStep] at h
  · simp [rxStep] at h

end Mono

theorem rxRunC_succ : ∀ {n : Nat} {p x : Tree} {o : Tree × Nat},
    rxRunC n p x = some o → rxRunC (n + 1) p x = some o
  | 0, _, _, _, h => by simp [rxRunC] at h
  | n + 1, _, _, _, h => rxStep_mono (fun e => rxRunC_succ e) h

/-- **More fuel does not change a result, or its cost.** -/
theorem rxRunC_mono {n m : Nat} (hnm : n ≤ m) {p x : Tree} {o : Tree × Nat}
    (h : rxRunC n p x = some o) : rxRunC m p x = some o := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact rxRunC_succ ih

/-- A result and its cost do not depend on the fuel. -/
theorem rxRunC_unique {n m : Nat} {p x : Tree} {o o' : Tree × Nat}
    (h : rxRunC n p x = some o) (h' : rxRunC m p x = some o') : o = o' := by
  have e1 := rxRunC_mono (Nat.le_max_left n m) h
  have e2 := rxRunC_mono (Nat.le_max_right n m) h'
  rw [e1] at e2
  exact Option.some.inj e2

/-! ## Completeness -/

section Complete
variable {r : Tree → Tree → Option (Tree × Nat)} {S : Tree → Tree → Tree → Prop}

theorem rxBodyF_complete (h1 : ∀ {p x y}, S p x y → ∃ k, r p x = some (y, k))
    {q x y : Tree} (h : rtcBody S q x y) : ∃ k, rxBodyF r q x = some (y, k) := by
  rcases q with _ | u | ⟨_ | a | ⟨a, b⟩, c⟩
  · exact ⟨1, by simp only [rtcBody] at h; subst h; rfl⟩
  · exact ⟨1, by simp only [rtcBody] at h; subst h; rfl⟩
  · obtain ⟨u, v, w, y₀, rfl, hs, rfl⟩ := h
    obtain ⟨i, e⟩ := h1 hs
    exact ⟨i + 1, by simp [rxBodyF, e]⟩
  · obtain ⟨m, ha, hb⟩ := h
    obtain ⟨i, e⟩ := h1 ha
    obtain ⟨j, e'⟩ := h1 hb
    exact ⟨i + j + 1, by simp [rxBodyF, e, e']⟩
  · rcases h with ⟨s, s', rfl, rfl, hs⟩ | ⟨t, s, t', s', rfl, rfl, hs⟩ |
      ⟨t₁, t₂, s, s₁, s₂, s', rfl, rfl, hs⟩
    · obtain ⟨i, e⟩ := h1 hs
      exact ⟨i + 1, by simp [rxBodyF, exBranch, e, exTriOut, exSameHead]⟩
    · obtain ⟨i, e⟩ := h1 hs
      exact ⟨i + 1, by simp [rxBodyF, exBranch, e, exTriOut, exSameHead]⟩
    · obtain ⟨i, e⟩ := h1 hs
      exact ⟨i + 1, by simp [rxBodyF, exBranch, e, exTriOut, exSameHead]⟩

theorem rxBodyB_complete (h2 : ∀ {p x y}, S p x y → ∃ k, r (rtcRev p) y = some (x, k))
    {q x y : Tree} (h : rtcBody S q x y) : ∃ k, rxBodyB r q y = some (x, k) := by
  rcases q with _ | u | ⟨_ | a | ⟨a, b⟩, c⟩
  · exact ⟨1, by simp only [rtcBody] at h; subst h; rfl⟩
  · exact ⟨1, by simp only [rtcBody] at h; subst h; simp [rxBodyB]⟩
  · obtain ⟨u, v, w, y₀, rfl, hs, rfl⟩ := h
    obtain ⟨i, e⟩ := h2 hs
    exact ⟨i + 1, by simp [rxBodyB, e]⟩
  · obtain ⟨m, ha, hb⟩ := h
    obtain ⟨i, e⟩ := h2 ha
    obtain ⟨j, e'⟩ := h2 hb
    exact ⟨i + j + 1, by simp [rxBodyB, e, e']⟩
  · rcases h with ⟨s, s', rfl, rfl, hs⟩ | ⟨t, s, t', s', rfl, rfl, hs⟩ |
      ⟨t₁, t₂, s, s₁, s₂, s', rfl, rfl, hs⟩
    · obtain ⟨i, e⟩ := h2 hs
      exact ⟨i + 1, by simp [rxBodyB, exBranch, e, exTriOut, exSameHead]⟩
    · obtain ⟨i, e⟩ := h2 hs
      exact ⟨i + 1, by simp [rxBodyB, exBranch, e, exTriOut, exSameHead]⟩
    · obtain ⟨i, e⟩ := h2 hs
      exact ⟨i + 1, by simp [rxBodyB, exBranch, e, exTriOut, exSameHead]⟩

/-- Every interpreter step whose sub-runs the evaluator finds, forwards and backwards,
is found. -/
theorem rxStep_complete (h1 : ∀ {p x y}, S p x y → ∃ k, r p x = some (y, k))
    (h2 : ∀ {p x y}, S p x y → ∃ k, r (rtcRev p) y = some (x, k)) {p x y : Tree}
    (h : rtcStep S p x y) : ∃ k, rxStep r p x = some (y, k) := by
  rcases h with ⟨rfl, c, x₀, y₀, rfl, rfl, hs⟩ | ⟨q, rfl, hb⟩ | ⟨q, rfl, hb⟩
  · obtain ⟨i, e⟩ := h1 hs
    exact ⟨i + 1, by simp [rxStep, e]⟩
  · exact rxBodyF_complete (r := r) (S := S) h1 hb
  · exact rxBodyB_complete (r := r) (S := S) h2 hb

end Complete

/-- **Completeness, with the fuel bounded by the height of a derivation**: a run with a
derivation of height at most `n` is found at fuel `n`. -/
theorem rxRunC_complete_runN : ∀ {n : Nat} {p x y : Tree}, RtcRunN n p x y →
    ∃ k, rxRunC n p x = some (y, k)
  | 0, _, _, _, h => absurd h rtcRunN_zero
  | _ + 1, _, _, _, h =>
    rxStep_complete (fun hs => rxRunC_complete_runN hs)
      (fun hs => let ⟨k, e⟩ := rxRunC_complete_runN hs; ⟨k, rxRunC_rev e⟩) (rtcRunN_step h)

/-! ## The evaluator: soundness, completeness, the contract -/

section Main
variable {n m : Nat} {p x p' y : Tree} {k : Nat}

theorem rxRun_eq_some : rxRun n p x = some y ↔ ∃ k, rxRunC n p x = some (y, k) := by
  unfold rxRun
  cases rxRunC n p x with
  | none => simp
  | some q =>
    obtain ⟨y', k⟩ := q
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => ⟨k, by rw [h]⟩, fun ⟨_, h⟩ => (Prod.mk.inj h).1⟩

/-- **Soundness**: every result of the evaluator is a run. -/
theorem rxRun_sound (h : rxRun n p x = some y) : RtcRun p x y :=
  let ⟨_, e⟩ := rxRun_eq_some.1 h
  rxRunC_sound e

/-- **Completeness**: every run is found with enough fuel, and with any more, at one
cost. -/
theorem rxRunC_complete (h : RtcRun p x y) :
    ∃ N k, ∀ m, N ≤ m → rxRunC m p x = some (y, k) := by
  obtain ⟨N, hN⟩ := rtcRun_iff_exists_runN.mp h
  obtain ⟨k, e⟩ := rxRunC_complete_runN hN
  exact ⟨N, k, fun _ hm => rxRunC_mono hm e⟩

/-- **The evaluator computes `RtcRun`.** -/
theorem rtcRun_iff_rxRun : RtcRun p x y ↔ ∃ n, rxRun n p x = some y := by
  constructor
  · intro h
    obtain ⟨N, k, hN⟩ := rxRunC_complete h
    exact ⟨N, rxRun_eq_some.2 ⟨k, hN N (Nat.le_refl N)⟩⟩
  · rintro ⟨_, h⟩; exact rxRun_sound h

/-- No output at any fuel exactly when there is no run. -/
theorem rxRun_none_iff : (∀ n, rxRun n p x = none) ↔ ∀ y, ¬ RtcRun p x y := by
  constructor
  · intro h y hr
    obtain ⟨n, hn⟩ := rtcRun_iff_rxRun.mp hr
    rw [h n] at hn
    cases hn
  · intro h n
    cases e : rxRun n p x with
    | none => rfl
    | some y => exact absurd (rxRun_sound e) (h y)

/-- **Apply, executably.** `rxApply n p x = some (p', y, k)`: `p` applied to `x` gives
the program `p'` and the output `y`, by a derivation with `k` rule applications other
than `sym` (see the module comment). -/
def rxApply (n : Nat) (p x : Tree) : Option (Tree × Tree × Nat) :=
  (rxRunC n p x).map fun q => (rtcRev p, q.1, q.2)

theorem rxApply_eq_some :
    rxApply n p x = some (p', y, k) ↔ p' = rtcRev p ∧ rxRunC n p x = some (y, k) := by
  unfold rxApply
  cases e : rxRunC n p x with
  | none => simp
  | some q =>
    obtain ⟨y', k'⟩ := q
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

/-- **Soundness of apply.** -/
theorem rxApply_sound (h : rxApply n p x = some (p', y, k)) : RtcApply p x p' y := by
  obtain ⟨rfl, e⟩ := rxApply_eq_some.1 h
  exact rxRunC_sound e

/-- **Completeness of apply**: a derivation of height at most `n` is found at fuel `n`. -/
theorem rxApply_complete_height (h : RtcN n p x p' y) : ∃ k, rxApply n p x = some (p', y, k) := by
  have e := rtcApply_rev h.toApply
  subst e
  obtain ⟨k, hk⟩ := rxRunC_complete_runN h.run
  exact ⟨k, rxApply_eq_some.2 ⟨rfl, hk⟩⟩

/-- **Completeness of apply**: every derivation is found with enough fuel, and with
any more, at one cost. -/
theorem rxApply_complete (h : RtcApply p x p' y) :
    ∃ N k, ∀ m, N ≤ m → rxApply m p x = some (p', y, k) := by
  obtain ⟨N, hN⟩ := h.toN
  obtain ⟨k, hk⟩ := rxApply_complete_height hN
  refine ⟨N, k, fun m hm => ?_⟩
  obtain ⟨rfl, e⟩ := rxApply_eq_some.1 hk
  exact rxApply_eq_some.2 ⟨rfl, rxRunC_mono hm e⟩

/-- **Monotone in fuel.** -/
theorem rxApply_mono (hnm : n ≤ m) (h : rxApply n p x = some (p', y, k)) :
    rxApply m p x = some (p', y, k) := by
  obtain ⟨rfl, e⟩ := rxApply_eq_some.1 h
  exact rxApply_eq_some.2 ⟨rfl, rxRunC_mono hnm e⟩

/-- **The result and the cost do not depend on the fuel.** -/
theorem rxApply_unique {p₂ y₂ : Tree} {k₂ : Nat} (h : rxApply n p x = some (p', y, k))
    (h' : rxApply m p x = some (p₂, y₂, k₂)) : p' = p₂ ∧ y = y₂ ∧ k = k₂ := by
  obtain ⟨rfl, e⟩ := rxApply_eq_some.1 h
  obtain ⟨rfl, e'⟩ := rxApply_eq_some.1 h'
  cases rxRunC_unique e e'
  exact ⟨rfl, rfl, rfl⟩

/-- **The evaluator computes `RtcApply`.** -/
theorem rtcApply_iff_rxApply : RtcApply p x p' y ↔ ∃ n k, rxApply n p x = some (p', y, k) := by
  constructor
  · intro h
    obtain ⟨N, k, hN⟩ := rxApply_complete h
    exact ⟨N, k, hN N (Nat.le_refl N)⟩
  · rintro ⟨_, _, h⟩; exact rxApply_sound h

/-- **`none` at every fuel exactly when there is no derivation.** -/
theorem rxApply_none_iff : (∀ n, rxApply n p x = none) ↔ ∀ p' y, ¬ RtcApply p x p' y := by
  constructor
  · intro h p' y hr
    obtain ⟨n, k, hn⟩ := rtcApply_iff_rxApply.mp hr
    rw [h n] at hn
    cases hn
  · intro h n
    cases e : rxApply n p x with
    | none => rfl
    | some q =>
      obtain ⟨p', y, k⟩ := q
      exact absurd (rxApply_sound e) (h p' y)

/-- **The contract, executably, and running backwards costs the same.** If `p` applied
to `x` gives `(p', y)` with cost `k` at fuel `n`, then `p'` applied to `y` gives `(p, x)`
with the same cost at the same fuel. -/
theorem rxApply_contract (h : rxApply n p x = some (p', y, k)) :
    rxApply n p' y = some (p, x, k) := by
  obtain ⟨rfl, e⟩ := rxApply_eq_some.1 h
  exact rxApply_eq_some.2 ⟨(rtcRev_rtcRev p).symm, rxRunC_rev e⟩

/-- **Running `(△△, q)` is running `(△, q)` backwards, at the same cost and fuel.** -/
theorem rxRunC_bwd_iff {q : Tree} :
    rxRunC n (fork (stem leaf) q) y = some (x, k) ↔ rxRunC n (fork leaf q) x = some (y, k) :=
  rxRunC_rev_iff (p := fork leaf q)

end Main

/-! ## Costs of composite programs

`RxEv p x y k`: with enough fuel, `p` maps `x` to `y` at cost `k`. The lemmas below
compute costs compositionally. -/

/-- `p` maps `x` to `y` with cost `k`, at some fuel (so at all larger fuel). -/
def RxEv (p x y : Tree) (k : Nat) : Prop := ∃ n, rxRunC n p x = some (y, k)

namespace RxEv
variable {a b c p x y z : Tree} {i j k : Nat}

theorem cast (h : RxEv p x y k) (e : k = j) : RxEv p x y j := e ▸ h

theorem run (h : RxEv p x y k) : RtcRun p x y := let ⟨_, e⟩ := h; rxRunC_sound e

theorem det {y' : Tree} {k' : Nat} (h : RxEv p x y k) (h' : RxEv p x y' k') :
    y = y' ∧ k = k' := by
  obtain ⟨n, e⟩ := h
  obtain ⟨n', e'⟩ := h'
  cases rxRunC_unique e e'
  exact ⟨rfl, rfl⟩

theorem rev (h : RxEv p x y k) : RxEv (rtcRev p) y x k := let ⟨n, e⟩ := h; ⟨n, rxRunC_rev e⟩

theorem stemP : RxEv rtcStemP x (stem x) 1 := ⟨1, rfl⟩
theorem stemInv : RxEv (rtcRev rtcStemP) (stem x) x 1 := ⟨1, rfl⟩
theorem push (u : Tree) : RxEv (rtcPush u) x (fork u x) 1 := ⟨1, rfl⟩
theorem pop (u : Tree) : RxEv (rtcPop u) (fork u x) x 1 :=
  ⟨1, by simp [rxRunC, rtcPop, rtcPush, rxStep, rxBodyB]⟩

theorem eval (h : RxEv c x y k) : RxEv rtcEval (fork c x) (fork (rtcRev c) y) (k + 1) := by
  obtain ⟨n, e⟩ := h
  exact ⟨n + 1, by simp [rxRunC, rtcEval, rxStep, e]⟩

theorem seq (h₁ : RxEv a x y i) (h₂ : RxEv b y z j) : RxEv (rtcSeq a b) x z (i + j + 1) := by
  obtain ⟨n₁, e₁⟩ := h₁
  obtain ⟨n₂, e₂⟩ := h₂
  exact ⟨max n₁ n₂ + 1, by
    simp [rxRunC, rtcSeq, rxStep, rxBodyF, rxRunC_mono (Nat.le_max_left _ _) e₁,
      rxRunC_mono (Nat.le_max_right _ _) e₂]⟩

theorem rot {u v w : Tree} (h : RxEv a (fork u v) y k) :
    RxEv (rtcRot a) (fork u (fork v w)) (fork w y) (k + 1) := by
  obtain ⟨n, e⟩ := h
  exact ⟨n + 1, by simp [rxRunC, rtcRot, rxStep, rxBodyF, e]⟩

theorem triL {s s' : Tree} (h : RxEv a (fork leaf s) (fork leaf s') k) :
    RxEv (rtcTri a b c) (fork leaf s) (fork leaf s') (k + 1) := by
  obtain ⟨n, e⟩ := h
  exact ⟨n + 1, by simp [rxRunC, rtcTri, rxStep, rxBodyF, exBranch, e, exTriOut, exSameHead]⟩

theorem triS {t s t' s' : Tree} (h : RxEv b (fork (stem t) s) (fork (stem t') s') k) :
    RxEv (rtcTri a b c) (fork (stem t) s) (fork (stem t') s') (k + 1) := by
  obtain ⟨n, e⟩ := h
  exact ⟨n + 1, by simp [rxRunC, rtcTri, rxStep, rxBodyF, exBranch, e, exTriOut, exSameHead]⟩

theorem triF {t₁ t₂ s s₁ s₂ s' : Tree}
    (h : RxEv c (fork (fork t₁ t₂) s) (fork (fork s₁ s₂) s') k) :
    RxEv (rtcTri a b c) (fork (fork t₁ t₂) s) (fork (fork s₁ s₂) s') (k + 1) := by
  obtain ⟨n, e⟩ := h
  exact ⟨n + 1, by simp [rxRunC, rtcTri, rxStep, rxBodyF, exBranch, e, exTriOut, exSameHead]⟩

/-! ### Derived programs -/

theorem id : RxEv rtcId x x 3 := (stemP.seq stemInv)

theorem flipOn {u v : Tree} (h : RxEv a u y k) : RxEv (rtcFlipOn a) (fork u v) (fork v y) (k + 5) :=
  ((push leaf).seq (((pop leaf).seq h).rot)).cast (by omega)

theorem swap {u v : Tree} : RxEv rtcSwap (fork u v) (fork v u) 8 := (flipOn id).cast rfl

theorem on {u v u' v' : Tree} (h₁ : RxEv a u u' i) (h₂ : RxEv b v v' j) :
    RxEv (rtcOn a b) (fork u v) (fork u' v') (i + j + 11) :=
  ((flipOn h₁).seq (flipOn h₂)).cast (by omega)

theorem assocInv {u v w : Tree} : RxEv rtcAssocInv (fork u (fork v w)) (fork (fork u v) w) 13 :=
  ((id.rot).seq swap).cast rfl

theorem assoc {u v w : Tree} : RxEv rtcAssoc (fork (fork u v) w) (fork u (fork v w)) 13 :=
  assocInv.rev

theorem xchg {u v w : Tree} : RxEv rtcXchg (fork u (fork v w)) (fork v (fork u w)) 50 :=
  (assocInv.seq ((on swap id).seq assoc)).cast rfl

theorem mk {l s : Tree} : RxEv rtcMk (fork l s) (fork (stem l) s) 15 := (on stemP id).cast rfl

theorem unmk {l s : Tree} : RxEv rtcUnmk (fork (stem l) s) (fork l s) 15 := mk.rev

theorem onAll_leaf : RxEv (rtcOnAll a b) leaf leaf 26 :=
  ((push leaf).seq (swap.seq ((triL id).seq (swap.seq (pop leaf))))).cast rfl

theorem onAll_stem {u u' : Tree} (h : RxEv a u u' k) :
    RxEv (rtcOnAll a b) (stem u) (stem u') (k + 41) :=
  ((push leaf).seq (swap.seq ((triS (on (stemInv.seq (h.seq stemP)) id)).seq
    (swap.seq (pop leaf))))).cast (by omega)

theorem onAll_fork {u v u' v' : Tree} (h₁ : RxEv a u u' i) (h₂ : RxEv b v v' j) :
    RxEv (rtcOnAll a b) (fork u v) (fork u' v') (i + j + 48) :=
  ((push leaf).seq (swap.seq ((triF (on (on h₁ h₂) id)).seq
    (swap.seq (pop leaf))))).cast (by omega)

/-- **Copying any tree costs 58 rule applications**: the tree travels inside the
program `(△, △x)` that `eval` runs, and no rule walks it. -/
theorem copy : RxEv rtcCopy x (fork x x) 58 :=
  (stemP.seq ((push leaf).seq ((push leaf).seq (swap.seq ((eval (push x)).seq
    (on (unmk.seq ((pop leaf).seq stemInv)) (swap.seq (pop leaf)))))))).cast rfl

/-- **Uncall costs the run it undoes, plus 31.** -/
theorem uncall {q : Tree} (h : RxEv (fork leaf q) x y k) :
    RxEv rtcUncall (fork (fork leaf q) y) (fork (fork leaf q) x) (k + 31) :=
  ((on mk id).seq (eval h.rev)).cast (by omega)

end RxEv

/-! ## The cost of compilation, for loop-free programs -/

/-- The number of `seq`, `tri` and `on` nodes of a RevCore program. -/
def rxCtl : Prog → Nat
  | .atom _ => 0
  | .seq a b | .on a b => rxCtl a + rxCtl b + 1
  | .tri a b c => rxCtl a + rxCtl b + rxCtl c + 1
  | .loop _ a => rxCtl a

/-- A compiled atom costs at most 13 rule applications. -/
theorem rx_atom_cost (a : Atom) (ha : a ≠ .eval) {x y : Tree} {n k : Nat}
    (h : RevCore.exAtomC okNoEval (exRunC n okNoEval) a x = some (y, k)) :
    ∃ j, RxEv (rtcCompile (.atom a)) x y j ∧ j ≤ 13 * k := by
  cases a with
  | swap =>
    rcases x with _ | _ | ⟨u, v⟩ <;> simp [RevCore.exAtomC] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, RxEv.swap, by omega⟩
  | assoc =>
    rcases x with _ | _ | ⟨_ | _ | ⟨u, v⟩, w⟩ <;> simp [RevCore.exAtomC] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, RxEv.assoc, by omega⟩
  | assocInv =>
    rcases x with _ | _ | ⟨u, _ | _ | ⟨v, w⟩⟩ <;> simp [RevCore.exAtomC] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, RxEv.assocInv, by omega⟩
  | stem =>
    simp [RevCore.exAtomC] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, RxEv.stemP, by omega⟩
  | stemInv =>
    rcases x with _ | x | _ <;> simp [RevCore.exAtomC] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, RxEv.stemInv, by omega⟩
  | unit =>
    simp [RevCore.exAtomC] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, RxEv.push _, by omega⟩
  | unitInv =>
    rcases x with _ | _ | ⟨_ | _ | _, x⟩ <;> simp [RevCore.exAtomC] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, RxEv.pop _, by omega⟩
  | eval => exact absurd rfl ha

/-- **Compilation has linear overhead on loop-free programs.** If an eval-free,
loop-free RevCore program `P` maps `x` to `y` executing `k` atoms, its tree
`rtcCompile P` maps `x` to `y` with at most `13 k + 48 c` rule applications, where `c`
is the number of `seq`, `tri` and `on` nodes of `P`. (`13` is the cost of the compiled
`assoc` and `assocInv`, the dearest atoms; `48` that of the `on` wrapper `rtcOnAll` on
a fork.) The structural term is needed: RevCore counts only atoms, so `on` on `△` costs
it nothing, while its tree costs 26. -/
theorem rx_compile_cost : ∀ (P : Prog), P.loopFree = true → P.allowed okNoEval = true →
    ∀ {n : Nat} {x y : Tree} {k : Nat}, exRunC n okNoEval P x = some (y, k) →
      ∃ j, RxEv (rtcCompile P) x y j ∧ j ≤ 13 * k + 48 * rxCtl P
  | .atom a, _, hP, n, x, y, k, h => by
      have ha : a ≠ .eval := by rintro rfl; simp [Prog.allowed, okNoEval] at hP
      cases n with
      | zero => simp [exRunC] at h
      | succ n =>
        simp only [exRunC] at h
        split at h
        · obtain ⟨j, hj, hle⟩ := rx_atom_cost a ha h
          exact ⟨j, hj, by simp only [rxCtl]; omega⟩
        · cases h
  | .seq a b, hL, hP, n, x, z, k, h => by
      simp only [Prog.loopFree, Prog.allowed, Bool.and_eq_true] at hL hP
      cases n with
      | zero => simp [exRunC] at h
      | succ n =>
        simp only [exRunC] at h
        split at h
        · rename_i y i e
          obtain ⟨j, hj, rfl⟩ := RevCore.exAdd_eq_some.1 h
          obtain ⟨ja, ha, hla⟩ := rx_compile_cost a hL.1 hP.1 e
          obtain ⟨jb, hb, hlb⟩ := rx_compile_cost b hL.2 hP.2 hj
          exact ⟨_, ha.seq hb, by simp only [rxCtl]; omega⟩
        · cases h
  | .tri a b c, hL, hP, n, x, y, k, h => by
      simp only [Prog.loopFree, Prog.allowed, Bool.and_eq_true] at hL hP
      cases n with
      | zero => simp [exRunC] at h
      | succ n =>
        simp only [exRunC] at h
        split at h
        · rename_i t s
          cases e : exRunC n okNoEval (exBranch a b c t) (fork t s) with
          | none => rw [e] at h; simp [exTriOut] at h
          | some q =>
            obtain ⟨y', i⟩ := q
            rw [e] at h
            rcases y' with _ | _ | ⟨l, s'⟩
            · simp [exTriOut] at h
            · simp [exTriOut] at h
            · simp only [exTriOut] at h
              rcases t with _ | t | ⟨t₁, t₂⟩ <;> rcases l with _ | l | ⟨l₁, l₂⟩ <;>
                simp only [exSameHead, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
                  Bool.false_eq_true, ite_false, ite_true] at h <;>
                obtain ⟨rfl, rfl⟩ := h <;> simp only [exBranch] at e
              · obtain ⟨j, hj, hle⟩ := rx_compile_cost a hL.1.1 hP.1.1 e
                exact ⟨_, RxEv.triL hj, by simp only [rxCtl]; omega⟩
              · obtain ⟨j, hj, hle⟩ := rx_compile_cost b hL.1.2 hP.1.2 e
                exact ⟨_, RxEv.triS hj, by simp only [rxCtl]; omega⟩
              · obtain ⟨j, hj, hle⟩ := rx_compile_cost c hL.2 hP.2 e
                exact ⟨_, RxEv.triF hj, by simp only [rxCtl]; omega⟩
        · cases h
  | .on a b, hL, hP, n, x, y, k, h => by
      simp only [Prog.loopFree, Prog.allowed, Bool.and_eq_true] at hL hP
      cases n with
      | zero => simp [exRunC] at h
      | succ n =>
        simp only [exRunC] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, RxEv.onAll_leaf, by simp only [rxCtl]; omega⟩
        · rename_i u
          cases e : exRunC n okNoEval a u with
          | none => rw [e] at h; cases h
          | some q =>
            obtain ⟨u', i⟩ := q
            rw [e] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨j, hj, hle⟩ := rx_compile_cost a hL.1 hP.1 e
            exact ⟨_, RxEv.onAll_stem hj, by simp only [rxCtl]; omega⟩
        · rename_i u v
          cases e1 : exRunC n okNoEval a u with
          | none => rw [e1] at h; cases h
          | some q =>
            cases e2 : exRunC n okNoEval b v with
            | none => rw [e1, e2] at h; cases h
            | some q' =>
              obtain ⟨u', i⟩ := q
              obtain ⟨v', i'⟩ := q'
              rw [e1, e2] at h
              simp only [RevCore.exOnF, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨j, hj, hle⟩ := rx_compile_cost a hL.1 hP.1 e1
              obtain ⟨j', hj', hle'⟩ := rx_compile_cost b hL.2 hP.2 e2
              exact ⟨_, RxEv.onAll_fork hj hj', by simp only [rxCtl]; omega⟩
  | .loop _ _, hL, _, _, _, _, _, _ => by simp [Prog.loopFree] at hL

/-! ## Printing and parsing

Display only: nothing below is used by a theorem. -/

/-- A tree in `△` notation, or its size if it is large. -/
def rxShowT (t : Tree) : String :=
  if exNodes t ≤ 24 then exShow t else s!"<{exNodes t} nodes>"

/-- Derived programs printed by name. -/
def rxNames : List (Tree × String) :=
  [(rtcId, "id"), (rtcSwap, "swap"), (rtcAssoc, "assoc"), (rtcAssocInv, "assocInv"),
   (rtcXchg, "xchg"), (rtcMk, "mk"), (rtcUnmk, "unmk"), (rtcCopy, "copy"),
   (rtcUncall, "uncall"), (rtcCall, "call"), (rtcFail, "fail")]

/-- If `t` is `rtcFlipOn a`, then `a`. -/
def rxFlipArg? : Tree → Option Tree
  | fork leaf (fork (stem _) (fork leaf (fork leaf (fork leaf (fork (stem _) a))))) =>
    if fork leaf (fork (stem (rtcPush leaf)) (rtcRot (rtcSeq (rtcPop leaf) a))) = rtcFlipOn a
      then some a else none
  | _ => none

/-- `t = rtcFlipOn a` exactly. -/
def rxFlipOn? (t : Tree) : Option Tree :=
  (rxFlipArg? t).bind fun a => if rtcFlipOn a = t then some a else none

/-- If `t` is `rtcOn a b`, then `(a, b)`. -/
def rxOn? : Tree → Option (Tree × Tree)
  | t@(fork leaf (fork (stem f) g)) => do
    let a ← rxFlipOn? f
    let b ← rxFlipOn? g
    if rtcOn a b = t then some (a, b) else none
  | _ => none

/-- If `t` is `rtcOnAll a b`, then `(a, b)`: read `a` and `b` off the fork branch of its
`tri`, and check. -/
def rxOnAll? : Tree → Option (Tree × Tree)
  | t@(fork leaf (fork (stem _) (fork leaf (fork (stem _) (fork leaf (fork (stem tr) _)))))) =>
    match tr with
    | fork leaf (fork (fork _ _) y) => do
      let (o, _) ← rxOn? y
      let (a, b) ← rxOn? o
      if rtcOnAll a b = t then some (a, b) else none
    | _ => none
  | _ => none

/-- If `t` is `rtcLoop d A`, then `(d, A)`: read `A` off the first step of the count, and
check. -/
def rxLoop? : Tree → Option (Bool × Tree)
  | t@(fork leaf (fork (stem top) _)) =>
    match top with
    | fork leaf (fork (stem _) (fork leaf (fork (stem cnt) _))) =>
      match cnt with
      | fork leaf (fork (stem lift) _) => do
        let (_, A) ← rxOn? lift
        if rtcLoop false A = t then some (false, A)
        else if rtcLoop true A = t then some (true, A) else none
      | _ => none
    | _ => none
  | _ => none

/-- A program tree, decompiled by shape (`o`: inside a `seq` chain, whose closing bracket
the last element prints). -/
partial def rxShowAux (o : Bool) (t : Tree) : String :=
  let cl := if o then "]" else ""
  match (rxNames.find? (·.1 == t)).map (·.2) with
  | some s => s ++ cl
  | none =>
  match rxLoop? t with
  | some (d, A) => s!"loop {d} ({rxShowAux false A})" ++ cl
  | none =>
  match rxOnAll? t with
  | some (a, b) => s!"onAll({rxShowAux false a}, {rxShowAux false b})" ++ cl
  | none =>
  match rxOn? t with
  | some (a, b) => s!"on({rxShowAux false a}, {rxShowAux false b})" ++ cl
  | none =>
  match rxFlipOn? t with
  | some a => s!"flipOn({rxShowAux false a})" ++ cl
  | none =>
  match t with
  | fork leaf (fork (stem a) b) =>
    (if o then "" else "[") ++ rxShowAux false a ++ "; " ++ rxShowAux true b
  | leaf => "eval" ++ cl
  | fork leaf leaf => "stem" ++ cl
  | fork leaf (stem u) => "push " ++ rxShowT u ++ cl
  | fork leaf (fork leaf a) => "rot(" ++ rxShowAux false a ++ ")" ++ cl
  | fork leaf (fork (fork a b) c) =>
    "tri(" ++ rxShowAux false a ++ ", " ++ rxShowAux false b ++ ", " ++ rxShowAux false c ++ ")" ++
      cl
  | fork (stem leaf) leaf => "unstem" ++ cl
  | fork (stem leaf) (stem u) => "pop " ++ rxShowT u ++ cl
  | fork (stem leaf) q => rxShowAux false (fork leaf q) ++ "†" ++ cl
  | t => "fail " ++ rxShowT t ++ cl

/-- **A program tree, readably.** `eval` is `△`; `stem`, `push u`, `rot(a)`, `[a; b; …]`
and `tri(a, b, c)` are the five forward bodies; `unstem` and `pop u` are `stem` and
`push u` backwards, and `p†` is any other program with its marker flipped (`rtcRev`).
Some derived programs are printed by name (`swap`, `on(a, b)`, `onAll(a, b)`,
`loop d (A)`, …). A tree that is no program prints as `fail t`. -/
def rxShowP (p : Tree) : String := rxShowAux false p

/-- Skip spaces. -/
def rxSkip : List Char → List Char
  | ' ' :: cs => rxSkip cs
  | cs => cs

/-- The value of a superscript digit. -/
def rxSupDigit : Char → Option Nat
  | '⁰' => some 0 | '¹' => some 1 | '²' => some 2 | '³' => some 3 | '⁴' => some 4
  | '⁵' => some 5 | '⁶' => some 6 | '⁷' => some 7 | '⁸' => some 8 | '⁹' => some 9
  | _ => none

/-- A superscript numeral at the front, if any. -/
def rxSup : Nat → List Char → Option Nat × List Char
  | acc, c :: cs =>
    match rxSupDigit c with
    | some d => let (n, r) := rxSup (10 * acc + d) cs; (some (n.getD (10 * acc + d)), r)
    | none => (none, c :: cs)
  | _, [] => (none, [])

/-- `t` under `n` stems. -/
def rxStems : Nat → Tree → Tree
  | 0, t => t
  | n + 1, t => stem (rxStems n t)

/-- Parse a tree in `△` notation (`△`, `△t`, `△ⁿt`, `(t, u)`), returning the rest. -/
def rxParseT : Nat → List Char → Option (Tree × List Char)
  | 0, _ => none
  | f + 1, cs =>
    match rxSkip cs with
    | '△' :: r =>
      match rxSup 0 r with
      | (some k, r') => (rxParseT f r').map fun (t, r'') => (rxStems k t, r'')
      | (none, r') =>
        match rxSkip r' with
        | '△' :: _ | '(' :: _ => (rxParseT f r').map fun (t, r'') => (stem t, r'')
        | _ => some (leaf, r')
    | '(' :: r => do
      let (a, r1) ← rxParseT f r
      match rxSkip r1 with
      | ',' :: r2 =>
        let (b, r3) ← rxParseT f r2
        match rxSkip r3 with
        | ')' :: r4 => some (fork a b, r4)
        | _ => none
      | _ => none
    | _ => none

/-- **A tree from `△` notation**, the inverse of `exShow`: `rxTree? "(△△, △³△)"`. -/
def rxTree? (s : String) : Option Tree :=
  match rxParseT (s.length + 1) s.toList with
  | some (t, r) => if rxSkip r = [] then some t else none
  | none => none

/-- A word of letters at the front. -/
def rxWord : List Char → String × List Char
  | c :: cs =>
    if c.isAlpha then let (w, r) := rxWord cs; (String.singleton c ++ w, r) else ("", c :: cs)
  | [] => ("", [])

/-- Named programs known to the parser. -/
def rxNamed (w : String) : Option Tree :=
  if w = "eval" then some rtcEval else if w = "stem" then some rtcStemP
  else if w = "unstem" then some (rtcRev rtcStemP)
  else (rxNames.find? (·.2 == w)).map (·.1)

/-- Programs built from arguments. -/
def rxBuild : String → List Tree → Option Tree
  | "rot", [a] => some (rtcRot a)
  | "tri", [a, b, c] => some (rtcTri a b c)
  | "flipOn", [a] => some (rtcFlipOn a)
  | "on", [a, b] => some (rtcOn a b)
  | "onAll", [a, b] => some (rtcOnAll a b)
  | _, _ => none

/-- Apply trailing `†`s. -/
def rxDaggers : Tree → List Char → Tree × List Char
  | p, ' ' :: r => rxDaggers p r
  | p, '†' :: r => rxDaggers (rtcRev p) r
  | p, r => (p, r)

mutual
/-- Parse a program: a primary, then any number of `†`. -/
def rxParseP : Nat → List Char → Option (Tree × List Char)
  | 0, _ => none
  | f + 1, cs => do
    let (p, r) ← rxParsePrim f cs
    some (rxDaggers p r)
/-- Parse a program without trailing `†`. -/
def rxParsePrim : Nat → List Char → Option (Tree × List Char)
  | 0, _ => none
  | f + 1, cs =>
    match rxSkip cs with
    | '[' :: r => rxParseSeq f r
    | '(' :: r => do
      let (p, r') ← rxParseP f r
      match rxSkip r' with
      | ')' :: r'' => some (p, r'')
      | _ => none
    | r =>
      match rxWord r with
      | ("push", r') => (rxParseT (r'.length + 1) r').map fun (u, r'') => (rtcPush u, r'')
      | ("pop", r') => (rxParseT (r'.length + 1) r').map fun (u, r'') => (rtcPop u, r'')
      | ("loop", r') =>
        let (d, r'') := rxWord (rxSkip r')
        let d? : Option Bool := if d = "false" then some false else if d = "true" then some true
          else none
        match d?, rxSkip r'' with
        | some d, '(' :: r3 => do
          let (A, r4) ← rxParseP f r3
          match rxSkip r4 with
          | ')' :: r5 => some (rtcLoop d A, r5)
          | _ => none
        | _, _ => none
      | (w, r') =>
        match rxSkip r' with
        | '(' :: r'' => do
          let (args, r3) ← rxParseArgs f r''
          let p ← rxBuild w args
          some (p, r3)
        | _ => (rxNamed w).map fun p => (p, r')
/-- Parse `a, b, …)` after an opening parenthesis. -/
def rxParseArgs : Nat → List Char → Option (List Tree × List Char)
  | 0, _ => none
  | f + 1, cs => do
    let (a, r) ← rxParseP f cs
    match rxSkip r with
    | ',' :: r' => (rxParseArgs f r').map fun (as, r'') => (a :: as, r'')
    | ')' :: r' => some ([a], r')
    | _ => none
/-- Parse the rest of `[a; b; …]` after the opening bracket. -/
def rxParseSeq : Nat → List Char → Option (Tree × List Char)
  | 0, _ => none
  | f + 1, cs => do
    let (a, r) ← rxParseP f cs
    match rxSkip r with
    | ';' :: r' => (rxParseSeq f r').map fun (b, r'') => (rtcSeq a b, r'')
    | ']' :: r' => some (a, r')
    | _ => none
end

/-- **A program from text**, e.g. `rxProg? "[push △; swap; pop △]"`. A display aid, not
an exact inverse of `rxShowP`: the printer abbreviates trees over 24 nodes inside `push`
and `pop` as a size, and prints dead programs as `fail t`, which this parser reads only
in the bare form `fail`. -/
def rxProg? (s : String) : Option Tree :=
  match rxParseP (s.length + 1) s.toList with
  | some (p, r) => if rxSkip r = [] then some p else none
  | none => none

#eval IO.println <| exTable <|
  ["text", "tree", "printed back"] ::
  (["[stem; unstem]", "[push △; swap; pop △]", "rot(id)†", "tri(id, [unstem; stem], swap)",
    "on(stem, id)", "onAll(unstem, swap)", "loop false (id)", "[push (△, △³△); copy]",
    "uncall"].map fun s =>
    [s, (rxProg? s).map rxShowT |>.getD "⊥", (rxProg? s).map rxShowP |>.getD "⊥"])
/- Output:
text                           tree                                printed back
[stem; unstem]                 (△, (△(△, △), (△△, △)))             id
[push △; swap; pop △]          <49 nodes>                          [push △; swap; pop △]
rot(id)†                       (△△, (△, (△, (△(△, △), (△△, △)))))  rot(id)†
tri(id, [unstem; stem], swap)  <58 nodes>                          tri(id, [unstem; stem], swap)
on(stem, id)                   <60 nodes>                          mk
onAll(unstem, swap)            <319 nodes>                         onAll(unstem, swap)
loop false (id)                <19719 nodes>                       loop false (id)
[push (△, △³△); copy]          <242 nodes>                         [push (△, △³△); copy]
uncall                         <122 nodes>                         uncall
-/

/- `rtcDouble`, decompiled: RevCore's `doubleP` with its atoms and `on` read back. -/
#eval IO.println (rxShowP rtcDouble)
/- Output:
[[stem; push △; swap; push △]; loop false ([[swap; onAll(swap, id); assoc; tri(onAll(id, [swap; pop △]), onAll(id, [swap; onAll(pop △, id); pop △]), onAll(id, [swap; onAll(pop △, id); pop △])); swap]; onAll(unstem, [stem; stem]); onAll(id, push △); tri(onAll(id, onAll(stem, id)), onAll(id, onAll(push △, id)), onAll(id, onAll(push △, id))); assocInv; onAll(swap, id); assoc]); onAll(unstem, id); pop △; pop △; unstem; unstem]
-/

/- On these samples, printing and parsing back give the same tree (not true in general: see `rxProg?`). -/
#eval ((["[stem; unstem]", "on(stem, id)", "loop false (id)"].map fun s =>
  (rxProg? s).bind fun p => rxProg? (rxShowP p) |>.map (· == p)),
  rxTree? "(△△, △³△)" == some (fork (tag 1) (tag 3)))
/- Output:
([some true, some true, some true], true)
-/

/-! ## Demos

The outputs of the `#eval`s, as printed when this module was checked, are in the
comments under them; `⊥` means no result at fuel `10⁶`. Costs are rule applications
other than `sym`. The `theorem`s are checked by the kernel evaluating the evaluator
(`decide`) and become statements about `RtcRun` through soundness. -/

/-- The least fuel at which `p` gives a result on `x`, by bisection below `2²⁰` (the
evaluator is monotone in fuel, `rxRunC_mono`). -/
def rxFuelNeeded (p x : Tree) : Option Nat :=
  if (rxRunC (2 ^ 20) p x).isSome then some (go 0 (2 ^ 20) 21) else none
where
  /-- Bisection: no result at `lo`, a result at `hi`. -/
  go (lo hi : Nat) : Nat → Nat
  | 0 => hi
  | f + 1 =>
    if lo + 1 ≥ hi then hi else
    let mid := (lo + hi) / 2
    if (rxRunC mid p x).isSome then go lo mid f else go mid hi f

/-! ### Small programs, forwards and backwards -/

theorem rxDemo_swap : RtcRun rtcSwap (fork leaf (stem leaf)) (fork (stem leaf) leaf) :=
  rxRun_sound (n := 10) (by decide)

theorem rxDemo_copy : RtcRun rtcCopy (fork leaf (stem leaf))
    (fork (fork leaf (stem leaf)) (fork leaf (stem leaf))) :=
  rxRun_sound (n := 16) (by decide)

/-- Backwards: the reversal of `copy` takes `(x, x)` to `x`. -/
theorem rxDemo_uncopy : RtcRun (rtcRev rtcCopy) (fork (stem leaf) (stem leaf)) (stem leaf) :=
  rxRun_sound (n := 16) (by decide)

/-- Both directions of `copy` cost 58, at fuel 16 and not below. -/
example : rxApply 16 rtcCopy leaf = some (rtcRev rtcCopy, fork leaf leaf, 58) ∧
    rxApply 16 (rtcRev rtcCopy) (fork leaf leaf) = some (rtcCopy, leaf, 58) ∧
    rxApply 15 rtcCopy leaf = none := by decide

#eval IO.println <| exTable <|
  ["program", "input", "output", "cost", "fuel", "rtcRev p on the output", "cost"] ::
  ([("id", rtcId, tag 2), ("swap", rtcSwap, fork leaf (stem leaf)),
    ("assoc", rtcAssoc, fork (fork leaf (stem leaf)) (tag 2)),
    ("xchg", rtcXchg, fork leaf (fork (stem leaf) (tag 2))),
    ("mk", rtcMk, fork leaf (stem leaf)),
    ("onAll(stem, swap)", rtcOnAll rtcStemP rtcSwap, fork leaf (fork leaf (stem leaf))),
    ("onAll(stem, swap)", rtcOnAll rtcStemP rtcSwap, stem (tag 2)),
    ("copy", rtcCopy, fork (stem leaf) leaf),
    ("copy", rtcCopy, exComb 3),
    ("eval", rtcEval, fork rtcCopy (stem leaf)),
    ("eval", rtcEval, fork (rtcRev rtcCopy) (fork (stem leaf) (stem leaf))),
    ("eval", rtcEval, fork (rtcRev rtcCopy) (fork (stem leaf) leaf))].map fun (nm, p, x) =>
    let r := rxRunC exFuel p x
    let sh : Tree → String := fun
      | fork c y =>
        if exNodes c > 24 then "(" ++ rxShowP c ++ ", " ++ exShow y ++ ")" else exShow (fork c y)
      | t => exShow t
    [nm, sh x, (r.map fun q => sh q.1).getD "⊥", exShowN (r.map Prod.snd),
     exShowN (rxFuelNeeded p x),
     (match r with
      | some (y, _) => ((rxRun exFuel (rtcRev p) y).map sh).getD "⊥"
      | none => "-"),
     (match r with
      | some (y, _) => exShowN (rxCost exFuel (rtcRev p) y)
      | none => "-")])
/- Output:
program            input              output                                cost  fuel  rtcRev p on the output  cost
id                 △△△                △△△                                   3     2     △△△                     3
swap               (△, △△)            (△△, △)                               8     5     (△, △△)                 8
assoc              ((△, △△), △△△)     (△, (△△, △△△))                        13    6     ((△, △△), △△△)          13
xchg               (△, (△△, △△△))     (△△, (△, △△△))                        50    11    (△, (△△, △△△))          50
mk                 (△, △△)            (△△, △△)                              15    6     (△, △△)                 15
onAll(stem, swap)  (△, (△, △△))       (△△, (△△, △))                         57    17    (△, (△, △△))            57
onAll(stem, swap)  △³△                △⁴△                                   42    11    △³△                     42
copy               (△△, △)            ((△△, △), (△△, △))                    58    16    (△△, △)                 58
copy               (((△, △), △), △)   ((((△, △), △), △), (((△, △), △), △))  58    16    (((△, △), △), △)        58
eval               (copy, △△)         (copy†, (△△, △△))                     59    17    (copy, △△)              59
eval               (copy†, (△△, △△))  (copy, △△)                            59    17    (copy†, (△△, △△))       59
eval               (copy†, (△△, △))   ⊥                                     ⊥     ⊥     -                       -
-/

/-! ### Uncall: running a program from the data backwards -/

#eval IO.println <| exTable <|
  ["input", "output", "cost", "cost of rtcDouble on the answer"] ::
  ([0, 2, 6].map fun m =>
    let x := fork rtcDouble (tag m)
    let r := rxRunC exFuel rtcUncall x
    [s!"(rtcDouble, {exShow (tag m)})",
     (match r with
      | some (fork c y, _) => (if c == rtcDouble then "(rtcDouble, " else "(?, ") ++ exShow y ++ ")"
      | _ => "⊥"),
     exShowN (r.map Prod.snd),
     exShowN (rxCost exFuel rtcDouble (tag (m / 2)))])
/- Output:
input             output            cost   cost of rtcDouble on the answer
(rtcDouble, △)    (rtcDouble, △)    2074   2043
(rtcDouble, △△△)  (rtcDouble, △△)   5039   5008
(rtcDouble, △⁶△)  (rtcDouble, △³△)  10969  10938
-/

/-! ### Doubling, and halving by flipping the marker -/

theorem rxDemo_double : RtcRun rtcDouble leaf leaf := rxRun_sound (n := 48) (by decide)

#eval IO.println <| exTable <|
  ["n", "rtcDouble △ⁿ△", "cost", "fuel", "rtcRev rtcDouble △²ⁿ△", "cost", "on △²ⁿ⁺¹△",
    "RevCore atoms", "ratio"] ::
  ([0, 1, 2, 3, 5, 10, 20].map fun n =>
    [toString n, exShowO (rxRun exFuel rtcDouble (tag n)),
     exShowN (rxCost exFuel rtcDouble (tag n)),
     exShowN (rxFuelNeeded rtcDouble (tag n)),
     exShowO (rxRun exFuel (rtcRev rtcDouble) (tag (2 * n))),
     exShowN (rxCost exFuel (rtcRev rtcDouble) (tag (2 * n))),
     exShowO (rxRun exFuel (rtcRev rtcDouble) (tag (2 * n + 1))),
     exShowN (exCost exFuel all doubleP (tag n)),
     exRatio (rxCost exFuel rtcDouble (tag n)) (exCost exFuel all doubleP (tag n))])
/- Output:
n   rtcDouble △ⁿ△  cost   fuel  rtcRev rtcDouble △²ⁿ△  cost   on △²ⁿ⁺¹△  RevCore atoms  ratio
0   △              2043   48    △                      2043   ⊥          37             55.2
1   △△△            5008   58    △△                     5008   ⊥          66             75.9
2   △⁴△            7973   68    △△△                    7973   ⊥          95             83.9
3   △⁶△            10938  78    △³△                    10938  ⊥          124            88.2
5   △¹⁰△           16868  99    △⁵△                    16868  ⊥          182            92.7
10  △²⁰△           31693  154   △¹⁰△                   31693  ⊥          327            96.9
20  △⁴⁰△           61343  264   △²⁰△                   61343  ⊥          617            99.4
-/

/-! ### Loops from `eval`: the overhead -/

/-- Iterate the program `A` from `x` until the end tag of direction `d`: the number of
steps and their total cost (to compare a compiled loop with its body). -/
def rxIterCost (A : Tree) (d : Bool) : Nat → Tree → Option (Nat × Nat)
  | 0, _ => none
  | f + 1, x =>
    match rxRunC exFuel A x with
    | some (y, k) =>
      if RevCore.exTagged (RevCore.endTag d) y then some (1, k)
      else (rxIterCost A d f y).map fun (i, c) => (i + 1, c + k)
    | none => none

/-- The start state of the doubling loop: `(△, (△ⁿ⁺¹△, △))`. -/
def rxDblStart (n : Nat) : Tree := fork leaf (fork (tag (n + 1)) leaf)

#eval IO.println <| exTable <|
  ["n", "steps", "RevCore atoms", "body (compiled), all steps", "loop (compiled)",
    "loop − 3 × body", "per step"] ::
  ([0, 1, 2, 5, 10, 20, 40].map fun n =>
    let x := rxDblStart n
    let body := rtcCompile RevCore.dblBody
    let it := rxIterCost body false 1000 x
    let L := rxCost exFuel (rtcCompile (.loop false RevCore.dblBody)) x
    let extra := match it, L with
      | some (_, c), some l => some (l - 3 * c)
      | _, _ => none
    [toString n, exShowN (it.map Prod.fst),
     exShowN (exCost exFuel all (.loop false RevCore.dblBody) x),
     exShowN (it.map Prod.snd), exShowN L, exShowN extra,
     exRatio extra (it.map Prod.fst)])
/- Output:
n   steps  RevCore atoms  body (compiled), all steps  loop (compiled)  loop − 3 × body  per step
0   1      26             453                         1967             608              608.0
1   2      55             959                         4932             2055             1027.5
2   3      84             1465                        7897             3502             1167.3
5   6      171            2983                        16792            7843             1307.2
10  11     316            5513                        31617            15078            1370.7
20  21     606            10573                       61267            29548            1407.0
40  41     1186           20693                       120567           58488            1426.5
-/

/-! ### Compiling loop-free programs: measured against `rx_compile_cost` -/

#eval IO.println <| exTable <|
  ["program, input", "RevCore atoms k", "seq/tri/on c", "tree cost j", "j / k", "13k + 48c"] ::
  ([("xchg", RevCore.xchg, fork leaf (fork (stem leaf) leaf)),
    ("dblPre", RevCore.dblPre, tag 3),
    ("dblBody", RevCore.dblBody, rxDblStart 3),
    ("dblBody", RevCore.dblBody, fork (fork leaf leaf) (fork (tag 2) (tag 2))),
    ("dblRetag", RevCore.dblRetag, fork (tag 2) (tag 4)),
    ("dblPost", RevCore.dblPost, fork (stem leaf) (fork leaf (tag 6))),
    ("on(idP, idP)", .on RevCore.idP RevCore.idP, leaf)].map fun (nm, P, x) =>
    let k := exCost exFuel okNoEval P x
    let j := rxCost exFuel (rtcCompile P) x
    [s!"{nm}, {exShow x}", exShowN k, toString (rxCtl P), exShowN j, exRatio j k,
     exShowN (k.map fun k => 13 * k + 48 * rxCtl P)])
/- Output:
program, input                 RevCore atoms k  seq/tri/on c  tree cost j  j / k  13k + 48c
xchg, (△, (△△, △))             5                4             87           17.4   257
dblPre, △³△                    4                3             14           3.5    196
dblBody, (△, (△⁴△, △))         26               47            453          17.4   2594
dblBody, ((△, △), (△△△, △△△))  29               47            506          17.4   2633
dblRetag, (△△△, △⁴△)           13               21            245          18.8   1177
dblPost, (△△, (△, △⁶△))        7                6             60           8.6    379
on(idP, idP), △                0                3             26           -      144
-/

/-! ### The graft machine, compiled -/

/-- Whatever the evaluator returns on `(△, △)` is the graft. (The run takes 132013 rule
applications, out of reach of kernel evaluation; the `#eval` below runs it.) -/
theorem rxDemo_graft_sound {y : Tree} {n : Nat}
    (h : rxRun n (rtcCompile (tapeProg tapeGraftM)) (fork leaf leaf) = some y) :
    y = fork (stem leaf) leaf :=
  (rtc_graft _ _).mp (rxRun_sound h)

#eval IO.println <| exTable <|
  ["t", "output", "cost", "RevCore atoms", "ratio", "backwards cost"] ::
  ([leaf, tag 3, fork leaf leaf, fork (fork leaf (stem leaf)) (fork leaf leaf)].map fun t =>
    let P := rtcCompile (tapeProg tapeGraftM)
    let r := rxRunC exFuel P t
    let k := exCost exFuel okNoEval (tapeProg tapeGraftM) t
    [exShow t, exShowO (r.map Prod.fst), exShowN (r.map Prod.snd),
     exShowN k, exRatio (r.map Prod.snd) k,
     exShowN ((r.map Prod.fst).bind fun y => rxCost exFuel (rtcRev P) y)])
/- Output:
t                  output              cost    RevCore atoms  ratio  backwards cost
△                  △△                  107631  2070           52.0   107631
△³△                △⁴△                 146013  2658           54.9   146013
(△, △)             (△△, △)             132013  2442           54.1   132013
((△, △△), (△, △))  ((△△, △△), (△, △))  193571  3382           57.2   193571
-/

/-! ### A machine that walks, compiled -/

#eval IO.println <| exTable <|
  ["block of 1s", "machine steps", "RevCore atoms", "tree cost", "per machine step", "ratio"] ::
  ([1, 2, 4].map fun k =>
    let c : RevCore.RtmCfg := ⟨0, [], 1, List.replicate (k - 1) 1⟩
    let x := RevCore.rtmEnc c
    let a := exCost exFuel okNoEval (RevCore.simRtm RevCore.rtmMarch) x
    let j := rxCost exFuel (rtcCompile (RevCore.simRtm RevCore.rtmMarch)) x
    let st := RevCore.exRtmSteps RevCore.rtmMarch 1000 c
    [toString k, exShowN st, exShowN a, exShowN j, exRatio j st, exRatio j a])
/- Output:
block of 1s  machine steps  RevCore atoms  tree cost  per machine step  ratio
1            3              810            42412      14137.3           52.4
2            5              1413           74025      14805.0           52.4
4            9              2619           137251     15250.1           52.4
-/

end RevTC
end TreeCalculus

/-
# Reversible Turing machines in the two-way tree calculus

Reversible Turing machines compute exactly the computable partial injections
(Bennett 1973; Axelsen and Glück, "What do reversible programs compute?", 2011).
This module simulates every such machine exactly, in the calculus of `RevCore`
without `eval`, on codes of canonical configurations. Getting from arbitrary
trees to tapes and back is `RevTape`; universality for partial injections on
trees needs both and the cited machine result, which is not reproved.

**Machines.** `Rtm` is a machine in Bennett/Morita quadruple form: a list of rules,
read-write `(q, s, s', q')` or move `(q, /, d, q')`, over states and symbols in
`Nat` (blank `0`). `Rtm.WF` is the standard form: no two rules have overlapping
domains (`RtmRule.domDisj`), no two have overlapping ranges (`RtmRule.ranDisj`), no
rule enters the start state `0`, no rule leaves the final state `1`. A
configuration `RtmCfg` is a zipper `(q, L, s, R)` of a two-way infinite tape:
`L` and `R` list the cells left and right of the head, nearest first, up to the
last non-blank cell (`RtmCfg.Canon`; each tape with finitely many non-blank cells
and a head position has exactly one such form). Moving off the listed part reads
a blank (`rtmUncons`), moving a blank onto an empty side drops it (`rtmCons`).
`Rtm.Step` and `Rtm.Reach` are one step and finitely many.

**Codes.** `rtmEnc (q, L, s, R) = (tag q, (L, (tag s, R)))` with the left side
coded as `(rest, top)` and the right side as `(top, rest)`, so that a head move is
`assocInv` or `assoc`. The state is the left part, so the start state `0` is the
loop's start tag `△` and the final state `1` its end tag `△△`.

**The simulator** `simRtm M` is one Janus loop around a loop-free step program
`simBody M`. The step adds an index register `B = 0` (`unit`) and runs three
phases over the rules: phase 1 adds `j + 1` to `B` for the rule `j` that fires
(forward determinism: at most one does; tests are chains of `tri` on the unary
state and symbol, `simWhen`); phase 2 checks `B ≠ 0` and applies rule `j`;
phase 3 subtracts `k + 1` for every rule `k` that can have produced the new state
and symbol (backward determinism: only `j`); then `B = 0` is dropped (`unitInv`).
Registers are rearranged with `xchg`. The blank at the end of a side is made and
removed by `simE`, a Janus conditional whose exit test differs from its entry
test, built from a flag.

* `simWhen`, `sim_when_iff`       a test on a unary numeral; every branch keeps the shape
* `simE`, `sim_E_iff`             `△ ↦ (△, △)`, the identity on other trees except `(△, △)`
* `simMove`, `sim_move_right`, `sim_move_left`   head moves, with blank extension and trimming
* `simAct`, `sim_act_iff`         the effect of one rule on a code
* `sim_phase1_iff`, `sim_phase2_iff`, `sim_phase3_iff`, `simMsum_eq`   the three phases
* `sim_body_iff`                  **one step, exactly: on the code of a canonical
                                  configuration `c`, `Run ok (simBody M) (rtmEnc c) y ↔
                                  ∃ c', M.Step c c' ∧ y = rtmEnc c'`**
* `sim_exact`                     **exact simulation: for `M.WF` and a canonical `c₀` in
                                  state `0`, `Run ok (simRtm M) (rtmEnc c₀) y ↔
                                  ∃ c, M.Reach c₀ c ∧ c.q = 1 ∧ y = rtmEnc c`**
* `allowed_simRtm`                **the fragment: `(simRtm M).allowed okNoEval = true`**, so the
                                  atoms used are `swap`, `assoc`, `assocInv`, `stem`, `stemInv`,
                                  `unit`, `unitInv`, never `eval`
* `loopFree_simBody`              the step program has no loop: one loop in all
* `rtmMarch`, `rtmMarch_wf`, `run_simRtm_march`   non-vacuity: a machine that marks a
                                  block of `1`s and walks to its end, and its simulated run
* `rtmMarch_needs_unit`           no program in a fragment without `unit` performs that run

All results hold in every fragment `ok` that allows the seven atoms (`SimOk ok`),
`okNoEval` and `all` included.

**Not proved here.** The universality of reversible Turing machines is cited.
This module simulates machines on codes of configurations; trees are put on
tapes in `RevTape`, and even there universality on trees rests on the cited
result and an unformalised transport step. The theorems are about canonical configurations; on a code
with a trailing blank `simE` may have no output. The construction uses `swap`
(in `xchg` and in `simE`). No construction without it was found: tests read
the left part of a fork and their branches must keep its shape, so without `swap`
information seems to flow only rightwards in the order of the leaves, while a
machine step needs the state and the head symbol to act on each other.
`swap_necessary` (in `RevNecessary`) is about raw trees and does not settle this for
codes. Avoiding `assoc` and `assocInv` was not attempted. `unit` cannot be
avoided for tapes that grow (`rtmMarch_needs_unit`, from `nLeaves_le`).
-/
import TreeCalculus.RevNecessary

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## The fragment and inversion lemmas -/

/-- `ok` allows every atom except possibly `eval`. -/
class SimOk (ok : Atom → Bool) : Prop where
  ok_of_ne : ∀ a, a ≠ .eval → ok a = true

instance : SimOk okNoEval := ⟨fun a h => by cases a <;> simp_all [okNoEval]⟩
instance : SimOk all := ⟨fun _ _ => rfl⟩

section Basic
variable {ok : Atom → Bool}

theorem SimOk.rev_eq [SimOk ok] (a : Atom) : ok a.rev = ok a := by
  have h := SimOk.ok_of_ne (ok := ok)
  cases a <;> simp [Atom.rev, h]

theorem sim_seq_iff {a b : Prog} {x z : Tree} :
    Run ok (.seq a b) x z ↔ ∃ y, Run ok a x y ∧ Run ok b y z :=
  ⟨fun h => by cases h with | seq h1 h2 => exact ⟨_, h1, h2⟩, fun ⟨_, h1, h2⟩ => .seq h1 h2⟩

theorem sim_swap_iff [SimOk ok] (u v y : Tree) :
    Run ok (.atom .swap) (fork u v) y ↔ y = fork v u :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .swap u v (SimOk.ok_of_ne _ (by decide))⟩

theorem sim_assoc_iff [SimOk ok] (u v w y : Tree) :
    Run ok (.atom .assoc) (fork (fork u v) w) y ↔ y = fork u (fork v w) :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .assoc u v w (SimOk.ok_of_ne _ (by decide))⟩

theorem sim_assocInv_iff [SimOk ok] (u v w y : Tree) :
    Run ok (.atom .assocInv) (fork u (fork v w)) y ↔ y = fork (fork u v) w :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .assocInv u v w (SimOk.ok_of_ne _ (by decide))⟩

theorem sim_stem_iff [SimOk ok] (x y : Tree) :
    Run ok (.atom .stem) x y ↔ y = stem x :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .stem x (SimOk.ok_of_ne _ (by decide))⟩

theorem sim_stemInv_iff [SimOk ok] (x y : Tree) :
    Run ok (.atom .stemInv) x y ↔ x = stem y :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .stemInv y (SimOk.ok_of_ne _ (by decide))⟩

theorem sim_unit_iff [SimOk ok] (x y : Tree) :
    Run ok (.atom .unit) x y ↔ y = fork leaf x :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .unit x (SimOk.ok_of_ne _ (by decide))⟩

theorem sim_unitInv_iff [SimOk ok] (u x y : Tree) :
    Run ok (.atom .unitInv) (fork u x) y ↔ u = leaf ∧ y = x :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl⟩,
   fun ⟨h1, h2⟩ => by subst h1 h2; exact .unitInv _ (SimOk.ok_of_ne _ (by decide))⟩

theorem sim_on_leaf_iff {a b : Prog} (y : Tree) : Run ok (.on a b) leaf y ↔ y = leaf :=
  ⟨fun h => by cases h; rfl, fun h => by subst h; exact .onL⟩

theorem sim_on_stem_iff {a b : Prog} (u y : Tree) :
    Run ok (.on a b) (stem u) y ↔ ∃ u', Run ok a u u' ∧ y = stem u' :=
  ⟨fun h => by cases h with | onS h => exact ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ .onS h⟩

theorem sim_on_fork_iff {a b : Prog} (u v y : Tree) :
    Run ok (.on a b) (fork u v) y ↔ ∃ u' v', Run ok a u u' ∧ Run ok b v v' ∧ y = fork u' v' :=
  ⟨fun h => by cases h with | onF h h' => exact ⟨_, _, h, h', rfl⟩,
   fun ⟨_, _, h, h', e⟩ => e ▸ .onF h h'⟩

/-- The shape of the left part of a fork: `0`, `1`, `2` for a leaf, stem or fork,
`3` if the tree is not a fork. -/
def simLsh : Tree → Nat
  | fork leaf _ => 0
  | fork (stem _) _ => 1
  | fork (fork _ _) _ => 2
  | _ => 3

theorem simLsh_leaf (r : Tree) : simLsh (fork leaf r) = 0 := rfl
theorem simLsh_stem (t r : Tree) : simLsh (fork (stem t) r) = 1 := rfl
theorem simLsh_fork (t₁ t₂ r : Tree) : simLsh (fork (fork t₁ t₂) r) = 2 := rfl

theorem sim_eq_and_lsh (y t : Tree) (n : Nat) :
    (y = t ∧ simLsh y = n) ↔ (y = t ∧ simLsh t = n) := by
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

theorem sim_ex_ex {p q : Tree → Prop} {f : Tree → Tree} :
    (∃ b, (∃ a, p a ∧ b = f a) ∧ q b) ↔ ∃ a, p a ∧ q (f a) :=
  ⟨fun ⟨_, ⟨a, h, e⟩, h'⟩ => ⟨a, h, e ▸ h'⟩, fun ⟨a, h, h'⟩ => ⟨_, ⟨a, h, rfl⟩, h'⟩⟩

theorem sim_tri_leaf_iff {a b c : Prog} (r y : Tree) :
    Run ok (.tri a b c) (fork leaf r) y ↔ Run ok a (fork leaf r) y ∧ simLsh y = 0 :=
  ⟨fun h => by cases h with | triL h => exact ⟨h, rfl⟩,
   fun ⟨h, e⟩ => by
    match y, e with
    | fork leaf _, _ => exact .triL h⟩

theorem sim_tri_stem_iff {a b c : Prog} (t r y : Tree) :
    Run ok (.tri a b c) (fork (stem t) r) y ↔ Run ok b (fork (stem t) r) y ∧ simLsh y = 1 :=
  ⟨fun h => by cases h with | triS h => exact ⟨h, rfl⟩,
   fun ⟨h, e⟩ => by
    match y, e with
    | fork (stem _) _, _ => exact .triS h⟩

theorem sim_tri_fork_iff {a b c : Prog} (t₁ t₂ r y : Tree) :
    Run ok (.tri a b c) (fork (fork t₁ t₂) r) y ↔
      Run ok c (fork (fork t₁ t₂) r) y ∧ simLsh y = 2 :=
  ⟨fun h => by cases h with | triF h => exact ⟨h, rfl⟩,
   fun ⟨h, e⟩ => by
    match y, e with
    | fork (fork _ _) _, _ => exact .triF h⟩

theorem sim_idP_iff [SimOk ok] (x y : Tree) : Run ok idP x y ↔ y = x := by
  simp [idP, sim_seq_iff, sim_stem_iff, sim_stemInv_iff, eq_comm]

theorem sim_xchg_iff [SimOk ok] (t u v y : Tree) :
    Run ok xchg (fork t (fork u v)) y ↔ y = fork u (fork t v) := by
  simp [xchg, sim_seq_iff, sim_assocInv_iff, sim_on_fork_iff, sim_swap_iff, sim_idP_iff,
    sim_assoc_iff]

end Basic

attribute [local simp] simLsh_leaf simLsh_stem simLsh_fork sim_eq_and_lsh sim_ex_ex


/-- The simp set of the inversion lemmas. -/
macro "sim_simp" : tactic => `(tactic| simp [sim_seq_iff, sim_swap_iff, sim_assoc_iff,
  sim_assocInv_iff, sim_stem_iff, sim_stemInv_iff, sim_unit_iff, sim_unitInv_iff,
  sim_on_leaf_iff, sim_on_stem_iff, sim_on_fork_iff, sim_tri_leaf_iff, sim_tri_stem_iff,
  sim_tri_fork_iff, sim_idP_iff, sim_xchg_iff, and_assoc])

/-! ## Small pieces -/

section Pieces
variable {ok : Atom → Bool} [SimOk ok]

/-- On `(x, F)`: add a stem to the flag `F` when `x = △`. -/
def simT1 : Prog := .tri (.on idP (.atom .stem)) idP idP
/-- On `(F, x)`: replace `x` by `(△, x)` when the flag is a stem. -/
def simT2 : Prog := .tri idP (.on idP (.atom .unit)) idP
/-- On `(x, F)`: remove a stem from the flag `F` when `x = (△, △)`. -/
def simU : Prog :=
  .tri idP idP (.seq (.atom .assoc)
    (.seq (.tri (.on idP (.tri (.on idP (.atom .stemInv)) idP idP)) idP idP) (.atom .assocInv)))

/-- **Blank extension.** `simE` sends `△` to `(△, △)` and fixes every other tree
except `(△, △)`, where it has no output. On the code of a trimmed list it pops
the first symbol, reading a blank off the empty list. It is a Janus conditional
with a different exit test, built from a flag: set the flag when the input is
`△`, act on the flag, clear the flag when the output is `(△, △)`. -/
def simE : Prog :=
  .seq (.atom .unit) (.seq (.atom .swap) (.seq simT1 (.seq (.atom .swap) (.seq simT2
    (.seq (.atom .swap) (.seq simU (.seq (.atom .swap) (.atom .unitInv))))))))

/-- What `simE` computes. -/
def simEf : Tree → Tree
  | leaf => fork leaf leaf
  | t => t

theorem sim_E_iff (x y : Tree) : Run ok simE x y ↔ x ≠ fork leaf leaf ∧ y = simEf x := by
  cases x with
  | leaf => simp [simE, simT1, simT2, simU, simEf]; sim_simp
  | stem t => simp [simE, simT1, simT2, simU, simEf]; sim_simp
  | fork u v =>
    cases u <;> cases v <;> simp [simE, simT1, simT2, simU, simEf] <;> sim_simp

/-- What `simE.rev` computes. -/
def simEi : Tree → Tree
  | fork leaf leaf => leaf
  | t => t

theorem simEf_leaf : simEf leaf = fork leaf leaf := rfl
theorem simEf_stem (t : Tree) : simEf (stem t) = stem t := rfl
theorem simEf_fork (u v : Tree) : simEf (fork u v) = fork u v := rfl

attribute [local simp] simEf_leaf simEf_stem simEf_fork

theorem sim_Erev_iff (x y : Tree) : Run ok simE.rev x y ↔ x ≠ leaf ∧ y = simEi x := by
  rw [run_rev_iff SimOk.rev_eq, sim_E_iff]
  rcases x with _ | _ | ⟨_ | _ | _, _ | _ | _⟩ <;> rcases y with _ | _ | ⟨_ | _ | _, _ | _ | _⟩ <;>
    simp [simEf, simEi, eq_comm]

theorem sim_tag_eq_leaf (n : Nat) : tag n = leaf ↔ n = 0 := by cases n <;> simp [tag]

theorem sim_tag_inj {m n : Nat} : tag m = tag n ↔ m = n := by
  induction m generalizing n with
  | zero => cases n <;> simp [tag]
  | succ m ih => cases n <;> simp [tag, ih]

/-- `n` stems: `tag b ↦ tag (b + n)`. -/
def simAdd : Nat → Prog
  | 0 => idP
  | n + 1 => .seq (simAdd n) (.atom .stem)

/-- `n` stems off: `tag b ↦ tag (b - n)`, defined when `n ≤ b`. -/
def simSub : Nat → Prog
  | 0 => idP
  | n + 1 => .seq (.atom .stemInv) (simSub n)

/-- `tag b ↦ tag (b - m + n)`, defined when `m ≤ b`. -/
def simSet (m n : Nat) : Prog := .seq (simSub m) (simAdd n)

theorem sim_add_iff (n b : Nat) (y : Tree) : Run ok (simAdd n) (tag b) y ↔ y = tag (b + n) := by
  induction n generalizing y with
  | zero => simp [simAdd, sim_idP_iff]
  | succ n ih => simp [simAdd, sim_seq_iff, ih, sim_stem_iff, tag]

theorem sim_sub_iff (n b : Nat) (y : Tree) :
    Run ok (simSub n) (tag b) y ↔ n ≤ b ∧ y = tag (b - n) := by
  induction n generalizing b with
  | zero => simp [simSub, sim_idP_iff]
  | succ n ih =>
    cases b with
    | zero => simp [simSub, sim_seq_iff, sim_stemInv_iff, tag]
    | succ b => simp [simSub, sim_seq_iff, sim_stemInv_iff, tag, ih, Nat.succ_sub_succ]

theorem sim_set_iff (m n b : Nat) (y : Tree) :
    Run ok (simSet m n) (tag b) y ↔ m ≤ b ∧ y = tag (b - m + n) := by
  simp [simSet, sim_seq_iff, sim_sub_iff, sim_add_iff, and_assoc]

/-- `simWhen k f`, on `(tag n, X)`: run `f` on `X` when `n = k`, else do nothing.
The test is a chain of `tri`s peeling the numeral; every branch keeps the shape
of the left part, so every exit assertion holds. -/
def simWhen : Nat → Prog → Prog
  | 0, f => .tri (.on idP f) idP idP
  | k + 1, f =>
    .tri idP (.seq (.on (.atom .stemInv) idP) (.seq (simWhen k f) (.on (.atom .stem) idP))) idP

theorem sim_when_iff (k n : Nat) (f : Prog) (X y : Tree) :
    Run ok (simWhen k f) (fork (tag n) X) y ↔
      (n = k ∧ ∃ X', Run ok f X X' ∧ y = fork (tag n) X') ∨ (n ≠ k ∧ y = fork (tag n) X) := by
  induction k generalizing n X y with
  | zero =>
    cases n with
    | zero => simp +contextual [simWhen, tag, sim_tri_leaf_iff, sim_on_fork_iff, sim_idP_iff]
    | succ n => simp +contextual [simWhen, tag, sim_tri_stem_iff, sim_idP_iff]
  | succ k ih =>
    cases n with
    | zero => simp +contextual [simWhen, tag, sim_tri_leaf_iff, sim_idP_iff]
    | succ n =>
      rw [show tag (n + 1) = stem (tag n) from rfl]
      simp +contextual [simWhen, sim_tri_stem_iff, sim_seq_iff, sim_on_fork_iff, sim_stemInv_iff,
        sim_stem_iff, sim_idP_iff, ih, and_assoc, or_and_right, exists_or]
      constructor
      · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
        · exact .inl ⟨h1, h2⟩
        · exact .inr ⟨h1, h2⟩
      · rintro (⟨h1, a, h, rfl⟩ | ⟨h1, rfl⟩)
        · exact .inl ⟨h1, ⟨a, h, rfl⟩, rfl⟩
        · exact .inr ⟨h1, rfl, rfl⟩

end Pieces

attribute [local simp] simEf_leaf simEf_stem simEf_fork


/-! ## Reversible Turing machines -/

/-- Head moves. -/
inductive RtmDir
  | left | right
  deriving DecidableEq, Repr

/-- Rules in quadruple form: read-write `(q, s, s', q')`: in state `q` reading `s`,
write `s'` and go to `q'`; move `(q, /, d, q')`: in state `q`, move the head one
cell in direction `d` and go to `q'`. -/
inductive RtmRule
  | rw (q s s' q' : Nat)
  | mv (q : Nat) (d : RtmDir) (q' : Nat)
  deriving DecidableEq, Repr

/-- A configuration: state `q`, the cells left of the head `L` (nearest first),
the symbol under the head `s`, the cells right of the head `R` (nearest first).
Symbols are numbers, `0` is the blank. The tape is two-way infinite; `L` and `R`
list it up to the last non-blank cell (`RtmCfg.Canon`). -/
structure RtmCfg where
  q : Nat
  L : List Nat
  s : Nat
  R : List Nat
  deriving DecidableEq, Repr

/-- A machine is a finite list of rules. State `0` is the start state, state `1`
the final state. -/
structure Rtm where
  rules : List RtmRule

/-- Push a cell onto a trimmed list: a blank pushed onto the empty list is
dropped. -/
def rtmCons : Nat → List Nat → List Nat
  | 0, [] => []
  | s, l => s :: l

/-- Pop a cell off a list; the empty list gives a blank. -/
def rtmUncons : List Nat → Nat × List Nat
  | [] => (0, [])
  | s :: l => (s, l)

/-- No trailing blank. -/
def rtmTrim : List Nat → Bool
  | [] => true
  | [s] => s != 0
  | _ :: l => rtmTrim l

/-- The configuration lists no trailing blanks: each two-way infinite tape with
finitely many non-blank cells, with a head position, has exactly one such
representation. -/
def RtmCfg.Canon (c : RtmCfg) : Prop := rtmTrim c.L = true ∧ rtmTrim c.R = true

namespace RtmRule

def src : RtmRule → Nat
  | rw q .. => q
  | mv q .. => q

def dst : RtmRule → Nat
  | rw _ _ _ q' => q'
  | mv _ _ q' => q'

/-- The symbol read (read-write rules only). -/
def rd : RtmRule → Option Nat
  | rw _ s _ _ => some s
  | mv .. => none

/-- The symbol written (read-write rules only). -/
def wr : RtmRule → Option Nat
  | rw _ _ s' _ => some s'
  | mv .. => none

def symOk : Option Nat → Nat → Bool
  | none, _ => true
  | some s, s' => s == s'

/-- The rule applies in state `q` reading `s`. -/
def fires (r : RtmRule) (q s : Nat) : Bool := r.src == q && symOk r.rd s

/-- The rule can have produced state `q` with `s` under the head. -/
def lands (r : RtmRule) (q s : Nat) : Bool := r.dst == q && symOk r.wr s

/-- The effect of a rule. -/
def apply : RtmRule → RtmCfg → RtmCfg
  | rw _ _ s' q', c => ⟨q', c.L, s', c.R⟩
  | mv _ .right q', c => ⟨q', rtmCons c.s c.L, (rtmUncons c.R).1, (rtmUncons c.R).2⟩
  | mv _ .left q', c => ⟨q', (rtmUncons c.L).2, (rtmUncons c.L).1, rtmCons c.s c.R⟩

/-- Domains do not overlap (forward determinism, for a pair of rules). -/
def domDisj : RtmRule → RtmRule → Bool
  | rw q s _ _, rw q' s' _ _ => q != q' || s != s'
  | r, r' => r.src != r'.src

/-- Ranges do not overlap (backward determinism, for a pair of rules). -/
def ranDisj : RtmRule → RtmRule → Bool
  | rw _ _ s q, rw _ _ s' q' => q != q' || s != s'
  | r, r' => r.dst != r'.dst

theorem not_fires_of_domDisj {r r' : RtmRule} (h : domDisj r r' = true) (q s : Nat) :
    ¬ (r.fires q s = true ∧ r'.fires q s = true) := by
  cases r <;> cases r' <;> simp_all [domDisj, fires, src, rd, symOk] <;> omega

theorem not_lands_of_ranDisj {r r' : RtmRule} (h : ranDisj r r' = true) (q s : Nat) :
    ¬ (r.lands q s = true ∧ r'.lands q s = true) := by
  cases r <;> cases r' <;> simp_all [ranDisj, lands, dst, wr, symOk] <;> omega

theorem lands_apply (r : RtmRule) (c : RtmCfg) : r.lands (r.apply c).q (r.apply c).s = true := by
  rcases r with _ | ⟨_, _ | _, _⟩ <;> simp [lands, apply, dst, wr, symOk]

end RtmRule

namespace Rtm

/-- One step of the machine. -/
def Step (M : Rtm) (c c' : RtmCfg) : Prop :=
  ∃ r ∈ M.rules, r.fires c.q c.s = true ∧ c' = r.apply c

/-- Finitely many steps. -/
inductive Reach (M : Rtm) : RtmCfg → RtmCfg → Prop
  | refl (c : RtmCfg) : Reach M c c
  | step {c c' c'' : RtmCfg} : M.Step c c' → Reach M c' c'' → Reach M c c''

/-- A reversible Turing machine in standard form: no two rules have overlapping
domains (local forward determinism), no two rules have overlapping ranges
(local backward determinism), no rule enters the start state `0` and no rule
leaves the final state `1`. -/
def WF (M : Rtm) : Prop :=
  M.rules.Pairwise (fun r r' => RtmRule.domDisj r r' = true) ∧
  M.rules.Pairwise (fun r r' => RtmRule.ranDisj r r' = true) ∧
  (∀ r ∈ M.rules, r.dst ≠ 0) ∧ (∀ r ∈ M.rules, r.src ≠ 1)

end Rtm

theorem rtmTrim_cons (s : Nat) (l : List Nat) (h : rtmTrim l = true) :
    rtmTrim (rtmCons s l) = true := by
  rcases l with _ | ⟨t, l⟩
  · cases s <;> simp [rtmCons, rtmTrim]
  · cases s <;> simpa [rtmCons, rtmTrim] using h

theorem rtmTrim_uncons (l : List Nat) (h : rtmTrim l = true) :
    rtmTrim (rtmUncons l).2 = true := by
  rcases l with _ | ⟨s, _ | ⟨t, l⟩⟩ <;> simp_all [rtmUncons, rtmTrim]

theorem rtmCons_uncons (l : List Nat) (h : rtmTrim l = true) :
    rtmCons (rtmUncons l).1 (rtmUncons l).2 = l := by
  rcases l with _ | ⟨s, _ | ⟨t, l⟩⟩
  · rfl
  · cases s <;> simp_all [rtmUncons, rtmCons, rtmTrim]
  · cases s <;> simp [rtmUncons, rtmCons]

theorem RtmRule.canon_apply (r : RtmRule) {c : RtmCfg} (h : c.Canon) : (r.apply c).Canon := by
  obtain ⟨hL, hR⟩ := h
  rcases r with _ | ⟨_, _ | _, _⟩ <;> simp only [RtmRule.apply, RtmCfg.Canon]
  · exact ⟨hL, hR⟩
  · exact ⟨rtmTrim_uncons _ hL, rtmTrim_cons _ _ hR⟩
  · exact ⟨rtmTrim_cons _ _ hL, rtmTrim_uncons _ hR⟩

/-! ## Configurations as trees -/

/-- Cells left of the head, nearest on top: `(rest, top)`. -/
def rtmEL : List Nat → Tree
  | [] => leaf
  | s :: l => fork (rtmEL l) (tag s)

/-- Cells right of the head, nearest on top: `(top, rest)`. -/
def rtmER : List Nat → Tree
  | [] => leaf
  | s :: l => fork (tag s) (rtmER l)

/-- **The code of a configuration**: `(tag q, (L, (tag s, R)))`. The state is the
left part, so the start state `0` is the loop's start tag `△` and the final state
`1` its end tag `△△`. -/
def rtmEnc (c : RtmCfg) : Tree :=
  fork (tag c.q) (fork (rtmEL c.L) (fork (tag c.s) (rtmER c.R)))

theorem rtmEL_inj : ∀ {l l' : List Nat}, rtmEL l = rtmEL l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [rtmEL] at h
  | _ :: _, [], h => by simp [rtmEL] at h
  | _ :: _, _ :: _, h => by
    simp only [rtmEL, Tree.fork.injEq, sim_tag_inj] at h
    rw [rtmEL_inj h.1, h.2]

theorem rtmER_inj : ∀ {l l' : List Nat}, rtmER l = rtmER l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [rtmER] at h
  | _ :: _, [], h => by simp [rtmER] at h
  | _ :: _, _ :: _, h => by
    simp only [rtmER, Tree.fork.injEq, sim_tag_inj] at h
    rw [rtmER_inj h.2, h.1]

theorem rtmEnc_inj {c c' : RtmCfg} (h : rtmEnc c = rtmEnc c') : c = c' := by
  cases c; cases c'
  simp only [rtmEnc, Tree.fork.injEq, sim_tag_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [h1, rtmEL_inj h2, h3, rtmER_inj h4]

section Tape
variable {ok : Atom → Bool} [SimOk ok]

theorem sim_E_ER (l : List Nat) (h : rtmTrim l = true) (y : Tree) :
    Run ok simE (rtmER l) y ↔ y = fork (tag (rtmUncons l).1) (rtmER (rtmUncons l).2) := by
  rw [sim_E_iff]
  rcases l with _ | ⟨s, _ | ⟨t, l⟩⟩
  · simp [rtmER, rtmUncons, tag]
  · cases s <;> simp_all [rtmER, rtmUncons, rtmTrim, tag]
  · simp [rtmER, rtmUncons]

theorem sim_E_EL (l : List Nat) (h : rtmTrim l = true) (y : Tree) :
    Run ok simE (rtmEL l) y ↔ y = fork (rtmEL (rtmUncons l).2) (tag (rtmUncons l).1) := by
  rw [sim_E_iff]
  rcases l with _ | ⟨s, _ | ⟨t, l⟩⟩
  · simp [rtmEL, rtmUncons, tag]
  · cases s <;> simp_all [rtmEL, rtmUncons, rtmTrim, tag]
  · simp [rtmEL, rtmUncons]

theorem sim_Erev_ER (s : Nat) (l : List Nat) (y : Tree) :
    Run ok simE.rev (fork (tag s) (rtmER l)) y ↔ y = rtmER (rtmCons s l) := by
  rw [sim_Erev_iff]
  rcases l with _ | ⟨t, l⟩ <;> cases s <;> simp [rtmER, rtmCons, simEi, tag]

theorem sim_Erev_EL (s : Nat) (l : List Nat) (y : Tree) :
    Run ok simE.rev (fork (rtmEL l) (tag s)) y ↔ y = rtmEL (rtmCons s l) := by
  rw [sim_Erev_iff]
  rcases l with _ | ⟨t, l⟩ <;> cases s <;> simp [rtmEL, rtmCons, simEi, tag]

end Tape

/-! ## One step of the machine -/

section Machine
variable {ok : Atom → Bool} [SimOk ok]

/-- Head moves on `(L, (tag s, R))`: re-associate, then trim the side the head
left (`simE.rev`) and pop the side it entered (`simE`). -/
def simMove : RtmDir → Prog
  | .right => .seq (.atom .assocInv) (.on simE.rev simE)
  | .left => .seq (.on simE simE.rev) (.atom .assoc)

theorem sim_move_right (L R : List Nat) (s : Nat) (hR : rtmTrim R = true) (y : Tree) :
    Run ok (simMove .right) (fork (rtmEL L) (fork (tag s) (rtmER R))) y ↔
      y = fork (rtmEL (rtmCons s L)) (fork (tag (rtmUncons R).1) (rtmER (rtmUncons R).2)) := by
  simp [simMove, sim_seq_iff, sim_assocInv_iff, sim_on_fork_iff, sim_Erev_EL, sim_E_ER _ hR]

theorem sim_move_left (L R : List Nat) (s : Nat) (hL : rtmTrim L = true) (y : Tree) :
    Run ok (simMove .left) (fork (rtmEL L) (fork (tag s) (rtmER R))) y ↔
      y = fork (rtmEL (rtmUncons L).2) (fork (tag (rtmUncons L).1) (rtmER (rtmCons s R))) := by
  simp [simMove, sim_seq_iff, sim_on_fork_iff, sim_E_EL _ hL, sim_Erev_ER, sim_assoc_iff]

/-- The action of a rule on a configuration code. -/
def simAct : RtmRule → Prog
  | .rw q s s' q' => .on (simSet q q') (.on idP (.on (simSet s s') idP))
  | .mv q d q' => .on (simSet q q') (simMove d)

theorem sim_act_iff (r : RtmRule) (c : RtmCfg) (hc : c.Canon) (hf : r.fires c.q c.s = true)
    (y : Tree) : Run ok (simAct r) (rtmEnc c) y ↔ y = rtmEnc (r.apply c) := by
  obtain ⟨hL, hR⟩ := hc
  rcases c with ⟨cq, cL, cs, cR⟩
  rcases r with ⟨q, s, s', q'⟩ | ⟨q, _ | _, q'⟩ <;>
    simp [RtmRule.fires, RtmRule.src, RtmRule.rd, RtmRule.symOk] at hf
  · obtain ⟨rfl, rfl⟩ := hf
    simp [simAct, rtmEnc, RtmRule.apply, sim_on_fork_iff, sim_set_iff, sim_idP_iff]
  · subst hf
    simp [simAct, rtmEnc, RtmRule.apply, sim_on_fork_iff, sim_set_iff, sim_move_left _ _ _ hL]
  · subst hf
    simp [simAct, rtmEnc, RtmRule.apply, sim_on_fork_iff, sim_set_iff, sim_move_right _ _ _ hR]

/-- The layout used for tests on the state and the symbol: `(tag a, (tag s, (B, Z)))`. -/
def simP1 (a s : Nat) (B Z : Tree) : Tree := fork (tag a) (fork (tag s) (fork B Z))

/-- On `simP1 a s B Z`: run `f` on `B` when `a = q` and `s` agrees with `o`. -/
def simGuard (q : Nat) (o : Option Nat) (f : Prog) : Prog :=
  match o with
  | some s => simWhen q (simWhen s (.on f idP))
  | none => simWhen q (.on idP (.on f idP))

theorem sim_guard_iff (q : Nat) (o : Option Nat) (f : Prog) (a s : Nat) (B Z y : Tree) :
    Run ok (simGuard q o f) (simP1 a s B Z) y ↔
      ((q == a && RtmRule.symOk o s) = true ∧ ∃ B', Run ok f B B' ∧ y = simP1 a s B' Z) ∨
      ((q == a && RtmRule.symOk o s) = false ∧ y = simP1 a s B Z) := by
  cases o with
  | none =>
    simp [simGuard, simP1, sim_when_iff, sim_on_fork_iff, sim_idP_iff, RtmRule.symOk]
    by_cases h1 : a = q
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  | some s0 =>
    simp [simGuard, simP1, sim_when_iff, sim_on_fork_iff, sim_idP_iff, RtmRule.symOk]
    by_cases h1 : a = q
    · subst h1
      by_cases h2 : s = s0
      · subst h2; simp
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]

/-- Run `g r k` for the rules `r` of a list in turn, `k` counting from the given
index. -/
def simPhase (g : RtmRule → Nat → Prog) : List RtmRule → Nat → Prog
  | [], _ => idP
  | r :: rs, k => .seq (g r k) (simPhase g rs (k + 1))

/-- The sum of `k + 1` over the rules (at index `k`) that satisfy `p`. -/
def simMsum (p : RtmRule → Bool) : List RtmRule → Nat → Nat
  | [], _ => 0
  | r :: rs, k => (if p r then k + 1 else 0) + simMsum p rs (k + 1)

/-- Phase 1, for the rule at index `k`: if it fires, add `k + 1` to the index register. -/
def simG1 (r : RtmRule) (k : Nat) : Prog := simGuard r.src r.rd (simAdd (k + 1))
/-- Phase 2, for the rule at index `k`: if the index register is `k + 1`, act. -/
def simG2 (r : RtmRule) (k : Nat) : Prog := simWhen (k + 1) (simAct r)
/-- Phase 3, for the rule at index `k`: if it can have produced the current state
and symbol, subtract `k + 1` from the index register. -/
def simG3 (r : RtmRule) (k : Nat) : Prog := simGuard r.dst r.wr (simSub (k + 1))

theorem sim_phase1_iff (rs : List RtmRule) (k a s b : Nat) (Z y : Tree) :
    Run ok (simPhase simG1 rs k) (simP1 a s (tag b) Z) y ↔
      y = simP1 a s (tag (b + simMsum (fun r => r.fires a s) rs k)) Z := by
  induction rs generalizing k b y with
  | nil => simp [simPhase, simMsum, sim_idP_iff]
  | cons r rs ih =>
    simp only [simPhase, simMsum, sim_seq_iff, simG1, sim_guard_iff, sim_add_iff]
    rw [show (r.src == a && RtmRule.symOk r.rd s) = r.fires a s from rfl]
    by_cases h : r.fires a s = true <;>
      simp [h, ih, Nat.add_assoc]

theorem sim_phase3_iff (rs : List RtmRule) (k a s b : Nat) (Z y : Tree) :
    Run ok (simPhase simG3 rs k) (simP1 a s (tag b) Z) y ↔
      simMsum (fun r => r.lands a s) rs k ≤ b ∧
        y = simP1 a s (tag (b - simMsum (fun r => r.lands a s) rs k)) Z := by
  induction rs generalizing k b y with
  | nil => simp [simPhase, simMsum, sim_idP_iff]
  | cons r rs ih =>
    simp only [simPhase, simMsum, sim_seq_iff, simG3, sim_guard_iff, sim_sub_iff]
    rw [show (r.dst == a && RtmRule.symOk r.wr s) = r.lands a s from rfl]
    by_cases h : r.lands a s = true
    · simp only [h, Bool.true_eq_false, false_and, or_false, true_and, ite_true]
      constructor
      · rintro ⟨_, ⟨_, ⟨hk, rfl⟩, rfl⟩, h'⟩
        rw [ih] at h'
        obtain ⟨h1, rfl⟩ := h'
        exact ⟨by omega, by rw [Nat.sub_sub]⟩
      · rintro ⟨h1, rfl⟩
        refine ⟨_, ⟨_, ⟨by omega, rfl⟩, rfl⟩, (ih _ _ _).2 ⟨by omega, by rw [Nat.sub_sub]⟩⟩
    · simp [h, ih]

theorem sim_phase2_low (rs : List RtmRule) (k b : Nat) (hb : b ≤ k) (X y : Tree) :
    Run ok (simPhase simG2 rs k) (fork (tag b) X) y ↔ y = fork (tag b) X := by
  induction rs generalizing k y with
  | nil => simp [simPhase, sim_idP_iff]
  | cons r rs ih =>
    simp [simPhase, sim_seq_iff, simG2, sim_when_iff, show b ≠ k + 1 by omega,
      ih _ (Nat.le_succ_of_le hb)]

theorem sim_phase2_iff (rs : List RtmRule) (k i : Nat) (r : RtmRule) (hi : rs[i]? = some r)
    (X y : Tree) :
    Run ok (simPhase simG2 rs k) (fork (tag (k + i + 1)) X) y ↔
      ∃ X', Run ok (simAct r) X X' ∧ y = fork (tag (k + i + 1)) X' := by
  induction rs generalizing k i y with
  | nil => simp at hi
  | cons r0 rs ih =>
    cases i with
    | zero =>
      simp at hi; subst hi
      simp [simPhase, sim_seq_iff, simG2, sim_when_iff, sim_phase2_low rs (k + 1) (k + 0 + 1) (by omega)]
    | succ i =>
      simp at hi
      have := ih (k + 1) i hi y
      rw [show k + 1 + i + 1 = k + (i + 1) + 1 by omega] at this
      simp [simPhase, sim_seq_iff, simG2, sim_when_iff, this]

theorem simMsum_zero (p : RtmRule → Bool) (rs : List RtmRule) (k : Nat)
    (h : ∀ r ∈ rs, p r = false) : simMsum p rs k = 0 := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    simp [simMsum, h r (List.mem_cons_self ..), ih (k + 1) (fun r' h' => h r' (List.mem_cons_of_mem _ h'))]

theorem simMsum_pos (p : RtmRule → Bool) (rs : List RtmRule) (k : Nat)
    (h : simMsum p rs k ≠ 0) : ∃ (i : Nat) (r : RtmRule), rs[i]? = some r ∧ p r = true := by
  induction rs generalizing k with
  | nil => exact absurd rfl h
  | cons r rs ih =>
    by_cases hr : p r = true
    · exact ⟨0, r, rfl, hr⟩
    · have h' : simMsum p rs (k + 1) ≠ 0 := by simpa [simMsum, hr] using h
      obtain ⟨i, r', hi, hr'⟩ := ih _ h'
      exact ⟨i + 1, r', by simpa using hi, hr'⟩

theorem simMsum_eq (p : RtmRule → Bool) (rs : List RtmRule) (k i : Nat) (r : RtmRule)
    (hpw : rs.Pairwise (fun r r' => ¬ (p r = true ∧ p r' = true)))
    (hi : rs[i]? = some r) (hr : p r = true) : simMsum p rs k = k + i + 1 := by
  induction rs generalizing k i with
  | nil => simp at hi
  | cons r0 rs ih =>
    rw [List.pairwise_cons] at hpw
    cases i with
    | zero =>
      simp at hi; subst hi
      rw [simMsum, simMsum_zero p rs (k + 1) (fun r' h' => by
        have := hpw.1 r' h'; cases e : p r' <;> simp_all)]
      simp [hr]
    | succ i =>
      simp at hi
      have h0 : p r0 = false := by
        have := hpw.1 r (List.mem_of_getElem? hi); cases e : p r0 <;> simp_all
      rw [simMsum, ih (k + 1) i hpw.2 hi]
      simp [h0]; omega

/-- From `(B, (tag q, (L, (tag s, R))))` to `simP1 q s B (L, R)`. -/
def simToP1 : Prog := .seq xchg (.on idP (.seq (.on idP xchg) xchg))
/-- From `simP1 q s B (L, R)` back to `(B, (tag q, (L, (tag s, R))))`. -/
def simToP2 : Prog := .seq (.on idP (.seq xchg (.on idP xchg))) xchg
/-- On `(tag b, X)`: no output when `b = 0`, the identity otherwise. -/
def simNonzero : Prog := .tri (.atom .stemInv) idP idP

/-- The tape of a configuration without the head symbol. -/
def simZ (c : RtmCfg) : Tree := fork (rtmEL c.L) (rtmER c.R)

theorem sim_toP1_iff (B : Tree) (c : RtmCfg) (y : Tree) :
    Run ok simToP1 (fork B (rtmEnc c)) y ↔ y = simP1 c.q c.s B (simZ c) := by
  simp [simToP1, rtmEnc, simP1, simZ, sim_seq_iff, sim_xchg_iff, sim_on_fork_iff, sim_idP_iff]

theorem sim_toP2_iff (B : Tree) (c : RtmCfg) (y : Tree) :
    Run ok simToP2 (simP1 c.q c.s B (simZ c)) y ↔ y = fork B (rtmEnc c) := by
  simp [simToP2, rtmEnc, simP1, simZ, sim_seq_iff, sim_xchg_iff, sim_on_fork_iff, sim_idP_iff]

theorem sim_nonzero_iff (b : Nat) (X y : Tree) :
    Run ok simNonzero (fork (tag b) X) y ↔ b ≠ 0 ∧ y = fork (tag b) X := by
  cases b with
  | zero => simp [simNonzero, tag, sim_tri_leaf_iff, sim_stemInv_iff]
  | succ b =>
    simp +contextual [simNonzero, tag, sim_tri_stem_iff, sim_idP_iff]

/-- Add the index register `B = 0` and move to the test layout. -/
def simPre : Prog := .seq (.atom .unit) simToP1
/-- Check that a rule fired, act, and move back to the test layout. -/
def simMid (M : Rtm) : Prog :=
  .seq simToP2 (.seq simNonzero (.seq (simPhase simG2 M.rules 0) simToP1))
/-- Move back and drop the index register, which must be `0`. -/
def simPost : Prog := .seq simToP2 (.atom .unitInv)

/-- **The step program.** Phase 1 computes the index `j + 1` of the rule that
fires (forward determinism: at most one does), phase 2 applies rule `j`, phase 3
uncomputes the index from the new state and symbol (backward determinism: only
rule `j` can have produced them). -/
def simBody (M : Rtm) : Prog :=
  .seq simPre (.seq (simPhase simG1 M.rules 0) (.seq (simMid M)
    (.seq (simPhase simG3 M.rules 0) simPost)))

theorem sim_pre_iff (c : RtmCfg) (y : Tree) :
    Run ok simPre (rtmEnc c) y ↔ y = simP1 c.q c.s (tag 0) (simZ c) := by
  simp [simPre, sim_seq_iff, sim_unit_iff, sim_toP1_iff, tag]

theorem sim_post_iff (c : RtmCfg) (b : Nat) (y : Tree) :
    Run ok simPost (simP1 c.q c.s (tag b) (simZ c)) y ↔ b = 0 ∧ y = rtmEnc c := by
  simp [simPost, sim_seq_iff, sim_toP2_iff, sim_unitInv_iff, sim_tag_eq_leaf]

theorem sim_mid_zero (M : Rtm) (c : RtmCfg) (y : Tree) :
    ¬ Run ok (simMid M) (simP1 c.q c.s (tag 0) (simZ c)) y := by
  simp [simMid, sim_seq_iff, sim_toP2_iff, sim_nonzero_iff]

theorem sim_mid_iff (M : Rtm) (c : RtmCfg) (hc : c.Canon) (i : Nat) (r : RtmRule)
    (hi : M.rules[i]? = some r) (hf : r.fires c.q c.s = true) (y : Tree) :
    Run ok (simMid M) (simP1 c.q c.s (tag (i + 1)) (simZ c)) y ↔
      y = simP1 (r.apply c).q (r.apply c).s (tag (i + 1)) (simZ (r.apply c)) := by
  have h2 := sim_phase2_iff (ok := ok) M.rules 0 i r hi (rtmEnc c)
  rw [Nat.zero_add] at h2
  simp [simMid, sim_seq_iff, sim_toP2_iff, sim_nonzero_iff, h2, sim_act_iff r c hc hf,
    sim_toP1_iff]

/-- **One step, exactly.** On the code of a canonical configuration, the step
program has an output exactly when the machine can step, and the output is the
code of the next configuration. -/
theorem sim_body_iff (M : Rtm) (hM : M.WF) (c : RtmCfg) (hc : c.Canon) (y : Tree) :
    Run ok (simBody M) (rtmEnc c) y ↔ ∃ c', M.Step c c' ∧ y = rtmEnc c' := by
  obtain ⟨hfwd, hbwd, -, -⟩ := hM
  simp only [simBody, sim_seq_iff, sim_pre_iff, sim_phase1_iff, exists_eq_left, Nat.zero_add]
  constructor
  · rintro ⟨y3, hmid, y4, h3, hpost⟩
    by_cases hF : simMsum (fun r => r.fires c.q c.s) M.rules 0 = 0
    · rw [hF] at hmid; exact absurd hmid (sim_mid_zero M c y3)
    obtain ⟨i, r, hi, hf⟩ := simMsum_pos _ _ _ hF
    have hpw := hfwd.imp (fun h => RtmRule.not_fires_of_domDisj h c.q c.s)
    rw [simMsum_eq _ _ 0 i r hpw hi hf, Nat.zero_add, sim_mid_iff M c hc i r hi hf] at hmid
    subst hmid
    rw [sim_phase3_iff] at h3
    obtain ⟨-, rfl⟩ := h3
    rw [sim_post_iff] at hpost
    exact ⟨_, ⟨r, List.mem_of_getElem? hi, hf, rfl⟩, hpost.2⟩
  · rintro ⟨c', ⟨r, hmem, hf, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
    have hpw := hfwd.imp (fun h => RtmRule.not_fires_of_domDisj h c.q c.s)
    have hpw' := hbwd.imp (fun h => RtmRule.not_lands_of_ranDisj h (r.apply c).q (r.apply c).s)
    have e1 := simMsum_eq _ _ 0 i r hpw hi hf
    have e3 := simMsum_eq _ _ 0 i r hpw' hi (RtmRule.lands_apply r c)
    rw [e1, Nat.zero_add]
    refine ⟨_, (sim_mid_iff M c hc i r hi hf _).2 rfl, _, (sim_phase3_iff _ _ _ _ _ _ _).2
      ⟨by omega, rfl⟩, (sim_post_iff _ _ _).2 ⟨by omega, rfl⟩⟩

end Machine

/-! ## The simulation -/

/-- **The simulator**: one Janus loop around the step program. -/
def simRtm (M : Rtm) : Prog := .loop false (simBody M)

theorem sim_loop_iff {ok : Atom → Bool} (d : Bool) (a : Prog) (x z : Tree) :
    Run ok (.loop d a) x z ↔ Tagged (startTag d) x ∧ Iter ok d a x z :=
  ⟨fun h => by cases h with | loop h1 h2 => exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ => .loop h1 h2⟩

section Simulation
variable {ok : Atom → Bool} [SimOk ok]

theorem rtmEnc_end (c : RtmCfg) : Tagged (endTag false) (rtmEnc c) ↔ c.q = 1 := by
  simp only [rtmEnc, Tagged, endTag]
  exact (sim_tag_inj (n := 1))

theorem rtmEnc_start (c : RtmCfg) : Tagged (startTag false) (rtmEnc c) ↔ c.q = 0 := by
  simp only [rtmEnc, Tagged, startTag]
  exact sim_tag_eq_leaf _

theorem RtmRule.apply_q (r : RtmRule) (c : RtmCfg) : (r.apply c).q = r.dst := by
  rcases r with _ | ⟨_, _ | _, _⟩ <;> rfl

theorem RtmRule.src_of_fires {r : RtmRule} {q s : Nat} (h : r.fires q s = true) : r.src = q := by
  simp only [RtmRule.fires, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem Rtm.Step.canon {M : Rtm} {c c' : RtmCfg} (h : M.Step c c') (hc : c.Canon) : c'.Canon := by
  obtain ⟨r, -, -, rfl⟩ := h
  exact r.canon_apply hc

theorem sim_chain_sound (M : Rtm) (hM : M.WF) {x z : Tree}
    (h : Chain (Run ok (simBody M)) (Mid false) x z) :
    ∀ c, c.Canon → x = rtmEnc c → ∃ c', M.Reach c c' ∧ z = rtmEnc c' := by
  induction h with
  | one hr =>
    intro c hc e; subst e
    obtain ⟨c', hs, rfl⟩ := (sim_body_iff M hM c hc _).1 hr
    exact ⟨c', .step hs (.refl _), rfl⟩
  | cons hr _ _ ih =>
    intro c hc e; subst e
    obtain ⟨c₁, hs, rfl⟩ := (sim_body_iff M hM c hc _).1 hr
    obtain ⟨c', hr', rfl⟩ := ih c₁ (hs.canon hc) rfl
    exact ⟨c', .step hs hr', rfl⟩

theorem sim_chain_complete (M : Rtm) (hM : M.WF) {c c' : RtmCfg} (h : M.Reach c c') :
    c.Canon → c.q ≠ 1 → c'.q = 1 →
      Chain (Run ok (simBody M)) (Mid false) (rtmEnc c) (rtmEnc c') := by
  induction h with
  | refl c => intro _ h1 h2; exact absurd h2 h1
  | @step c c₁ c' hs hr ih =>
    intro hc h1 h2
    have hrun : Run ok (simBody M) (rtmEnc c) (rtmEnc c₁) :=
      (sim_body_iff M hM c hc _).2 ⟨c₁, hs, rfl⟩
    by_cases hq : c₁.q = 1
    · cases hr with
      | refl => exact .one hrun
      | step hs' _ =>
        obtain ⟨r, hmem, hf, -⟩ := hs'
        exact absurd ((RtmRule.src_of_fires hf).trans hq) (hM.2.2.2 r hmem)
    · have h0 : c₁.q ≠ 0 := by
        obtain ⟨r, hmem, -, rfl⟩ := hs
        rw [RtmRule.apply_q]; exact hM.2.2.1 r hmem
      refine .cons hrun ⟨?_, ?_⟩ (ih (hs.canon hc) hq h2)
      · rw [rtmEnc_end]; exact hq
      · rw [rtmEnc_start]; exact h0

/-- **Exact simulation of reversible Turing machines.** For a machine in
standard form and a canonical start configuration in the start state, the
simulator has an output exactly when the machine reaches the final state, and
the output is the code of the final configuration. -/
theorem sim_exact (M : Rtm) (hM : M.WF) (c₀ : RtmCfg) (hc : c₀.Canon) (h0 : c₀.q = 0)
    (y : Tree) :
    Run ok (simRtm M) (rtmEnc c₀) y ↔ ∃ c, M.Reach c₀ c ∧ c.q = 1 ∧ y = rtmEnc c := by
  rw [simRtm, sim_loop_iff, iter_iff_chain]
  constructor
  · rintro ⟨-, hch, hend⟩
    obtain ⟨c, hr, rfl⟩ := sim_chain_sound M hM hch c₀ hc rfl
    exact ⟨c, hr, (rtmEnc_end c).1 hend, rfl⟩
  · rintro ⟨c, hr, h1, rfl⟩
    refine ⟨(rtmEnc_start c₀).2 h0, sim_chain_complete M hM hr hc (by omega) h1,
      (rtmEnc_end c).2 h1⟩

end Simulation

/-! ## The pieces used -/

theorem allowed_simAdd (n : Nat) : (simAdd n).allowed okNoEval = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [simAdd, Prog.allowed, ih, okNoEval]

theorem allowed_simSub (n : Nat) : (simSub n).allowed okNoEval = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [simSub, Prog.allowed, ih, okNoEval]

theorem allowed_simWhen (k : Nat) (f : Prog) (hf : f.allowed okNoEval = true) :
    (simWhen k f).allowed okNoEval = true := by
  induction k with
  | zero => simp [simWhen, Prog.allowed, hf, idP, okNoEval]
  | succ k ih => simp [simWhen, Prog.allowed, ih, idP, okNoEval]

theorem allowed_simGuard (q : Nat) (o : Option Nat) (f : Prog) (hf : f.allowed okNoEval = true) :
    (simGuard q o f).allowed okNoEval = true := by
  cases o <;> simp only [simGuard] <;> apply allowed_simWhen <;>
    (try apply allowed_simWhen) <;> simp [Prog.allowed, hf, idP, okNoEval]

theorem allowed_simAct (r : RtmRule) : (simAct r).allowed okNoEval = true := by
  rcases r with _ | ⟨_, _ | _, _⟩ <;>
    simp [simAct, simSet, Prog.allowed, allowed_simAdd, allowed_simSub, idP, okNoEval] <;> rfl

theorem allowed_simPhase (g : RtmRule → Nat → Prog) (hg : ∀ r k, (g r k).allowed okNoEval = true)
    (rs : List RtmRule) (k : Nat) : (simPhase g rs k).allowed okNoEval = true := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => simp [simPhase, Prog.allowed, hg, ih]

/-- **The fragment.** The simulator uses every atom except `eval`: `swap`,
`assoc`, `assocInv`, `stem`, `stemInv`, `unit`, `unitInv`. -/
theorem allowed_simRtm (M : Rtm) : (simRtm M).allowed okNoEval = true := by
  have h1 := allowed_simPhase simG1 (fun r k => allowed_simGuard _ _ _ (allowed_simAdd _)) M.rules 0
  have h2 := allowed_simPhase simG2 (fun r k => allowed_simWhen _ _ (allowed_simAct r)) M.rules 0
  have h3 := allowed_simPhase simG3 (fun r k => allowed_simGuard _ _ _ (allowed_simSub _)) M.rules 0
  have e1 : simToP1.allowed okNoEval = true := rfl
  have e2 : simToP2.allowed okNoEval = true := rfl
  have e3 : simNonzero.allowed okNoEval = true := rfl
  simp [simRtm, simBody, simPre, simMid, simPost, Prog.allowed, h1, h2, h3, e1, e2, e3, okNoEval]

theorem loopFree_simAdd (n : Nat) : (simAdd n).loopFree = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [simAdd, Prog.loopFree, ih]

theorem loopFree_simSub (n : Nat) : (simSub n).loopFree = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [simSub, Prog.loopFree, ih]

theorem loopFree_simWhen (k : Nat) (f : Prog) (hf : f.loopFree = true) :
    (simWhen k f).loopFree = true := by
  induction k with
  | zero => simp [simWhen, Prog.loopFree, hf, idP]
  | succ k ih => simp [simWhen, Prog.loopFree, ih, idP]

theorem loopFree_simGuard (q : Nat) (o : Option Nat) (f : Prog) (hf : f.loopFree = true) :
    (simGuard q o f).loopFree = true := by
  cases o <;> simp only [simGuard] <;> apply loopFree_simWhen <;>
    (try apply loopFree_simWhen) <;> simp [Prog.loopFree, hf, idP]

theorem loopFree_simAct (r : RtmRule) : (simAct r).loopFree = true := by
  rcases r with _ | ⟨_, _ | _, _⟩ <;>
    simp [simAct, simSet, Prog.loopFree, loopFree_simAdd, loopFree_simSub, idP] <;> rfl

theorem loopFree_simPhase (g : RtmRule → Nat → Prog) (hg : ∀ r k, (g r k).loopFree = true)
    (rs : List RtmRule) (k : Nat) : (simPhase g rs k).loopFree = true := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => simp [simPhase, Prog.loopFree, hg, ih]

/-- **One loop.** The step program has no loop, so the simulator is a single loop
around a loop-free program. -/
theorem loopFree_simBody (M : Rtm) : (simBody M).loopFree = true := by
  have h1 := loopFree_simPhase simG1 (fun r k => loopFree_simGuard _ _ _ (loopFree_simAdd _)) M.rules 0
  have h2 := loopFree_simPhase simG2 (fun r k => loopFree_simWhen _ _ (loopFree_simAct r)) M.rules 0
  have h3 := loopFree_simPhase simG3 (fun r k => loopFree_simGuard _ _ _ (loopFree_simSub _)) M.rules 0
  have e1 : simToP1.loopFree = true := rfl
  have e2 : simToP2.loopFree = true := rfl
  have e3 : simNonzero.loopFree = true := rfl
  simp [simBody, simPre, simMid, simPost, Prog.loopFree, h1, h2, h3, e1, e2, e3]

/-! ## An example -/

/-- A machine that marks the first cell of a block of `1`s with `2` and walks
right to the first blank: `(0, 1, 2, 3)`, `(3, /, →, 2)`, `(2, 1, 1, 3)`, `(2, 0, 0, 1)`. -/
def rtmMarch : Rtm := ⟨[.rw 0 1 2 3, .mv 3 .right 2, .rw 2 1 1 3, .rw 2 0 0 1]⟩

theorem rtmMarch_wf : rtmMarch.WF := by unfold Rtm.WF; decide

/-- **Non-vacuity**: on the block `11`, head on the first `1`, the simulator
outputs the code of the final configuration `2 1 [0]`, and nothing else. -/
theorem run_simRtm_march (y : Tree) :
    Run okNoEval (simRtm rtmMarch) (rtmEnc ⟨0, [], 1, [1]⟩) y ↔
      y = rtmEnc ⟨1, [1, 2], 0, []⟩ := by
  have hr : rtmMarch.Reach ⟨0, [], 1, [1]⟩ ⟨1, [1, 2], 0, []⟩ :=
    .step ⟨.rw 0 1 2 3, by decide, rfl, rfl⟩ <|
    .step ⟨.mv 3 .right 2, by decide, rfl, rfl⟩ <|
    .step ⟨.rw 2 1 1 3, by decide, rfl, rfl⟩ <|
    .step ⟨.mv 3 .right 2, by decide, rfl, rfl⟩ <|
    .step ⟨.rw 2 0 0 1, by decide, rfl, rfl⟩ <| .refl _
  have h := (sim_exact (ok := okNoEval) rtmMarch rtmMarch_wf ⟨0, [], 1, [1]⟩ ⟨rfl, rfl⟩ rfl
    (rtmEnc ⟨1, [1, 2], 0, []⟩)).2 ⟨_, hr, rfl, rfl⟩
  exact ⟨fun h' => h'.det h, fun e => e ▸ h⟩

/-- `unit` is needed for this run, by any program: it adds a leaf to the code
(the tape grows by one cell), and without `unit` no run adds leaves. -/
theorem rtmMarch_needs_unit {ok : Atom → Bool} (h : ok .unit = false) (P : Prog) :
    ¬ Run ok P (rtmEnc ⟨0, [], 1, [1]⟩) (rtmEnc ⟨1, [1, 2], 0, []⟩) := fun hr => by
  have := nLeaves_le h hr
  simp [rtmEnc, rtmEL, rtmER, tag, nLeaves] at this

end RevCore
end TreeCalculus

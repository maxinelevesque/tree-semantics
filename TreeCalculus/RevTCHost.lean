/-
# Tree calculus inside the reversible tree calculus, with its history

Tree calculus loses information only through K, which erases its argument, and
triage, which drops two of its three branches (`Reversible`, wave 3). This module builds
one tree `rhTC` of the nine-rule reversible calculus of `RevTCCore` that runs ordinary
tree calculus: applied to `(p, x)` it evaluates `p x` with a stack machine and returns
the result together with a history of what tree calculus erased and which rules ran
(Landauer's embedding, in the form Bennett used). Forgetting the history gives `Eval`
back, and the reversed tree `rtcRev rhTC` takes the result and the history back to
`(p, x)`.

**The history.** A list of records, newest first, one per machine step, as a tree
`rhHist hs` (the records consed, `(r, H)`, onto the empty history `(△, △)`).
`RhEval a b r hs` is `Eval` with the records of its run; its clauses follow `Eval`'s:

| rule | records | kept material |
|---|---|---|
| leaf, `△ z` | `rhRecEL` | |
| stem, `△u z` | `rhRecES` | |
| K, `(△, y) z` | `rhRecK z` | the erased argument `z` |
| S, `(△x, y) z` | `rhRecS`, then the records of `x z`, `rhRecF1`, those of `y z`, `rhRecF2`, those of `xz yz` | none: the copy of `z` is undone by comparing the two copies |
| triage on `△` | `rhRecTL x y` | the two dropped branches |
| triage on `△u` | `rhRecTS w y`, then those of `x u` | the two dropped branches |
| triage on `(u, v)` | `rhRecTF w x`, those of `y u`, `rhRecF3`, those of `yu v` | the two dropped branches |

This is wave 3's `EvalH` history for `Eval` instead of disp's `EvalD`, linearized in
the order the machine runs. Wave 3 noted the `Eval` version as immediate but did not
state it; it is stated here. The rule tags are part of the record, which
`hist_needs_rules` shows an injective record needs.

**The machine** (`RhSt`, `rhStep`). States evaluate `a b` (`ev a b K H`) or return a value
(`ret v K H`), with a continuation stack `K` of three kinds of frame (`RhFrame`: the two
waits of S and the wait of triage on a fork) and the history `H`. Every step pushes one
record. `rhEnc` writes states as trees whose left part is the loop tag: `△` at the start,
`△△` at the end, a fork while evaluating, a stem `△(v, K)` while returning.

**The host.** `rhBody` is one step: a `tri` on the tag, nested `tri`s on the program, on
the argument (for triage) and on the top frame, each branch ending with a record of the
shape its `tri` requires, then `xchg` pushes the record. The S step copies the argument
with `rtcCopy` (built from `eval`). `rhTC` puts the start tag on `(p, x)`, runs
`rtcLoop false rhBody` (`RevTCLoop`), and takes the result and the history off the end
state. It is built from the derived trees of `RevTCCore` (`rtcSeq`, `rtcTri`, `rtcOn`,
`rtcPush`, `rtcAssoc`, `rtcXchg`, `rtcCopy`, ...), not compiled from RevCore:
`rtcCompile` covers eval-free RevCore programs, and copying is cheaper through `eval`.

**Main results.**

* `rhBody_step`: on the code of every state except the end, the body runs one machine step.
* `RhEval.path`, `rhPath_sound`, `rhMachine_iff`: the machine started on `p x` ends at
  `fin r H` exactly when `RhEval p x r hs` and `H = rhHist hs`.
* `rhTC_iff`: **`RtcRun rhTC (fork p x) y ↔ ∃ r hs, RhEval p x r hs ∧ y = fork r (rhHist hs)`.**
* `rhTC_forget`: `(∃ H, RtcRun rhTC (fork p x) (fork r H)) ↔ Eval p x r`;
  `rhTC_halts_iff`: the host has an output exactly when `p x` evaluates.
* `rhTC_back`: `RtcRun (rtcRev rhTC) (fork r (rhHist hs)) w ↔ w = fork p x`.
* `RhEval.inj`: the result and the history determine `(p, x)`, here as a consequence of
  `rtcRun_inj`; `RhEval.det`: the input determines both; `RhEval.eval`,
  `rhEval_of_eval`: forgetting and recovering the history.
* `rhBennett_iff`: **compute, copy the result, uncompute**:
  `RtcRun rhBennett (fork p x) y ↔ ∃ r, Eval p x r ∧ y = fork r (fork p x)`. So tree
  calculus's evaluation, kept together with its input, is a tree of the reversible
  calculus, and no history is left over.
* Examples: K (`rhTC_K`) and its collision separated (`rhTC_K_collision`), `S K K` as
  the identity with a six-record history (`rhTC_SKK`), negation by triage on `ff` and
  `tt` (`rhTC_not_ff`, `rhTC_not_tt`) and backwards (`rhTC_not_tt_back`), triage on a
  fork through the frame `f3` (`rhTC_triFork`), and Bennett's construction on `not tt`
  (`rhBennett_not_tt`). Together they use every kind of record.

**Not proved here.**

* Nothing is claimed about inputs that are not forks `(p, x)`.
* Cost. By construction the loop makes one iteration per record plus two (start and
  end), but this is not stated in Lean, the loop of `RevTCLoop` runs its body about
  three times per iteration, and `rtcCopy` and the derived pieces have their own costs;
  no bound is proved. The tree is large:
  `rhBody` has 9234 nodes and `rhTC` 130487 (computed with `#eval`, not stated in Lean).
* Only `Eval` (call-by-value, all seven clauses) is hosted, not disp's `EvalD` with its
  K-discard, nor its paused machine (`ReversibleMachine`).
* The history keeps rule tags and padding; no claim is made that it is the smallest
  record making evaluation injective. For a fixed program on the erasure-free fragment
  that question is open (`docs/notes/reversible.md`).
* Running the host needs an evaluator for the nine-rule calculus; none is used here, so
  the examples are proved, not executed.

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.RevTCLoop

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (Tagged startTag endTag Mid Chain)

/-! ## Forward-reading lemmas for the pieces -/

/-- The shape of the left part of a fork, `3` for other trees. -/
def rhLsh : Tree → Nat
  | fork leaf _ => 0
  | fork (stem _) _ => 1
  | fork (fork _ _) _ => 2
  | _ => 3

@[simp] theorem rhLsh_leaf (r : Tree) : rhLsh (fork leaf r) = 0 := rfl
@[simp] theorem rhLsh_stem (t r : Tree) : rhLsh (fork (stem t) r) = 1 := rfl
@[simp] theorem rhLsh_fork (t₁ t₂ r : Tree) : rhLsh (fork (fork t₁ t₂) r) = 2 := rfl

theorem rh_tri_leaf {a b c r y : Tree} :
    RtcRun (rtcTri a b c) (fork leaf r) y ↔ RtcRun a (fork leaf r) y ∧ rhLsh y = 0 := by
  rw [rtcRun_tri_leaf]
  constructor
  · rintro ⟨r', rfl, h⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, e⟩
    match y, e with
    | fork leaf _, _ => exact ⟨_, rfl, h⟩

theorem rh_tri_stem {a b c t r y : Tree} :
    RtcRun (rtcTri a b c) (fork (stem t) r) y ↔ RtcRun b (fork (stem t) r) y ∧ rhLsh y = 1 := by
  rw [rtcRun_tri_stem]
  constructor
  · rintro ⟨t', r', rfl, h⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, e⟩
    match y, e with
    | fork (stem _) _, _ => exact ⟨_, _, rfl, h⟩

theorem rh_tri_fork {a b c t₁ t₂ r y : Tree} :
    RtcRun (rtcTri a b c) (fork (fork t₁ t₂) r) y ↔
      RtcRun c (fork (fork t₁ t₂) r) y ∧ rhLsh y = 2 := by
  rw [rtcRun_tri_fork]
  constructor
  · rintro ⟨s₁, s₂, r', rfl, h⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, e⟩
    match y, e with
    | fork (fork _ _) _, _ => exact ⟨_, _, _, rfl, h⟩

theorem rh_assoc {u v w y : Tree} :
    RtcRun rtcAssoc (fork (fork u v) w) y ↔ y = fork u (fork v w) := by
  rw [rtcRun_assoc_iff]
  constructor
  · rintro ⟨_, _, _, e, rfl⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, _, rfl, rfl⟩

theorem rh_assocInv {u v w y : Tree} :
    RtcRun rtcAssocInv (fork u (fork v w)) y ↔ y = fork (fork u v) w := by
  rw [rtcRun_assocInv_iff]
  constructor
  · rintro ⟨_, _, _, e, rfl⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, _, rfl, rfl⟩

/-- Act on the left part of a fork. -/
def rhL (a : Tree) : Tree := rtcOn a rtcId
/-- Act on the right part of a fork. -/
def rhR (b : Tree) : Tree := rtcOn rtcId b
/-- Remove a stem: `△x ↦ x`. -/
def rhSI : Tree := rtcRev rtcStemP

set_option hygiene false in
/-- The simp set that runs the pieces forwards on concrete shapes. -/
macro "rh_simp" : tactic => `(tactic| simp [rhL, rhR, rhSI, rtcRun_seq_iff, rtcRun_push_iff,
  rtcRun_pop_iff, rtcRun_stemP_iff, rtcRun_stemInv_iff, rtcRun_swap_fork, rtcRun_on_fork,
  rtcRun_xchg_fork, rh_assoc, rh_assocInv, rh_tri_leaf, rh_tri_stem, rh_tri_fork, rtcCopy_iff,
  rtcRun_id_iff, and_assoc, exists_eq_left, rhK, rhRecEL, rhRecES, rhRecK, rhRecS, rhRecTL, rhRecTS,
  rhRecTF, rhRecF1, rhRecF2, rhRecF3])

/-! ## The history -/

/-- Record of the leaf rule `△ z = △z`. -/
def rhRecEL : Tree := fork leaf leaf
/-- Record of the stem rule `△u z = (u, z)`. -/
def rhRecES : Tree := fork (stem leaf) leaf
/-- Record of K, `(△, y) z = y`: keeps the erased argument `z`. -/
def rhRecK (z : Tree) : Tree := fork (fork leaf z) leaf
/-- Record of S, `(△x, y) z`: the start of the step; the copy of `z` is not kept. -/
def rhRecS : Tree := fork (fork (stem leaf) leaf) leaf
/-- Record of triage on a leaf: keeps the two dropped branches `x`, `y`. -/
def rhRecTL (x y : Tree) : Tree := fork (fork (fork leaf (fork x y)) leaf) leaf
/-- Record of triage on a stem: keeps the two dropped branches `w`, `y`. -/
def rhRecTS (w y : Tree) : Tree := fork (fork (fork (stem leaf) (fork w y)) leaf) leaf
/-- Record of triage on a fork: keeps the two dropped branches `w`, `x`. -/
def rhRecTF (w x : Tree) : Tree := fork (fork (fork (fork leaf leaf) (fork w x)) leaf) leaf
/-- Record of S, after `x z` returned: start `y z`. -/
def rhRecF1 : Tree := stem (fork (fork (fork leaf leaf) leaf) leaf)
/-- Record of S, after `y z` returned: apply the first result to the second. -/
def rhRecF2 : Tree := stem (fork (fork (stem leaf) leaf) leaf)
/-- Record of triage on a fork `(u, v)`, after `y u` returned: apply it to `v`. -/
def rhRecF3 : Tree := stem (fork (stem leaf) leaf)

/-- **Evaluation with its history.** `RhEval a b r hs`: `a` applied to `b` gives `r`
(`Eval`), and `hs` lists the records of the run, newest first. -/
inductive RhEval : Tree → Tree → Tree → List Tree → Prop where
  | leaf (z) : RhEval leaf z (stem z) [rhRecEL]
  | stem (u z) : RhEval (stem u) z (fork u z) [rhRecES]
  | k (y z) : RhEval (fork leaf y) z y [rhRecK z]
  | s {x y z xz yz r h₁ h₂ h₃} : RhEval x z xz h₁ → RhEval y z yz h₂ → RhEval xz yz r h₃ →
      RhEval (fork (stem x) y) z r (h₃ ++ rhRecF2 :: h₂ ++ rhRecF1 :: h₁ ++ [rhRecS])
  | tleaf (w x y) : RhEval (fork (fork w x) y) leaf w [rhRecTL x y]
  | tstem {w x y u r h} : RhEval x u r h →
      RhEval (fork (fork w x) y) (stem u) r (h ++ [rhRecTS w y])
  | tfork {w x y u v yu r h₁ h₂} : RhEval y u yu h₁ → RhEval yu v r h₂ →
      RhEval (fork (fork w x) y) (fork u v) r (h₂ ++ rhRecF3 :: h₁ ++ [rhRecTF w x])

/-- Push records onto a history, the first of the list on top. -/
def rhPush : List Tree → Tree → Tree
  | [], H => H
  | r :: rs, H => fork r (rhPush rs H)

/-- The history as a tree: the records on top of the empty history `(△, △)`. -/
def rhHist (hs : List Tree) : Tree := rhPush hs (fork leaf leaf)

theorem rhPush_append (l₁ l₂ : List Tree) (H : Tree) :
    rhPush (l₁ ++ l₂) H = rhPush l₁ (rhPush l₂ H) := by
  induction l₁ with
  | nil => rfl
  | cons r rs ih => simp [rhPush, ih]

/-! ## The machine -/

/-- Continuation frames. -/
inductive RhFrame where
  /-- S: `x z` is running; then run `y z`. -/
  | f1 (y z : Tree)
  /-- S: `y z` is running; then apply `xz` to its result. -/
  | f2 (xz : Tree)
  /-- Triage on `(u, v)`: `y u` is running; then apply its result to `v`. -/
  | f3 (v : Tree)

/-- The continuation as a tree. -/
def rhK : List RhFrame → Tree
  | [] => leaf
  | .f1 y z :: K => fork (fork y z) (rhK K)
  | .f2 xz :: K => fork (stem xz) (rhK K)
  | .f3 v :: K => stem (fork v (rhK K))

/-- Machine states. -/
inductive RhSt where
  | start (p x : Tree)
  | ev (a b : Tree) (K : List RhFrame) (H : Tree)
  | ret (v : Tree) (K : List RhFrame) (H : Tree)
  | fin (r H : Tree)

/-- States as trees. The left part is the loop tag: `△` at the start, `△△` at the end,
a fork when evaluating, a stem `△(v, K)` when returning. -/
def rhEnc : RhSt → Tree
  | .start p x => fork leaf (fork p x)
  | .ev a b K H => fork (fork (fork a b) (rhK K)) H
  | .ret v K H => fork (stem (fork v (rhK K))) H
  | .fin r H => fork (stem leaf) (fork (stem (fork leaf r)) H)

/-- One step, pushing one record. -/
def rhStep : RhSt → RhSt
  | .start p x => .ev p x [] (fork leaf leaf)
  | .ev leaf b K H => .ret (stem b) K (fork rhRecEL H)
  | .ev (stem u) b K H => .ret (fork u b) K (fork rhRecES H)
  | .ev (fork leaf y) b K H => .ret y K (fork (rhRecK b) H)
  | .ev (fork (stem x) y) b K H => .ev x b (.f1 y b :: K) (fork rhRecS H)
  | .ev (fork (fork w x) y) leaf K H => .ret w K (fork (rhRecTL x y) H)
  | .ev (fork (fork w x) y) (stem u) K H => .ev x u K (fork (rhRecTS w y) H)
  | .ev (fork (fork w x) y) (fork u v) K H => .ev y u (.f3 v :: K) (fork (rhRecTF w x) H)
  | .ret v [] H => .fin v H
  | .ret v (.f1 y z :: K) H => .ev y z (.f2 v :: K) (fork rhRecF1 H)
  | .ret v (.f2 xz :: K) H => .ev xz v K (fork rhRecF2 H)
  | .ret v (.f3 u :: K) H => .ev v u K (fork rhRecF3 H)
  | .fin r H => .fin r H

/-! ## The host program -/

/-- Start: `(△, (p, x)) ↦ (△, (((p, x), △), △))`. -/
def rhStart : Tree :=
  rhR (rtcSeq (rtcPush leaf) (rtcSeq rtcSwap (rtcSeq (rtcPush leaf) rtcSwap)))

/-- Evaluating with a leaf program: `ret (△b) K`, record `(△, △)`. -/
def rhEL : Tree :=
  rhR (rtcSeq rtcAssocInv (rtcSeq (rhL (rtcSeq (rhL rtcStemP) rtcStemP)) (rtcPush leaf)))

/-- Evaluating with a stem program `△u`: `ret (u, b) K`. -/
def rhES : Tree :=
  rtcSeq (rhL rhSI) (rtcSeq rtcAssocInv (rtcSeq rtcAssocInv (rtcSeq (rhL rtcStemP)
    (rtcSeq (rtcPush leaf) (rtcPush (stem leaf))))))

/-- K, `(△, y) b`: `ret y K`, keeping `b` in the record. -/
def rhEK : Tree := rhR (rtcSeq rtcXchg (rhR (rtcSeq rtcAssocInv (rhL rtcStemP))))

/-- S, `(△x, y) b`: copy `b`, evaluate `x b` under the frame `f1 y b`. -/
def rhESS : Tree :=
  rtcSeq (rhL rhSI) (rtcSeq (rhR (rhR (rhL rtcCopy))) (rtcSeq (rhR (rhR rtcAssoc))
    (rtcSeq (rhR rtcXchg) (rtcSeq rtcAssocInv (rtcSeq (rhR rtcAssocInv)
    (rtcSeq (rhR rtcAssocInv) (rtcSeq rtcAssocInv (rtcSeq (rtcPush leaf) (rtcPush (stem leaf))))))))))

/-- Triage on a leaf: `ret w K`, keeping `x`, `y`. -/
def rhETL : Tree :=
  rhR (rtcSeq rtcAssoc (rtcSeq rtcXchg (rtcSeq (rhR rtcXchg) (rtcSeq rtcAssocInv
    (rhR (rtcSeq rtcAssocInv (rhL rtcStemP)))))))

/-- Triage on a stem `△u`: evaluate `x u`, keeping `w`, `y`. -/
def rhETS : Tree :=
  rtcSeq (rhL rhSI) (rtcSeq (rhR rtcAssoc) (rtcSeq rtcXchg (rtcSeq (rhR rtcXchg)
    (rtcSeq (rhR (rhR rtcXchg)) (rtcSeq (rhR rtcXchg) (rtcSeq rtcAssocInv
    (rtcSeq (rhR rtcAssocInv) (rtcSeq (rhR rtcAssocInv) (rtcPush (stem leaf))))))))))

/-- Triage on a fork `(u, v)`: evaluate `y u` under the frame `f3 v`, keeping `w`, `x`. -/
def rhETF : Tree :=
  rtcSeq rtcXchg (rtcSeq (rhR rtcAssoc) (rtcSeq (rhR (rhR rtcXchg)) (rtcSeq (rhR rtcXchg)
    (rtcSeq (rhR rtcAssocInv) (rtcSeq (rhR (rhR (rtcSeq rtcAssocInv (rhL rtcStemP))))
    (rtcSeq (rhR rtcAssocInv) (rtcPush (fork leaf leaf))))))))

/-- Triage: dispatch on the argument. -/
def rhET : Tree :=
  rtcSeq (rhR rtcXchg) (rtcSeq rtcXchg (rtcSeq (rtcTri rhETL rhETS rhETF)
    (rtcSeq rtcAssocInv (rhR (rtcPush leaf)))))

/-- A fork program: dispatch on its left part (K, S or triage). -/
def rhEF : Tree :=
  rtcSeq rtcAssoc (rtcSeq (rtcTri rhEK rhESS rhET) (rtcSeq rtcAssocInv (rhR (rtcPush leaf))))

/-- Evaluating: dispatch on the program. On `((a, b), K), H)` it returns
`(record, state)` with a fork as record. -/
def rhEv : Tree :=
  rtcSeq rtcAssoc (rtcSeq rtcAssoc (rtcSeq (rtcTri rhEL rhES rhEF) rtcAssocInv))

/-- Returning to the empty continuation: the end state, the value in the record. -/
def rhRN : Tree := rhR (rhR (rtcPush (stem leaf)))

/-- Returning to `f3 u`: evaluate `v u`. -/
def rhR3 : Tree :=
  rtcSeq (rhL rhSI) (rtcSeq rtcXchg (rtcSeq rtcAssocInv (rtcSeq (rhL rtcAssocInv)
    (rtcSeq (rtcPush leaf) (rtcPush (stem leaf))))))

/-- Returning to `f2 xz`: evaluate `xz v`. -/
def rhRF2 : Tree :=
  rtcSeq (rhL rhSI) (rtcSeq (rhR rtcXchg) (rtcSeq rtcAssocInv (rtcSeq rtcAssocInv
    (rtcSeq (rtcPush leaf) (rtcPush (stem leaf))))))

/-- Returning to `f1 y z`: evaluate `y z` under `f2 v`. -/
def rhRF1 : Tree :=
  rtcSeq (rhR rtcXchg) (rtcSeq (rhR (rhL rtcStemP)) (rtcSeq (rhR rtcAssocInv)
    (rtcSeq rtcAssocInv (rtcSeq (rtcPush leaf) (rtcPush (fork leaf leaf))))))

/-- Returning to an S frame: dispatch on its kind. -/
def rhRF : Tree :=
  rtcSeq rtcAssoc (rtcSeq (rtcTri rtcFail rhRF2 rhRF1) (rtcSeq rtcAssocInv (rhR (rtcPush leaf))))

/-- Returning: dispatch on the continuation. On `(△(v, K), H)` it returns
`(record, state)` with a stem as record. -/
def rhRet : Tree :=
  rtcSeq (rhL rhSI) (rtcSeq (rhL rtcSwap) (rtcSeq rtcAssoc (rtcSeq (rtcTri rhRN rhR3 rhRF)
    (rtcSeq rtcAssocInv (rhL rtcStemP)))))

/-- The loop body: dispatch on the tag, then push the record. -/
def rhBody : Tree := rtcSeq (rtcTri rhStart rhRet rhEv) rtcXchg

/-- **One step.** On the code of every state but the end, the body runs `rhStep`. -/
theorem rhBody_step (s : RhSt) (hs : ∀ r H, s ≠ .fin r H) :
    RtcRun rhBody (rhEnc s) (rhEnc (rhStep s)) := by
  rcases s with ⟨p, x⟩ | ⟨a, b, K, H⟩ | ⟨v, K, H⟩ | ⟨r, H⟩
  · simp [rhBody, rhEnc, rhStep, rhStart]
    rh_simp
  · rcases a with _ | u | ⟨_ | x | ⟨w, x⟩, y⟩
    · simp [rhBody, rhEnc, rhStep, rhEv, rhEL]; rh_simp
    · simp [rhBody, rhEnc, rhStep, rhEv, rhES]; rh_simp
    · simp [rhBody, rhEnc, rhStep, rhEv, rhEF, rhEK]; rh_simp
    · simp [rhBody, rhEnc, rhStep, rhEv, rhEF, rhESS]; rh_simp
    · rcases b with _ | u | ⟨u, v⟩
      · simp [rhBody, rhEnc, rhStep, rhEv, rhEF, rhET, rhETL]; rh_simp
      · simp [rhBody, rhEnc, rhStep, rhEv, rhEF, rhET, rhETS]; rh_simp
      · simp [rhBody, rhEnc, rhStep, rhEv, rhEF, rhET, rhETF]; rh_simp
  · rcases K with _ | ⟨f | f | f, K⟩
    · simp [rhBody, rhEnc, rhStep, rhK, rhRet, rhRN]; rh_simp
    · simp [rhBody, rhEnc, rhStep, rhK, rhRet, rhRF, rhRF1]; rh_simp
    · simp [rhBody, rhEnc, rhStep, rhK, rhRet, rhRF, rhRF2]; rh_simp
    · simp [rhBody, rhEnc, rhStep, rhK, rhRet, rhR3]; rh_simp
  · exact absurd rfl (hs r H)

/-! ## Evaluation with history is evaluation -/

/-- Forgetting the history gives tree calculus's evaluation. -/
theorem RhEval.eval {a b r : Tree} {hs : List Tree} (h : RhEval a b r hs) : Eval a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih₁ ih₂ ih₃ => exact .s ih₁ ih₂ ih₃
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih₁ ih₂ => exact .tfork ih₁ ih₂

/-- Every evaluation has a history. -/
theorem rhEval_of_eval {a b r : Tree} (h : Eval a b r) : ∃ hs, RhEval a b r hs := by
  induction h with
  | leaf z => exact ⟨_, .leaf z⟩
  | stem u z => exact ⟨_, .stem u z⟩
  | k y z => exact ⟨_, .k y z⟩
  | s _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, h₁⟩ := ih₁; obtain ⟨_, h₂⟩ := ih₂; obtain ⟨_, h₃⟩ := ih₃
    exact ⟨_, .s h₁ h₂ h₃⟩
  | tleaf w x y => exact ⟨_, .tleaf w x y⟩
  | tstem _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .tstem h⟩
  | tfork _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁; obtain ⟨_, h₂⟩ := ih₂
    exact ⟨_, .tfork h₁ h₂⟩

/-- The history is determined by the input. -/
theorem RhEval.det {a b r r' : Tree} {hs hs' : List Tree} (h : RhEval a b r hs)
    (h' : RhEval a b r' hs') : r = r' ∧ hs = hs' := by
  induction h generalizing r' hs' with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | s _ _ _ ih₁ ih₂ ih₃ =>
    cases h' with
    | s g₁ g₂ g₃ =>
      obtain ⟨rfl, rfl⟩ := ih₁ g₁
      obtain ⟨rfl, rfl⟩ := ih₂ g₂
      obtain ⟨rfl, rfl⟩ := ih₃ g₃
      exact ⟨rfl, rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl⟩
  | tstem _ ih => cases h' with | tstem g => obtain ⟨rfl, rfl⟩ := ih g; exact ⟨rfl, rfl⟩
  | tfork _ _ ih₁ ih₂ =>
    cases h' with
    | tfork g₁ g₂ =>
      obtain ⟨rfl, rfl⟩ := ih₁ g₁
      obtain ⟨rfl, rfl⟩ := ih₂ g₂
      exact ⟨rfl, rfl⟩

/-! ## Runs of the machine -/

/-- The states that are evaluating or returning. -/
def RhSt.Live : RhSt → Prop
  | .ev .. => True
  | .ret .. => True
  | _ => False

/-- `RhPath n s t`: `n` steps from `s` reach `t`, each taken from a live state. -/
inductive RhPath : Nat → RhSt → RhSt → Prop where
  | zero (s : RhSt) : RhPath 0 s s
  | succ {n : Nat} {s t : RhSt} : s.Live → RhPath n (rhStep s) t → RhPath (n + 1) s t

theorem RhPath.trans {m n : Nat} {s t u : RhSt} (h : RhPath m s t) (h' : RhPath n t u) :
    RhPath (n + m) s u := by
  induction h with
  | zero => exact h'
  | succ hs _ ih => exact .succ hs (ih h')

theorem RhPath.one {s : RhSt} (hs : s.Live) : RhPath 1 s (rhStep s) := .succ hs (.zero _)

/-- A path out of a state other than its end takes a first step. -/
theorem RhPath.first {n : Nat} {s t : RhSt} (h : RhPath n s t) (hne : s ≠ t) :
    ∃ n', n = n' + 1 ∧ RhPath n' (rhStep s) t := by
  cases h with
  | zero => exact absurd rfl hne
  | succ _ h => exact ⟨_, rfl, h⟩

theorem RhPath.from_fin {n : Nat} {r H : Tree} {t : RhSt} (h : RhPath n (.fin r H) t) :
    t = .fin r H := by
  cases h with
  | zero => rfl
  | succ hs _ => exact absurd hs id

/-- **Completeness of the machine.** A run with history `hs` takes the machine from
evaluating `a b` to returning `r`, with `hs` pushed onto the history. -/
theorem RhEval.path {a b r : Tree} {hs : List Tree} (h : RhEval a b r hs) :
    ∀ K H, ∃ n, RhPath n (.ev a b K H) (.ret r K (rhPush hs H)) := by
  induction h with
  | leaf z => intro K H; exact ⟨1, RhPath.one trivial⟩
  | stem u z => intro K H; exact ⟨1, RhPath.one trivial⟩
  | k y z => intro K H; exact ⟨1, RhPath.one trivial⟩
  | tleaf w x y => intro K H; exact ⟨1, RhPath.one trivial⟩
  | @s x y z xz yz r h₁ h₂ h₃ _ _ _ ih₁ ih₂ ih₃ =>
    intro K H
    obtain ⟨n₁, p₁⟩ := ih₁ (.f1 y z :: K) (fork rhRecS H)
    obtain ⟨n₂, p₂⟩ := ih₂ (.f2 xz :: K) (fork rhRecF1 (rhPush h₁ (fork rhRecS H)))
    obtain ⟨n₃, p₃⟩ := ih₃ K (fork rhRecF2 (rhPush h₂ (fork rhRecF1 (rhPush h₁ (fork rhRecS H)))))
    have e : rhPush (h₃ ++ rhRecF2 :: h₂ ++ rhRecF1 :: h₁ ++ [rhRecS]) H =
        rhPush h₃ (fork rhRecF2 (rhPush h₂ (fork rhRecF1 (rhPush h₁ (fork rhRecS H))))) := by
      simp [rhPush_append, rhPush]
    rw [e]
    exact ⟨_, (RhPath.one (s := .ev (fork (Tree.stem x) y) z K H) trivial).trans
      (p₁.trans ((RhPath.one (s := .ret xz (.f1 y z :: K) _) trivial).trans
      (p₂.trans ((RhPath.one (s := .ret yz (.f2 xz :: K) _) trivial).trans p₃))))⟩
  | @tstem w x y u r h₁ _ ih =>
    intro K H
    obtain ⟨n₁, p₁⟩ := ih K (fork (rhRecTS w y) H)
    have e : rhPush (h₁ ++ [rhRecTS w y]) H = rhPush h₁ (fork (rhRecTS w y) H) := by
      simp [rhPush_append, rhPush]
    rw [e]
    exact ⟨_, (RhPath.one (s := .ev (fork (fork w x) y) (Tree.stem u) K H) trivial).trans p₁⟩
  | @tfork w x y u v yu r h₁ h₂ _ _ ih₁ ih₂ =>
    intro K H
    obtain ⟨n₁, p₁⟩ := ih₁ (.f3 v :: K) (fork (rhRecTF w x) H)
    obtain ⟨n₂, p₂⟩ := ih₂ K (fork rhRecF3 (rhPush h₁ (fork (rhRecTF w x) H)))
    have e : rhPush (h₂ ++ rhRecF3 :: h₁ ++ [rhRecTF w x]) H =
        rhPush h₂ (fork rhRecF3 (rhPush h₁ (fork (rhRecTF w x) H))) := by
      simp [rhPush_append, rhPush]
    rw [e]
    exact ⟨_, (RhPath.one (s := .ev (fork (fork w x) y) (fork u v) K H) trivial).trans
      (p₁.trans ((RhPath.one (s := .ret yu (.f3 v :: K) _) trivial).trans p₂))⟩

/-- **Soundness of the machine.** If the machine, evaluating `a b`, reaches an end, then
`a b` has a run with some history `hs`, and the machine first returns its result with
`hs` pushed, in fewer steps. -/
theorem rhPath_sound : ∀ (N n : Nat), n ≤ N → ∀ {a b : Tree} {K : List RhFrame} {H r' H' : Tree},
    RhPath n (.ev a b K H) (.fin r' H') →
    ∃ r hs m, m < n ∧ RhEval a b r hs ∧ RhPath m (.ret r K (rhPush hs H)) (.fin r' H') := by
  intro N
  induction N with
  | zero =>
    intro n hn a b K H r' H' h
    obtain ⟨n', rfl, -⟩ := h.first (by simp)
    omega
  | succ N ih =>
    intro n₀ hn a b K H r' H' h₀
    obtain ⟨n, rfl, h⟩ := h₀.first (by simp)
    -- one more step from a `ret` state
    have back : ∀ {m : Nat} {v : Tree} {K : List RhFrame} {H : Tree}, K ≠ [] →
        RhPath m (.ret v K H) (.fin r' H') → ∃ m', m = m' + 1 ∧
          RhPath m' (rhStep (.ret v K H)) (.fin r' H') := by
      intro m v K H hK hp
      exact hp.first (by cases K <;> simp_all)
    rcases a with _ | u | ⟨_ | x | ⟨w, x⟩, y⟩
    · exact ⟨_, _, n, by omega, .leaf b, h⟩
    · exact ⟨_, _, n, by omega, .stem u b, h⟩
    · exact ⟨_, _, n, by omega, .k y b, h⟩
    · obtain ⟨xz, h₁, m₁, hm₁, e₁, p₁⟩ := ih n (by omega) h
      obtain ⟨k₁, rfl, q₁⟩ := back (by simp) p₁
      obtain ⟨yz, h₂, m₂, hm₂, e₂, p₂⟩ := ih k₁ (by omega) q₁
      obtain ⟨k₂, rfl, q₂⟩ := back (by simp) p₂
      obtain ⟨r, h₃, m₃, hm₃, e₃, p₃⟩ := ih k₂ (by omega) q₂
      exact ⟨r, _, m₃, by omega, .s e₁ e₂ e₃, by simpa [rhPush_append, rhPush] using p₃⟩
    · rcases b with _ | u | ⟨u, v⟩
      · exact ⟨_, _, n, by omega, .tleaf w x y, h⟩
      · obtain ⟨r, h₁, m₁, hm₁, e₁, p₁⟩ := ih n (by omega) h
        exact ⟨r, _, m₁, by omega, .tstem e₁, by simpa [rhPush_append, rhPush] using p₁⟩
      · obtain ⟨yu, h₁, m₁, hm₁, e₁, p₁⟩ := ih n (by omega) h
        obtain ⟨k₁, rfl, q₁⟩ := back (by simp) p₁
        obtain ⟨r, h₂, m₂, hm₂, e₂, p₂⟩ := ih k₁ (by omega) q₁
        exact ⟨r, _, m₂, by omega, .tfork e₁ e₂, by simpa [rhPush_append, rhPush] using p₂⟩

/-- **The machine computes evaluation with history.** From `start p x` it reaches an end
`fin r H` exactly when `p x` evaluates to `r` with history `hs` and `H` is that history. -/
theorem rhMachine_iff (p x r H : Tree) :
    (∃ n, RhPath n (rhStep (.start p x)) (.fin r H)) ↔
      ∃ hs, RhEval p x r hs ∧ H = rhHist hs := by
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨r₁, hs, m, -, e, hp⟩ := rhPath_sound n n (Nat.le_refl _) h
    obtain ⟨m', -, hp⟩ := hp.first (by simp)
    cases hp.from_fin
    exact ⟨hs, e, rfl⟩
  · rintro ⟨hs, e, rfl⟩
    obtain ⟨n, h⟩ := e.path [] (fork leaf leaf)
    exact ⟨_, h.trans (RhPath.one trivial)⟩

/-! ## The loop runs the machine -/

/-- Only the end state carries the end tag. -/
theorem rhEnc_end (t : RhSt) : Tagged (endTag false) (rhEnc t) ↔ ∃ r H, t = .fin r H := by
  rcases t with _ | _ | ⟨v, K, H⟩ | _ <;> simp [rhEnc, Tagged, endTag]

/-- Untagged codes are live states. -/
theorem rhEnc_mid (t : RhSt) (h : Mid false (rhEnc t)) : t.Live := by
  rcases t with _ | _ | _ | _ <;> simp_all [rhEnc, Mid, Tagged, endTag, startTag, RhSt.Live]

/-- Live states are untagged. -/
theorem rhLive_mid {t : RhSt} (h : t.Live) : Mid false (rhEnc t) := by
  rcases t with _ | _ | ⟨v, K, H⟩ | _ <;> simp_all [rhEnc, Mid, Tagged, endTag, startTag, RhSt.Live]

theorem rhLive_not_fin {t : RhSt} (h : t.Live) : ∀ r H, t ≠ .fin r H := by
  rintro r H rfl; exact h

/-- Chains of the body from an encoded state follow the machine. -/
theorem rhChain_sound {x z : Tree} (h : Chain (RtcRun rhBody) (Mid false) x z) :
    ∀ s : RhSt, (∀ r H, s ≠ .fin r H) → x = rhEnc s →
      ∃ n t, RhPath n (rhStep s) t ∧ z = rhEnc t := by
  induction h with
  | one h =>
    intro s hs e
    subst e
    exact ⟨0, _, .zero _, rtcRun_det (rhBody_step s hs) h⟩
  | cons h hm _ ih =>
    intro s hs e
    subst e
    have e := rtcRun_det (rhBody_step s hs) h
    subst e
    have hl := rhEnc_mid _ hm
    obtain ⟨n, t, hp, rfl⟩ := ih (rhStep s) (rhLive_not_fin hl) rfl
    exact ⟨n + 1, t, .succ hl hp, rfl⟩

/-- Paths of the machine are chains of the body. -/
theorem rhChain_complete {n : Nat} {s t : RhSt} (h : RhPath n s t) :
    ∀ x, RtcRun rhBody x (rhEnc s) → Chain (RtcRun rhBody) (Mid false) x (rhEnc t) := by
  induction h with
  | zero => intro x hx; exact .one hx
  | succ hl _ ih =>
    intro x hx
    exact .cons hx (rhLive_mid hl) (ih _ (rhBody_step _ (rhLive_not_fin hl)))

/-! ## The host -/

/-- Leave the loop: `(△△, (△(△, r), H)) ↦ (r, H)`. -/
def rhPost : Tree := rtcSeq (rtcPop (stem leaf)) (rhL (rtcSeq rhSI (rtcPop leaf)))

/-- **The host.** Applied to `(p, x)`, it runs tree calculus's `p x` reversibly and returns
the result with the history: `(p, x) ↦ (r, H)`. -/
def rhTC : Tree := rtcSeq (rtcPush leaf) (rtcSeq (rtcLoop false rhBody) rhPost)

/-- Leaving the loop. -/
theorem rhPost_fin (r H : Tree) : RtcRun rhPost (rhEnc (.fin r H)) (fork r H) := by
  simp [rhPost, rhEnc]; rh_simp

/-- **Tree calculus runs inside the reversible calculus, with its history.** The tree
`rhTC` maps `(p, x)` to `y` exactly when `p x` evaluates in tree calculus to some `r`
with history `hs`, and `y = (r, H)` with `H` the history as a tree. -/
theorem rhTC_iff (p x y : Tree) :
    RtcRun rhTC (fork p x) y ↔ ∃ r hs, RhEval p x r hs ∧ y = fork r (rhHist hs) := by
  constructor
  · intro h
    obtain ⟨s₀, h₀, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_push_iff] at h₀; subst h₀
    obtain ⟨z, hl, hp⟩ := rtcRun_seq_iff.mp h
    obtain ⟨-, hc, ht⟩ := rtcLoop_iff_chain.mp hl
    obtain ⟨n, t, hpath, rfl⟩ := rhChain_sound hc (.start p x) (by simp) rfl
    obtain ⟨r, H, rfl⟩ := (rhEnc_end t).mp ht
    obtain ⟨hs, e, rfl⟩ := (rhMachine_iff p x r H).mp ⟨n, hpath⟩
    exact ⟨r, hs, e, rtcRun_det (rhPost_fin r _) hp⟩
  · rintro ⟨r, hs, e, rfl⟩
    obtain ⟨n, hpath⟩ := (rhMachine_iff p x r (rhHist hs)).mpr ⟨hs, e, rfl⟩
    refine (rtcRun_push_iff.mpr rfl).seq ((rtcLoop_iff_chain.mpr
      ⟨(show Tagged (startTag false) (fork leaf (fork p x)) from rfl), ?_, ?_⟩).seq
      (rhPost_fin r _))
    · exact rhChain_complete hpath _ (rhBody_step (.start p x) (by simp))
    · exact (rhEnc_end _).mpr ⟨_, _, rfl⟩

/-- The output for a given run with history. -/
theorem rhTC_of {p x r : Tree} {hs : List Tree} (h : RhEval p x r hs) (y : Tree) :
    RtcRun rhTC (fork p x) y ↔ y = fork r (rhHist hs) := by
  rw [rhTC_iff]
  constructor
  · rintro ⟨r', hs', h', rfl⟩
    obtain ⟨rfl, rfl⟩ := h.det h'
    rfl
  · rintro rfl; exact ⟨r, hs, h, rfl⟩

/-- **Forgetting the history gives tree calculus's evaluation.** The host has an output
on `(p, x)` exactly when `p x` evaluates, and the left part of the output is the result. -/
theorem rhTC_forget (p x r : Tree) : (∃ H, RtcRun rhTC (fork p x) (fork r H)) ↔ Eval p x r := by
  constructor
  · rintro ⟨H, h⟩
    obtain ⟨r', hs, e, he⟩ := (rhTC_iff p x _).mp h
    cases he
    exact e.eval
  · intro e
    obtain ⟨hs, h⟩ := rhEval_of_eval e
    exact ⟨_, (rhTC_of h _).mpr rfl⟩

/-- The host has an output exactly when tree calculus evaluation terminates. -/
theorem rhTC_halts_iff (p x : Tree) : (∃ y, RtcRun rhTC (fork p x) y) ↔ ∃ r, Eval p x r := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨r, hs, e, -⟩ := (rhTC_iff p x y).mp h
    exact ⟨r, e.eval⟩
  · rintro ⟨r, e⟩
    obtain ⟨H, h⟩ := (rhTC_forget p x r).mpr e
    exact ⟨_, h⟩

/-- **Running backwards recovers the input.** The reversed host, `rtcRev rhTC` (the same
tree with its outer marker flipped), maps the result and the history back to `(p, x)`,
and to nothing else. -/
theorem rhTC_back {p x r : Tree} {hs : List Tree} (h : RhEval p x r hs) (w : Tree) :
    RtcRun (rtcRev rhTC) (fork r (rhHist hs)) w ↔ w = fork p x := by
  rw [rtcRun_rev_iff]
  have h₀ := (rhTC_of h _).mpr rfl
  exact ⟨fun h₁ => rtcRun_inj h₀ h₁, fun e => e ▸ h₀⟩

/-- **The history map is injective**: the result and the history determine the program and
the argument. Here it is a consequence of the host being a tree of the reversible
calculus (`rtcRun_inj`). -/
theorem RhEval.inj {a b a' b' r : Tree} {hs : List Tree} (h : RhEval a b r hs)
    (h' : RhEval a' b' r hs) : a = a' ∧ b = b' := by
  have e := rtcRun_inj ((rhTC_of h _).mpr rfl) ((rhTC_of h' _).mpr rfl)
  cases e
  exact ⟨rfl, rfl⟩

/-! ## Erasing the history: compute, copy, uncompute -/

/-- **Bennett's construction.** Run the host, copy the result, and run the host backwards
on the result and the history: `(p, x) ↦ (r, (p, x))`. -/
def rhBennett : Tree :=
  rtcSeq rhTC (rtcSeq (rhL rtcCopy) (rtcSeq rtcAssoc (rhR (rtcRev rhTC))))

/-- **Tree calculus's evaluation as a reversible map without garbage.** `rhBennett`
maps `(p, x)` to `y` exactly when `p x` evaluates to some `r` and `y = (r, (p, x))`. -/
theorem rhBennett_iff (p x y : Tree) :
    RtcRun rhBennett (fork p x) y ↔ ∃ r, Eval p x r ∧ y = fork r (fork p x) := by
  constructor
  · intro h
    obtain ⟨y₁, h₁, h⟩ := rtcRun_seq_iff.mp h
    obtain ⟨r, hs, e, rfl⟩ := (rhTC_iff p x y₁).mp h₁
    obtain ⟨y₂, h₂, h⟩ := rtcRun_seq_iff.mp h
    simp only [rhL, rtcRun_on_fork, rtcCopy_iff, rtcRun_id_iff] at h₂
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h₂
    obtain ⟨y₃, h₃, h⟩ := rtcRun_seq_iff.mp h
    rw [rh_assoc] at h₃; subst h₃
    simp only [rhR, rtcRun_on_fork, rtcRun_id_iff, rhTC_back e] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨_, e.eval, rfl⟩
  · rintro ⟨r, e, rfl⟩
    obtain ⟨hs, h⟩ := rhEval_of_eval e
    have h₂ : RtcRun (rhL rtcCopy) (fork r (rhHist hs)) (fork (fork r r) (rhHist hs)) := by
      simp [rhL, rtcCopy_iff]
    have h₄ : RtcRun (rhR (rtcRev rhTC)) (fork r (fork r (rhHist hs))) (fork r (fork p x)) := by
      simp [rhR, rhTC_back h]
    exact ((rhTC_of h _).mpr rfl).seq (h₂.seq ((rh_assoc.mpr rfl).seq h₄))

/-! ## Examples -/

/-- K: `(△, y) z = y`, erasing `z`; the history keeps it. -/
theorem rhTC_K (y z out : Tree) :
    RtcRun rhTC (fork (fork leaf y) z) out ↔ out = fork y (rhHist [rhRecK z]) :=
  rhTC_of (.k y z) out

/-- K's collision `△△△ △ = △△△ (△△) = △` (`eval_k_collision`) is separated by the
history, and running backwards tells the two inputs apart. -/
theorem rhTC_K_collision :
    RtcRun rhTC (fork (fork leaf leaf) leaf) (fork leaf (rhHist [rhRecK leaf])) ∧
    RtcRun rhTC (fork (fork leaf leaf) (stem leaf)) (fork leaf (rhHist [rhRecK (stem leaf)])) ∧
    rhHist [rhRecK leaf] ≠ rhHist [rhRecK (stem leaf)] :=
  ⟨(rhTC_K _ _ _).mpr rfl, (rhTC_K _ _ _).mpr rfl, by simp [rhHist, rhPush, rhRecK]⟩

/-- `S K K`, the identity built from S and K. -/
def rhSKK : Tree := fork (stem kT) kT

/-- **S K K runs as the identity**, with a six-record history: S starts, `K z`, the first
branch returns, `K z` again, the second returns, and K erases its argument `K z`. -/
theorem rhTC_SKK (z out : Tree) :
    RtcRun rhTC (fork rhSKK z) out ↔
      out = fork z (rhHist [rhRecK (fork leaf z), rhRecF2, rhRecES, rhRecF1, rhRecES, rhRecS]) :=
  rhTC_of (.s (.stem leaf z) (.stem leaf z) (.k z (fork leaf z))) out

/-- Boolean negation (`notT`, by triage) on `ff`: the two dropped branches are kept. -/
theorem rhTC_not_ff (out : Tree) :
    RtcRun rhTC (fork notT ff) out ↔ out = fork tt (rhHist [rhRecTL (fork leaf leaf) leaf]) :=
  rhTC_of (.tleaf _ _ _) out

/-- Boolean negation on `tt`: triage on a stem, then K. -/
theorem rhTC_not_tt (out : Tree) :
    RtcRun rhTC (fork notT tt) out ↔
      out = fork ff (rhHist [rhRecK leaf, rhRecTS (stem leaf) leaf]) :=
  rhTC_of (.tstem (.k leaf leaf)) out

/-- And backwards: the reversed host maps the result and history of `not tt` to
`(not, tt)`. -/
theorem rhTC_not_tt_back (w : Tree) :
    RtcRun (rtcRev rhTC) (fork ff (rhHist [rhRecK leaf, rhRecTS (stem leaf) leaf])) w ↔
      w = fork notT tt :=
  rhTC_back (.tstem (.k leaf leaf)) w

/-- Triage on a fork: `((△, △), △) (u, v) = △u v = (u, v)`. -/
theorem rhTC_triFork (u v out : Tree) :
    RtcRun rhTC (fork (fork (fork leaf leaf) leaf) (fork u v)) out ↔
      out = fork (fork u v) (rhHist [rhRecES, rhRecF3, rhRecEL, rhRecTF leaf leaf]) :=
  rhTC_of (.tfork (.leaf u) (.stem u v)) out

/-- Bennett's construction on `not tt`: `(not, tt) ↦ (ff, (not, tt))`. -/
theorem rhBennett_not_tt (y : Tree) :
    RtcRun rhBennett (fork notT tt) y ↔ y = fork ff (fork notT tt) := by
  rw [rhBennett_iff]
  constructor
  · rintro ⟨r, e, rfl⟩; rw [Eval.det e not_tt]
  · rintro rfl; exact ⟨_, not_tt, rfl⟩

end RevTC
end TreeCalculus

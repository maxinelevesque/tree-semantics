/-
# Trees on tapes: reversible Turing machines compute on trees

`sim_exact` (in `RevUniversal`) simulates every reversible Turing machine in standard
form on codes of configurations. This module puts trees on tapes and takes them
off again inside the calculus, without `eval`, so that every partial function on
trees that some such machine computes is a program of the eval-free fragment.

**The code.** A tree is written on the tape in postfix (reverse Polish) form over
the symbols `1`, `2`, `3`: `tapeSyms △ = 1`, `tapeSyms (△t) = tapeSyms t 2`,
`tapeSyms (t, u) = tapeSyms t tapeSyms u 3`. No blank occurs, so the code is a
canonical right side of a tape (`tapeSyms_trim`), and a stack machine reads it
back (`tapeParse_syms`), so the code is injective (`tapeSyms_inj`). Postfix rather
than prefix because of the direction of the serializer below: its loop writes the
code backwards, one symbol at a time on top of the output.

**The I/O convention.** `Rtm.Computes M f`: started in state `0` with the head on
a blank, the code of `t` right of it and nothing else on the tape
(`⟨0, [], 0, tapeSyms t⟩`), `M` reaches a configuration in state `1` exactly when
`f t = some u`, and that configuration is `⟨1, [], 0, tapeSyms u⟩`.

**The serializer** `serP` is one Janus loop on states `(tag, (S, O))`: a stack `S`
of pending subtrees and the output `O`, coded as a tape side. Each round pops a
tree, writes its symbol on top of `O` and pushes its children (the right child on
top). A round is invertible from the symbol on top of `O`. The tag is computed
in each round with `tri`: the start tag `△` when `O` is empty, the end tag `△△`
when `S` is empty, `(△, △)` otherwise. The loop's branches end with a marker of
the shape of the popped tree (the exit assertion of `tri` demands it), and the
marker is removed by a test on the symbol just written (`simWhen`).

* `tapeSyms`, `tapeSyms_inj`, `tapeSyms_trim`   the postfix code: injective, no blanks
* `ser_chain`                     the loop on one subtree: from `t` on top of the stack it
                                  writes `tapeSyms t` and pops `t`, through untagged states
* `ser_iff`                       **the serializer, exactly: `Run ok serP t y ↔
                                  y = rtmEnc ⟨0, [], 0, tapeSyms t⟩`**
* `ser_rev_iff`, `serBack_iff`    **the read-back `serBack` (state `1` to `0`, then
                                  `serP.rev`): `Run ok serBack (rtmEnc ⟨1, [], 0, tapeSyms u⟩) y ↔
                                  y = u`**
* `Rtm.Computes`                  the I/O convention
* `tape_universal`                **universality on trees: for `M.WF` and `M.Computes f`,
                                  `Run ok (tapeProg M) t y ↔ f t = some y`, where
                                  `tapeProg M = serP; simRtm M; serBack`**
* `allowed_tapeProg`              **`(tapeProg M).allowed okNoEval = true`: no `eval`**
* `Rtm.Computes.inj`              only partial injections are computed
* `ser_example`, `tapeGraftM`, `tapeGraftM_computes`, `tape_graft`   non-vacuity: a
                                  five-rule machine that replaces the leftmost leaf by `△△`,
                                  and the program built from it

All results hold in every fragment `ok` that allows the seven non-eval atoms
(`SimOk ok`), `okNoEval` and `all` included.

**Not proved here.** That reversible Turing machines compute every computable
partial injection (Bennett 1973; Axelsen and Glück 2011) is cited, not proved.
`tape_universal` is about the partial functions on trees that a machine in
standard form computes in the sense of `Rtm.Computes`; with the cited theorem
(transported to this code of trees and this I/O convention, which is a routine
but unformalised step), this makes the eval-free fragment universal for
computable partial injections on trees. No machine is constructed here beyond the
example, and nothing here is about machines whose final tape holds anything
besides the output code.
-/
import TreeCalculus.RevUniversal

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Trees as symbol lists -/

/-- **The code of a tree**, in postfix form: the symbol of a node (`1` leaf,
`2` stem, `3` fork) follows the codes of its children. -/
def tapeSyms : Tree → List Nat
  | leaf => [1]
  | stem t => tapeSyms t ++ [2]
  | fork t u => tapeSyms t ++ tapeSyms u ++ [3]

/-- Read a postfix code with a stack. -/
def tapeParse : List Nat → List Tree → Option (List Tree)
  | [], st => some st
  | 1 :: l, st => tapeParse l (leaf :: st)
  | 2 :: l, a :: st => tapeParse l (stem a :: st)
  | 3 :: l, u :: t :: st => tapeParse l (fork t u :: st)
  | _, _ => none

theorem tapeParse_syms (t : Tree) (l : List Nat) (st : List Tree) :
    tapeParse (tapeSyms t ++ l) st = tapeParse l (t :: st) := by
  induction t generalizing l st with
  | leaf => rfl
  | stem a ih => simp [tapeSyms, List.append_assoc, ih, tapeParse]
  | fork a b iha ihb => simp [tapeSyms, List.append_assoc, iha, ihb, tapeParse]

theorem tapeSyms_inj {t u : Tree} (h : tapeSyms t = tapeSyms u) : t = u := by
  have h1 := tapeParse_syms t [] []
  have h2 := tapeParse_syms u [] []
  rw [h, h2] at h1
  simpa [tapeParse] using h1.symm

theorem tapeSyms_ne_nil (t : Tree) : tapeSyms t ≠ [] := by
  cases t <;> simp [tapeSyms]

theorem tapeSyms_pos (t : Tree) : ∀ s ∈ tapeSyms t, s ≠ 0 := by
  induction t with
  | leaf => simp [tapeSyms]
  | stem a ih =>
    intro s hs
    simp only [tapeSyms, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact ih s hs
    · decide
  | fork a b iha ihb =>
    intro s hs
    simp only [tapeSyms, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · exact iha s hs
    · exact ihb s hs
    · decide

theorem tapeTrim_of_pos : ∀ (l : List Nat), (∀ s ∈ l, s ≠ 0) → rtmTrim l = true
  | [], _ => rfl
  | [s], h => by simpa [rtmTrim] using h s (by simp)
  | _ :: t :: l, h => by
    simp only [rtmTrim]
    exact tapeTrim_of_pos (t :: l) (fun s hs => h s (List.mem_cons_of_mem _ hs))

theorem tapeSyms_trim (t : Tree) : rtmTrim (tapeSyms t) = true :=
  tapeTrim_of_pos _ (tapeSyms_pos t)

/-! ## The serializer -/

attribute [local simp] simLsh_leaf simLsh_stem simLsh_fork sim_eq_and_lsh sim_ex_ex

/-- A stack of trees: `[]` is `△`, `t :: S` is `(t, S)`. -/
def serL : List Tree → Tree
  | [] => leaf
  | t :: S => fork t (serL S)

/-- The loop tag of a state with stack `S` and output `O`: the start tag `△`
when nothing has been written, the end tag `△△` when the stack is empty, and
`(△, △)` otherwise. -/
def serTag : List Tree → List Nat → Tree
  | _, [] => leaf
  | [], _ :: _ => stem leaf
  | _ :: _, _ :: _ => fork leaf leaf

/-- A state of the loop: `(tag, (stack, output))`, the output coded like the
right side of a tape. -/
def serSt (S : List Tree) (O : List Nat) : Tree := fork (serTag S O) (fork (serL S) (rtmER O))

/-- `O ↦ (tag e, O)`. -/
def serPush (e : Nat) : Prog := .seq (.atom .unit) (.on (simAdd e) idP)

/-- Remove the tag, which is `△` if the output is `△` and `(△, △)` otherwise. -/
def serUntag : Prog :=
  .seq xchg (.on idP (.seq (.atom .swap) (.seq (.tri idP idP (.on idP (.atom .unitInv)))
    (.seq (.atom .swap) (.atom .unitInv)))))

/-- Put the tag in front: `△△` if the stack is empty, `(△, △)` otherwise. -/
def serRetag : Prog :=
  .seq (.on idP (.atom .unit))
    (.seq (.tri (.on idP (.on (.atom .stem) idP)) idP (.on idP (.on (.atom .unit) idP))) xchg)

/-- Leaf on top: `(△, (S, O)) ↦ (△, (S, (1, O)))`. -/
def serWL : Prog := .on idP (.on idP (serPush 1))
/-- Stem on top: `(△a, (S, O)) ↦ (△△, ((a, S), (2, O)))`. -/
def serWS : Prog :=
  .seq (.on (.atom .stemInv) idP) (.seq (.atom .assocInv) (.seq (.on idP (serPush 2))
    (.seq (.atom .unit) (.on (.atom .stem) idP))))
/-- Fork on top: `((a, b), (S, O)) ↦ ((△, △), ((b, (a, S)), (3, O)))`. -/
def serWF : Prog :=
  .seq (.atom .assoc) (.seq xchg (.seq (.on idP (.atom .assocInv)) (.seq (.atom .assocInv)
    (.seq (.on idP (serPush 3)) (.seq (.atom .unit) (.seq (.atom .unit) (.atom .assocInv)))))))
/-- Remove the shape marker `m`, known from the symbol just written:
`(m, (S, (e, O))) ↦ (S, (e, O))`. -/
def serClean : Prog :=
  .seq (.on idP xchg) (.seq xchg (.seq (simWhen 2 (.on (.atom .stemInv) idP))
    (.seq (simWhen 3 (.on (.atom .unitInv) idP)) (.seq xchg (.seq (.atom .unitInv) xchg)))))

/-- One step without tags: pop a tree, write its symbol, push its children. -/
def serWork : Prog := .seq (.atom .assoc) (.seq (.tri serWL serWS serWF) serClean)

/-- The loop body. -/
def serBody : Prog := .seq serUntag (.seq serWork serRetag)

/-- `t ↦ (△, ((t, △), △))`, the start state. -/
def serPre : Prog :=
  .seq (.atom .unit) (.seq (.atom .swap) (.seq (.atom .unit) (.seq (.atom .swap) (.atom .unit))))

/-- `(△△, (△, O)) ↦ (△, (△, (△, O)))`. -/
def serPost : Prog := .on (.atom .stemInv) (.on idP (.atom .unit))

/-- **The serializer**: `t ↦ rtmEnc ⟨0, [], 0, tapeSyms t⟩` (`ser_iff`). Set up the
start state, run the loop, add the head cell and the empty left side. -/
def serP : Prog := .seq serPre (.seq (.loop false serBody) serPost)

section Ser
variable {ok : Atom → Bool} [SimOk ok]

theorem ser_add_leaf (n : Nat) (y : Tree) : Run ok (simAdd n) leaf y ↔ y = tag n := by
  have := sim_add_iff (ok := ok) n 0 y
  rwa [Nat.zero_add] at this

theorem ser_push_iff (e : Nat) (X y : Tree) : Run ok (serPush e) X y ↔ y = fork (tag e) X := by
  simp [serPush, sim_seq_iff, sim_unit_iff, sim_on_fork_iff, sim_idP_iff, ser_add_leaf]

theorem ser_untag (t : Tree) (S : List Tree) (O : List Nat) :
    Run ok serUntag (serSt (t :: S) O) (fork (serL (t :: S)) (rtmER O)) := by
  cases O <;> simp [serUntag, serSt, serTag, serL, rtmER] <;> sim_simp

theorem ser_retag (S : List Tree) (e : Nat) (O : List Nat) :
    Run ok serRetag (fork (serL S) (rtmER (e :: O))) (serSt S (e :: O)) := by
  cases S <;> simp [serRetag, serSt, serTag, serL, rtmER] <;> sim_simp

theorem ser_clean (e : Nat) (m X R : Tree)
    (h : (e = 1 ∧ m = leaf) ∨ (e = 2 ∧ m = stem leaf) ∨ (e = 3 ∧ m = fork leaf leaf)) :
    Run ok serClean (fork m (fork X (fork (tag e) R))) (fork X (fork (tag e) R)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [serClean, sim_seq_iff, sim_on_fork_iff, sim_xchg_iff, sim_idP_iff, sim_when_iff,
      sim_stemInv_iff, sim_unitInv_iff]

theorem ser_work_leaf (S : List Tree) (O : List Nat) :
    Run ok serWork (fork (serL (leaf :: S)) (rtmER O)) (fork (serL S) (rtmER (1 :: O))) := by
  simp [serWork, serWL, serL, rtmER, sim_seq_iff, sim_assoc_iff, sim_tri_leaf_iff,
    sim_on_fork_iff, sim_idP_iff, ser_push_iff]
  exact ⟨_, ⟨rfl, rfl⟩, ser_clean (ok := ok) 1 _ _ _ (.inl ⟨rfl, rfl⟩)⟩

theorem ser_work_stem (a : Tree) (S : List Tree) (O : List Nat) :
    Run ok serWork (fork (serL (stem a :: S)) (rtmER O)) (fork (serL (a :: S)) (rtmER (2 :: O))) := by
  simp [serWork, serWS, serL, rtmER, sim_seq_iff, sim_assoc_iff, sim_tri_stem_iff,
    sim_on_fork_iff, sim_idP_iff, ser_push_iff, sim_stemInv_iff, sim_assocInv_iff,
    sim_unit_iff, sim_stem_iff]
  exact ⟨_, ⟨rfl, rfl⟩, ser_clean (ok := ok) 2 _ _ _ (.inr (.inl ⟨rfl, rfl⟩))⟩

theorem ser_work_fork (a b : Tree) (S : List Tree) (O : List Nat) :
    Run ok serWork (fork (serL (fork a b :: S)) (rtmER O))
      (fork (serL (b :: a :: S)) (rtmER (3 :: O))) := by
  simp [serWork, serWF, serL, rtmER, sim_seq_iff, sim_assoc_iff, sim_tri_fork_iff,
    sim_on_fork_iff, sim_idP_iff, ser_push_iff, sim_xchg_iff, sim_assocInv_iff,
    sim_unit_iff]
  exact ⟨_, ⟨rfl, rfl⟩, ser_clean (ok := ok) 3 _ _ _ (.inr (.inr ⟨rfl, rfl⟩))⟩

theorem ser_body_leaf (S : List Tree) (O : List Nat) :
    Run ok serBody (serSt (leaf :: S) O) (serSt S (1 :: O)) :=
  .seq (ser_untag _ _ _) (.seq (ser_work_leaf _ _) (ser_retag _ _ _))

theorem ser_body_stem (a : Tree) (S : List Tree) (O : List Nat) :
    Run ok serBody (serSt (stem a :: S) O) (serSt (a :: S) (2 :: O)) :=
  .seq (ser_untag _ _ _) (.seq (ser_work_stem _ _ _) (ser_retag _ _ _))

theorem ser_body_fork (a b : Tree) (S : List Tree) (O : List Nat) :
    Run ok serBody (serSt (fork a b :: S) O) (serSt (b :: a :: S) (3 :: O)) :=
  .seq (ser_untag _ _ _) (.seq (ser_work_fork _ _ _ _) (ser_retag _ _ _))

end Ser

theorem serChain_trans {R : Tree → Tree → Prop} {M : Tree → Prop} {x y z : Tree}
    (h : Chain R M x y) (hy : M y) (h' : Chain R M y z) : Chain R M x z := by
  induction h with
  | one h => exact .cons h hy h'
  | cons h hm _ ih => exact .cons h hm (ih hy h')

theorem ser_mid (t : Tree) (S : List Tree) (O : List Nat) (hO : O ≠ []) :
    Mid false (serSt (t :: S) O) := by
  cases O with
  | nil => exact absurd rfl hO
  | cons e O => simp [Mid, serSt, serTag, Tagged, startTag, endTag]

section Ser
variable {ok : Atom → Bool} [SimOk ok]

/-- **The loop on one subtree**: from a state with `t` on top of the stack, the
loop body writes the code of `t` onto the output and pops `t`, through states
that carry neither tag. -/
theorem ser_chain (t : Tree) (S : List Tree) (O : List Nat) :
    Chain (Run ok serBody) (Mid false) (serSt (t :: S) O) (serSt S (tapeSyms t ++ O)) := by
  induction t generalizing S O with
  | leaf => exact .one (ser_body_leaf S O)
  | stem a ih =>
    rw [tapeSyms, List.append_assoc]
    exact .cons (ser_body_stem a S O) (ser_mid _ _ _ (by simp)) (ih S _)
  | fork a b iha ihb =>
    rw [tapeSyms, List.append_assoc, List.append_assoc]
    exact .cons (ser_body_fork a b S O) (ser_mid _ _ _ (by simp))
      (serChain_trans (ihb (a :: S) _) (ser_mid _ _ _ (by simp)) (iha S _))

theorem ser_run (t : Tree) : Run ok serP t (rtmEnc ⟨0, [], 0, tapeSyms t⟩) := by
  have hc := ser_chain (ok := ok) t [] []
  rw [List.append_nil] at hc
  have hne := tapeSyms_ne_nil t
  obtain ⟨e, O, hO⟩ : ∃ e O, tapeSyms t = e :: O := by
    cases h : tapeSyms t with
    | nil => exact absurd h hne
    | cons e O => exact ⟨e, O, rfl⟩
  rw [hO] at hc ⊢
  refine .seq ?_ (.seq (.loop (show Tagged (startTag false) (serSt [t] []) from rfl)
    (iter_iff_chain.2 ⟨hc, rfl⟩)) ?_)
  · simp [serPre, serSt, serTag, serL, rtmER, sim_seq_iff, sim_unit_iff, sim_swap_iff]
  · simp [serPost, serSt, serTag, serL, rtmEnc, rtmEL, tag, sim_on_fork_iff, sim_stemInv_iff,
      sim_idP_iff, sim_unit_iff]

/-- **The serializer, exactly.** `serP` sends every tree `t` to the code of the
start configuration with the code of `t` right of the head, and nothing else. -/
theorem ser_iff (t y : Tree) : Run ok serP t y ↔ y = rtmEnc ⟨0, [], 0, tapeSyms t⟩ :=
  ⟨fun h => h.det (ser_run t), fun h => h ▸ ser_run t⟩

end Ser

/-! ## Reading the result back -/

/-- **The read-back**: change the state `1` to `0`, then run the serializer
backwards. -/
def serBack : Prog := .seq (.on (.atom .stemInv) idP) serP.rev

section Back
variable {ok : Atom → Bool} [SimOk ok]

/-- The reversed serializer, exactly: it accepts only codes of start
configurations holding the code of a tree, and returns the tree. -/
theorem ser_rev_iff (x y : Tree) : Run ok serP.rev x y ↔ x = rtmEnc ⟨0, [], 0, tapeSyms y⟩ := by
  rw [run_rev_iff SimOk.rev_eq, ser_iff]

/-- **The read-back, exactly.** On the code of the final configuration holding
the code of `u` right of the head, `serBack` returns `u`, and nothing else. -/
theorem serBack_iff (u y : Tree) :
    Run ok serBack (rtmEnc ⟨1, [], 0, tapeSyms u⟩) y ↔ y = u := by
  simp only [serBack, sim_seq_iff, rtmEnc, tag, sim_on_fork_iff, sim_stemInv_iff, sim_idP_iff,
    ser_rev_iff]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨⟩, rfl, rfl⟩, h⟩
    simp only [Tree.fork.injEq] at h
    exact (tapeSyms_inj (rtmER_inj h.2.2.2)).symm
  · rintro rfl
    exact ⟨_, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩

end Back

theorem allowed_serP : serP.allowed okNoEval = true := by decide

theorem allowed_serBack : serBack.allowed okNoEval = true := by
  simp only [serBack, Prog.allowed, allowed_rev SimOk.rev_eq, allowed_serP]; rfl

/-! ## Machines on trees -/

/-- **A machine computes a partial function on trees**, with the standard I/O
convention: started in state `0` on a blank, with the code of `t` right of the
head and nothing else on the tape, it reaches the final state `1` exactly when
`f t` is defined, and then it is again on a blank with the code of `f t` right of
the head and nothing else on the tape. -/
def Rtm.Computes (M : Rtm) (f : Tree → Option Tree) : Prop :=
  ∀ t c, M.Reach ⟨0, [], 0, tapeSyms t⟩ c ∧ c.q = 1 ↔
    ∃ u, f t = some u ∧ c = ⟨1, [], 0, tapeSyms u⟩

/-- The program for a machine: serialize, simulate, read back. -/
def tapeProg (M : Rtm) : Prog := .seq serP (.seq (simRtm M) serBack)

theorem allowed_tapeProg (M : Rtm) : (tapeProg M).allowed okNoEval = true := by
  simp [tapeProg, Prog.allowed, allowed_serP, allowed_simRtm, allowed_serBack]

/-- **Universality on trees.** If a reversible Turing machine in standard form
computes `f` on codes of trees, the program `tapeProg M` computes `f` on trees,
exactly: it maps `t` to `y` iff `f t = some y`, and has no output where `f` is
undefined. It uses no `eval` (`allowed_tapeProg`). -/
theorem tape_universal {ok : Atom → Bool} [SimOk ok] (M : Rtm) (hM : M.WF)
    (f : Tree → Option Tree) (hf : M.Computes f) (t y : Tree) :
    Run ok (tapeProg M) t y ↔ f t = some y := by
  have hs := sim_exact (ok := ok) M hM ⟨0, [], 0, tapeSyms t⟩ ⟨rfl, tapeSyms_trim t⟩ rfl
  simp only [tapeProg, sim_seq_iff, ser_iff, exists_eq_left, hs]
  constructor
  · rintro ⟨_, ⟨c, hr, hq, rfl⟩, h⟩
    obtain ⟨u, hu, rfl⟩ := (hf t c).1 ⟨hr, hq⟩
    rw [serBack_iff] at h
    exact h ▸ hu
  · intro h
    obtain ⟨hr, hq⟩ := (hf t ⟨1, [], 0, tapeSyms y⟩).2 ⟨y, h, rfl⟩
    exact ⟨_, ⟨_, hr, hq, rfl⟩, (serBack_iff y y).2 rfl⟩

/-- Only injections are computed: a machine in standard form that computes `f`
gives equal results only on equal trees (from `Run.inj`). -/
theorem Rtm.Computes.inj {M : Rtm} (hM : M.WF) {f : Tree → Option Tree} (hf : M.Computes f)
    {t t' y : Tree} (h : f t = some y) (h' : f t' = some y) : t = t' :=
  Run.inj ((tape_universal (ok := okNoEval) M hM f hf t y).2 h)
    ((tape_universal (ok := okNoEval) M hM f hf t' y).2 h')

/-! ## Examples -/

/-- The serializer on `(△, △△)`, whose postfix code is `1 1 2 3`. -/
theorem ser_example (y : Tree) :
    Run okNoEval serP (fork leaf (stem leaf)) y ↔ y = rtmEnc ⟨0, [], 0, [1, 1, 2, 3]⟩ :=
  ser_iff _ y

/-- Replace the leftmost leaf by `△△`. -/
def tapeGraft : Tree → Tree
  | leaf => stem leaf
  | stem a => stem (tapeGraft a)
  | fork a b => fork (tapeGraft a) b

/-- The code of every tree starts with `1` (its leftmost leaf), and grafting
inserts a `2` after it. -/
theorem tapeSyms_graft (t : Tree) :
    ∃ l, tapeSyms t = 1 :: l ∧ tapeSyms (tapeGraft t) = 1 :: 2 :: l := by
  induction t with
  | leaf => exact ⟨[], rfl, rfl⟩
  | stem a ih =>
    obtain ⟨l, h1, h2⟩ := ih
    exact ⟨l ++ [2], by simp [tapeSyms, h1], by simp [tapeSyms, tapeGraft, h2]⟩
  | fork a b iha _ =>
    obtain ⟨l, h1, h2⟩ := iha
    exact ⟨l ++ tapeSyms b ++ [3], by simp [tapeSyms, h1], by simp [tapeSyms, tapeGraft, h2]⟩

/-- A machine for `tapeGraft`: step onto the first symbol `1`, write `2`, step
back left, write `1` on the blank, step left once more. -/
def tapeGraftM : Rtm :=
  ⟨[.mv 0 .right 2, .rw 2 1 2 3, .mv 3 .left 4, .rw 4 0 1 5, .mv 5 .left 1]⟩

theorem tapeGraftM_wf : tapeGraftM.WF := by unfold Rtm.WF; decide

theorem tapeReach_det {M : Rtm} {c d c' : RtmCfg} (hd : ∀ e, M.Step c e ↔ e = d)
    (h : M.Reach c c') : c' = c ∨ M.Reach d c' := by
  cases h with
  | refl => exact .inl rfl
  | step hs hr => exact .inr ((hd _).1 hs ▸ hr)

theorem tapeReach_final {M : Rtm} (hM : ∀ r ∈ M.rules, r.src ≠ 1) {c c' : RtmCfg}
    (hq : c.q = 1) (h : M.Reach c c') : c' = c := by
  cases h with
  | refl => rfl
  | step hs _ =>
    obtain ⟨r, hmem, hf, -⟩ := hs
    exact absurd ((RtmRule.src_of_fires hf).trans hq) (hM r hmem)

theorem tapeGraftM_computes : tapeGraftM.Computes (fun t => some (tapeGraft t)) := by
  intro t c
  obtain ⟨l, h1, h2⟩ := tapeSyms_graft t
  simp only [Option.some.injEq, exists_eq_left', h1, h2]
  have s1 : ∀ e, tapeGraftM.Step ⟨0, [], 0, 1 :: l⟩ e ↔ e = ⟨2, [], 1, l⟩ := by
    intro e; simp [Rtm.Step, tapeGraftM, RtmRule.fires, RtmRule.src, RtmRule.rd, RtmRule.symOk,
      RtmRule.apply, rtmCons, rtmUncons]
  have s2 : ∀ e, tapeGraftM.Step ⟨2, [], 1, l⟩ e ↔ e = ⟨3, [], 2, l⟩ := by
    intro e; simp [Rtm.Step, tapeGraftM, RtmRule.fires, RtmRule.src, RtmRule.rd, RtmRule.symOk,
      RtmRule.apply, rtmCons, rtmUncons]
  have s3 : ∀ e, tapeGraftM.Step ⟨3, [], 2, l⟩ e ↔ e = ⟨4, [], 0, 2 :: l⟩ := by
    intro e; simp [Rtm.Step, tapeGraftM, RtmRule.fires, RtmRule.src, RtmRule.rd, RtmRule.symOk,
      RtmRule.apply, rtmCons, rtmUncons]
  have s4 : ∀ e, tapeGraftM.Step ⟨4, [], 0, 2 :: l⟩ e ↔ e = ⟨5, [], 1, 2 :: l⟩ := by
    intro e; simp [Rtm.Step, tapeGraftM, RtmRule.fires, RtmRule.src, RtmRule.rd, RtmRule.symOk,
      RtmRule.apply, rtmCons, rtmUncons]
  have s5 : ∀ e, tapeGraftM.Step ⟨5, [], 1, 2 :: l⟩ e ↔ e = ⟨1, [], 0, 1 :: 2 :: l⟩ := by
    intro e; simp [Rtm.Step, tapeGraftM, RtmRule.fires, RtmRule.src, RtmRule.rd, RtmRule.symOk,
      RtmRule.apply, rtmCons, rtmUncons]
  constructor
  · rintro ⟨hr, hq⟩
    rcases tapeReach_det s1 hr with rfl | hr; · simp at hq
    rcases tapeReach_det s2 hr with rfl | hr; · simp at hq
    rcases tapeReach_det s3 hr with rfl | hr; · simp at hq
    rcases tapeReach_det s4 hr with rfl | hr; · simp at hq
    rcases tapeReach_det s5 hr with rfl | hr; · simp at hq
    exact tapeReach_final tapeGraftM_wf.2.2.2 rfl hr
  · rintro rfl
    exact ⟨.step ((s1 _).2 rfl) <| .step ((s2 _).2 rfl) <| .step ((s3 _).2 rfl) <|
      .step ((s4 _).2 rfl) <| .step ((s5 _).2 rfl) <| .refl _, rfl⟩

/-- **Non-vacuity of `tape_universal`**: the program built from `tapeGraftM`
replaces the leftmost leaf of every tree by `△△`, exactly, without `eval`. -/
theorem tape_graft (t y : Tree) : Run okNoEval (tapeProg tapeGraftM) t y ↔ y = tapeGraft t := by
  rw [tape_universal tapeGraftM tapeGraftM_wf _ tapeGraftM_computes, Option.some.injEq, eq_comm]

/-- On `(△, △)`: `((△△), △)`. -/
theorem tape_graft_example (y : Tree) :
    Run okNoEval (tapeProg tapeGraftM) (fork leaf leaf) y ↔ y = fork (stem leaf) leaf :=
  tape_graft _ y

end RevCore
end TreeCalculus

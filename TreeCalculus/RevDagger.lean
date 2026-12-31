/-
# The two-way tree calculus: reversal is a program

In `RevCore` reversal is computed in the metalanguage: `Prog.rev` is a Lean function,
and `eval` hands back `code P.rev`. This module shows that reversal on codes is
itself a program of the eval-free fragment. With `eval`, running a coded program
backwards (uncall) and the `flip'` of the program-stays-put contract (`RevContract`)
are programs too. So in this calculus a dagger `b†` and a `flip` are not extra
pieces.

**The traversal.** A code is a tree of nodes `(tag n, payload)`. `dagFlat r` walks a
code with one Janus loop on states `(tag, (S, O))`, tagged as in `serP` (`RevTape`):
`S` is a stack of subcodes still to visit, `O` a record of the nodes visited. Each
round pops a node, checks its tag and the shape of its payload (`dagNodeN`), pushes
its subcodes and writes one entry `(tag n, d)` on the record: the atom code for an
atom, the bool code for a loop, `△` otherwise. With `r = true` each node is reversed
as it is read: an atom code becomes the code of the inverse atom (`pairF ↔ pairB`
under the stems), the two halves of a `seq` are visited in the other order, and a
loop's bool flips. So the reversing traversal of `code P` writes exactly the record
that the plain traversal writes on `code P.rev` (`dag_chain`).

**Reversal.** `dagP` runs the reversing traversal, then the plain traversal
backwards, which rebuilds the one code with that record. It is exact. On codes this
follows from `dag_chain` and `Run.inj`. On other trees there is no output, because
every round checks its node and a run that reaches the end tag has checked every
node of its input (`dag_valid`, by induction on the loop's chain).

* `dagChkPair`, `dagChkCore`, `dagAtom`, `dag_atom_iff`   shape tests; `dagAtom r`
                                  accepts exactly the atom codes, inverted when `r`
* `dagSw`, `dag_sw_iff`           dispatch on a numeral tag
* `dagNodeN`, `dagWork`, `dag_work_iff`, `dag_body_iff`   one node, one round of the
                                  loop, exactly, on every tree
* `dagO`, `dag_chain`             the record of a program; the loop on one subcode
* `dag_valid`                     only codes reach the end tag
* `dagFlat`, `dag_flat_iff`       the traversal, exactly
* `dagP`, `dag_iff`               **reversal as a program: `Run ok dagP c y ↔ ∃ P,
                                  decode c = some P ∧ y = code P.rev`, for every tree `c`
                                  and `y` and every fragment with the seven non-eval
                                  atoms (`SimOk ok`)**
* `allowed_dagP`                  **`dagP.allowed okNoEval = true`: no `eval`**
* `dag_dag_iff`, `dag_rev_iff`    `dagP` twice is the identity on codes, with no output
                                  elsewhere; `dagP.rev` computes the same function as
                                  `dagP`
* `dag_loopFree`                  compiled with `elCompile` (`RevEvalLoop`), reversal is
                                  also a program without `loop` (it uses `eval`)
* `dagFlipP`, `dag_flip_iff`      **`flip'` as a program, on pairs whose left part is a
                                  code; no `eval`**
* `dagUncallP`, `dag_uncall_iff`, `dag_uncall`   **uncall: `Run all dagUncallP
                                  (code P, y) (code P, x) ↔ Run all P x y`**
* `dagApplyP`, `dag_apply'_iff`   `Apply' all` (the code stays put) as a program
* `dagger_is_program`             **the corollary: reversal, `flip'` and uncall are
                                  programs**
* `dag_example`, `dag_example_double`, `dag_example_noncode`, `dag_uncall_double`,
  `dag_uncall_stem`               non-vacuity

**Not proved here.** `dagFlipP` has no output on pairs whose left part is not a code,
where `flip'` is the identity. A version that is the identity there would compute a
computable bijection of trees, so it is a program on the cited grounds of `RevTape`,
but I have not built it. Uncall and the internal `apply'` are stated for `all`: a
fragment with `eval` and the seven other atoms is `all` pointwise. Nothing is
measured about cost: `dagP` makes two passes of the loop, one round per node each.
Nothing here is about disp's own `b†` or `flip`.
-/
import TreeCalculus.RevEvalLoop

namespace TreeCalculus
namespace RevCore
open Tree

attribute [local simp] simLsh_leaf simLsh_stem simLsh_fork sim_eq_and_lsh sim_ex_ex

/-! ## Inversion lemmas for arbitrary inputs -/

theorem dag_eq_and_lsh (y t r : Tree) (n : Nat) :
    (y = t ∧ simLsh (fork y r) = n) ↔ (y = t ∧ simLsh (fork t r) = n) := by
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

attribute [local simp] dag_eq_and_lsh

section Inv
variable {ok : Atom → Bool} [SimOk ok]

theorem dag_swap_iff (x y : Tree) :
    Run ok (.atom .swap) x y ↔ ∃ u v, x = fork u v ∧ y = fork v u :=
  ⟨fun h => by cases h; exact ⟨_, _, rfl, rfl⟩,
   fun ⟨u, v, e1, e2⟩ => e1 ▸ e2 ▸ .swap u v (SimOk.ok_of_ne _ (by decide))⟩

theorem dag_assoc_iff (x y : Tree) :
    Run ok (.atom .assoc) x y ↔ ∃ u v w, x = fork (fork u v) w ∧ y = fork u (fork v w) :=
  ⟨fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩,
   fun ⟨u, v, w, e1, e2⟩ => e1 ▸ e2 ▸ .assoc u v w (SimOk.ok_of_ne _ (by decide))⟩

theorem dag_assocInv_iff (x y : Tree) :
    Run ok (.atom .assocInv) x y ↔ ∃ u v w, x = fork u (fork v w) ∧ y = fork (fork u v) w :=
  ⟨fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩,
   fun ⟨u, v, w, e1, e2⟩ => e1 ▸ e2 ▸ .assocInv u v w (SimOk.ok_of_ne _ (by decide))⟩

theorem dag_unitInv_iff (x y : Tree) : Run ok (.atom .unitInv) x y ↔ x = fork leaf y :=
  ⟨fun h => by cases h; rfl, fun e => e ▸ .unitInv y (SimOk.ok_of_ne _ (by decide))⟩

end Inv

theorem dag_fail {ok : Atom → Bool} (x y : Tree) : Run ok elFail x y ↔ False :=
  ⟨fun h => by (cases h with | seq h1 h2 => cases h1; cases h2), False.elim⟩

theorem dag_tri_leaf {ok : Atom → Bool} {a b c : Prog} (y : Tree) :
    Run ok (.tri a b c) leaf y ↔ False :=
  ⟨fun h => by (cases h), False.elim⟩

theorem dag_tri_stem {ok : Atom → Bool} {a b c : Prog} (t y : Tree) :
    Run ok (.tri a b c) (stem t) y ↔ False :=
  ⟨fun h => by (cases h), False.elim⟩

/-! ## Shape tests -/

/-- Identity on `△`, no output elsewhere. -/
def dagChkL : Prog := .on elFail elFail
/-- Identity on `△△`, no output elsewhere. -/
def dagChkSL : Prog := .seq (.atom .stemInv) (.seq dagChkL (.atom .stem))
/-- Identity on `△` and `△△`, no output elsewhere. -/
def dagChkLS : Prog := .on dagChkL elFail
/-- Identity on `pairF` and `pairB`, no output elsewhere. -/
def dagChkPair : Prog := .tri (.on idP dagChkSL) (.on (.on dagChkL idP) dagChkL) elFail
/-- Identity on `(△, △)`, `pairF` and `pairB`, no output elsewhere. -/
def dagChkCore : Prog := .tri (.on idP dagChkLS) (.on (.on dagChkL idP) dagChkL) elFail

/-- `swap` when `r`, the identity otherwise. -/
def dagSwapIf : Bool → Prog
  | true => .atom .swap
  | false => idP

/-- `x ↦ (x, △)`, run `tri a b c`, and back. -/
def dagT (a b c : Prog) : Prog :=
  .seq (.atom .unit) (.seq (.atom .swap) (.seq (.tri a b c) (.seq (.atom .swap) (.atom .unitInv))))

/-- The code of a bool, flipped when `r`. -/
def dagBool (r : Bool) : Prog := .seq dagChkPair (dagSwapIf r)

/-- An atom code below one stem: `pairF`, `pairB`, `△pairF`, `△pairB`, with the core
pair flipped when `r`. -/
def dagAtS (r : Bool) : Prog :=
  dagT elFail (.on (.on (dagBool r) idP) idP) (.on (dagBool r) idP)

/-- **An atom code**, checked, and replaced by the code of the inverse atom when `r`. -/
def dagAtom (r : Bool) : Prog :=
  dagT idP (.on (.on (dagAtS r) idP) idP) (.on (.seq dagChkCore (dagSwapIf r)) idP)

theorem dag_chkL_iff {ok : Atom → Bool} (x y : Tree) :
    Run ok dagChkL x y ↔ x = leaf ∧ y = leaf := by
  cases x <;> simp [dagChkL, sim_on_leaf_iff, sim_on_stem_iff, sim_on_fork_iff, dag_fail]

theorem dag_chkLS_iff {ok : Atom → Bool} (x y : Tree) :
    Run ok dagChkLS x y ↔ (x = leaf ∨ x = stem leaf) ∧ y = x := by
  cases x <;> simp +contextual [dagChkLS, sim_on_leaf_iff, sim_on_stem_iff, sim_on_fork_iff,
    dag_fail,
    dag_chkL_iff, and_assoc]

section Tests
variable {ok : Atom → Bool} [SimOk ok]

theorem dag_chkSL_iff (x y : Tree) : Run ok dagChkSL x y ↔ x = stem leaf ∧ y = stem leaf := by
  simp only [dagChkSL, sim_seq_iff, sim_stemInv_iff, dag_chkL_iff, sim_stem_iff]
  constructor
  · rintro ⟨_, rfl, _, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨_, rfl, _, ⟨rfl, rfl⟩, rfl⟩

theorem dag_chkPair_iff (x y : Tree) :
    Run ok dagChkPair x y ↔ (x = pairF ∨ x = pairB) ∧ y = x := by
  rcases x with _ | _ | ⟨_ | u | ⟨u1, u2⟩, v⟩ <;>
    simp +contextual [dagChkPair, pairF, pairB, dag_tri_leaf, dag_tri_stem, sim_tri_leaf_iff,
      sim_tri_stem_iff, sim_tri_fork_iff, sim_on_fork_iff, sim_on_stem_iff, sim_idP_iff,
      dag_chkSL_iff, dag_chkL_iff, dag_fail, and_assoc]

theorem dag_chkCore_iff (x y : Tree) :
    Run ok dagChkCore x y ↔ (x = fork leaf leaf ∨ x = pairF ∨ x = pairB) ∧ y = x := by
  rcases x with _ | _ | ⟨_ | u | ⟨u1, u2⟩, v⟩ <;>
    simp +contextual [dagChkCore, pairF, pairB, dag_tri_leaf, dag_tri_stem, sim_tri_leaf_iff,
      sim_tri_stem_iff, sim_tri_fork_iff, sim_on_fork_iff, sim_on_stem_iff, sim_idP_iff,
      dag_chkLS_iff, dag_chkL_iff, dag_fail, and_assoc]

theorem dag_T_iff (a b c : Prog) (x y : Tree) :
    Run ok (dagT a b c) x y ↔ Run ok (.tri a b c) (fork x leaf) (fork y leaf) := by
  simp only [dagT, sim_seq_iff, sim_unit_iff, exists_eq_left, sim_swap_iff]
  constructor
  · rintro ⟨w, h, w2, h2, h3⟩
    rw [dag_swap_iff] at h2
    obtain ⟨u, v, rfl, rfl⟩ := h2
    rw [dag_unitInv_iff] at h3
    simp only [Tree.fork.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    exact h
  · intro h
    exact ⟨_, h, _, (sim_swap_iff _ _ _).2 rfl, (sim_unitInv_iff _ _ _).2 ⟨rfl, rfl⟩⟩

theorem dag_swapIf_iff (r : Bool) (x y : Tree) :
    Run ok (dagSwapIf r) x y ↔ (if r then ∃ u v, x = fork u v ∧ y = fork v u else y = x) := by
  cases r <;> simp [dagSwapIf, sim_idP_iff, dag_swap_iff]

theorem dag_bool_iff (r : Bool) (x y : Tree) :
    Run ok (dagBool r) x y ↔ ∃ e, x = boolCode e ∧ y = boolCode (if r then !e else e) := by
  cases r <;> simp [dagBool, dagSwapIf, sim_seq_iff, dag_chkPair_iff, sim_idP_iff, dag_swap_iff,
    boolCode, pairF, pairB] <;> grind

theorem dag_atS_iff (r : Bool) (t y : Tree) :
    Run ok (dagAtS r) t y ↔
      (∃ e, t = boolCode e ∧ y = boolCode (if r then !e else e)) ∨
      (∃ e, t = stem (boolCode e) ∧ y = stem (boolCode (if r then !e else e))) := by
  rw [dagAtS, dag_T_iff]
  cases r <;> rcases t with _ | t | ⟨u, v⟩ <;>
    simp +contextual [sim_tri_leaf_iff, sim_tri_stem_iff, sim_tri_fork_iff, sim_on_fork_iff,
      sim_on_stem_iff, sim_idP_iff, dag_fail, dag_bool_iff, boolCode, pairF, pairB, and_assoc,
      or_and_right, exists_or]
  all_goals grind [simLsh]

theorem dag_exists_atom (p : Atom → Prop) :
    (∃ a, p a) ↔ p .swap ∨ p .assoc ∨ p .assocInv ∨ p .stem ∨ p .stemInv ∨ p .unit ∨
      p .unitInv ∨ p .eval :=
  ⟨fun ⟨a, h⟩ => by cases a <;> simp [h], fun h => by
    rcases h with h | h | h | h | h | h | h | h <;> exact ⟨_, h⟩⟩

/-- **The atom codes**: `dagAtom r` accepts exactly the codes of atoms and returns the
code of the same atom (`r = false`) or of its inverse (`r = true`). -/
theorem dag_atom_iff (r : Bool) (x y : Tree) :
    Run ok (dagAtom r) x y ↔ ∃ a, x = atomCode a ∧ y = atomCode (if r then a.rev else a) := by
  rw [dag_exists_atom, dagAtom, dag_T_iff]
  cases r <;> rcases x with _ | t | ⟨u, v⟩ <;>
    simp +contextual [sim_tri_leaf_iff, sim_tri_stem_iff, sim_tri_fork_iff, sim_on_fork_iff,
      sim_on_stem_iff, sim_idP_iff, sim_seq_iff, dag_atS_iff, dag_chkCore_iff,
      dagSwapIf, dag_swap_iff, atomCode, Atom.rev, boolCode, pairF, pairB, and_assoc,
      or_and_right, exists_or]
  all_goals grind [simLsh]

end Tests

/-! ## One node of a code -/

/-- Dispatch on a numeral: on `(tag n, X)`, run the `n`-th program of the list on `X`
and keep the numeral; no output when the left part is not `tag n` for an index of
the list. -/
def dagSw : List Prog → Prog
  | [] => elFail
  | f :: fs => .tri (.on idP f)
      (.seq (.on (.atom .stemInv) idP) (.seq (dagSw fs) (.on (.atom .stem) idP))) elFail

/-- Push a list of trees onto a stack. -/
def dagApp (ch : List Tree) (S : Tree) : Tree := ch.foldr fork S

/-- **One node of a code, locally.** For the tag `n` and the payload `B` of a code
node: the subcodes to visit next (in that order) and the entry to record. With
`r = true` the node is reversed on the way: an atom becomes its inverse, the two
halves of a `seq` are visited in the other order, and a loop's bool flips. No
result when the payload has the wrong shape for the tag. -/
def dagNodeN (r : Bool) : Nat → Tree → Option (List Tree × Tree)
  | 0, ac => (decAtom ac).map fun a => ([], atomCode (if r then a.rev else a))
  | 1, fork a b => some (if r then [b, a] else [a, b], leaf)
  | 2, fork a (fork b c) => some ([a, b, c], leaf)
  | 3, fork a b => some ([a, b], leaf)
  | 4, fork d a => (decBool d).map fun e => ([a], boolCode (if r then !e else e))
  | _, _ => none

/-- Atom node: `(ac, (S, O)) ↦ (S, (ac', O))`. -/
def dagF0 (r : Bool) : Prog := .seq xchg (.on idP (.on (dagAtom r) idP))
/-- Two subcodes (`seq`, `on`): `((a, b), (S, O)) ↦ ((a, (b, S)), (△, O))`, with `a` and
`b` exchanged first when `r`. -/
def dagF1 (r : Bool) : Prog :=
  .seq (.on (dagSwapIf r) idP)
    (.seq (.atom .assocInv) (.seq (.on (.atom .assoc) idP) (.on idP (.atom .unit))))
/-- Three subcodes (`tri`): `((a, (b, c)), (S, O)) ↦ ((a, (b, (c, S))), (△, O))`. -/
def dagF2 : Prog :=
  .seq (.atom .assocInv)
    (.seq (.on (.seq (.atom .assoc) (.on idP (.atom .assoc))) idP) (.on idP (.atom .unit)))
/-- Loop node: `((d, a), (S, O)) ↦ ((a, S), (d', O))`, the bool code checked, and
flipped when `r`. -/
def dagF4 (r : Bool) : Prog :=
  .seq (.on (.atom .swap) idP) (.seq (.atom .assoc) (.seq (.on idP xchg)
    (.seq (.atom .assocInv) (.on idP (.on (dagBool r) idP)))))

/-- The five node programs, by tag. -/
def dagFs (r : Bool) : List Prog := [dagF0 r, dagF1 r, dagF2, dagF1 false, dagF4 r]

theorem dag_decAtom_iff (x : Tree) (a : Atom) : decAtom x = some a ↔ x = atomCode a :=
  ⟨fun h => (atomCode_of_decAtom h).symm, fun h => h ▸ decAtom_atomCode a⟩

theorem dag_decBool_iff (x : Tree) (e : Bool) : decBool x = some e ↔ x = boolCode e :=
  ⟨fun h => (boolCode_of_decBool h).symm, fun h => h ▸ decBool_boolCode e⟩

theorem dag_leaf_eq_tag (n : Nat) : leaf = tag n ↔ n = 0 := by
  cases n <;> simp [tag]

theorem dag_stem_eq_tag (t : Tree) (n : Nat) :
    stem t = tag n ↔ ∃ m, n = m + 1 ∧ t = tag m := by
  cases n <;> simp [tag]

theorem dag_fork_ne_tag (u v : Tree) (n : Nat) : fork u v = tag n ↔ False := by
  cases n <;> simp [tag]

section Node
variable {ok : Atom → Bool} [SimOk ok]

/-- **The dispatch, exactly.** -/
theorem dag_sw_iff (fs : List Prog) (t X y : Tree) :
    Run ok (dagSw fs) (fork t X) y ↔
      ∃ n f X', t = tag n ∧ fs[n]? = some f ∧ Run ok f X X' ∧ y = fork t X' := by
  induction fs generalizing t X y with
  | nil => simp [dagSw, dag_fail]
  | cons f fs ih =>
    rcases t with _ | t | ⟨t1, t2⟩
    · simp +contextual [dagSw, sim_tri_leaf_iff, sim_on_fork_iff, sim_idP_iff, dag_leaf_eq_tag]
    · simp +contextual [dagSw, sim_tri_stem_iff, sim_seq_iff, sim_on_fork_iff, sim_stemInv_iff,
        sim_idP_iff, ih, dag_stem_eq_tag]
      constructor
      · rintro ⟨⟨_, ⟨n, rfl, f', hf, X', hr, rfl⟩, h⟩, -⟩
        simp [sim_on_fork_iff, sim_stem_iff, sim_idP_iff] at h
        exact ⟨n + 1, ⟨n, rfl, rfl⟩, f', by simpa using hf, X', hr, h⟩
      · rintro ⟨_, ⟨m, rfl, rfl⟩, f', hf, X', hr, rfl⟩
        refine ⟨⟨_, ⟨m, rfl, f', by simpa using hf, X', hr, rfl⟩, ?_⟩, rfl⟩
        simp [sim_on_fork_iff, sim_stem_iff, sim_idP_iff]
    · simp [dagSw, sim_tri_fork_iff, dag_fail, dag_fork_ne_tag]

theorem dag_f0_iff (r : Bool) (B S O X : Tree) :
    Run ok (dagF0 r) (fork B (fork S O)) X ↔
      ∃ ch d, dagNodeN r 0 B = some (ch, d) ∧ X = fork (dagApp ch S) (fork d O) := by
  simp [dagF0, dagNodeN, dagApp, sim_seq_iff, sim_xchg_iff, sim_on_fork_iff, sim_idP_iff,
    dag_atom_iff, dag_decAtom_iff, Option.map_eq_some_iff]
  grind

theorem dag_f1_iff (r : Bool) (B S O X : Tree) :
    Run ok (dagF1 r) (fork B (fork S O)) X ↔
      ∃ ch d, dagNodeN r 1 B = some (ch, d) ∧ X = fork (dagApp ch S) (fork d O) := by
  cases r <;> rcases B with _ | _ | ⟨a, b⟩ <;>
    simp [dagF1, dagNodeN, dagApp, dagSwapIf, sim_seq_iff, sim_on_fork_iff, sim_idP_iff,
      dag_swap_iff, sim_assocInv_iff, dag_assoc_iff, sim_unit_iff, and_assoc, eq_comm]

theorem dag_f3_iff (B S O X : Tree) :
    Run ok (dagF1 false) (fork B (fork S O)) X ↔
      ∃ ch d, dagNodeN false 3 B = some (ch, d) ∧ X = fork (dagApp ch S) (fork d O) := by
  rw [dag_f1_iff]
  rcases B with _ | _ | ⟨a, b⟩ <;> simp [dagNodeN]

theorem dag_f2_iff (r : Bool) (B S O X : Tree) :
    Run ok dagF2 (fork B (fork S O)) X ↔
      ∃ ch d, dagNodeN r 2 B = some (ch, d) ∧ X = fork (dagApp ch S) (fork d O) := by
  rcases B with _ | _ | ⟨a, _ | _ | ⟨b, c⟩⟩ <;>
    simp [dagF2, dagNodeN, dagApp, sim_seq_iff, sim_on_fork_iff, sim_idP_iff,
      sim_assocInv_iff, dag_assoc_iff, sim_unit_iff, and_assoc, eq_comm]

theorem dag_f4_iff (r : Bool) (B S O X : Tree) :
    Run ok (dagF4 r) (fork B (fork S O)) X ↔
      ∃ ch d, dagNodeN r 4 B = some (ch, d) ∧ X = fork (dagApp ch S) (fork d O) := by
  rcases B with _ | _ | ⟨d, a⟩ <;>
    simp [dagF4, dagNodeN, dagApp, sim_seq_iff, sim_on_fork_iff, sim_idP_iff, dag_swap_iff,
      sim_assoc_iff, sim_xchg_iff, sim_assocInv_iff, dag_bool_iff, dag_decBool_iff,
      Option.map_eq_some_iff, Bool.exists_bool, and_assoc, or_and_right, exists_or] <;>
    cases r <;> simp <;> grind

/-- The node programs by tag, exactly. -/
theorem dag_fs_iff (r : Bool) (n : Nat) (B S O X : Tree) :
    (∃ f, (dagFs r)[n]? = some f ∧ Run ok f (fork B (fork S O)) X) ↔
      ∃ ch d, dagNodeN r n B = some (ch, d) ∧ X = fork (dagApp ch S) (fork d O) := by
  match n with
  | 0 => simp [dagFs, dag_f0_iff]
  | 1 => simp [dagFs, dag_f1_iff]
  | 2 => simp [dagFs, dag_f2_iff r]
  | 3 =>
    simp only [dagFs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      exists_eq_left', dag_f3_iff]
    rcases B with _ | _ | ⟨a, b⟩ <;> simp [dagNodeN]
  | 4 => simp [dagFs, dag_f4_iff]
  | n + 5 => simp [dagFs, dagNodeN]

/-- One step without the loop tags: pop a node, check it, push its subcodes, record
its entry. -/
def dagWork (r : Bool) : Prog :=
  .seq (.atom .assoc) (.seq (.atom .assoc)
    (.seq (dagSw (dagFs r)) (.seq xchg (.on idP (.atom .assocInv)))))

/-- **One step, exactly**: on `((t, S), O)` the step succeeds iff `t` is a node
`(tag n, B)` whose payload fits its tag, and then it pushes the subcodes onto `S`
and the entry `(tag n, d)` onto `O`. -/
theorem dag_work_iff (r : Bool) (t S O y : Tree) :
    Run ok (dagWork r) (fork (fork t S) O) y ↔
      ∃ n B ch d, t = fork (tag n) B ∧ dagNodeN r n B = some (ch, d) ∧
        y = fork (dagApp ch S) (fork (fork (tag n) d) O) := by
  simp only [dagWork, sim_seq_iff, sim_assoc_iff, exists_eq_left]
  rcases t with _ | t | ⟨tg, B⟩
  · simp [dag_assoc_iff]
  · simp [dag_assoc_iff]
  · simp only [sim_assoc_iff, exists_eq_left, dag_sw_iff]
    constructor
    · rintro ⟨_, ⟨n, f, X', rfl, hf, hr, rfl⟩, h⟩
      obtain ⟨ch, d, hd, rfl⟩ := (dag_fs_iff (ok := ok) r n B S O X').1 ⟨f, hf, hr⟩
      simp only [sim_xchg_iff, exists_eq_left, sim_on_fork_iff, sim_idP_iff,
        sim_assocInv_iff] at h
      obtain ⟨_, _, rfl, rfl, rfl⟩ := h
      exact ⟨n, B, ch, d, rfl, hd, rfl⟩
    · rintro ⟨n, B', ch, d, he, hd, rfl⟩
      simp only [Tree.fork.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨f, hf, hr⟩ := (dag_fs_iff (ok := ok) r n B S O _).2 ⟨ch, d, hd, rfl⟩
      refine ⟨_, ⟨n, f, _, rfl, hf, hr, rfl⟩, ?_⟩
      simp [sim_xchg_iff, sim_on_fork_iff, sim_idP_iff, sim_assocInv_iff]

end Node

/-! ## The traversal -/

/-- The loop tag of a state with stack `S` and record `O`: the start tag `△` when
nothing has been recorded, the end tag `△△` when the stack is empty, and `(△, △)`
otherwise (as `serTag` in `RevTape`). -/
def dagTag : List Tree → List Tree → Tree
  | _, [] => leaf
  | [], _ :: _ => stem leaf
  | _ :: _, _ :: _ => fork leaf leaf

/-- A state of the traversal: `(tag, (stack, record))`, both lists as `serL`. -/
def dagSt (S O : List Tree) : Tree := fork (dagTag S O) (fork (serL S) (serL O))

/-- The loop body: untag, one step, retag (`serUntag` and `serRetag` from `RevTape`). -/
def dagBody (r : Bool) : Prog := .seq serUntag (.seq (dagWork r) serRetag)

theorem dag_serL_append (ch S : List Tree) : serL (ch ++ S) = dagApp ch (serL S) := by
  induction ch with
  | nil => rfl
  | cons c ch ih => simp [serL, dagApp] at *; exact ih

section Body
variable {ok : Atom → Bool} [SimOk ok]

theorem dag_untag (t : Tree) (S O : List Tree) (y : Tree) :
    Run ok serUntag (dagSt (t :: S) O) y ↔ y = fork (serL (t :: S)) (serL O) := by
  have h : Run ok serUntag (dagSt (t :: S) O) (fork (serL (t :: S)) (serL O)) := by
    cases O <;> simp [serUntag, dagSt, dagTag, serL] <;> sim_simp
  exact ⟨fun h' => h'.det h, fun e => e ▸ h⟩

theorem dag_retag (S : List Tree) (e : Tree) (O : List Tree) (y : Tree) :
    Run ok serRetag (fork (serL S) (serL (e :: O))) y ↔ y = dagSt S (e :: O) := by
  have h : Run ok serRetag (fork (serL S) (serL (e :: O))) (dagSt S (e :: O)) := by
    cases S <;> simp [serRetag, dagSt, dagTag, serL] <;> sim_simp
  exact ⟨fun h' => h'.det h, fun e => e ▸ h⟩

/-- **One round of the loop, exactly.** -/
theorem dag_body_iff (r : Bool) (t : Tree) (S O : List Tree) (y : Tree) :
    Run ok (dagBody r) (dagSt (t :: S) O) y ↔
      ∃ n B ch d, t = fork (tag n) B ∧ dagNodeN r n B = some (ch, d) ∧
        y = dagSt (ch ++ S) (fork (tag n) d :: O) := by
  simp only [dagBody, sim_seq_iff, dag_untag, exists_eq_left, serL, dag_work_iff]
  constructor
  · rintro ⟨_, ⟨n, B, ch, d, rfl, hd, rfl⟩, h⟩
    rw [← dag_serL_append, show fork (fork (tag n) d) (serL O) = serL (fork (tag n) d :: O)
      from rfl, dag_retag] at h
    exact ⟨n, B, ch, d, rfl, hd, h⟩
  · rintro ⟨n, B, ch, d, rfl, hd, rfl⟩
    refine ⟨_, ⟨n, B, ch, d, rfl, hd, rfl⟩, ?_⟩
    rw [← dag_serL_append, show fork (fork (tag n) d) (serL O) = serL (fork (tag n) d :: O)
      from rfl, dag_retag]

end Body

/-- **The record of a program**, top first: the entries the plain traversal writes
on the code of `P`. Each node contributes one entry `(tag n, d)`, written before
the entries of its subcodes, which are visited left to right. -/
def dagO : Prog → List Tree
  | .atom a => [fork (tag 0) (atomCode a)]
  | .seq a b => dagO b ++ dagO a ++ [fork (tag 1) leaf]
  | .tri a b c => dagO c ++ dagO b ++ dagO a ++ [fork (tag 2) leaf]
  | .on a b => dagO b ++ dagO a ++ [fork (tag 3) leaf]
  | .loop d a => dagO a ++ [fork (tag 4) (boolCode d)]

theorem dagO_ne_nil (P : Prog) : dagO P ≠ [] := by
  cases P <;> simp [dagO]

/-- `P.rev` when `r`, `P` otherwise. -/
def dagSel (r : Bool) (P : Prog) : Prog := if r then P.rev else P

theorem dag_mid (t : Tree) (S O : List Tree) (hO : O ≠ []) : Mid false (dagSt (t :: S) O) := by
  cases O with
  | nil => exact absurd rfl hO
  | cons e O => simp [Mid, dagSt, dagTag, Tagged, startTag, endTag]

section Trav
variable {ok : Atom → Bool} [SimOk ok]

/-- **The traversal on one subcode**: from a state with the code of `Q` on top of the
stack, the loop body records the entries of `Q` (of `Q.rev` when `r`) and pops it,
through states that carry neither tag. -/
theorem dag_chain (r : Bool) (Q : Prog) (S O : List Tree) :
    Chain (Run ok (dagBody r)) (Mid false) (dagSt (code Q :: S) O)
      (dagSt S (dagO (dagSel r Q) ++ O)) := by
  induction Q generalizing S O with
  | atom a =>
    refine .one ((dag_body_iff r _ S O _).2
      ⟨0, atomCode a, [], atomCode (if r then a.rev else a), rfl, ?_, ?_⟩)
    · simp [dagNodeN, decAtom_atomCode]
    · cases r <;> simp [dagSel, dagO, Prog.rev]
  | seq a b iha ihb =>
    cases r
    · refine .cons
        ((dag_body_iff false _ S O _).2 ⟨1, _, [code a, code b], leaf, rfl, rfl, rfl⟩)
        (dag_mid _ _ _ (by simp)) ?_
      have h := serChain_trans (iha (code b :: S) _) (dag_mid _ _ _ (by simp [dagO_ne_nil]))
        (ihb S (dagO (dagSel false a) ++ fork (tag 1) leaf :: O))
      simpa [dagSel, dagO, List.append_assoc] using h
    · refine .cons
        ((dag_body_iff true _ S O _).2 ⟨1, _, [code b, code a], leaf, rfl, rfl, rfl⟩)
        (dag_mid _ _ _ (by simp)) ?_
      have h := serChain_trans (ihb (code a :: S) _) (dag_mid _ _ _ (by simp [dagO_ne_nil]))
        (iha S (dagO (dagSel true b) ++ fork (tag 1) leaf :: O))
      simpa [dagSel, dagO, Prog.rev, List.append_assoc] using h
  | tri a b c iha ihb ihc =>
    refine .cons
      ((dag_body_iff r _ S O _).2 ⟨2, _, [code a, code b, code c], leaf, rfl, rfl, rfl⟩)
      (dag_mid _ _ _ (by simp)) ?_
    have h := serChain_trans (iha (code b :: code c :: S) _)
      (dag_mid _ _ _ (by simp [dagO_ne_nil]))
      (serChain_trans (ihb (code c :: S) _) (dag_mid _ _ _ (by simp [dagO_ne_nil]))
        (ihc S (dagO (dagSel r b) ++ (dagO (dagSel r a) ++ fork (tag 2) leaf :: O))))
    cases r <;> simpa [dagSel, dagO, Prog.rev, List.append_assoc] using h
  | on a b iha ihb =>
    refine .cons ((dag_body_iff r _ S O _).2 ⟨3, _, [code a, code b], leaf, rfl, rfl, rfl⟩)
      (dag_mid _ _ _ (by simp)) ?_
    have h := serChain_trans (iha (code b :: S) _) (dag_mid _ _ _ (by simp [dagO_ne_nil]))
      (ihb S (dagO (dagSel r a) ++ fork (tag 3) leaf :: O))
    cases r <;> simpa [dagSel, dagO, Prog.rev, List.append_assoc] using h
  | loop d a ih =>
    refine .cons ((dag_body_iff r _ S O _).2
      ⟨4, _, [code a], boolCode (if r then !d else d), rfl, ?_, rfl⟩)
      (dag_mid _ _ _ (by simp)) ?_
    · simp [dagNodeN, decBool_boolCode]
    · have h := ih S (fork (tag 4) (boolCode (if r then !d else d)) :: O)
      cases r <;> simpa [dagSel, dagO, Prog.rev, List.append_assoc] using h

/-- A node whose subcodes decode decodes. -/
theorem dag_node_decode {r : Bool} {n : Nat} {B : Tree} {ch : List Tree} {d : Tree}
    (h : dagNodeN r n B = some (ch, d)) (hc : ∀ c ∈ ch, ∃ Q, decode c = some Q) :
    ∃ P, decode (fork (tag n) B) = some P := by
  match n, B, h with
  | 0, B, h =>
    simp only [dagNodeN, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, -⟩ := h
    exact ⟨.atom a, by simp [decode, tag, ha]⟩
  | 1, fork a b, h =>
    simp only [dagNodeN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨p, hp⟩ := hc a (by cases r <;> simp)
    obtain ⟨q, hq⟩ := hc b (by cases r <;> simp)
    exact ⟨.seq p q, by simp [decode, tag, hp, hq]⟩
  | 2, fork a (fork b c), h =>
    simp only [dagNodeN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨p, hp⟩ := hc a (by simp)
    obtain ⟨q, hq⟩ := hc b (by simp)
    obtain ⟨u, hu⟩ := hc c (by simp)
    exact ⟨.tri p q u, by simp [decode, tag, hp, hq, hu]⟩
  | 3, fork a b, h =>
    simp only [dagNodeN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨p, hp⟩ := hc a (by simp)
    obtain ⟨q, hq⟩ := hc b (by simp)
    exact ⟨.on p q, by simp [decode, tag, hp, hq]⟩
  | 4, fork e a, h =>
    simp only [dagNodeN, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨b, hb, rfl, -⟩ := h
    obtain ⟨p, hp⟩ := hc a (by simp)
    exact ⟨.loop b p, by simp [decode, tag, hb, hp]⟩

/-- **Only codes get through.** If the loop runs from a state whose stack is `L` to an
end state, every tree on `L` is a code. -/
theorem dag_valid (r : Bool) {x z : Tree} (h : Chain (Run ok (dagBody r)) (Mid false) x z)
    (hz : Tagged (endTag false) z) :
    ∀ L O, x = dagSt L O → L ≠ [] → ∀ t ∈ L, ∃ Q, decode t = some Q := by
  induction h with
  | @one x z hr =>
    rintro (_ | ⟨t, S⟩) O rfl hL
    · exact absurd rfl hL
    obtain ⟨n, B, ch, d, rfl, hd, rfl⟩ := (dag_body_iff r t S O z).1 hr
    have he : ch ++ S = [] := by
      cases h' : ch ++ S with
      | nil => rfl
      | cons _ _ => simp [h', dagSt, dagTag, Tagged, endTag] at hz
    simp only [List.append_eq_nil_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact dag_node_decode hd (by simp)
  | @cons x y z hr hm _ ih =>
    rintro (_ | ⟨t, S⟩) O rfl hL
    · exact absurd rfl hL
    obtain ⟨n, B, ch, d, rfl, hd, rfl⟩ := (dag_body_iff r t S O y).1 hr
    have hne : ch ++ S ≠ [] := by
      intro h'
      simp [h', Mid, dagSt, dagTag, Tagged, endTag] at hm
    have hv := ih hz _ _ rfl hne
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact dag_node_decode hd (fun c hc => hv c (List.mem_append_left _ hc))
    · exact hv u (List.mem_append_right _ hu)

end Trav

/-- **The traversal**: record the nodes of a code, reversed when `r`. Set up
`(△, ((c, △), △))` (`serPre` from `RevTape`), then one Janus loop. -/
def dagFlat (r : Bool) : Prog := .seq serPre (.loop false (dagBody r))

section Flat
variable {ok : Atom → Bool} [SimOk ok]

theorem dag_pre_iff (c y : Tree) : Run ok serPre c y ↔ y = dagSt [c] [] := by
  have h : Run ok serPre c (dagSt [c] []) := by
    simp [serPre, dagSt, dagTag, serL, sim_seq_iff, sim_unit_iff, sim_swap_iff]
  exact ⟨fun h' => h'.det h, fun e => e ▸ h⟩

theorem dag_flat_run (r : Bool) (P : Prog) :
    Run ok (dagFlat r) (code P) (dagSt [] (dagO (dagSel r P))) := by
  have hc := dag_chain (ok := ok) r P [] []
  rw [List.append_nil] at hc
  refine .seq ((dag_pre_iff _ _).2 rfl) (.loop rfl (iter_iff_chain.2 ⟨hc, ?_⟩))
  cases h : dagO (dagSel r P) with
  | nil => exact absurd h (dagO_ne_nil _)
  | cons e O => simp [dagSt, dagTag, Tagged, endTag]

/-- **The traversal, exactly**: it accepts exactly the codes, and records the nodes of
`P` (of `P.rev` when `r`). -/
theorem dag_flat_iff (r : Bool) (c z : Tree) :
    Run ok (dagFlat r) c z ↔ ∃ P, decode c = some P ∧ z = dagSt [] (dagO (dagSel r P)) := by
  constructor
  · intro h
    have hP : ∃ P, decode c = some P := by
      simp only [dagFlat, sim_seq_iff, dag_pre_iff, exists_eq_left] at h
      cases h with
      | loop _ hi =>
        obtain ⟨hc, hz⟩ := iter_iff_chain.1 hi
        exact dag_valid r hc hz [c] [] rfl (by simp) c (by simp)
    obtain ⟨P, hP⟩ := hP
    rw [← code_decode hP] at h ⊢
    exact ⟨P, decode_code P, h.det (dag_flat_run r P)⟩
  · rintro ⟨P, hP, rfl⟩
    rw [← code_decode hP]
    exact dag_flat_run r P

end Flat

/-! ## Reversal as a program -/

/-- **Reversal as a program**: record the nodes of the reversed program, then run the
plain traversal backwards, which rebuilds the code the record belongs to. -/
def dagP : Prog := .seq (dagFlat true) (dagFlat false).rev

section Dag
variable {ok : Atom → Bool} [SimOk ok]

/-- **`dagP` computes reversal on codes, exactly**: on a code of `P` it returns the code
of `P.rev`, and it has no output on trees that are not codes. -/
theorem dag_iff (c y : Tree) : Run ok dagP c y ↔ ∃ P, decode c = some P ∧ y = code P.rev := by
  simp only [dagP, sim_seq_iff, run_rev_iff SimOk.rev_eq, dag_flat_iff]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, he⟩
    refine ⟨P, hP, Run.inj (ok := ok) (P := dagFlat false) ?_ (dag_flat_run false P.rev)⟩
    rw [← code_decode hQ]
    have := dag_flat_run (ok := ok) false Q
    rw [← he] at this
    simpa [dagSel] using this
  · rintro ⟨P, hP, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, P.rev, decode_code _, by simp [dagSel]⟩

/-- On the code of a program. -/
theorem dag_code_iff (P : Prog) (y : Tree) : Run ok dagP (code P) y ↔ y = code P.rev := by
  simp [dag_iff, decode_code]

/-- `dagP` undoes itself: on codes, running it twice is the identity, and the run of
`dagP` on any tree that is not a code has no output. -/
theorem dag_dag_iff (c y : Tree) :
    Run ok (.seq dagP dagP) c y ↔ (∃ P, decode c = some P) ∧ y = c := by
  simp only [sim_seq_iff, dag_iff]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, Q, hQ, rfl⟩
    rw [decode_code] at hQ
    cases hQ
    exact ⟨⟨P, hP⟩, by rw [Prog.rev_rev, code_decode hP]⟩
  · rintro ⟨⟨P, hP⟩, rfl⟩
    exact ⟨_, ⟨P, hP, rfl⟩, P.rev, decode_code _, by rw [Prog.rev_rev, code_decode hP]⟩

/-- `dagP.rev`, the program read backwards, computes the same function. -/
theorem dag_rev_iff (c y : Tree) :
    Run ok dagP.rev c y ↔ ∃ P, decode c = some P ∧ y = code P.rev := by
  rw [run_rev_iff SimOk.rev_eq, dag_iff]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.rev, decode_code _, by rw [Prog.rev_rev, code_decode hP]⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.rev, decode_code _, by rw [Prog.rev_rev, code_decode hP]⟩

end Dag

/-- **`dagP` uses no `eval`.** -/
theorem allowed_dagP : dagP.allowed okNoEval = true := by decide

/-! ## Running backwards inside the calculus -/

/-- **The internal `flip'`**: on `(c, y)` with `c` a code, replace `c` by the code of the
reversed program. -/
def dagFlipP : Prog := .on dagP idP

/-- **Uncall**: given the code of `P` and an output `y`, recover the input and keep the
code. -/
def dagUncallP : Prog := .seq dagFlipP (.atom .eval)

/-- **The internal `apply'`**: run the coded program and keep its code in place. -/
def dagApplyP : Prog := .seq (.atom .eval) dagFlipP

theorem allowed_dagFlipP : dagFlipP.allowed okNoEval = true := by decide

theorem allowed_all (P : Prog) : P.allowed all = true := by
  induction P <;> simp_all [Prog.allowed, all]

section Flip
variable {ok : Atom → Bool} [SimOk ok]

/-- **`dagFlipP` computes `flip'` on pairs whose left part is a code**, and has no
output on the other pairs (where `flip'` is the identity). Only pairs are covered:
like every `on`, `dagFlipP` also acts on `△` and on stems. -/
theorem dag_flip_iff (c y w : Tree) :
    Run ok dagFlipP (fork c y) w ↔
      (∃ P, decode c = some P) ∧ w = fork (flip' (c, y)).1 (flip' (c, y)).2 := by
  simp only [dagFlipP, sim_on_fork_iff, dag_iff, sim_idP_iff]
  constructor
  · rintro ⟨_, _, ⟨P, hP, rfl⟩, rfl, rfl⟩
    exact ⟨⟨P, hP⟩, by rw [flip'_of_decode hP]⟩
  · rintro ⟨⟨P, hP⟩, rfl⟩
    exact ⟨_, _, ⟨P, hP, rfl⟩, rfl, by rw [flip'_of_decode hP]⟩

end Flip

theorem dag_eval_iff (x w : Tree) :
    Run all (.atom .eval) x w ↔
      ∃ c u v P, x = fork c u ∧ decode c = some P ∧ Run all P u v ∧
        w = fork (code P.rev) v := by
  constructor
  · intro h
    cases h with
    | eval _ hd _ hr => exact ⟨_, _, _, _, rfl, hd, hr, rfl⟩
  · rintro ⟨c, u, v, P, rfl, hd, hr, rfl⟩
    exact .eval rfl hd (allowed_all P) hr

/-- **Uncall, exactly**: on `(c, y)` the program `dagUncallP` returns `(c, x)` exactly
when `c` codes a program that maps `x` to `y`. -/
theorem dag_uncall_iff (c y w : Tree) :
    Run all dagUncallP (fork c y) w ↔
      ∃ P x, decode c = some P ∧ Run all P x y ∧ w = fork c x := by
  simp only [dagUncallP, sim_seq_iff, dagFlipP, sim_on_fork_iff, dag_iff, sim_idP_iff,
    dag_eval_iff]
  constructor
  · rintro ⟨_, ⟨_, _, ⟨P, hP, rfl⟩, rfl, rfl⟩, _, _, _, Q, he, hQ, hr, rfl⟩
    simp only [Tree.fork.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [decode_code] at hQ
    cases hQ
    refine ⟨P, _, hP, (run_rev_iff all_rev).1 hr, ?_⟩
    rw [Prog.rev_rev, code_decode hP]
  · rintro ⟨P, x, hP, hr, rfl⟩
    refine ⟨_, ⟨_, _, ⟨P, hP, rfl⟩, rfl, rfl⟩, _, _, _, P.rev, rfl, decode_code _,
      (run_rev_iff all_rev).2 hr, ?_⟩
    rw [Prog.rev_rev, code_decode hP]

/-- **Running backwards inside the calculus**: given the code of `P` and an output `y`,
`dagUncallP` recovers the input `x` and keeps the code. -/
theorem dag_uncall (P : Prog) (x y : Tree) :
    Run all dagUncallP (fork (code P) y) (fork (code P) x) ↔ Run all P x y := by
  rw [dag_uncall_iff]
  constructor
  · rintro ⟨Q, x', hQ, hr, he⟩
    rw [decode_code] at hQ
    cases hQ
    simp only [Tree.fork.injEq, true_and] at he
    exact he ▸ hr
  · intro h
    exact ⟨P, x, decode_code P, h, rfl⟩

/-- **The internal `apply'`, exactly**: `dagApplyP` computes `Apply' all`, the variant
of `apply` that hands the code back unchanged. -/
theorem dag_apply'_iff (c x c' y : Tree) :
    Run all dagApplyP (fork c x) (fork c' y) ↔ Apply' all (c, x) (c', y) := by
  simp only [dagApplyP, sim_seq_iff, dag_eval_iff, Apply']
  constructor
  · rintro ⟨_, ⟨_, _, v, P, he, hP, hr, rfl⟩, h⟩
    simp only [Tree.fork.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [dag_flip_iff, flip'_of_decode (decode_code P.rev), Prog.rev_rev, code_decode hP] at h
    simp only [Tree.fork.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨P, hP, allowed_all P, hr, rfl⟩
  · rintro ⟨P, hP, -, hr, he⟩
    subst he
    refine ⟨_, ⟨_, x, y, P, rfl, hP, hr, rfl⟩, ?_⟩
    rw [dag_flip_iff, flip'_of_decode (decode_code P.rev), Prog.rev_rev, code_decode hP]
    exact ⟨⟨_, decode_code _⟩, rfl⟩

/-! ## Reversal and `flip` are programs -/

/-- **Reversal and `flip'` are programs, not pieces.** One eval-free program computes
reversal on codes exactly, in every fragment with the seven non-eval atoms; one
eval-free program computes `flip'` on pairs whose left part is a code (with no
output on other pairs); and with `eval`, running a coded program backwards is a
program. -/
theorem dagger_is_program :
    (∃ D : Prog, D.allowed okNoEval = true ∧ ∀ (ok : Atom → Bool) [SimOk ok] (c y : Tree),
      Run ok D c y ↔ ∃ P, decode c = some P ∧ y = code P.rev) ∧
    (∃ F : Prog, F.allowed okNoEval = true ∧ ∀ (ok : Atom → Bool) [SimOk ok] (c y w : Tree),
      Run ok F (fork c y) w ↔
        (∃ P, decode c = some P) ∧ w = fork (flip' (c, y)).1 (flip' (c, y)).2) ∧
    (∃ U : Prog, ∀ (P : Prog) (x y : Tree),
      Run all U (fork (code P) y) (fork (code P) x) ↔ Run all P x y) :=
  ⟨⟨dagP, allowed_dagP, fun _ _ => dag_iff⟩,
   ⟨dagFlipP, allowed_dagFlipP, fun _ _ => dag_flip_iff⟩, ⟨dagUncallP, dag_uncall⟩⟩

/-- **Reversal without `loop`**: compiled with `elCompile` (`RevEvalLoop`), reversal is
also a program of the fragment without `loop` (with `eval`). -/
theorem dag_loopFree :
    (elCompile dagP).allowedC fragNoLoop all = true ∧
      ∀ c y, RunC fragNoLoop all (elCompile dagP) c y ↔
        ∃ P, decode c = some P ∧ y = code P.rev :=
  ⟨(loop_definable_from_eval dagP allowed_dagP).1, fun c y =>
    ((loop_definable_from_eval dagP allowed_dagP).2 c y).trans (dag_iff (ok := all) c y)⟩

/-! ## Examples -/

/-- `stem; loop false assoc` reversed is `loop true assocInv; stemInv`, computed by
`dagP` without `eval`. -/
theorem dag_example (y : Tree) :
    Run okNoEval dagP (code (.seq (.atom .stem) (.loop false (.atom .assoc)))) y ↔
      y = code (.seq (.loop true (.atom .assocInv)) (.atom .stemInv)) := by
  rw [dag_code_iff]; rfl

/-- The doubling loop of `RevNecessary`, reversed. -/
theorem dag_example_double (y : Tree) :
    Run okNoEval dagP (code doubleP) y ↔ y = code doubleP.rev :=
  dag_code_iff doubleP y

/-- Not a code: a `seq` tag with a leaf payload. No output. -/
theorem dag_example_noncode (y : Tree) : ¬ Run okNoEval dagP (fork (tag 1) leaf) y := by
  rw [dag_iff]; rintro ⟨P, h, -⟩; cases h

/-- Not a code: an atom tag with a payload that codes no atom. No output. -/
theorem dag_example_noncode' (y : Tree) :
    ¬ Run okNoEval dagP (fork leaf (fork (stem leaf) (stem leaf))) y := by
  rw [dag_iff]; rintro ⟨P, h, -⟩; cases h

/-- **Uncall, non-vacuously**: handed the code of the doubling loop and `2n`, the
program `dagUncallP` returns `n` and keeps the code. -/
theorem dag_uncall_double (n : Nat) (w : Tree) :
    Run all dagUncallP (fork (code doubleP) (tag (2 * n))) w ↔
      w = fork (code doubleP) (tag n) := by
  have hd : Run all doubleP (tag n) (tag (2 * n)) := run_doubleP (fun _ _ => rfl) n
  rw [dag_uncall_iff]
  constructor
  · rintro ⟨P, x, hP, hr, rfl⟩
    rw [decode_code] at hP
    cases hP
    rw [Run.inj hr hd]
  · rintro rfl
    exact ⟨doubleP, tag n, decode_code _, hd, rfl⟩

/-- Uncall of `stem` on `△△`: the input `△`. -/
theorem dag_uncall_stem (w : Tree) :
    Run all dagUncallP (fork (code (.atom .stem)) (stem leaf)) w ↔
      w = fork (code (.atom .stem)) leaf := by
  rw [dag_uncall_iff]
  constructor
  · rintro ⟨P, x, hP, hr, rfl⟩
    rw [decode_code] at hP
    cases hP
    cases hr
    rfl
  · rintro rfl
    exact ⟨_, _, decode_code _, .stem _ rfl, rfl⟩

end RevCore
end TreeCalculus

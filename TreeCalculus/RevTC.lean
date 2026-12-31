/-
# A reflective reversible tree calculus

Tree calculus has one operator, five rules, and no syntax besides trees: a program is a
tree read by its shape, so reflection is free. `RevCore` is a two-way calculus with a
separate program syntax, codes, and `eval` reading codes back. This module and
`RevTCCore`, `RevTCLoop` and `RevTCBounds` put the two together: a reversible calculus
whose programs are trees read directly by shape, with nine rules, in which apply undoes
itself, a tree evaluates programs held in the data, and every eval-free RevCore program
has an exact equivalent tree; hence so does every function on trees that a reversible
Turing machine computes in the sense of `Rtm.Computes`.

**The calculus** (`RtcApply p x p' y`: `p` applied to `x` gives the pair `(p', y)`).
A program is `(△, q)`, which runs the *body* `q` forwards, or `(△△, q)`, which runs it
backwards, or `△`, which is `eval`. Reversal `rtcRev` swaps the markers `△` and `△△`
of `(△, q)` and `(△△, q)` and is the identity on every other tree; it is an involution
on all trees. Every other tree (stems, forks whose left part is not `△` or `△△`) is a
program with no runs. Bodies are read by tree calculus's five shapes:

| rule  | program              | input            | output program        | output           | premise                    |
|-------|----------------------|------------------|-----------------------|------------------|----------------------------|
| sym   | `p'`                 | `y`              | `p`                   | `x`              | `p x ⇒ p' y`               |
| eval  | `△`                  | `(c, x)`         | `△`                   | `(c', y)`        | `c x ⇒ c' y`               |
| stem  | `(△, △)`             | `x`              | `(△△, △)`             | `△x`             |                            |
| push  | `(△, △u)`            | `x`              | `(△△, △u)`            | `(u, x)`         |                            |
| rot   | `(△, (△, a))`        | `(u, (v, w))`    | `(△△, (△, a))`        | `(w, y)`         | `a (u, v) ⇒ _ y`           |
| seq   | `(△, (△a, b))`       | `x`              | `(△△, (△a, b))`       | `z`              | `a x ⇒ _ y`, `b y ⇒ _ z`   |
| triL  | `(△, ((a, b), c))`   | `(△, r)`         | `(△△, ((a, b), c))`   | `(△, r')`        | `a (△, r) ⇒ _ (△, r')`     |
| triS  | `(△, ((a, b), c))`   | `(△t, r)`        | `(△△, ((a, b), c))`   | `(△t', r')`      | `b (△t, r) ⇒ _ (△t', r')`  |
| triF  | `(△, ((a, b), c))`   | `((t₁, t₂), r)`  | `(△△, ((a, b), c))`   | `((s₁, s₂), r')` | `c ((t₁, t₂), r) ⇒ _ ((s₁, s₂), r')` |

**Counting.** Nine rules, one per constructor of `RtcApply`. Tree calculus's `Eval`
has seven constructors: two that build values (`△ z = △z`, `△u z = (u, z)`) and its five
reduction rules (K, S and triage in three cases). Here seven clauses cover the same
five body shapes, in the same positions (`stem` and `push` for the two value clauses,
`rot` for K, `seq` for S, three `tri` rules for triage), and `sym` (reversal) and
`eval` (reflection) bring the total to nine. Backward runs are not extra rules: `(△△, q)` runs
`q` backwards by `sym` alone, and the inverses of `stem`, `push`, `rot`, `seq` and `tri`
are the same rules read through `sym` (`rtcRun_bwd_iff` shows that this is still a
syntax-directed interpreter, `rtcStep`). There is no loop rule.

**Main results.**

* `rtc_contract` (`RevTCCore`): `RtcApply p x p' y → p' = rtcRev p ∧ RtcApply p' y p x ∧
  ∀ q z, RtcApply p' y q z ↔ q = p ∧ z = x`. Apply undoes itself and `flip` is the
  identity, which is what `shape_flip_id_of_involutive` forces for an involutive
  reversal (there for calculi in which every program halts somewhere). The work is
  `rtcRun_det` and `rtcRun_inj`: **every tree denotes a partial injection.**
* `rtcRun_rev_iff`: `RtcRun (rtcRev p) y x ↔ RtcRun p x y`; reversal is flipping the
  marker, on all trees.
* **Reflection.** `rtcRun_eval_fork_iff`: `RtcRun rtcEval (fork c x) w ↔ ∃ y,
  w = fork (rtcRev c) y ∧ RtcRun c x y`. Programs build and run programs:
  `rtcUncall_iff` runs a program from the data backwards by putting a stem on its
  marker; `rtcCopy_iff` copies a tree (`x ↦ (x, x)`) by building `(△, △x)` and
  evaluating it.
* **Iteration from reflection** (`RevTCLoop`). `rtcLoop_iff`: for every tree `A`,
  `RtcRun (rtcLoop d A) x z ↔ Tagged (startTag d) x ∧ ∃ n, RtcIterN (RtcRun A) d x n z`,
  exactly RevCore's Janus loop, by recursion through `eval` (a helper `(△△, △P)` in the
  data supplies the code), counting, stepping back and uncounting.
* **Exact compilation.** `rtc_compile_iff`: for `P.allowed okNoEval = true` and any
  `ok` with `SimOk ok`, `RtcRun (rtcCompile P) x y ↔ Run ok P x y`.
* **Universality.** `rtc_universal`: if `M.WF` and `M.Computes f` then
  `RtcRun (rtcCompile (tapeProg M)) t y ↔ f t = some y`. Granting the cited
  completeness of reversible Turing machines (Bennett; Axelsen and Glück) and the
  unformalised transport of their input/output convention to `Rtm.Computes`, every
  computable partial injection on trees is a tree of this calculus.
* **Necessity** (`RevTCBounds`). Deleting any one of `sym`, `eval`, `stem`, `push`, `rot`,
  `seq`, or all three `tri` rules, loses a function the full calculus computes
  (`rtcF_sym_necessary`, `rtcF_eval_necessary`, `rtcF_stem_necessary`,
  `rtcF_push_necessary`, `rtcF_rot_necessary`, `rtcF_seq_necessary`,
  `rtcF_tri_necessary`; collected in `rtcF_necessary_summary` and
  `rtc_seven_necessary`). The invariants: stems never decrease without `sym`; leaves
  are invariant without `push`; stems wrap only trees already present without `stem`;
  runs from `△` have two shapes without `seq`; growth is bounded by program size
  without `eval`; information never leaves the bottom of the right spine without
  `rot`; a stem and a fork `((p, q), w)` look alike without `tri`.
* **Non-vacuity.** `rtcRun_id_iff`, `rtcDouble_iff` (a tree doubling numerals),
  `rtcHalve_iff` (its marker flipped halves them), `rtc_graft`, `rtcCopy_iff`,
  `rtcUncall_iff`.

**Scope of the lower bounds.** They are about sub-calculi of this one, obtained by
deleting rules (each theorem assumes only that its rule, or its three `tri` rules, are
deleted, so it also covers deleting more). So every universal sub-calculus of this
calculus contains `sym`, `eval`, `stem`, `push`, `rot`, `seq` and at least one `tri`
rule: the least number of rules of one is 7, 8 or 9. They say nothing about other
designs.

**Not proved here.**

* Whether each `tri` rule is necessary on its own (so whether 7 or 8 rules suffice in
  this family). With two `tri` rules present the relation used for the group fails,
  and `eval` on `((△, t), x)` already tells a leaf from a stem (it applies the `stem`
  rule or the `push` rule). Open.
* Lower bounds for other designs of this kind (programs read by shape, polarity by a
  cheap involution), for instance with `rot` and `push` merged into one rule.
* Compiling RevCore programs that use RevCore's own `eval` (which reads RevCore codes):
  the compiler covers eval-free programs, which suffices for universality.
* The completeness of reversible Turing machines (cited) and the transport of their
  convention to `Rtm.Computes` (not formalised).
* Cost. The compiled loop runs its body about three times per iteration, plus calls.

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.RevTCLoop
import TreeCalculus.RevTCBounds
import TreeCalculus.RevTape

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (Prog Atom Run Iter Tagged startTag endTag tag Mid Chain SimOk okNoEval
  sim_seq_iff iter_iff_chain tapeProg tape_universal Rtm tapeGraftM tapeGraft
  tapeGraftM_wf tapeGraftM_computes allowed_tapeProg doubleP run_doubleP)

/-! ## The compiler -/

/-- **Compiling RevCore's eval-free programs into trees.** Atoms go to their derived
trees, `seq` and `tri` to the rules of the same name, `on` to `rtcOnAll`, and `loop`
to `rtcLoop`. (`eval` goes to a tree with no runs; eval-free programs do not use it.) -/
def rtcCompile : Prog → Tree
  | .atom .swap => rtcSwap
  | .atom .assoc => rtcAssoc
  | .atom .assocInv => rtcAssocInv
  | .atom .stem => rtcStemP
  | .atom .stemInv => rtcRev rtcStemP
  | .atom .unit => rtcPush leaf
  | .atom .unitInv => rtcPop leaf
  | .atom .eval => rtcFail
  | .seq a b => rtcSeq (rtcCompile a) (rtcCompile b)
  | .tri a b c => rtcTri (rtcCompile a) (rtcCompile b) (rtcCompile c)
  | .on a b => rtcOnAll (rtcCompile a) (rtcCompile b)
  | .loop d a => rtcLoop d (rtcCompile a)

section Compile
variable {ok : Atom → Bool} [SimOk ok]

theorem rtc_atom_iff (a : Atom) (ha : a ≠ .eval) (x y : Tree) :
    RtcRun (rtcCompile (.atom a)) x y ↔ Run ok (.atom a) x y := by
  have hok : ok a = true := SimOk.ok_of_ne a ha
  cases a with
  | swap =>
    rw [rtcCompile, rtcRun_swap_iff]
    exact ⟨fun ⟨u, v, h1, h2⟩ => h1 ▸ h2 ▸ .swap u v hok,
      fun h => by cases h; exact ⟨_, _, rfl, rfl⟩⟩
  | assoc =>
    rw [rtcCompile, rtcRun_assoc_iff]
    exact ⟨fun ⟨u, v, w, h1, h2⟩ => h1 ▸ h2 ▸ .assoc u v w hok,
      fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩⟩
  | assocInv =>
    rw [rtcCompile, rtcRun_assocInv_iff]
    exact ⟨fun ⟨u, v, w, h1, h2⟩ => h1 ▸ h2 ▸ .assocInv u v w hok,
      fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩⟩
  | stem =>
    rw [rtcCompile, rtcRun_stemP_iff]
    exact ⟨fun h => h ▸ .stem x hok, fun h => by cases h; rfl⟩
  | stemInv =>
    rw [rtcCompile, rtcRun_stemInv_iff]
    exact ⟨fun h => h ▸ .stemInv y hok, fun h => by cases h; rfl⟩
  | unit =>
    rw [rtcCompile, rtcRun_push_iff]
    exact ⟨fun h => h ▸ .unit x hok, fun h => by cases h; rfl⟩
  | unitInv =>
    rw [rtcCompile, rtcRun_pop_iff]
    exact ⟨fun h => h ▸ .unitInv y hok, fun h => by cases h; rfl⟩
  | eval => exact absurd rfl ha

theorem rtc_chain_congr {R R' : Tree → Tree → Prop} (h : ∀ x y, R x y ↔ R' x y)
    {M : Tree → Prop} {x z : Tree} : Chain R M x z ↔ Chain R' M x z := by
  rw [rtcChain_iff_chain, rtcChain_iff_chain]
  exact ⟨fun ⟨n, c⟩ => ⟨n, c.mono (fun u v => (h u v).1) (fun _ h => h)⟩,
    fun ⟨n, c⟩ => ⟨n, c.mono (fun u v => (h u v).2) (fun _ h => h)⟩⟩

/-- **Exact compilation.** Every eval-free program of RevCore and its tree have the
same runs. -/
theorem rtc_compile_iff :
    ∀ (P : Prog), P.allowed okNoEval = true →
      ∀ x y, RtcRun (rtcCompile P) x y ↔ Run ok P x y
  | .atom a, hP, x, y => by
      have ha : a ≠ .eval := by rintro rfl; simp [Prog.allowed, okNoEval] at hP
      exact rtc_atom_iff a ha x y
  | .seq a b, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := rtc_compile_iff a hP.1
      have ihb := rtc_compile_iff b hP.2
      simp only [rtcCompile, rtcRun_seq_iff, iha, ihb, sim_seq_iff]
  | .tri a b c, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := rtc_compile_iff a hP.1.1
      have ihb := rtc_compile_iff b hP.1.2
      have ihc := rtc_compile_iff c hP.2
      rw [rtcCompile, rtcRun_tri_iff]
      constructor
      · rintro (⟨r, r', rfl, rfl, h⟩ | ⟨t, r, t', r', rfl, rfl, h⟩ |
          ⟨t₁, t₂, r, s₁, s₂, r', rfl, rfl, h⟩)
        · exact .triL ((iha _ _).1 h)
        · exact .triS ((ihb _ _).1 h)
        · exact .triF ((ihc _ _).1 h)
      · intro h
        cases h with
        | triL h => exact .inl ⟨_, _, rfl, rfl, (iha _ _).2 h⟩
        | triS h => exact .inr (.inl ⟨_, _, _, _, rfl, rfl, (ihb _ _).2 h⟩)
        | triF h => exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, (ihc _ _).2 h⟩)
  | .on a b, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := rtc_compile_iff a hP.1
      have ihb := rtc_compile_iff b hP.2
      rw [rtcCompile]
      cases x with
      | leaf =>
        rw [rtcRun_onAll_leaf]
        exact ⟨fun h => by subst h; exact .onL, fun h => by cases h; rfl⟩
      | stem u =>
        rw [rtcRun_onAll_stem]
        constructor
        · rintro ⟨u', h, rfl⟩; exact .onS ((iha _ _).1 h)
        · intro h; cases h with | onS h => exact ⟨_, (iha _ _).2 h, rfl⟩
      | fork u v =>
        rw [rtcRun_onAll_fork]
        constructor
        · rintro ⟨u', v', h1, h2, rfl⟩; exact .onF ((iha _ _).1 h1) ((ihb _ _).1 h2)
        · intro h; cases h with | onF h1 h2 => exact ⟨_, _, (iha _ _).2 h1, (ihb _ _).2 h2, rfl⟩
  | .loop d a, hP, x, y => by
      have iha := rtc_compile_iff a hP
      rw [rtcCompile, rtcLoop_iff_chain, rtc_chain_congr iha]
      constructor
      · rintro ⟨hs, hc, ht⟩
        exact .loop hs (iter_iff_chain.mpr ⟨hc, ht⟩)
      · intro h
        cases h with
        | loop hs hi =>
          obtain ⟨hc, ht⟩ := iter_iff_chain.mp hi
          exact ⟨hs, hc, ht⟩

end Compile

/-- **Universality.** If a reversible Turing machine in standard form computes `f` on
codes of trees (`Rtm.Computes`), the tree `rtcCompile (tapeProg M)` computes `f` on
trees, exactly: it maps `t` to `y` iff `f t = some y`. -/
theorem rtc_universal (M : Rtm) (hM : M.WF) (f : Tree → Option Tree) (hf : M.Computes f)
    (t y : Tree) : RtcRun (rtcCompile (tapeProg M)) t y ↔ f t = some y := by
  rw [rtc_compile_iff (ok := okNoEval) _ (allowed_tapeProg M)]
  exact tape_universal (ok := okNoEval) M hM f hf t y

/-! ## Examples -/

/-- Non-vacuity: a tree that replaces the leftmost leaf by `△△`. -/
theorem rtc_graft (t y : Tree) :
    RtcRun (rtcCompile (tapeProg tapeGraftM)) t y ↔ y = tapeGraft t := by
  rw [rtc_universal tapeGraftM tapeGraftM_wf _ tapeGraftM_computes, Option.some.injEq, eq_comm]

/-- The doubling program of `RevNecessary` as a tree. -/
def rtcDouble : Tree := rtcCompile doubleP

/-- **A tree that doubles numerals.** -/
theorem rtcDouble_iff (n : Nat) (y : Tree) : RtcRun rtcDouble (tag n) y ↔ y = tag (2 * n) := by
  have h : RtcRun rtcDouble (tag n) (tag (2 * n)) :=
    (rtc_compile_iff (ok := okNoEval) doubleP rfl _ _).mpr (run_doubleP (fun _ h => h) n)
  exact ⟨fun h' => rtcRun_det h h', fun e => e ▸ h⟩

/-- **Flipping the marker halves.** `rtcRev rtcDouble` is `rtcDouble` with `(△, ·)`
replaced by `(△△, ·)` at the root; it maps `△²ⁿ△` to `△ⁿ△`. -/
theorem rtcHalve_iff (n : Nat) (x : Tree) :
    RtcRun (rtcRev rtcDouble) (tag (2 * n)) x ↔ x = tag n := by
  rw [rtcRun_rev_iff]
  constructor
  · intro h
    have h' := (rtcDouble_iff n _).mpr rfl
    exact (rtcRun_inj h' h)
  · rintro rfl; exact (rtcDouble_iff n _).mpr rfl

/-! ## The necessary rules, in the full calculus -/

/-- **The full calculus does the seven things that need `sym`, `push`, `stem`, `seq`,
`eval`, `rot` and a `tri` rule** (`rtcF_necessary_summary`): so a fragment keeping all
its abilities keeps those six rules and one of the three `tri` rules. -/
theorem rtc_seven_necessary :
    (∃ p p', RtcApplyF (fun _ => true) p (stem leaf) p' leaf) ∧
    (∃ p p', RtcApplyF (fun _ => true) p leaf p' (fork leaf leaf)) ∧
    (∃ p, ∀ x, ∃ p', RtcApplyF (fun _ => true) p x p' (stem x)) ∧
    (∃ p p', RtcApplyF (fun _ => true) p leaf p' (stem (stem leaf))) ∧
    (∃ p, ∀ n, ∃ p', RtcApplyF (fun _ => true) p (tag n) p' (tag (2 * n))) ∧
    (∃ p, RtcRunF (fun _ => true) p (fork leaf leaf) (fork leaf leaf) ∧
      RtcRunF (fun _ => true) p (fork leaf (stem leaf)) (fork (stem leaf) leaf)) ∧
    (∃ p, RtcRunF (fun _ => true) p (fork (stem leaf) (fork leaf (stem leaf)))
        (fork (stem leaf) (fork (stem leaf) leaf)) ∧
      RtcRunF (fun _ => true) p (fork (fork (fork leaf leaf) leaf) (fork leaf (stem leaf)))
        (fork (fork (fork leaf leaf) leaf) (fork leaf (stem leaf)))) := by
  obtain ⟨w1, w2, w3, w4, ⟨w5, w6⟩, ⟨w7, w8⟩⟩ := rtc_witnesses
  exact ⟨⟨_, _, rtcApplyF_all.mpr w1⟩, ⟨_, _, rtcApplyF_all.mpr w2⟩,
    ⟨_, fun x => ⟨_, rtcApplyF_all.mpr (w3 x)⟩⟩, ⟨_, _, rtcApplyF_all.mpr w4⟩,
    ⟨rtcDouble, fun n => ⟨_, rtcApplyF_all.mpr ((rtcDouble_iff n _).mpr rfl)⟩⟩,
    ⟨rtcSwap, rtcApplyF_all.mpr w5, rtcApplyF_all.mpr w6⟩,
    ⟨rtcTriWitness, rtcApplyF_all.mpr w7, rtcApplyF_all.mpr w8⟩⟩

end RevTC
end TreeCalculus

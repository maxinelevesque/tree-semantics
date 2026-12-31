/-
# A reflective reversible tree calculus in six rules: compilation and universality

Every eval-free RevCore program has a tree of the six-rule calculus with exactly its
runs (`rtd_compile_iff`): atoms go to the derived trees of `RevTCDesignCore`, `seq` to
the rule `seq`, `tri` to `rtdTri` (`RevTCDesignTri`, built from `eval`), `on` to
`rtdOnAll` and `loop` to `rtdLoop` (`RevTCDesignLoop`). Hence, through `tape_universal`,
every function on trees that a reversible Turing machine computes in the sense of
`Rtm.Computes` is a tree of the calculus (`rtd_universal`); with the cited completeness
of reversible Turing machines and the unformalised transport of their input/output
convention, every computable partial injection on trees is.

* `rtdCompile`, `rtd_compile_iff`   **exact compilation**
* `rtd_universal`                   **universality**, as `rtc_universal`
* `rtd_graft`, `rtdDouble_iff`, `rtdHalve_iff`   examples

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.RevTCDesignLoop
import TreeCalculus.RevTC

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (Prog Atom Run Iter Tagged startTag endTag tag Mid Chain SimOk okNoEval
  sim_seq_iff iter_iff_chain tapeProg tape_universal Rtm tapeGraftM tapeGraft
  tapeGraftM_wf tapeGraftM_computes allowed_tapeProg doubleP run_doubleP)

/-! ## The compiler -/

/-- **Compiling RevCore's eval-free programs into trees.** Atoms go to their derived
trees, `seq` and `tri` to the rules of the same name, `on` to `rtdOnAll`, and `loop`
to `rtdLoop`. (`eval` goes to a tree with no runs; eval-free programs do not use it.) -/
def rtdCompile : Prog → Tree
  | .atom .swap => rtdSwap
  | .atom .assoc => rtdAssoc
  | .atom .assocInv => rtdAssocInv
  | .atom .stem => rtdStemP
  | .atom .stemInv => rtcRev rtdStemP
  | .atom .unit => rtdPush leaf
  | .atom .unitInv => rtdPop leaf
  | .atom .eval => rtdFail
  | .seq a b => rtdSeq (rtdCompile a) (rtdCompile b)
  | .tri a b c => rtdTri (rtdCompile a) (rtdCompile b) (rtdCompile c)
  | .on a b => rtdOnAll (rtdCompile a) (rtdCompile b)
  | .loop d a => rtdLoop d (rtdCompile a)

section Compile
variable {ok : Atom → Bool} [SimOk ok]

theorem rtd_atom_iff (a : Atom) (ha : a ≠ .eval) (x y : Tree) :
    RtdRun (rtdCompile (.atom a)) x y ↔ Run ok (.atom a) x y := by
  have hok : ok a = true := SimOk.ok_of_ne a ha
  cases a with
  | swap =>
    rw [rtdCompile, rtdRun_swap_iff]
    exact ⟨fun ⟨u, v, h1, h2⟩ => h1 ▸ h2 ▸ .swap u v hok,
      fun h => by cases h; exact ⟨_, _, rfl, rfl⟩⟩
  | assoc =>
    rw [rtdCompile, rtdRun_assoc_iff]
    exact ⟨fun ⟨u, v, w, h1, h2⟩ => h1 ▸ h2 ▸ .assoc u v w hok,
      fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩⟩
  | assocInv =>
    rw [rtdCompile, rtdRun_assocInv_iff]
    exact ⟨fun ⟨u, v, w, h1, h2⟩ => h1 ▸ h2 ▸ .assocInv u v w hok,
      fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩⟩
  | stem =>
    rw [rtdCompile, rtdRun_stemP_iff]
    exact ⟨fun h => h ▸ .stem x hok, fun h => by cases h; rfl⟩
  | stemInv =>
    rw [rtdCompile, rtdRun_stemInv_iff]
    exact ⟨fun h => h ▸ .stemInv y hok, fun h => by cases h; rfl⟩
  | unit =>
    rw [rtdCompile, rtdRun_push_iff]
    exact ⟨fun h => h ▸ .unit x hok, fun h => by cases h; rfl⟩
  | unitInv =>
    rw [rtdCompile, rtdRun_pop_iff]
    exact ⟨fun h => h ▸ .unitInv y hok, fun h => by cases h; rfl⟩
  | eval => exact absurd rfl ha

/-- **Exact compilation.** Every eval-free program of RevCore and its tree have the
same runs. -/
theorem rtd_compile_iff :
    ∀ (P : Prog), P.allowed okNoEval = true →
      ∀ x y, RtdRun (rtdCompile P) x y ↔ Run ok P x y
  | .atom a, hP, x, y => by
      have ha : a ≠ .eval := by rintro rfl; simp [Prog.allowed, okNoEval] at hP
      exact rtd_atom_iff a ha x y
  | .seq a b, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := rtd_compile_iff a hP.1
      have ihb := rtd_compile_iff b hP.2
      simp only [rtdCompile, rtdRun_seq_iff, iha, ihb, sim_seq_iff]
  | .tri a b c, hP, x, y => by
      simp only [Prog.allowed, Bool.and_eq_true] at hP
      have iha := rtd_compile_iff a hP.1.1
      have ihb := rtd_compile_iff b hP.1.2
      have ihc := rtd_compile_iff c hP.2
      rw [rtdCompile, rtdRun_tri_iff]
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
      have iha := rtd_compile_iff a hP.1
      have ihb := rtd_compile_iff b hP.2
      rw [rtdCompile]
      cases x with
      | leaf =>
        rw [rtdRun_onAll_leaf]
        exact ⟨fun h => by subst h; exact .onL, fun h => by cases h; rfl⟩
      | stem u =>
        rw [rtdRun_onAll_stem]
        constructor
        · rintro ⟨u', h, rfl⟩; exact .onS ((iha _ _).1 h)
        · intro h; cases h with | onS h => exact ⟨_, (iha _ _).2 h, rfl⟩
      | fork u v =>
        rw [rtdRun_onAll_fork]
        constructor
        · rintro ⟨u', v', h1, h2, rfl⟩; exact .onF ((iha _ _).1 h1) ((ihb _ _).1 h2)
        · intro h; cases h with | onF h1 h2 => exact ⟨_, _, (iha _ _).2 h1, (ihb _ _).2 h2, rfl⟩
  | .loop d a, hP, x, y => by
      have iha := rtd_compile_iff a hP
      rw [rtdCompile, rtdLoop_iff_chain, rtc_chain_congr iha]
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
codes of trees (`Rtm.Computes`), the tree `rtdCompile (tapeProg M)` computes `f` on
trees, exactly: it maps `t` to `y` iff `f t = some y`. -/
theorem rtd_universal (M : Rtm) (hM : M.WF) (f : Tree → Option Tree) (hf : M.Computes f)
    (t y : Tree) : RtdRun (rtdCompile (tapeProg M)) t y ↔ f t = some y := by
  rw [rtd_compile_iff (ok := okNoEval) _ (allowed_tapeProg M)]
  exact tape_universal (ok := okNoEval) M hM f hf t y

/-! ## Examples -/

/-- Non-vacuity: a tree that replaces the leftmost leaf by `△△`. -/
theorem rtd_graft (t y : Tree) :
    RtdRun (rtdCompile (tapeProg tapeGraftM)) t y ↔ y = tapeGraft t := by
  rw [rtd_universal tapeGraftM tapeGraftM_wf _ tapeGraftM_computes, Option.some.injEq, eq_comm]

/-- The doubling program of `RevNecessary` as a tree. -/
def rtdDouble : Tree := rtdCompile doubleP

/-- **A tree that doubles numerals.** -/
theorem rtdDouble_iff (n : Nat) (y : Tree) : RtdRun rtdDouble (tag n) y ↔ y = tag (2 * n) := by
  have h : RtdRun rtdDouble (tag n) (tag (2 * n)) :=
    (rtd_compile_iff (ok := okNoEval) doubleP rfl _ _).mpr (run_doubleP (fun _ h => h) n)
  exact ⟨fun h' => rtdRun_det h h', fun e => e ▸ h⟩

/-- **Flipping the marker halves.** `rtcRev rtdDouble` is `rtdDouble` with `(△, ·)`
replaced by `(△△, ·)` at the root; it maps `△²ⁿ△` to `△ⁿ△`. -/
theorem rtdHalve_iff (n : Nat) (x : Tree) :
    RtdRun (rtcRev rtdDouble) (tag (2 * n)) x ↔ x = tag n := by
  rw [rtdRun_rev_iff]
  constructor
  · intro h
    have h' := (rtdDouble_iff n _).mpr rfl
    exact (rtdRun_inj h' h)
  · rintro rfl; exact (rtdDouble_iff n _).mpr rfl

end RevTC
end TreeCalculus

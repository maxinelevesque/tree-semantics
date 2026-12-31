/-
# Actual ordinary and tree compilation for implemented partial oracles

The actual supplied Mathlib code q may implement an arbitrary PARTIAL oracle,
not only a total Boolean characteristic function. The compiler is the same
pco15ToOrdinary as before, with its accepted primitive-recursive construction
and raw embedding identity. The proof connects it to blocking partial-query
semantics and derives a service ledger with no remaining oracle queries.

The same explicit frozen popToTree/fxEntry output implements the partial
source, on the same raw index and numeric input. A finite universal backend
is a parameter, with the frozen popBackend_exists providing inhabitation.

Not proved here. An actual q is required for execution. Existence from a
Nat.Partrec proof is mathematical existence, not a Prop-to-code algorithm.
No physical cost is assigned to an arbitrary oracle; the actual tree cost
is separate from the oracle ledger and is not bounded by it here.
-/
import TreeCalculusMathlib.PcaOraclePushPartialControls
import TreeCalculusMathlib.PcaOraclePushTree

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popOrdinaryCode : Nat.Partrec.Code → popCode
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair f g => .pair (popOrdinaryCode f) (popOrdinaryCode g)
  | .comp f g => .comp (popOrdinaryCode f) (popOrdinaryCode g)
  | .prec f g => .prec (popOrdinaryCode f) (popOrdinaryCode g)
  | .rfind' f => .rfind (popOrdinaryCode f)

@[simp] theorem popOrdinaryCode_encode (c : Nat.Partrec.Code) :
    popEncode (popOrdinaryCode c) = pco14Embed c := by
  induction c <;> simp [popOrdinaryCode, popEncode, pco14Embed, *]

@[simp] theorem popOrdinaryCode_decode (c : Nat.Partrec.Code) :
    popDecode (pco14Embed c) = popOrdinaryCode c := by
  apply popEncode_injective
  simp only [popEncode_decode, popOrdinaryCode_encode]

theorem popOrdinaryCode_leaves (c : Nat.Partrec.Code) : popLeaves (popOrdinaryCode c) = 0 := by
  induction c <;> simp [popOrdinaryCode, popLeaves, *]

theorem popOrdinaryCode_eval (O : Nat →. Nat) (c : Nat.Partrec.Code) (n : Nat) :
    popPartialEval O (popOrdinaryCode c) n = c.eval n := by
  induction c generalizing n with
  | zero =>
    simp only [popOrdinaryCode, popPartialEval, Nat.Partrec.Code.eval]
    rfl
  | succ => simp [popOrdinaryCode, popPartialEval, Nat.Partrec.Code.eval]
  | left => simp [popOrdinaryCode, popPartialEval, Nat.Partrec.Code.eval]
  | right => simp [popOrdinaryCode, popPartialEval, Nat.Partrec.Code.eval]
  | pair f g ihf ihg =>
    simp only [popOrdinaryCode, popPartialEval_pair, Nat.Partrec.Code.eval, ihf, ihg]
  | comp f g ihf ihg =>
    simp only [popOrdinaryCode, popPartialEval_comp, Nat.Partrec.Code.eval, ihg]
    rw [funext ihf]
  | prec f g ihf ihg =>
    simp only [popOrdinaryCode, popPartialEval_prec, Nat.Partrec.Code.eval, Nat.unpaired, ihf, ihg]
  | rfind' f ihf =>
    simp only [popOrdinaryCode, popPartialEval_rfind, Nat.Partrec.Code.eval, Nat.unpaired, ihf]

theorem popPartialEmbed_eval (O : Nat →. Nat) (c : Nat.Partrec.Code) (n : Nat) :
    popPartialRawEval O (pco14Embed c) n = c.eval n := by
  rw [popPartialRawEval, popOrdinaryCode_decode, popOrdinaryCode_eval]

/-- Equality of produced syntax, not just equality of values on tests. -/
theorem popOrdinaryCode_compile (q : Nat.Partrec.Code) (e : Nat) :
    popOrdinaryCode (pco15ToOrdinary q e) = popSubst (popOrdinaryCode q) (popDecode e) := by
  apply popEncode_injective
  simp only [popOrdinaryCode_encode, popSubst_encode, popEncode_decode, pco15ToOrdinary_embed]

theorem popOrdinaryCode_compile_size (q : Nat.Partrec.Code) (e : Nat) :
    popSize (popOrdinaryCode (pco15ToOrdinary q e)) =
      popSolid (popDecode e) + popLeaves (popDecode e) * popSize (popOrdinaryCode q) := by
  rw [popOrdinaryCode_compile, popSubst_size]

/-- Exact ordinary execution, including blocking and every search prefix. -/
theorem popPartialToOrdinary_eval (O : Nat →. Nat) (q : Nat.Partrec.Code)
    (hq : ∀ n, q.eval n = O n) (e n : Nat) :
    (pco15ToOrdinary q e).eval n = popPartialRawEval O e n := by
  have hq' : ∀ a, popPartialRawEval popPartialNowhere (pco14Embed q) a = O a :=
    fun a => (popPartialEmbed_eval popPartialNowhere q a).trans (hq a)
  calc
    (pco15ToOrdinary q e).eval n =
        popPartialRawEval popPartialNowhere (pco14Embed (pco15ToOrdinary q e)) n :=
      (popPartialEmbed_eval _ _ _).symm
    _ = popPartialRawEval popPartialNowhere (pco15Subst (pco14Embed q) e) n := by
      rw [pco15ToOrdinary_embed]
    _ = popPartialRawEval O e n := popPartialSubst_raw O _ _ _ _ hq'

theorem popPartialOrdinary_compile (O : Nat →. Nat) (hO : Nat.Partrec O) :
    ∃ C : Nat → Nat.Partrec.Code, Primrec C ∧
      ∀ e n, (C e).eval n = popPartialRawEval O e n := by
  obtain ⟨q, hq⟩ := Nat.Partrec.Code.exists_code.mp hO
  exact ⟨pco15ToOrdinary q, pco15ToOrdinary_primrec.comp (Primrec.const q) Primrec.id,
    popPartialToOrdinary_eval O q (fun n => congrFun hq n)⟩

/-- A partial-recursive blocking oracle adds no ordinary partial functions.
This constructs the joint source evaluator through the actual ordinary compiler. -/
theorem popPartialUniversal_partrec (O : Nat →. Nat) (hO : Nat.Partrec O) :
    Nat.Partrec (fun p => popPartialRawEval O p.unpair.1 p.unpair.2) := by
  obtain ⟨C, hC, hsim⟩ := popPartialOrdinary_compile O hO
  apply Partrec.nat_iff.mp
  exact (Nat.Partrec.Code.eval_part.comp
    (hC.to_comp.comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)).of_eq
      (fun p => hsim p.unpair.1 p.unpair.2)

theorem popPartialExec_no_queries {O : Nat →. Nat} {e : popCode} {n r w : Nat}
    {qs : List (Nat × Nat)} (h : popPartialExec O e n r w qs) (hz : popLeaves e = 0) :
    qs = [] := by
  revert hz
  induction h with
  | zero n => intro _; rfl
  | succ n => intro _; rfl
  | left n => intro _; rfl
  | right n => intro _; rfl
  | oracle hr => intro hz; simp [popLeaves] at hz
  | pair hf hg ihf ihg =>
    intro hz
    simp only [popLeaves] at hz
    simp only [ihf (by omega), ihg (by omega), List.nil_append]
  | comp hg hf ihg ihf =>
    intro hz
    simp only [popLeaves] at hz
    simp only [ihg (by omega), ihf (by omega), List.nil_append]
  | precZero hf ih => intro hz; apply ih; simp only [popLeaves] at hz; omega
  | precSucc hp hg ihp ihg =>
    intro hz
    simp only [popLeaves] at hz
    simp only [ihp (by simpa only [popLeaves] using hz), ihg (by omega), List.nil_append]
  | rfindZero hf ih => intro hz; exact ih hz
  | rfindStep hf hn ht ihf iht =>
    intro hz
    simp only [popLeaves] at hz
    simp only [ihf hz, iht (by simpa only [popLeaves] using hz), List.nil_append]

/-- All inserted execution work is charged, and the actual ordinary output
contains no external oracle calls. This is not a bound on ordinary work. -/
theorem popPartialOrdinary_counted (O P : Nat →. Nat) (q : Nat.Partrec.Code)
    (hq : ∀ n, q.eval n = O n) {e : popCode} {n r w : Nat} {as : List (Nat × Nat)}
    (h : popPartialExec O e n r w as) : ∃ v,
    popPartialService P (popOrdinaryCode q) as v [] ∧
      popPartialExec P (popOrdinaryCode (pco15ToOrdinary q (popEncode e))) n r (w + v) [] := by
  have hq' : popPartialRealizes O P (popOrdinaryCode q) :=
    fun a => (popOrdinaryCode_eval P q a).trans (hq a)
  obtain ⟨v, ts, hs, ht⟩ := popPartialSubst_run (popOrdinaryCode q) hq' h
  have he : popOrdinaryCode (pco15ToOrdinary q (popEncode e)) = popSubst (popOrdinaryCode q) e := by
    simpa only [popDecode_encode] using popOrdinaryCode_compile q (popEncode e)
  have hout : popPartialExec P (popOrdinaryCode (pco15ToOrdinary q (popEncode e))) n r (w + v) ts := by
    rw [he]
    exact ht
  have hnil := popPartialExec_no_queries hout (popOrdinaryCode_leaves _)
  exact ⟨v, by simpa only [hnil] using hs, by simpa only [hnil] using hout⟩

theorem popPartialTree_correct (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    (O : Nat →. Nat) (q : Nat.Partrec.Code) (hq : ∀ n, q.eval n = O n)
    (e n : Nat) (v : Tree) : Tree.Eval (popToTree u q e) (Tree.num n) v ↔
      ∃ r, v = Tree.num r ∧ r ∈ popPartialRawEval O e n := by
  simp only [popToTree, popTreeOfOrdinary_correct u hu, popPartialToOrdinary_eval O q hq]

theorem popPartialTree_counted (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    (O : Nat →. Nat) (q : Nat.Partrec.Code) (hq : ∀ n, q.eval n = O n)
    (e n : Nat) (v : Tree) : Tree.Eval (popToTree u q e) (Tree.num n) v ↔
      ∃ r w qs, v = Tree.num r ∧ popPartialRun O e n r w qs := by
  rw [popPartialTree_correct u hu O q hq]
  constructor
  · rintro ⟨r, hv, hr⟩
    obtain ⟨w, qs, h⟩ := (popPartialRun_iff O e n r).mp hr
    exact ⟨r, w, qs, hv, h⟩
  · rintro ⟨r, w, qs, hv, h⟩
    exact ⟨r, hv, (popPartialRun_iff O e n r).mpr ⟨w, qs, h⟩⟩

theorem popPartialTree_machine (u : PRec)
    (hu : ∀ c : Nat.Partrec.Code, ∀ n r, u.Ev [Encodable.encode c, n] r ↔ r ∈ c.eval n)
    (O : Nat →. Nat) (q : Nat.Partrec.Code) (hq : ∀ n, q.eval n = O n)
    {e n r w : Nat} {qs : List (Nat × Nat)} (h : popPartialRun O e n r w qs) : ∃ k,
    Tree.fxRun (3 * k + 1) (popToTree u q e) (Tree.num n) = some (Tree.num r, k) := by
  have ht := (popPartialTree_counted u hu O q hq e n (Tree.num r)).mpr ⟨r, w, qs, rfl, h⟩
  obtain ⟨k, hk⟩ := ht.cost
  exact ⟨k, Tree.fxRun_complete hk (Nat.le_refl _)⟩

end TreeCalculus.Bridge

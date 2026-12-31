/-
# Total number-valued oracles through explicit graph queries

The Boolean oracle `popNatOracle F` answers whether a candidate is DIFFERENT
from F(n). The actual minimizing program `popReadNatCode` retrieves F(n).
Its counted run makes F(n)+1 queries: this presentation is deliberately not
a unit-cost Nat-valued query. A supplied total F program and a finite equality
implementation produce the converse graph program. Both simulations use the
same accepted raw grammar; no arbitrary Nat-oracle PCA is renamed as pco14Pca.

Not proved here. No partial-query convention, Nat-valued PCA classification,
or preservation of oracle costs between graph and direct-value signatures.
For partial oracles, a missing answer cannot be encoded by a false Boolean;
the totality used by the terminating search is an essential hypothesis.
-/
import TreeCalculusMathlib.PcaOraclePushProduction

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popNatOracle (F : Nat → Nat) (p : Nat) : Bool :=
  !(p.unpair.2 == F p.unpair.1)

def popInterval (a : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, k + 1 => Nat.pair a m :: popInterval a (m + 1) k

theorem popInterval_length (a m k : Nat) : (popInterval a m k).length = k := by
  induction k generalizing m <;> simp [popInterval, *]

/-- A finite search proof that exposes every rejected candidate. -/
theorem popNatSearch_run (F : Nat → Nat) (a m k : Nat) (hk : m + k = F a) :
    popExec (popNatOracle F) (.rfind .oracle) (Nat.pair a m) (F a)
      (k + 1) (popInterval a m (k + 1)) := by
  induction k generalizing m with
  | zero =>
    have hm : m = F a := by omega
    have hq : popExec (popNatOracle F) .oracle (Nat.pair a m) 0 0 [Nat.pair a m] := by
      simpa [popBit, popNatOracle, Nat.unpair_pair, hm] using
        popExec.oracle (A := popNatOracle F) (Nat.pair a m)
    simpa [popInterval, hm] using popExec.rfindZero hq
  | succ k ih =>
    have hn : m ≠ F a := by omega
    have hq : popExec (popNatOracle F) .oracle (Nat.pair a m) 1 0 [Nat.pair a m] := by
      simpa [popBit, popNatOracle, Nat.unpair_pair, hn] using
        popExec.oracle (A := popNatOracle F) (Nat.pair a m)
    have ht := ih (m + 1) (by omega)
    have hs := popExec.rfindStep hq (by decide) ht
    rw [show 1 + 0 + (k + 1) = k + 1 + 1 by omega] at hs
    exact hs

def popReadNatCode : popCode := .comp (.rfind .oracle) (.pair popId .zero)

def popReadNat : Nat := popEncode popReadNatCode

theorem popReadNat_run (F : Nat → Nat) (n : Nat) :
    popExec (popNatOracle F) popReadNatCode n (F n) (F n + 7)
      (popInterval n 0 (F n + 1)) := by
  have hi : popExec (popNatOracle F) popId n n 3 [] := by
    simpa [popId, Nat.pair_unpair] using
      popExec.pair (popExec.left (A := popNatOracle F) n) (popExec.right (A := popNatOracle F) n)
  have hp := popExec.pair hi (popExec.zero (A := popNatOracle F) n)
  simpa [popReadNatCode, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    popExec.comp hp (popNatSearch_run F n 0 (F n) (by omega))

theorem popReadNat_eval (F : Nat → Nat) (n : Nat) :
    pco14Eval (popNatOracle F) popReadNat n = Part.some (F n) :=
  Part.eq_some_iff.mpr (popExec_sound (popReadNat_run F n))

theorem popReadNat_queries (F : Nat → Nat) (n : Nat) :
    (popInterval n 0 (F n + 1)).length = F n + 1 := popInterval_length _ _ _

/-- The substitution ledger also covers the unbounded family of terminating
minimizations used to retrieve total natural values. -/
theorem popReadNat_subst_ledger (F : Nat → Nat) (B : Nat → Bool) (q : popCode)
    (work : Nat → Nat) (trace : Nat → List Nat)
    (hq : ∀ a, popExec B q a (popBit (popNatOracle F) a) (work a) (trace a)) (n : Nat) :
    popExec B (popSubst q popReadNatCode) n (F n)
      (F n + 7 + ((popInterval n 0 (F n + 1)).map work).sum)
      ((popInterval n 0 (F n + 1)).flatMap trace) :=
  popExec_subst_exact q work trace hq (popReadNat_run F n)

/-- A supplied graph implementation computes the value by actual substitution. -/
theorem popNat_extract {F : Nat → Nat} {B : Nat → Bool} {q : Nat}
    (hq : popRealizes (popNatOracle F) B q) (n : Nat) :
    pco14Eval B (pco15Subst q popReadNat) n = Part.some (F n) := by
  rw [pco15Subst_eval _ _ q hq, popReadNat_eval]

def popNatGraphProgram (e d : Nat) : Nat :=
  pco14Comp d (pco14Pair pco14Right (pco14Comp e pco14Left))

/-- Reverse simulation from actual supplied implementations of F and inequality. -/
theorem popNatGraph_correct {F : Nat → Nat} {B : Nat → Bool} (e d : Nat)
    (he : ∀ n, pco14Eval B e n = Part.some (F n))
    (hd : ∀ p, pco14Eval B d p =
      Part.some (if p.unpair.1 = p.unpair.2 then 0 else 1)) :
    popRealizes (popNatOracle F) B (popNatGraphProgram e d) := by
  intro p
  have hf : pco14Eval B (pco14Comp e pco14Left) p = Part.some (F p.unpair.1) := by
    rw [pco14Eval_comp_some B e pco14Left p p.unpair.1 (pco14Eval_left B p), he]
  have hp : pco14Eval B (pco14Pair pco14Right (pco14Comp e pco14Left)) p =
      Part.some (Nat.pair p.unpair.2 (F p.unpair.1)) := by
    rw [pco14Eval_pair, pco14Eval_right, hf]
    simp [Seq.seq]
  rw [popNatGraphProgram, pco14Eval_comp_some B d _ p _ hp, hd]
  by_cases hh : p.unpair.2 = F p.unpair.1 <;>
    simp [pco14OracleFn, popNatOracle, Nat.unpair_pair, hh]

theorem popNatComparator_exists (B : Nat → Bool) : ∃ d, ∀ p,
    pco14Eval B d p = Part.some (if p.unpair.1 = p.unpair.2 then 0 else 1) := by
  apply pco14Computable_representable
  exact (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
    (Primrec.const 0) (Primrec.const 1)).to_comp

/-- Equivalence of two precise total-function presentations of relative recursion.
This says nothing about arbitrary Nat-oracle PCA morphisms. -/
theorem popNat_recursive_iff_graph (F : Nat → Nat) (B : Nat → Bool) :
    Nat.RecursiveIn (pco14OracleSet B) (fun n => Part.some (F n)) ↔
      pco15Reducible (popNatOracle F) B := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := pco14Recursive_representable B h
    obtain ⟨d, hd⟩ := popNatComparator_exists B
    exact (pco15Reducible_iff_index _ _).mpr
      ⟨popNatGraphProgram e d, popNatGraph_correct e d he hd⟩
  · intro h
    obtain ⟨q, hq⟩ := (pco15Reducible_iff_index _ _).mp h
    exact (pco15Eval_recursiveIn B (pco15Subst q popReadNat)).of_eq (popNat_extract hq)

/-- All Boolean representatives are decoded by the accepted extraction theorem,
then the new minimizing program retrieves the total natural value. -/
theorem popNat_mor_extract (F : Nat → Nat) (B : Nat → Bool)
    (γ : Pk1Mor (pco14Pca (popNatOracle F)) (pco14Pca B)) (hd : pcn14Decidable γ) :
    ∃ e, ∀ n, pco14Eval B e n = Part.some (F n) := by
  have h := pco15Characteristic_extract (pco14Pca (popNatOracle F)) (popNatOracle F) B
    (pco14Oracle_characteristic _) γ hd
  obtain ⟨q, hq⟩ := (pco15Reducible_iff_index _ _).mp h
  exact ⟨pco15Subst q popReadNat, popNat_extract hq⟩

/-- Total finite products use explicit Mathlib pairing of outputs. -/
def popNatProduct (F G : Nat → Nat) (n : Nat) : Nat := Nat.pair (F n) (G n)

theorem popNatProduct_program {F G : Nat → Nat} {B : Nat → Bool} (e d : Nat)
    (he : ∀ n, pco14Eval B e n = Part.some (F n))
    (hd : ∀ n, pco14Eval B d n = Part.some (G n)) (n : Nat) :
    pco14Eval B (pco14Pair e d) n = Part.some (popNatProduct F G n) := by
  rw [pco14Eval_pair, he, hd]
  simp [popNatProduct, Seq.seq]

theorem popNatProduct_extract {F G : Nat → Nat} {B : Nat → Bool} (e : Nat)
    (he : ∀ n, pco14Eval B e n = Part.some (popNatProduct F G n)) :
    (∀ n, pco14Eval B (pco14Comp pco14Left e) n = Part.some (F n)) ∧
      (∀ n, pco14Eval B (pco14Comp pco14Right e) n = Part.some (G n)) := by
  constructor
  · intro n
    rw [pco14Eval_comp_some B pco14Left e n _ (he n), pco14Eval_left]
    simp [popNatProduct, Nat.unpair_pair]
  · intro n
    rw [pco14Eval_comp_some B pco14Right e n _ (he n), pco14Eval_right]
    simp [popNatProduct, Nat.unpair_pair]

end TreeCalculus.Bridge

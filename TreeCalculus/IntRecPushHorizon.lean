/-
# Concrete interfaces toward effective code operations and a source agent

UNCOMPILED draft. A typed partial source-code operation is instantiated by
the actual receiver admission, with its realization obligations discharged.
Capturing environments preserves the permitted residual equation. A typed
source bounded-search skeleton uses the actual intensional fix rule, passes
its own literal code to a checker, and recurs through let-box. Zero/one-budget
source derivations below compile to actual executions with a concrete
code-inspecting checker.

Not proved here. The interface is not a modular adequacy theorem for adding
arbitrary primitives to source syntax. No partial categorical/exposure model
or naturality law is claimed. The concrete checker compares source codes; it
does NOT check formal proofs, so this is not the requested completed FairBot.
General bounded search correctness, proof-data/service realization, and funding
remain explicit obligations. Arbitrary noncomputable operations are not realized.
-/
import TreeCalculus.IntRecPushCosts

namespace TreeCalculus
open Tree Expr

theorem irpResidual_capture (ns : List Nat) {M N : irs14Tm} (h : irpResidual M N) :
    irpResidual (irpCloseSource ns M) (irpCloseSource ns N) := by
  induction ns generalizing M N with
  | nil => exact h
  | cons n ns ih => exact ih (.app (.lam h) (.refl (.numeral n)))

/-- This composition is a source equation in its exact permitted observation
grammar, rather than an asserted exposure/naturality law. -/
theorem irpCaptured_equation (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) :
    irs14FullEq [] [] (irpCloseSource ns (irpNatSource e))
      (irpCloseSource ns (irpTransform (irpNatSource e))) .nat := by
  have ht := irpNat_typed (irpCloseNat ns e) 0 (by rw [irpCloseNat_need ns e hd]; omega)
  have ht' : irs14Has [] [] (irpCloseSource ns (irpNatSource e)) .nat := by
    simpa only [List.replicate_zero, irpCloseNat_source] using ht
  exact irpResidual_equation (irpResidual_capture ns (irpTransform_residual (irpNatSource e))) ht'

/-- Explicit implementation obligations for a typed, partial intensional code
operation. The concrete instance below proves the fields from execution. -/
structure irpEffectiveChange (B : irs14Ty) where
  source : irs14Tm → Option irs14Tm
  realizer : Tree
  typed : ∀ M N, source M = some N → irs14Has [] [] N B
  realized : ∀ M, Eval realizer (irs14TmCode M)
    (match source M with
      | none => .leaf
      | some N => .fork (irs14TmCode N) (irs14FullC (fun _ => .leaf) N))

def irpChangeSource (ns : List Nat) (M : irs14Tm) : Option irs14Tm :=
  (irpRead ns.length (irs14TmCode M)).map
    (fun e => irpCloseSource ns (irpTransform (irpNatSource e)))

def irpChangeBody (ns : List Nat) : Expr (Option Empty) :=
  .app (.const irpAdmission) (r15CodeForkE (.const (irpEnvBytes ns)) (.var none))
def irpChangeTree (ns : List Nat) : Tree := lam ρ0 (irpChangeBody ns)

theorem irpChangeTree_raw (ns : List Nat) (raw : Tree) :
    Eval (irpChangeTree ns) raw (irpAdmissionResult (irpEnvBytes ns) raw) :=
  lam_spec (.app (.const _) (r15CodeForkE_run (.const _) (.var none)) (irpAdmission_exact _ _))

theorem irpChangeSource_typed (ns : List Nat) (M N : irs14Tm)
    (h : irpChangeSource ns M = some N) : irs14Has [] [] N .nat := by
  cases hr : irpRead ns.length (irs14TmCode M) with
  | none => simp [irpChangeSource, hr] at h
  | some e =>
      have he : irpCloseSource ns (irpTransform (irpNatSource e)) = N := by
        simpa [irpChangeSource, hr] using h
      rw [← he]
      exact (irpCaptured_sameSource ns e (irpRead_sound _ _ _ hr).2).2.2

theorem irpChangeTree_realized (ns : List Nat) (M : irs14Tm) :
    Eval (irpChangeTree ns) (irs14TmCode M)
      (match irpChangeSource ns M with
      | none => .leaf
      | some N => .fork (irs14TmCode N) (irs14FullC (fun _ => .leaf) N)) := by
  have h := irpChangeTree_raw ns (irs14TmCode M)
  cases hr : irpRead ns.length (irs14TmCode M) with
  | none => simpa only [irpChangeSource, hr, Option.map_none,
      irpAdmissionResult, irpEnvRead_complete] using h
  | some e =>
      obtain ⟨ha, hc, ht⟩ := irpCaptured_sameSource ns e (irpRead_sound _ _ _ hr).2
      simpa only [irpChangeSource, hr, Option.map_some,
        irpAdmissionResult, irpEnvRead_complete, ha, hc] using h

/-- A nontrivial computable FAMILY of typed code operations, with every
realization obligation proved; no arbitrary oracle field is left to callers. -/
def irpActualChange (ns : List Nat) : irpEffectiveChange .nat where
  source := irpChangeSource ns
  realizer := irpChangeTree ns
  typed := irpChangeSource_typed ns
  realized := irpChangeTree_realized ns

/-- The transformed lambda discards any argument computation. The proof has
NO termination hypothesis on Q; it therefore also covers divergent Q. -/
theorem irpCBN_discarded (Q : irs14Tm) (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (.app (.lam .nat (.app .succ (.numeral 1))) Q)) γ (num 2) ∧
    Eval (irs14FullC δ (irpTransform (.app (.lam .nat (.app .succ (.numeral 1))) Q))) γ (num 2) := by
  constructor
  · exact irs14Full_beta (irs14FullSucc_run δ _ 1)
  · exact irs14Full_beta (irs14Full_numeral δ _ 2)

def irpSearcherTy : irs14Ty := .arr .nat .bool
def irpCheckerTy : irs14Ty := .arr (.box irpSearcherTy) (.arr .nat .bool)

/-- The checker receives actual self code and a decreasing bound. The
recursive branch executes code obtained by unboxing the actual diagonal. -/
def irpSearcherBody : irs14Tm :=
  .lam .nat
    (.ite (.app .iszero (.v 0)) .fls
      (.ite (.app (.app (.mv 0) (.v 1)) (.app .pred (.v 0))) .tru
        (.letbox (.v 1) (.app (.mv 0) (.app .pred (.v 0))))))

def irpSearcher : irs14Tm := .fix irpSearcherTy irpSearcherBody

theorem irpSearcherBody_typed :
    irs14Has [irpCheckerTy] [.box irpSearcherTy] irpSearcherBody irpSearcherTy :=
  .lam (.ite (.app .iszero (.v rfl)) .fls
    (.ite (.app (.app (.mv rfl) (.v rfl)) (.app .pred (.v rfl))) .tru
      (.letbox (.v rfl) (.app (.mv rfl) (.app .pred (.v rfl))))))

theorem irpSearcher_typed : irs14Has [irpCheckerTy] [] irpSearcher irpSearcherTy :=
  .fix irpSearcherBody_typed

/-- Literal capture-avoiding SOURCE self-code/query equation at its real type. -/
theorem irpSearcher_selfCode :
    irs14FullEq [irpCheckerTy] [] irpSearcher
      (irpSearcherBody.osubst (irs14FullOInst (.box irpSearcher))) irpSearcherTy :=
  .fix irpSearcherBody_typed

theorem irpSearcher_selfCode_observation :
    irs14FullObsEq irs14FullC [irpCheckerTy] [] irpSearcher
      (irpSearcherBody.osubst (irs14FullOInst (.box irpSearcher))) irpSearcherTy :=
  irs14FullEq_sound irpSearcher_selfCode

theorem irpSearcher_zero_source (δ : irs14FullModEnv) :
    irs14FullSourceEval (.mk (.app irpSearcher (.numeral 0)) δ .nil) .fls :=
  .appFn (.fix .lam) (.iteTrue (.appZeroTrue .iszero (.var rfl (.numeral 0))) .fls)

def irpSelfChecker : irs14Tm :=
  .lam (.box irpSearcherTy) (.lam .nat (.app (.app (.eqc irpSearcherTy) (.v 1)) (.v 1)))

theorem irpSelfChecker_typed : irs14Has [] [] irpSelfChecker irpCheckerTy :=
  .lam (.lam (.app (.app .eqc (.v rfl)) (.v rfl)))

def irpCheckerEnv : irs14FullModEnv := .cons (.mk irpSelfChecker .nil) .nil

/-- Concrete code inspection is performed in the checker. This instance
proves no formal proof-search property and is not advertised as FairBot. -/
theorem irpSearcher_one_source :
    irs14FullSourceEval (.mk (.app irpSearcher (.numeral 1)) irpCheckerEnv .nil) .tru :=
  .appFn (.fix .lam)
    (.iteFalse (.appZeroFalse .iszero (.var rfl (.numeral 1)))
      (.iteTrue
        (.appFn (.appFn (.mv rfl .lam) .lam)
          (.eqTrue (.eqFirst .eqc) (.var rfl (.var rfl .box))
            (.var rfl (.var rfl .box)) rfl)) .tru))

theorem irpSearcher_zero_run (δ : irs14FullModEnv) :
    Eval (irs14FullC (irs14FullModalTree δ) (.app irpSearcher (.numeral 0))) .leaf ff :=
  irs14FullSource_sound (irpSearcher_zero_source δ)

theorem irpSearcher_one_run :
    Eval (irs14FullC (irs14FullModalTree irpCheckerEnv) (.app irpSearcher (.numeral 1))) .leaf tt :=
  irs14FullSource_sound irpSearcher_one_source

/-- A concrete rejecting checker still inspects the supplied source code.
Its numerical argument is lazy; this checker is not a formal-proof service. -/
def irpRejectChecker : irs14Tm :=
  .lam (.box irpSearcherTy) (.lam .nat
    (.ite (.app (.app (.eqc irpSearcherTy) (.v 1)) (.v 1)) .fls .tru))

theorem irpRejectChecker_typed : irs14Has [] [] irpRejectChecker irpCheckerTy :=
  .lam (.lam (.ite (.app (.app .eqc (.v rfl)) (.v rfl)) .fls .tru))

def irpRejectEnv : irs14FullModEnv := .cons (.mk irpRejectChecker .nil) .nil

def irpSearcherTail : irs14Tm :=
  .ite (.app .iszero (.v 0)) .fls
    (.ite (.app (.app (.mv 0) (.v 1)) (.app .pred (.v 0))) .tru
      (.letbox (.v 1) (.app (.mv 0) (.app .pred (.v 0)))))

def irpSearchOrd (a : irs14FullClos) : irs14FullOrdEnv :=
  .cons a (.cons (.mk (.box irpSearcher) irpRejectEnv .nil) .nil)

theorem irpReject_query (a : irs14FullClos) :
    irs14FullSourceEval
      (.mk (.app (.app (.mv 0) (.v 1)) (.app .pred (.v 0))) irpRejectEnv (irpSearchOrd a)) .fls :=
  .appFn (.appFn (.mv rfl .lam) .lam)
    (.iteTrue
      (.eqTrue (.eqFirst .eqc) (.var rfl (.var rfl .box))
        (.var rfl (.var rfl .box)) rfl) .fls)

/-- A separate induction proves termination of this recursive OUTPUT source.
The compiler's structural termination is not used to infer that fact. Every
positive-budget step unboxes and invokes its actual self code. -/
theorem irpSearcher_reject_body (n : Nat) : ∀ a : irs14FullClos,
    irs14FullSourceEval a (.nat n) →
    irs14FullSourceEval (.mk irpSearcherTail irpRejectEnv (irpSearchOrd a)) .fls := by
  induction n with
  | zero =>
      intro a ha
      exact .iteTrue (.appZeroTrue .iszero (.var rfl ha)) .fls
  | succ n ih =>
      intro a ha
      apply irs14FullSourceEval.iteFalse (.appZeroFalse .iszero (.var rfl ha))
      apply irs14FullSourceEval.iteFalse (irpReject_query a)
      exact .letbox (.var rfl .box)
        (.appFn (.mv rfl (.fix .lam)) (ih _ (.appPred .pred (.var rfl ha))))

theorem irpSearcher_reject_source (n : Nat) :
    irs14FullSourceEval (.mk (.app irpSearcher (.numeral n)) irpRejectEnv .nil) .fls :=
  .appFn (.fix .lam) (irpSearcher_reject_body n _ (.numeral n))

theorem irpSearcher_reject_run (n : Nat) :
    Eval (irs14FullC (irs14FullModalTree irpRejectEnv) (.app irpSearcher (.numeral n))) .leaf ff :=
  irs14FullSource_sound (irpSearcher_reject_source n)

end TreeCalculus

/-
# Two actual observations of received open generated code

UNCOMPILED draft. This compositional extension admits a source pair of two
open Nat/let programs. Both components are closed by the actual received
environment, transformed, compiled and installed. A subsequent query forces
BOTH returned components. The nonvacuity family uses every binder on its
free-variable path and also observes the changed constant arithmetic path.
The environment gate is paid twice: each child uses the standalone admission.

Not proved here. This outer-product grammar is not arbitrary function/product
source parsing. No Item2 admission bridge, universal cost bound, categorical
model or completed typed FairBot is inferred.
-/
import TreeCalculus.IntRecPushCosts

namespace TreeCalculus
open Tree Expr

def irpProductCode (a b : Tree) : Tree :=
  irpS (irpS (irpK .leaf) (irpThunk a)) (irpThunk b)

def irpProductAdmitBody : FO := .case (.var 0) .leaf .leaf
  (.case (.var 0) .leaf .leaf
    (irpFOIf (irpFOExact (num 4) (.var 1))
      (.case (.var 0) .leaf .leaf
        (.case (.call 9 (.fork (.var 5) (.var 1))) .leaf .leaf
          (.case (.call 9 (.fork (.var 7) (.var 2))) .leaf .leaf
            (.fork (.fork (irpFOConst (num 4)) (.fork (.var 3) (.var 1)))
              (irpFOS (irpFOS (irpFOK .leaf) (irpFOThunk (.var 2))) (irpFOThunk (.var 0))))))) .leaf))

def irpProductReceiveBody : FO := .case (.var 0) .leaf .leaf
  (.case (.call 11 (.var 0)) (.var 1) (.var 2)
    (.fork (.case (.var 3) .leaf .leaf (.var 1)) (.fork (.var 1) (.var 0))))

def irpProductProgram : List FO := irpReceiverProgram ++ [irpProductAdmitBody, irpProductReceiveBody]
def irpProductAdmission : Tree := fxEntry irpProductProgram 11
def irpProductReceiver : Tree := fxEntry irpProductProgram 12

def irpProductResult (env : Tree) : Tree → Tree
  | .fork tag (.fork a b) => if tag = num 4 then
      match irpAdmissionResult env a, irpAdmissionResult env b with
      | .fork astA exeA, .fork astB exeB =>
          .fork (.fork (num 4) (.fork astA astB)) (irpProductCode exeA exeB)
      | _, _ => .leaf
    else .leaf
  | _ => .leaf

theorem irpProductAdmit_run (env raw : Tree) :
    Run irpProductProgram [.fork env raw] irpProductAdmitBody (irpProductResult env raw) := by
  apply Run.caseFork (.var rfl)
  cases raw with
  | leaf => exact .caseLeaf (.var rfl) .leaf
  | stem raw => exact .caseStem (.var rfl) .leaf
  | fork tag payload =>
      apply Run.caseFork (.var rfl)
      by_cases ht : tag = num 4
      · apply irpFOIf_yes (irpFOExact_eq (.var rfl) ht)
        cases payload with
        | leaf => exact .caseLeaf (.var rfl) .leaf
        | stem p => exact .caseStem (.var rfl) .leaf
        | fork a b =>
            simp only [irpProductResult, ite_eq_left ht]
            apply Run.caseFork (.var rfl)
            have ha := irpRun_append (irpAdmit_run env a) [irpProductAdmitBody, irpProductReceiveBody]
            have hb := irpRun_append (irpAdmit_run env b) [irpProductAdmitBody, irpProductReceiveBody]
            cases hA : irpAdmissionResult env a with
            | leaf => exact .caseLeaf (.call (.fork (.var rfl) (.var rfl)) rfl
                (by simpa [hA, irpProductProgram] using ha)) .leaf
            | stem a => exact .caseStem (.call (.fork (.var rfl) (.var rfl)) rfl
                (by simpa [hA, irpProductProgram] using ha)) .leaf
            | fork astA exeA =>
                apply Run.caseFork (.call (.fork (.var rfl) (.var rfl)) rfl
                  (by simpa [hA, irpProductProgram] using ha))
                cases hB : irpAdmissionResult env b with
                | leaf => exact .caseLeaf (.call (.fork (.var rfl) (.var rfl)) rfl
                    (by simpa [hB, irpProductProgram] using hb)) .leaf
                | stem b => exact .caseStem (.call (.fork (.var rfl) (.var rfl)) rfl
                    (by simpa [hB, irpProductProgram] using hb)) .leaf
                | fork astB exeB =>
                    apply Run.caseFork (.call (.fork (.var rfl) (.var rfl)) rfl
                      (by simpa [hB, irpProductProgram] using hb))
                    irp_build
      · have hr : irpProductResult env (.fork tag payload) = .leaf := by
          cases payload <;> simp [irpProductResult, ht]
        rw [hr]
        exact irpFOIf_no (irpFOExact_no (.var rfl) ht) .leaf

theorem irpProductAdmission_exact (env raw : Tree) :
    Eval irpProductAdmission (.fork env raw) (irpProductResult env raw) := by
  obtain ⟨k, n, hn⟩ := gcRunC_of_run (irpProductAdmit_run env raw)
  rw [irpProductAdmission, fxEntry_eq (show irpProductProgram[11]? = some irpProductAdmitBody from rfl)]
  exact (gcEntry (gcSim hn)).eval

theorem irpProductCode_source (δ : Nat → Tree) (M N : irs14Tm) :
    irpProductCode (irs14FullC δ M) (irs14FullC δ N) = irs14FullC δ (.pair M N) := by
  simp [irpProductCode, irpS, irpK, irpThunk, irs14FullC, irs14FullTmpl,
    irs14ThunkT, ircS, ircK, IrcT.plug, IrcT.plug_ofTree]

def irpForcePairBody : Expr (Option Empty) :=
  r15CodeForkE (.app (.const irs14Force) (.app (.const fstT) (.var none)))
    (.app (.const irs14Force) (.app (.const sndT) (.var none)))
def irpForcePair : Tree := lam ρ0 irpForcePairBody
def irpProductQuery : Tree := r15CodeThen irpForcePair irpQuery

theorem irpProductQuery_run {guard ast a b γ x y : Tree}
    (ha : Eval a γ x) (hb : Eval b γ y)
    (hp : Eval (irpProductCode a b) .leaf (.fork (.fork a γ) (.fork b γ))) :
    Eval irpProductQuery (.fork guard (.fork ast (irpProductCode a b))) (.fork x y) := by
  apply r15CodeThen_eval (irpQuery_run hp)
  apply lam_spec
  exact r15CodeForkE_run
    (.app (.const _) (.app (.const _) (.var none) (fstT_eval _ _)) (irs14Force_eval ha))
    (.app (.const _) (.app (.const _) (.var none) (sndT_eval _ _)) (irs14Force_eval hb))

def irpUsedFamily : irpNat :=
  .letE (.succ (.var 0)) (.letE (.succ (.var 0)) (.succ (.var 0)))
def irpActiveFold (n : Nat) : irpNat :=
  .letE (.succ (.pred (.lit (n+1)))) (.succ (.var 0))

theorem irpUsedFamily_values :
    irpNatValue (irpCloseValues [2] (fun _ => 0)) irpUsedFamily = 5 ∧
    irpNatValue (irpCloseValues [8] (fun _ => 0)) irpUsedFamily = 11 := by decide

/-- Both observed computations are used: one depends on a truly free variable
through all local binders; the other uses the optimized arithmetic binding. -/
theorem irpProduct_nonvacuity (n : Nat) :
    irpNatNeed irpUsedFamily = 1 ∧ irpNatNeed (irpActiveFold n) = 0 ∧
    irpNatValue (fun _ => 0) (irpActiveFold n) = n+2 := by
  simp [irpUsedFamily, irpActiveFold, irpNatNeed, irpNatValue, irpNatCons]

theorem irpActiveFold_source_changes (n : Nat) :
    irs14TmCode (irpNatSource (irpActiveFold n)) ≠
      irs14TmCode (irpNatSource (irpNatFold (irpActiveFold n))) := by
  intro h
  have hs := (irs14TmCode_inj _ _).mp h
  simp [irpActiveFold, irpNatFold, irpNatSucc, irpNatPred, irpNatSource] at hs

def irpProductPacket (ns : List Nat) (a b : irpNat) : Tree :=
  .fork
    (.fork (num 4) (.fork
      (irpCloseAst ns (irs14TmCode (irpNatSource (irpNatFold a))))
      (irpCloseAst ns (irs14TmCode (irpNatSource (irpNatFold b))))))
    (irpProductCode (irpCloseCode ns (irpNatCompile (irpNatFold a)))
      (irpCloseCode ns (irpNatCompile (irpNatFold b))))

def irpProductSource (ns : List Nat) (a b : irpNat) : irs14Tm :=
  .pair (irpCloseSource ns (irpTransform (irpNatSource a)))
    (irpCloseSource ns (irpTransform (irpNatSource b)))

/-- Both output slots are derived from one closed typed product source. Each
child captures the received environment before the product is constructed. -/
theorem irpProductPacket_source (ns : List Nat) (a b : irpNat)
    (ha : irpNatNeed a ≤ ns.length) (hb : irpNatNeed b ≤ ns.length) :
    irpProductPacket ns a b =
      .fork (irs14TmCode (irpProductSource ns a b))
        (irs14FullC (fun _ => .leaf) (irpProductSource ns a b)) ∧
    irs14Has [] [] (irpProductSource ns a b) (.prod .nat .nat) := by
  obtain ⟨haAst, haCode, haTyped⟩ := irpCaptured_sameSource ns a ha
  obtain ⟨hbAst, hbCode, hbTyped⟩ := irpCaptured_sameSource ns b hb
  constructor
  · simp only [irpProductPacket, haAst, haCode, hbAst, hbCode,
      irpProductSource, irs14TmCode, irpProductCode_source]
  · exact .pair haTyped hbTyped

theorem irpProductResult_valid (ns : List Nat) (a b : irpNat)
    (ha : irpNatNeed a ≤ ns.length) (hb : irpNatNeed b ≤ ns.length) :
    irpProductResult (irpEnvBytes ns) (irs14TmCode (.pair (irpNatSource a) (irpNatSource b))) =
      irpProductPacket ns a b := by
  simp only [irs14TmCode, irpProductResult, ↓reduceIte, irpAdmissionResult,
    irpEnvRead_complete, irpRead_complete a ns.length ha, irpRead_complete b ns.length hb,
    irpProductPacket]

theorem irpProductCode_eval (a b γ : Tree) :
    Eval (irpProductCode a b) γ (.fork (.fork a γ) (.fork b γ)) :=
  Eval.s (Eval.s (Eval.k _ _)
    (Eval.s (Eval.k _ _) (idT_eval _) (Eval.stem _ _)) (Eval.leaf _))
    (Eval.s (Eval.k _ _) (idT_eval _) (Eval.stem _ _)) (Eval.stem _ _)

theorem irpProductReceive_valid (p old : Tree) (ns : List Nat) (a b : irpNat)
    (ha : irpNatNeed a ≤ ns.length) (hb : irpNatNeed b ≤ ns.length) :
    Eval irpProductReceiver
      (.fork (.fork p old)
        (.fork (irpEnvBytes ns) (irs14TmCode (.pair (irpNatSource a) (irpNatSource b)))))
      (.fork p (irpProductPacket ns a b)) := by
  have hadmit := irpProductAdmit_run (irpEnvBytes ns)
    (irs14TmCode (.pair (irpNatSource a) (irpNatSource b)))
  rw [irpProductResult_valid ns a b ha hb] at hadmit
  have hrun : Run irpProductProgram
      [.fork (.fork p old) (.fork (irpEnvBytes ns)
        (irs14TmCode (.pair (irpNatSource a) (irpNatSource b))))]
      irpProductReceiveBody (.fork p (irpProductPacket ns a b)) :=
    .caseFork (.var rfl) (.caseFork (.call (.var rfl) rfl hadmit)
      (.fork (.caseFork (.var rfl) (.var rfl)) (.fork (.var rfl) (.var rfl))))
  obtain ⟨k, n, hn⟩ := gcRunC_of_run hrun
  rw [irpProductReceiver, fxEntry_eq (show irpProductProgram[12]? = some irpProductReceiveBody from rfl)]
  exact (gcEntry (gcSim hn)).eval

/-- Installation and observation use the ACTUAL state returned by reception. -/
theorem irpProductReturned_query (p old : Tree) (ns : List Nat) (a b : irpNat)
    (ha : irpNatNeed a ≤ ns.length) (hb : irpNatNeed b ≤ ns.length) {state' : Tree}
    (h : Eval irpProductReceiver
      (.fork (.fork p old)
        (.fork (irpEnvBytes ns) (irs14TmCode (.pair (irpNatSource a) (irpNatSource b))))) state') :
    Eval fstT state' p ∧
    Eval irpProductQuery state'
      (.fork (num (irpNatValue (irpCloseValues ns (fun _ => 0)) a))
        (num (irpNatValue (irpCloseValues ns (fun _ => 0)) b))) := by
  have he := h.det (irpProductReceive_valid p old ns a b ha hb)
  rw [he]
  exact ⟨fstT_eval _ _, irpProductQuery_run (irpCaptured_run ns a ha)
    (irpCaptured_run ns b hb) (irpProductCode_eval _ _ .leaf)⟩

/-- Concrete actual installations in different environments observe both
the live open binder chain and the live optimized closed arithmetic chain. -/
theorem irpProduct_benchmark (p old : Tree) (n : Nat) :
    ∃ state₂ state₈,
      Eval irpProductReceiver
        (.fork (.fork p old) (.fork (irpEnvBytes [2])
          (irs14TmCode (.pair (irpNatSource irpUsedFamily) (irpNatSource (irpActiveFold n)))))) state₂ ∧
      Eval irpProductReceiver
        (.fork (.fork p old) (.fork (irpEnvBytes [8])
          (irs14TmCode (.pair (irpNatSource irpUsedFamily) (irpNatSource (irpActiveFold n)))))) state₈ ∧
      Eval fstT state₂ p ∧ Eval fstT state₈ p ∧
      Eval irpProductQuery state₂ (.fork (num 5) (num (n+2))) ∧
      Eval irpProductQuery state₈ (.fork (num 11) (num (n+2))) := by
  have ha₂ : irpNatNeed irpUsedFamily ≤ [2].length := by decide
  have ha₈ : irpNatNeed irpUsedFamily ≤ [8].length := by decide
  have hb₂ : irpNatNeed (irpActiveFold n) ≤ [2].length := by
    simp [irpActiveFold, irpNatNeed]
  have hb₈ : irpNatNeed (irpActiveFold n) ≤ [8].length := by
    simp [irpActiveFold, irpNatNeed]
  have h₂ := irpProductReceive_valid p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂
  have h₈ := irpProductReceive_valid p old [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈
  have q₂ := irpProductReturned_query p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂ h₂
  have q₈ := irpProductReturned_query p old [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈ h₈
  refine ⟨_, _, h₂, h₈, q₂.1, q₈.1, ?_, ?_⟩
  · simpa [irpUsedFamily, irpActiveFold, irpCloseValues, irpNatValue, irpNatCons] using q₂.2
  · simpa [irpUsedFamily, irpActiveFold, irpCloseValues, irpNatValue, irpNatCons] using q₈.2

end TreeCalculus

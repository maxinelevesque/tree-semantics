/-
# Executed admission of a bundle of original checked evidence

An obligation fixes a presentation and a judgement, which may be an internal
proof's typing judgement. The packet supplies the ACTUAL judgement syntax
(including the internal term) and its original Deriv certificate. Executable
metadata equality binds the checked term to that obligation. All successful
checks are needed before installation. Current presentation validity is
rechecked, and later use reads and rechecks the installed bundle.

The route executes the existing source/morphism/regularity checks and BOTH
translators, then passes their actual J/d output as the first bundle entry.
No target acceptance is an input to the route theorem. All failure branches
on typed packets preserve the supplied old state.

Not proved here. Runtime proof generation, a uniform internal soundness
inhabitant, an all-raw canonical payload theorem, allocation/peak bounds,
or a finite-index or external adapter. Component checking is charged by actual
weighted runs, not inferred from certificate size or host construction.
-/
import TreeCalculus.GatInternalSound15Transfer
import TreeCalculus.GatNetwork15Relay

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Data only: no assumed acceptance, validity, or semantic conclusion fields. -/
structure gipPolicy where
  source : Pres
  target : Pres
  morphism : GmMorph
  morphismCertificates : List Deriv
  currentWF : List (List Deriv)
  obligations : List (Pres × Judgement)

def gipBundle : List (Judgement × Deriv) → Tree
  | [] => .leaf
  | (J,d) :: rest => .fork (r15NetProofPair J d) (gipBundle rest)

/-- Metadata is checked even when the supplied certificate proves another statement. -/
def gipVerifyB : List (Pres × Judgement) → List (Judgement × Deriv) → Bool
  | [], [] => true
  | (P,K) :: ps, (J,d) :: ds =>
      decide (gtJ J = gtJ K) && check P J d && gipVerifyB ps ds
  | _, _ => false

/-- Fixed finite policy, but arbitrary actual evidence terms/certificates in the packet. -/
def gipVerifyF : List (Pres × Judgement) → Tree.FO
  | [] => .case (.var 0) (.stem .leaf) .leaf .leaf
  | (P,J) :: rest =>
      .case (.var 0) .leaf .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.call 0 (.fork (.var 1) (Tree.quoteFO (gtJ J)))) .leaf
            (.case (.call 5 (.fork (Tree.quoteFO (gtPres P)) (.fork (.var 2) (.var 1)))) .leaf
              (.case (.stem (.var 4)) .leaf (gipVerifyF rest) .leaf) .leaf) .leaf))

def gipBase (c : gipPolicy) : Nat :=
  (r15NetTransferProg c.source c.target c.morphism c.morphismCertificates).length

def gipInstalled (old : Tree) (data : List (Judgement × Deriv)) : Tree :=
  .fork old (.stem (gipBundle data))

/-- Actual current-presentation WF check, followed by the entire evidence verifier. -/
def gipAdmitF (c : gipPolicy) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 30 (Tree.quoteFO (gtEncPres c.target c.currentWF))) (.var 1)
      (.case (.call (gipBase c) (.var 1)) (.var 2)
        (.fork (.var 3) (.stem (.var 2))) (.var 2)) (.var 1))

/-- Later use reads the installed evidence and repeats the current checks. -/
def gipUseF (c : gipPolicy) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf
      (.case (.call 30 (Tree.quoteFO (gtEncPres c.target c.currentWF))) .leaf
        (.case (.call (gipBase c) (.var 1)) .leaf (.stem (.var 4)) .leaf) .leaf) .leaf)

/-- Actual translated output, not a caller-provided target certificate, enters admission. -/
def gipRouteF (c : gipPolicy) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.var 1) (.var 2)
      (.case (.call guProg.length (.var 1)) (.var 3) (.var 4)
        (.call (gipBase c + 1)
          (.fork (.var 5) (.fork (.fork (.var 1) (.var 0)) (.var 2))))))

def gipAdmissionProg (c : gipPolicy) : List Tree.FO :=
  r15NetTransferProg c.source c.target c.morphism c.morphismCertificates ++
    [gipVerifyF c.obligations, gipAdmitF c, gipUseF c, gipRouteF c]

def gipAdmit (c : gipPolicy) : Tree := Tree.fxEntry (gipAdmissionProg c) (gipBase c + 1)
def gipUse (c : gipPolicy) : Tree := Tree.fxEntry (gipAdmissionProg c) (gipBase c + 2)
def gipRoute (c : gipPolicy) : Tree := Tree.fxEntry (gipAdmissionProg c) (gipBase c + 3)

theorem gipRun_append {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run P env e r) (extra : List Tree.FO) : Tree.Run (P ++ extra) env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih1 ih2 => exact .caseLeaf ih1 ih2
  | caseStem _ _ ih1 ih2 => exact .caseStem ih1 ih2
  | caseFork _ _ ih1 ih2 => exact .caseFork ih1 ih2
  | call _ hf _ ih1 ih2 =>
    exact .call ih1 (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]; exact hf) ih2

theorem gipLiftGT (c : gipPolicy) {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gtProg env e r) : Tree.Run (gipAdmissionProg c) env e r :=
  gipRun_append (r15NetTransfer_lift c.source c.target c.morphism c.morphismCertificates (gu_lift h)) _

theorem gipEntry (c : gipPolicy) (i : Nat) (hi : i < 4) :
    (gipAdmissionProg c)[gipBase c + i]? =
      [gipVerifyF c.obligations, gipAdmitF c, gipUseF c, gipRouteF c][i]? := by
  unfold gipAdmissionProg gipBase
  rw [List.getElem?_append_right (by omega)]
  simp

/-- Total run on typed packets, including wrong metadata and failed evidence checks. -/
theorem gipVerify_run (c : gipPolicy) (ps : List (Pres × Judgement))
    (data : List (Judgement × Deriv)) (env : List Tree) :
    Tree.Run (gipAdmissionProg c) (gipBundle data :: env) (gipVerifyF ps)
      (gtBool (gipVerifyB ps data)) := by
  induction ps generalizing data env with
  | nil =>
    cases data with
    | nil => exact .caseLeaf (.var rfl) (.stem .leaf)
    | cons pair rest => exact .caseFork (.var rfl) .leaf
  | cons pair ps ih =>
    obtain ⟨P,K⟩ := pair
    cases data with
    | nil => exact .caseLeaf (.var rfl) .leaf
    | cons pair rest =>
      obtain ⟨J,d⟩ := pair
      have he := gipLiftGT c (gtEq_run (gtJ J) (gtJ K))
      have hc := gipLiftGT c (gtChk_run P d J)
      by_cases hmeta : gtJ J = gtJ K
      · rw [show decide (gtJ J = gtJ K) = true from by simp [hmeta]] at he
        simp only [gtBool] at he
        cases hd : check P J d with
        | false =>
          simp only [hd, gtBool] at hc
          simp only [gipVerifyB, hmeta, decide_true, hd, Bool.true_and, Bool.false_and, gtBool]
          apply Tree.Run.caseFork (.var rfl)
          apply Tree.Run.caseFork (.var rfl)
          apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (.var rfl) (Tree.quoteFO_run _ _ _)) rfl he)
          exact .caseLeaf (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
            (Tree.Run.fork (.var rfl) (.var rfl))) rfl hc) .leaf
        | true =>
          simp only [hd, gtBool] at hc
          simp only [gipVerifyB, hmeta, decide_true, hd, Bool.true_and]
          apply Tree.Run.caseFork (.var rfl)
          apply Tree.Run.caseFork (.var rfl)
          apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (.var rfl) (Tree.quoteFO_run _ _ _)) rfl he)
          apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
            (Tree.Run.fork (.var rfl) (.var rfl))) rfl hc)
          exact .caseStem (.stem (.var rfl)) (ih rest _)
      · simp only [hmeta, decide_false, gtBool] at he
        simp only [gipVerifyB, hmeta, decide_false, Bool.false_and, gtBool]
        apply Tree.Run.caseFork (.var rfl)
        apply Tree.Run.caseFork (.var rfl)
        exact .caseLeaf (Tree.Run.call (Tree.Run.fork (.var rfl) (Tree.quoteFO_run _ _ _)) rfl he) .leaf

def gipAdmitResult (c : gipPolicy) (old : Tree) (data : List (Judgement × Deriv)) : Tree :=
  if checkPres c.target c.currentWF && gipVerifyB c.obligations data
    then gipInstalled old data else old

theorem gipAdmit_run (c : gipPolicy) (old : Tree) (data : List (Judgement × Deriv)) :
    Tree.Run (gipAdmissionProg c) [.fork old (gipBundle data)] (gipAdmitF c)
      (gipAdmitResult c old data) := by
  have hw := gipLiftGT c (gtPres_run c.target c.currentWF)
  have hv := gipVerify_run c c.obligations data []
  have hf : (gipAdmissionProg c)[gipBase c]? = some (gipVerifyF c.obligations) :=
    gipEntry c 0 (by decide)
  cases hW : checkPres c.target c.currentWF with
  | false =>
    simp only [hW, gtBool] at hw
    simp only [gipAdmitResult, hW, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact .caseFork (.var rfl) (.caseLeaf (Tree.Run.call (Tree.quoteFO_run _ _ _) rfl hw) (.var rfl))
  | true =>
    simp only [hW, gtBool] at hw
    cases hV : gipVerifyB c.obligations data with
    | false =>
      simp only [hV, gtBool] at hv
      simp only [gipAdmitResult, hW, hV, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      exact .caseFork (.var rfl) (.caseStem (Tree.Run.call (Tree.quoteFO_run _ _ _) rfl hw)
        (.caseLeaf (Tree.Run.call (.var rfl) hf hv) (.var rfl)))
    | true =>
      simp only [hV, gtBool] at hv
      simp only [gipAdmitResult, hW, hV, Bool.true_and, ↓reduceIte]
      exact .caseFork (.var rfl) (.caseStem (Tree.Run.call (Tree.quoteFO_run _ _ _) rfl hw)
        (.caseStem (Tree.Run.call (.var rfl) hf hv) (.fork (.var rfl) (.stem (.var rfl)))))

theorem gipAdmit_eval (c : gipPolicy) (old : Tree) (data : List (Judgement × Deriv)) :
    ∃ steps, Tree.EvalC (gipAdmit c) (.fork old (gipBundle data)) (gipAdmitResult c old data) steps := by
  obtain ⟨k,w,run⟩ := Tree.gcRunC_of_run (gipAdmit_run c old data)
  exact ⟨w + 18, gcEntry_sim (gipEntry c 1 (by decide)) run⟩

theorem gipAdmit_preserves_old (c : gipPolicy) (old : Tree) (data : List (Judgement × Deriv))
    (h : gipVerifyB c.obligations data = false) :
    ∃ steps, Tree.EvalC (gipAdmit c) (.fork old (gipBundle data)) old steps := by
  simpa [gipAdmitResult, h] using gipAdmit_eval c old data

theorem gipUse_run (c : gipPolicy) (old : Tree) (data : List (Judgement × Deriv))
    (hW : checkPres c.target c.currentWF = true) (hV : gipVerifyB c.obligations data = true) :
    Tree.Run (gipAdmissionProg c) [gipInstalled old data] (gipUseF c) (.stem old) := by
  have hw := gipLiftGT c (gtPres_run c.target c.currentWF)
  have hv := gipVerify_run c c.obligations data []
  rw [hW] at hw
  rw [hV] at hv
  exact .caseFork (.var rfl) (.caseStem (.var rfl)
    (.caseStem (Tree.Run.call (Tree.quoteFO_run _ _ _) rfl hw)
      (.caseStem (Tree.Run.call (.var rfl) (gipEntry c 0 (by decide)) hv) (.stem (.var rfl)))))

theorem gipRoute_run (c : gipPolicy) (old : Tree) (J : Judgement) (d : Deriv)
    (evidence : List (Judgement × Deriv))
    (hS : check c.source J d = true)
    (hF : gmCheck c.source c.target c.morphism c.morphismCertificates = true)
    (hR : gmRegular c.source c.morphismCertificates = true) :
    Tree.Run (gipAdmissionProg c)
      [.fork old (.fork (r15NetProofPair J d) (gipBundle evidence))] (gipRouteF c)
      (gipAdmitResult c old
        ((gmJ c.morphism J, gmD c.source c.target c.morphism c.morphismCertificates J d) :: evidence)) := by
  have ht := gipRun_append
    (r15NetTranslate_run c.source c.target c.morphism c.morphismCertificates J d hS hF hR)
    [gipVerifyF c.obligations, gipAdmitF c, gipUseF c, gipRouteF c]
  have hTx : (gipAdmissionProg c)[guProg.length]? =
      some (r15NetTranslateF c.source c.target c.morphism c.morphismCertificates) := by
    unfold gipAdmissionProg r15NetTransferProg
    rw [List.getElem?_append_left (by simp)]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  apply Tree.Run.caseFork (.var rfl)
  apply Tree.Run.caseFork (.var rfl)
  apply Tree.Run.caseFork (Tree.Run.call (.var rfl) hTx ht)
  exact Tree.Run.call
    (Tree.Run.fork (.var rfl) (Tree.Run.fork (Tree.Run.fork (.var rfl) (.var rfl)) (.var rfl)))
    (gipEntry c 1 (by decide)) (gipAdmit_run c old
      ((gmJ c.morphism J, gmD c.source c.target c.morphism c.morphismCertificates J d) :: evidence))

/-- One routed execution followed by a state-reading use, with honest summed costs. -/
theorem gipRoute_use (c : gipPolicy) (old : Tree) (J : Judgement) (d : Deriv)
    (evidence : List (Judgement × Deriv))
    (hS : check c.source J d = true)
    (hF : gmCheck c.source c.target c.morphism c.morphismCertificates = true)
    (hR : gmRegular c.source c.morphismCertificates = true)
    (hW : checkPres c.target c.currentWF = true)
    (hV : gipVerifyB c.obligations
      ((gmJ c.morphism J, gmD c.source c.target c.morphism c.morphismCertificates J d) :: evidence) = true) :
    ∃ routeWeight useWeight,
      Tree.EvalC (gfbComp (gipUse c) (gipRoute c))
        (.fork old (.fork (r15NetProofPair J d) (gipBundle evidence))) (.stem old)
        (routeWeight + useWeight + 38) := by
  have hr := gipRoute_run c old J d evidence hS hF hR
  simp only [gipAdmitResult, hW, hV, Bool.true_and, ↓reduceIte] at hr
  obtain ⟨kr,wr,rr⟩ := Tree.gcRunC_of_run hr
  obtain ⟨ku,wu,ru⟩ := Tree.gcRunC_of_run (gipUse_run c old _ hW hV)
  exact ⟨wr,wu,(r15NetCompose_cost
    (gcEntry_sim (gipEntry c 3 (by decide)) rr)
    (gcEntry_sim (gipEntry c 2 (by decide)) ru)).cast (by omega)⟩

end Gat
end TreeCalculus

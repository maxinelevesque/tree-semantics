/-
# Executable checked foreign proof transfer and a three-agent relay

`r15NetTranslate` is a real tree program: it validates the source derivation,
checks the morphism and regularity, constructs translator inputs, and executes
both judgement and certificate translators. The next hop validates its received
proof. The final receiver validates in the target. `r15NetRelay` retains both
intermediate certificates and exact stage costs, and charges the composition
combinators. No transfer or cost theorem is an assumed endpoint field.

Not proved here. Exact costs are derived from weighted source runs; a closed
arithmetic upper bound for the general translator is still required. This is
a paid proof relay, not mutual bounded-modal bot cooperation, a classifying
topos construction, an equilibrium, or an imported external communication instance. Allocation,
live storage and expanded-output bounds belong to the separate resource lane.
-/
import TreeCalculus.GatNetwork15Agents
import TreeCalculus.GatBudgetLogicLens
import TreeCalculus.GatTilingAgent

namespace TreeCalculus
namespace Gat
open Examples

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Input is the received judgement/certificate pair. Every encoding operation
below is part of the compiled expression, including the constant metadata. -/
def r15NetTranslateF (P Q : Pres) (F : GmMorph) (ds : List Deriv) : Tree.FO :=
  let source : Tree.FO := .call 5 (.fork (Tree.quoteFO (gtPres P)) (.fork (.var 1) (.var 0)))
  let morphism : Tree.FO := .call 45 (Tree.quoteFO (guEncM P Q F ds))
  let regular : Tree.FO := .call 47 (Tree.quoteFO (guEncR P ds))
  let result : Tree.FO := .fork
    (.call 41 (.fork (Tree.quoteFO (guMorph F)) (.var 4)))
    (.call 75 (.fork (Tree.quoteFO (guEncM P Q F ds)) (.fork (.var 4) (.var 3))))
  .case (.var 0) .leaf .leaf
    (.case source .leaf
      (.case morphism .leaf (.case regular .leaf result .leaf) .leaf) .leaf)

/-- A receiver checks the actual delivered proof, rather than trusting its label. -/
def r15NetReceiverF (Q : Pres) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.call 5 (.fork (Tree.quoteFO (gtPres Q)) (.fork (.var 1) (.var 0))))

def r15NetTransferProg (P Q : Pres) (F : GmMorph) (ds : List Deriv) : List Tree.FO :=
  guProg ++ [r15NetTranslateF P Q F ds,r15NetReceiverF Q]

def r15NetTranslate (P Q : Pres) (F : GmMorph) (ds : List Deriv) : Tree :=
  Tree.fxEntry (r15NetTransferProg P Q F ds) guProg.length

def r15NetReceiver (P Q : Pres) (F : GmMorph) (ds : List Deriv) : Tree :=
  Tree.fxEntry (r15NetTransferProg P Q F ds) (guProg.length + 1)

def r15NetProofPair (J : Judgement) (d : Deriv) : Tree := .fork (gtJ J) (gtDeriv d)

theorem r15NetTransfer_lift (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run guProg env e r) :
    Tree.Run (r15NetTransferProg P Q F ds) env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.Run.call ia _ ib
    unfold r15NetTransferProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem r15NetTranslate_run (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (J : Judgement) (d : Deriv) (hc : check P J d = true)
    (hF : gmCheck P Q F ds = true) (hR : gmRegular P ds = true) :
    Tree.Run (r15NetTransferProg P Q F ds) [r15NetProofPair J d]
      (r15NetTranslateF P Q F ds)
      (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) := by
  have hs := r15NetTransfer_lift P Q F ds (guChk_run P J d)
  rw [hc] at hs
  have hm := r15NetTransfer_lift P Q F ds (guCheck_run P Q F ds)
  rw [hF] at hm
  have hr := r15NetTransfer_lift P Q F ds (guReg_run P ds)
  rw [hR] at hr
  have hj := r15NetTransfer_lift P Q F ds (guJ_run F J)
  have hd := r15NetTransfer_lift P Q F ds (guD_run P Q F ds d J)
  unfold r15NetTranslateF r15NetProofPair
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem
  · exact Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs
  · apply Tree.Run.caseStem (Tree.Run.call (Tree.quoteFO_run _ _ _) rfl hm)
    apply Tree.Run.caseStem (Tree.Run.call (Tree.quoteFO_run _ _ _) rfl hr)
    exact Tree.Run.fork
      (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)) rfl hj)
      (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hd)

theorem r15NetTranslate_total (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (J : Judgement) (d : Deriv) (hc : check P J d = true)
    (hF : gmCheck P Q F ds = true) (hR : gmRegular P ds = true) :
    ∃ steps, Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
      (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) steps := by
  obtain ⟨k,w,h⟩ := Tree.gcRunC_of_run (r15NetTranslate_run P Q F ds J d hc hF hR)
  exact ⟨w+18,gcEntry_sim
    (show (r15NetTransferProg P Q F ds)[guProg.length]? = some (r15NetTranslateF P Q F ds) from by
      unfold r15NetTransferProg
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp) h⟩

/-- The weighted trace itself specifies an exact, reviewable complete runtime. -/
theorem r15NetTranslate_cost (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (J : Judgement) (d : Deriv) {k w : Nat}
    (trace : Tree.gcRunC (r15NetTransferProg P Q F ds) [r15NetProofPair J d]
      (r15NetTranslateF P Q F ds) (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) k w) :
    Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
      (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) (w+18) :=
  gcEntry_sim (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp) trace

theorem r15NetReceiver_total (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (J : Judgement) (d : Deriv) :
    ∃ steps, Tree.EvalC (r15NetReceiver P Q F ds) (r15NetProofPair J d)
      (gtBool (check Q J d)) steps := by
  have hc := r15NetTransfer_lift P Q F ds (guChk_run Q J d)
  have h : Tree.Run (r15NetTransferProg P Q F ds) [r15NetProofPair J d]
      (r15NetReceiverF Q) (gtBool (check Q J d)) := by
    unfold r15NetReceiverF r15NetProofPair
    apply Tree.Run.caseFork (Tree.Run.var rfl)
    exact Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hc
  obtain ⟨k,w,hw⟩ := Tree.gcRunC_of_run h
  exact ⟨w+18,gcEntry_sim (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (by omega)]
    simp) hw⟩

/-- Literal composition charges two combinator steps in addition to both runs. -/
theorem r15NetCompose_cost {f g input middle output : Tree} {u v : Nat}
    (h : Tree.EvalC f input middle u) (k : Tree.EvalC g middle output v) :
    Tree.EvalC (gfbComp g f) input output (u+v+2) :=
  (Tree.EvalC.s (Tree.EvalC.k g input) h k).cast (by omega)

/-- Native language translation: the point is realized by the monoid term e·e. -/
def r15NetF01 : GmMorph := gnbF (gnbPow 1)

def r15NetD01 : List Deriv := [sortD Mon.pres [] Mon.M,gnbPowD 1]

theorem r15NetF01_checked : gmCheck gnbPc Mon.pres r15NetF01 r15NetD01 = true := by decide +kernel

theorem r15NetF01_regular : gmRegular gnbPc r15NetD01 = true := by decide +kernel

def r15NetP (i : Fin 3) : Pres :=
  match i.val with
  | 0 => gnbPc
  | 1 => Mon.pres
  | _ => GmExamples.Grp.pres

def r15NetJ1 : Judgement := gmJ r15NetF01 gnbJc

def r15NetProof1 : Deriv := gmD gnbPc Mon.pres r15NetF01 r15NetD01 gnbJc gnbDc

def r15NetJ2 : Judgement := gmJ GmExamples.Grp.incl r15NetJ1

def r15NetProof2 : Deriv := gmD Mon.pres GmExamples.Grp.pres GmExamples.Grp.incl
  GmExamples.Grp.inclD r15NetJ1 r15NetProof1

theorem r15NetProof1_checked : check Mon.pres r15NetJ1 r15NetProof1 = true :=
  gmD_ok (by decide +kernel) Mon.pres_scoped r15NetF01_checked r15NetF01_regular
    gnbDc gnbDc_check trivial

theorem r15NetProof2_checked : check GmExamples.Grp.pres r15NetJ2 r15NetProof2 = true :=
  gmD_ok Mon.pres_scoped GmExamples.Grp.pres_scoped GmExamples.Grp.incl_check
    GmExamples.Grp.incl_regular r15NetProof1 r15NetProof1_checked trivial

theorem r15NetTranslation_changes_language : r15NetJ1 ≠ gnbJc := by
  intro h
  change Judgement.tm [] (.op 2 [Mon.e,Mon.e]) Mon.M =
    Judgement.tm [] (.op 1 []) Mon.M at h
  cases h

/-- Different actual languages accept genuinely different operation judgements. -/
theorem r15NetSchemes_distinct :
    check (r15NetP 0) (.tm [] (gnbPow 1) Mon.M) (gnbPowD 1) = false ∧
    check (r15NetP 1) (.tm [] (gnbPow 1) Mon.M) (gnbPowD 1) = true ∧
    check (r15NetP 1) (.tm [] (GmExamples.Grp.inv Mon.e) Mon.M)
      (tmD GmExamples.Grp.pres [] (GmExamples.Grp.inv Mon.e)) = false ∧
    check (r15NetP 2) (.tm [] (GmExamples.Grp.inv Mon.e) Mon.M)
      (tmD GmExamples.Grp.pres [] (GmExamples.Grp.inv Mon.e)) = true := by decide +kernel

theorem r15NetThreeAgents_execute :
    Tree.Eval (r15NetChecker r15NetP)
      (r15NetQuery (r15NetIndex (0 : Fin 3)) (.tm [] (gnbPow 1) Mon.M) (gnbPowD 1)) Tree.ff ∧
    Tree.Eval (r15NetChecker r15NetP)
      (r15NetQuery (r15NetIndex (1 : Fin 3)) (.tm [] (gnbPow 1) Mon.M) (gnbPowD 1)) Tree.tt ∧
    Tree.Eval (r15NetChecker r15NetP)
      (r15NetQuery (r15NetIndex (1 : Fin 3)) (.tm [] (GmExamples.Grp.inv Mon.e) Mon.M)
        (tmD GmExamples.Grp.pres [] (GmExamples.Grp.inv Mon.e))) Tree.ff ∧
    Tree.Eval (r15NetChecker r15NetP)
      (r15NetQuery (r15NetIndex (2 : Fin 3)) (.tm [] (GmExamples.Grp.inv Mon.e) Mon.M)
        (tmD GmExamples.Grp.pres [] (GmExamples.Grp.inv Mon.e))) Tree.tt := by
  obtain ⟨h0,h1,h2,h3⟩ := r15NetSchemes_distinct
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [h0,gtBool,Tree.ff] using
      r15NetIndexed_eval r15NetP (0 : Fin 3) (.tm [] (gnbPow 1) Mon.M) (gnbPowD 1)
  · simpa only [h1,gtBool,Tree.tt] using
      r15NetIndexed_eval r15NetP (1 : Fin 3) (.tm [] (gnbPow 1) Mon.M) (gnbPowD 1)
  · simpa only [h2,gtBool,Tree.ff] using r15NetIndexed_eval r15NetP (1 : Fin 3)
      (.tm [] (GmExamples.Grp.inv Mon.e) Mon.M)
      (tmD GmExamples.Grp.pres [] (GmExamples.Grp.inv Mon.e))
  · simpa only [h3,gtBool,Tree.tt] using r15NetIndexed_eval r15NetP (2 : Fin 3)
      (.tm [] (GmExamples.Grp.inv Mon.e) Mon.M)
      (tmD GmExamples.Grp.pres [] (GmExamples.Grp.inv Mon.e))

def r15NetHop01 : Tree := r15NetTranslate gnbPc Mon.pres r15NetF01 r15NetD01

def r15NetHop12 : Tree := r15NetTranslate Mon.pres GmExamples.Grp.pres
  GmExamples.Grp.incl GmExamples.Grp.inclD

def r15NetFinalReceiver : Tree := r15NetReceiver Mon.pres GmExamples.Grp.pres
  GmExamples.Grp.incl GmExamples.Grp.inclD

def r15NetRelayCode : Tree := gfbComp r15NetFinalReceiver (gfbComp r15NetHop12 r15NetHop01)

/-- Concrete paid relay: source validation, both morphism/regularity checks,
both syntax and proof translations, intermediate and final validation, and
all literal encoding/entry/composition overhead are present in these runs.
Hop programs and the encoded input pair are supplied. Dynamic route selection,
host code generation and host input preparation are separate costs. -/
theorem r15NetRelay : ∃ u v w,
    Tree.EvalC r15NetHop01 (r15NetProofPair gnbJc gnbDc) (r15NetProofPair r15NetJ1 r15NetProof1) u ∧
    Tree.EvalC r15NetHop12 (r15NetProofPair r15NetJ1 r15NetProof1) (r15NetProofPair r15NetJ2 r15NetProof2) v ∧
    Tree.EvalC r15NetFinalReceiver (r15NetProofPair r15NetJ2 r15NetProof2) Tree.tt w ∧
    Tree.EvalC r15NetRelayCode (r15NetProofPair gnbJc gnbDc) Tree.tt (u+v+w+4) := by
  obtain ⟨u,hu⟩ := r15NetTranslate_total gnbPc Mon.pres r15NetF01 r15NetD01
    gnbJc gnbDc gnbDc_check r15NetF01_checked r15NetF01_regular
  obtain ⟨v,hv⟩ := r15NetTranslate_total Mon.pres GmExamples.Grp.pres
    GmExamples.Grp.incl GmExamples.Grp.inclD r15NetJ1 r15NetProof1
    r15NetProof1_checked GmExamples.Grp.incl_check GmExamples.Grp.incl_regular
  obtain ⟨w,hw⟩ := r15NetReceiver_total Mon.pres GmExamples.Grp.pres
    GmExamples.Grp.incl GmExamples.Grp.inclD r15NetJ2 r15NetProof2
  rw [r15NetProof2_checked] at hw
  exact ⟨u,v,w,hu,hv,hw,(r15NetCompose_cost (r15NetCompose_cost hu hv) hw).cast (by omega)⟩

/-- Histories with identical delivered answers can still carry different work. -/
theorem r15NetRelay_distinct_work : ∃ steps,
    Tree.EvalC r15NetRelayCode (r15NetProofPair gnbJc gnbDc) Tree.tt steps ∧
    Tree.EvalC (gfbComp r15NetRelayCode gtiI) (r15NetProofPair gnbJc gnbDc) Tree.tt (steps+6) ∧
    steps ≠ steps+6 := by
  obtain ⟨u,v,w,_,_,_,hr⟩ := r15NetRelay
  exact ⟨_,hr,(r15NetCompose_cost (gtiI_run _) hr).cast (by omega),by omega⟩

/-- The explicitly permitted directed channel grammar. Reverse communication
is absent; no symmetry of logical transfer is inferred. -/
def r15NetDirection (source target : Fin 3) : Bool :=
  decide ((source.val = 0 ∧ target.val = 1) ∨ (source.val = 1 ∧ target.val = 2))

theorem r15NetMissingDirection :
    r15NetDirection 0 1 = true ∧ r15NetDirection 1 2 = true ∧ r15NetDirection 2 0 = false := by
  decide +kernel

def r15NetRouteRows : List (Tree × Tree) :=
  [(.fork (r15NetIndex (0 : Fin 3)) (r15NetIndex (1 : Fin 3)),.stem r15NetHop01),
   (.fork (r15NetIndex (1 : Fin 3)) (r15NetIndex (2 : Fin 3)),.stem r15NetHop12)]

def r15NetRoute : Tree := r15NetTableCode r15NetRouteRows

theorem r15NetRoute01 :
    Tree.EvalC r15NetRoute (.fork (r15NetIndex (0 : Fin 3)) (r15NetIndex (1 : Fin 3)))
      (.stem r15NetHop01)
      (r15NetTableW r15NetRouteRows (.fork (r15NetIndex (0 : Fin 3)) (r15NetIndex (1 : Fin 3))) + 18) :=
  r15NetTable_evalC _ _

theorem r15NetRoute12 :
    Tree.EvalC r15NetRoute (.fork (r15NetIndex (1 : Fin 3)) (r15NetIndex (2 : Fin 3)))
      (.stem r15NetHop12)
      (r15NetTableW r15NetRouteRows (.fork (r15NetIndex (1 : Fin 3)) (r15NetIndex (2 : Fin 3))) + 18) :=
  r15NetTable_evalC _ _

/-- Missing direction is rejected by the actual finite code selector. -/
theorem r15NetRoute_missing :
    Tree.Eval r15NetRoute (.fork (r15NetIndex (2 : Fin 3)) (r15NetIndex (0 : Fin 3))) .leaf ∧
    ¬ ∃ code, Tree.Eval r15NetRoute
      (.fork (r15NetIndex (2 : Fin 3)) (r15NetIndex (0 : Fin 3))) (.stem code) := by
  have h : Tree.Eval r15NetRoute
      (.fork (r15NetIndex (2 : Fin 3)) (r15NetIndex (0 : Fin 3))) .leaf :=
    (r15NetTable_evalC _ _).eval
  refine ⟨h,?_⟩
  rintro ⟨code,hc⟩
  have he := Tree.Eval.det h hc
  cases he

theorem r15NetRelay_zero_budget :
    ¬ r15NetPaid r15NetRelayCode (r15NetProofPair gnbJc gnbDc) Tree.tt 0 := by
  rintro ⟨steps,h,hk⟩
  have hz : steps = 0 := by omega
  subst steps
  cases h

end Gat
end TreeCalculus

/-
# Native evidence checking, serialized debit and repeated installation

The finite capability grammar permits replacement by either protected task
program. The receiver compares the actual delivered code and judgement,
checks the actual current presentation with native function 30, and calls
the ORIGINAL GAT derivation checker at function 5 on the delivered evidence.
It debits the actual predecessor allowance and copies the received code only
after these checks. Failed requests return the entire old state unchanged.

The endpoint is an explicit public input. The key additionally binds current
installed code and epoch. A driver must construct the endpoint from the real
opponent, queried self, context and reached budget; this receiver does not
authenticate an external caller's endpoint claim. Authorized initial states
are serializations below. Tree values are copyable, not physical tokens.

Not proved here. This is a finite native admission grammar, not the missing
uniform Item7 internal soundness certificate or arbitrary GAT migration.
All-raw state authentication, physical unforgeability and heap costs remain
separate. Counted executions exist; no polynomial charge is inferred.
-/
import TreeCalculus.GatAdaptivePushTrace
import TreeCalculus.GatNetwork15Messages

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gapPresentation : Pres := r15NetBoolPres
def gapJudgement (bit : Bool) : Judgement :=
  .tm [] (r15NetConceptTerm bit) ⟨0,[]⟩
def gapCertificate : Deriv := .op (.argsNil .teleNil)

theorem gapPresentation_checked :
    checkPres gapPresentation (autoPres gapPresentation) = true := by decide +kernel

theorem gapCertificate_checked (bit : Bool) :
    check gapPresentation (gapJudgement bit) gapCertificate = true :=
  r15NetConcept_checked bit

structure gapState where
  allowance : Nat
  installed : Option Bool
  epoch : Nat
  history : List Tree
  deriving DecidableEq

def gapInstalled (s : gapState) : Tree :=
  match s.installed with
  | none => r15LoopInitial
  | some bit => r15LoopCapability bit

def gapArchive : List Tree → Tree
  | [] => .leaf
  | x::xs => .fork x (gapArchive xs)

def gapStateCode (s : gapState) : Tree :=
  .fork (gtPres gapPresentation) (.fork (Tree.num s.allowance)
    (.fork (gapInstalled s) (.fork (Tree.num s.epoch) (gapArchive s.history))))

/-- Y, queried self, scheduling context, and the actually reached budget. -/
def gapEndpoint (Y A context : Tree) (budget : Nat) : Tree :=
  .fork Y (.fork A (.fork context (Tree.num budget)))

def gapKey (s : gapState) (endpoint : Tree) : Tree :=
  .fork endpoint (.fork (gapInstalled s) (Tree.num s.epoch))

def gapPacket (key code : Tree) (J : Judgement) (d : Deriv) : Tree :=
  .fork key (.fork code (.fork (gtJ J) (gtDeriv d)))

def gapGoodPacket (s : gapState) (endpoint : Tree) (bit : Bool) : Tree :=
  gapPacket (gapKey s endpoint) (r15LoopCapability bit) (gapJudgement bit) gapCertificate

def gapAfter (s : gapState) (bit : Bool) (packet : Tree) : gapState :=
  ⟨s.allowance-1,some bit,s.epoch+1,packet::s.history⟩

def gapOfferOK (s : gapState) (endpoint key : Tree) (bit : Bool)
    (J : Judgement) (d : Deriv) : Prop :=
  key = gapKey s endpoint ∧ gtJ J = gtJ (gapJudgement bit) ∧
    check gapPresentation J d = true ∧ 0 < s.allowance

instance gapOfferOK_decidable (s : gapState) (endpoint key : Tree) (bit : Bool) (J : Judgement) (d : Deriv) :
    Decidable (gapOfferOK s endpoint key bit J d) := inferInstanceAs
      (Decidable (key = gapKey s endpoint ∧ gtJ J = gtJ (gapJudgement bit) ∧
        check gapPresentation J d = true ∧ 0 < s.allowance))

def gapOfferResult (s : gapState) (endpoint key : Tree) (bit : Bool)
    (J : Judgement) (d : Deriv) : gapState :=
  if gapOfferOK s endpoint key bit J d then
    gapAfter s bit (gapPacket key (r15LoopCapability bit) J d) else s

/-- Small FO projections let every guarded continuation retain a parameter
pointing at the SAME original input, even under native case binders. -/
def gapFst (e : Tree.FO) : Tree.FO := .case e .leaf .leaf (.var 1)
def gapSnd (e : Tree.FO) : Tree.FO := .case e .leaf .leaf (.var 0)
def gapGuard (test yes no : Nat → Tree.FO) (i : Nat) : Tree.FO :=
  .case (test i) (no i) (yes (i+1)) (no (i+2))

def gapOldF (i : Nat) : Tree.FO := gapFst (.var i)
def gapEndpointF (i : Nat) : Tree.FO := gapFst (gapSnd (.var i))
def gapPacketF (i : Nat) : Tree.FO := gapSnd (gapSnd (.var i))
def gapOldPresF (i : Nat) : Tree.FO := gapFst (gapOldF i)
def gapAllowanceF (i : Nat) : Tree.FO := gapFst (gapSnd (gapOldF i))
def gapOldCodeF (i : Nat) : Tree.FO := gapFst (gapSnd (gapSnd (gapOldF i)))
def gapOldEpochF (i : Nat) : Tree.FO := gapFst (gapSnd (gapSnd (gapSnd (gapOldF i))))
def gapOldArchiveF (i : Nat) : Tree.FO := gapSnd (gapSnd (gapSnd (gapSnd (gapOldF i))))
def gapPacketKeyF (i : Nat) : Tree.FO := gapFst (gapPacketF i)
def gapPacketCodeF (i : Nat) : Tree.FO := gapFst (gapSnd (gapPacketF i))
def gapPacketJF (i : Nat) : Tree.FO := gapFst (gapSnd (gapSnd (gapPacketF i)))
def gapPacketDF (i : Nat) : Tree.FO := gapSnd (gapSnd (gapSnd (gapPacketF i)))

def gapEqF (a b : Tree.FO) : Tree.FO := .call 0 (.fork a b)
def gapExpectedKeyF (i : Nat) : Tree.FO :=
  .fork (gapEndpointF i) (.fork (gapOldCodeF i) (gapOldEpochF i))

/-- The debit reads the actual allowance tail; code is copied from the
checked packet rather than replaced by an assumed successful endpoint. -/
def gapCommitF (i : Nat) : Tree.FO :=
  .fork (gapOldPresF i)
    (.fork (.case (gapAllowanceF i) .leaf (.var 0) .leaf)
      (.fork (gapPacketCodeF i)
        (.fork (.stem (gapOldEpochF i)) (.fork (gapPacketF i) (gapOldArchiveF i)))))

def gapFundedF (i : Nat) : Tree.FO :=
  .case (gapAllowanceF i) (gapOldF i) (gapCommitF (i+1)) (gapOldF (i+2))

def gapEvidenceF (bit : Bool) : Nat → Tree.FO :=
  gapGuard (fun i => gapEqF (gapPacketJF i) (Tree.quoteFO (gtJ (gapJudgement bit))))
    (gapGuard (fun i => .call 5 (.fork (gapOldPresF i)
      (.fork (gapPacketJF i) (gapPacketDF i)))) gapFundedF gapOldF) gapOldF

def gapChooseF : Nat → Tree.FO :=
  gapGuard (fun i => gapEqF (gapPacketCodeF i) (Tree.quoteFO (r15LoopCapability false)))
    (gapEvidenceF false)
    (gapGuard (fun i => gapEqF (gapPacketCodeF i) (Tree.quoteFO (r15LoopCapability true)))
      (gapEvidenceF true) gapOldF)

def gapReceiverF : Tree.FO :=
  gapGuard (fun i => gapEqF (gapOldPresF i) (Tree.quoteFO (gtPres gapPresentation)))
    (gapGuard (fun i => .call 30 (.fork (gapOldPresF i)
      (Tree.quoteFO (gtDss (autoPres gapPresentation)))))
      (gapGuard (fun i => gapEqF (gapPacketKeyF i) (gapExpectedKeyF i))
        gapChooseF gapOldF) gapOldF) gapOldF 0

def gapReceiverProg : List Tree.FO := gtProg ++ [gapReceiverF]
def gapReceiver : Tree := Tree.fxEntry gapReceiverProg 31

theorem gapRun_append {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run P env e r) (Q : List Tree.FO) : Tree.Run (P++Q) env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih ih' => exact .fork ih ih'
  | caseLeaf _ _ ih ih' => exact .caseLeaf ih ih'
  | caseStem _ _ ih ih' => exact .caseStem ih ih'
  | caseFork _ _ ih ih' => exact .caseFork ih ih'
  | call _ hf _ ih ih' =>
    exact .call ih (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hf).1]; exact hf) ih'

theorem gapFst_run {P env e a b} (h : Tree.Run P env e (.fork a b)) :
    Tree.Run P env (gapFst e) a := .caseFork h (.var rfl)
theorem gapSnd_run {P env e a b} (h : Tree.Run P env e (.fork a b)) :
    Tree.Run P env (gapSnd e) b := .caseFork h (.var rfl)

theorem gapEq_run {env : List Tree} {a b : Tree.FO} {x y : Tree}
    (ha : Tree.Run gapReceiverProg env a x) (hb : Tree.Run gapReceiverProg env b y) :
    Tree.Run gapReceiverProg env (gapEqF a b) (gtBool (decide (x=y))) :=
  .call (.fork ha hb) rfl (gapRun_append (gtEq_run x y) [gapReceiverF])

theorem gapGuard_run {P : List Tree.FO} {env : List Tree} {i : Nat} {input out : Tree}
    {test yes no : Nat → Tree.FO} {b : Bool} (hi : env[i]? = some input)
    (ht : Tree.Run P env (test i) (gtBool b))
    (hy : b = true → ∀ env i, env[i]? = some input → Tree.Run P env (yes i) out)
    (hn : b = false → ∀ env i, env[i]? = some input → Tree.Run P env (no i) out) :
    Tree.Run P env (gapGuard test yes no i) out := by
  cases b with
  | false => exact .caseLeaf ht (hn rfl env i hi)
  | true => exact .caseStem ht (hy rfl (.leaf::env) (i+1) (by simpa using hi))

theorem gapInput_fields (s : gapState) (endpoint packet : Tree) (env : List Tree) (i : Nat)
    (hi : env[i]? = some (.fork (gapStateCode s) (.fork endpoint packet))) :
    Tree.Run gapReceiverProg env (gapOldF i) (gapStateCode s) ∧
    Tree.Run gapReceiverProg env (gapOldPresF i) (gtPres gapPresentation) ∧
    Tree.Run gapReceiverProg env (gapAllowanceF i) (Tree.num s.allowance) ∧
    Tree.Run gapReceiverProg env (gapOldCodeF i) (gapInstalled s) ∧
    Tree.Run gapReceiverProg env (gapOldEpochF i) (Tree.num s.epoch) ∧
    Tree.Run gapReceiverProg env (gapOldArchiveF i) (gapArchive s.history) ∧
    Tree.Run gapReceiverProg env (gapEndpointF i) endpoint ∧
    Tree.Run gapReceiverProg env (gapPacketF i) packet := by
  have ho := gapFst_run (P := gapReceiverProg) (Tree.Run.var hi)
  have hs := gapSnd_run (P := gapReceiverProg) (Tree.Run.var hi)
  have ht := gapSnd_run ho
  have hc := gapSnd_run ht
  have hh := gapSnd_run hc
  exact ⟨ho,gapFst_run ho,gapFst_run ht,gapFst_run hc,gapFst_run hh,
    gapSnd_run hh,gapFst_run hs,gapSnd_run hs⟩

theorem gapPacket_fields (s : gapState) (endpoint key code : Tree) (J : Judgement) (d : Deriv)
    (env : List Tree) (i : Nat)
    (hi : env[i]? = some (.fork (gapStateCode s) (.fork endpoint (gapPacket key code J d)))) :
    Tree.Run gapReceiverProg env (gapPacketKeyF i) key ∧
    Tree.Run gapReceiverProg env (gapPacketCodeF i) code ∧
    Tree.Run gapReceiverProg env (gapPacketJF i) (gtJ J) ∧
    Tree.Run gapReceiverProg env (gapPacketDF i) (gtDeriv d) := by
  have hp := (gapInput_fields s endpoint (gapPacket key code J d) env i hi).2.2.2.2.2.2.2
  have hc := gapSnd_run hp
  have hd := gapSnd_run hc
  exact ⟨gapFst_run hp,gapFst_run hc,gapFst_run hd,gapSnd_run hd⟩

theorem gapCommit_run (s : gapState) (endpoint key : Tree) (bit : Bool) (J : Judgement) (d : Deriv)
    (env : List Tree) (i : Nat)
    (hi : env[i]? = some (.fork (gapStateCode s)
      (.fork endpoint (gapPacket key (r15LoopCapability bit) J d))))
    (hf : 0 < s.allowance) :
    Tree.Run gapReceiverProg env (gapCommitF i)
      (gapStateCode (gapAfter s bit (gapPacket key (r15LoopCapability bit) J d))) := by
  obtain ⟨ho,hp,ha,hc,he,hh,hend,hpack⟩ := gapInput_fields s endpoint _ env i hi
  obtain ⟨hk,hnew,hj,hd⟩ := gapPacket_fields s endpoint key _ J d env i hi
  have hdebit : Tree.Run gapReceiverProg env
      (.case (gapAllowanceF i) .leaf (.var 0) .leaf) (Tree.num (s.allowance-1)) := by
    cases hn : s.allowance with
    | zero => omega
    | succ n =>
      rw [hn] at ha
      simpa only [hn,Tree.num,Nat.add_sub_cancel] using
        Tree.Run.caseStem ha (Tree.Run.var rfl)
  simpa only [gapCommitF,gapStateCode,gapAfter,gapInstalled,gapArchive,Tree.num] using
    Tree.Run.fork hp (Tree.Run.fork hdebit
      (Tree.Run.fork hnew (Tree.Run.fork (.stem he) (.fork hpack hh))))

theorem gapFunded_run (s : gapState) (endpoint key : Tree) (bit : Bool) (J : Judgement) (d : Deriv)
    (env : List Tree) (i : Nat)
    (hi : env[i]? = some (.fork (gapStateCode s)
      (.fork endpoint (gapPacket key (r15LoopCapability bit) J d)))) :
    Tree.Run gapReceiverProg env (gapFundedF i)
      (gapStateCode (if 0 < s.allowance then
        gapAfter s bit (gapPacket key (r15LoopCapability bit) J d) else s)) := by
  obtain ⟨ho,hp,ha,rest⟩ := gapInput_fields s endpoint _ env i hi
  cases hn : s.allowance with
  | zero =>
    simp only [Nat.lt_irrefl, ite_false]
    exact .caseLeaf (by simpa only [hn,Tree.num] using ha) ho
  | succ n =>
    simp only [Nat.zero_lt_succ, ite_true]
    exact .caseStem (by simpa only [hn,Tree.num] using ha)
      (gapCommit_run s endpoint key bit J d (.num n::env) (i+1) (by simpa using hi) (by omega))

theorem gapCapability_ne (a b : Bool) (h : a ≠ b) : r15LoopCapability a ≠ r15LoopCapability b := by
  intro he
  have ht := (r15LoopProgram_target (gtBool a)).eval
  change Tree.Eval (r15LoopCapability a) r15LoopTarget (gtBool a) at ht
  rw [he] at ht
  have eq := Tree.Eval.det ht (r15LoopProgram_target (gtBool b)).eval
  cases a <;> cases b <;> simp_all [gtBool]

/-- Arbitrary delivered typed certificates are actually checked. No success
predicate, endpoint theorem or adequacy field is an argument. -/
theorem gapReceiver_offer (s : gapState) (endpoint key : Tree) (bit : Bool) (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gapReceiver
      (.fork (gapStateCode s) (.fork endpoint (gapPacket key (r15LoopCapability bit) J d)))
      (gapStateCode (gapOfferResult s endpoint key bit J d)) n := by
  let input : Tree := .fork (gapStateCode s) (.fork endpoint (gapPacket key (r15LoopCapability bit) J d))
  have hold : ∀ env i, env[i]? = some input →
      Tree.Run gapReceiverProg env (gapOldF i) (gapStateCode s) := by
    intro env i hi; exact (gapInput_fields s endpoint _ env i hi).1
  have hev : ∀ env i, env[i]? = some input →
      Tree.Run gapReceiverProg env (gapEvidenceF bit i)
        (gapStateCode (if gtJ J = gtJ (gapJudgement bit) ∧ check gapPresentation J d = true ∧
          0 < s.allowance then gapAfter s bit (gapPacket key (r15LoopCapability bit) J d) else s)) := by
    intro env i hi
    have hj := (gapPacket_fields s endpoint key _ J d env i hi).2.2.1
    apply gapGuard_run hi (gapEq_run hj (Tree.quoteFO_run _ _ _))
    · intro hm env i hi
      have hmeta : gtJ J = gtJ (gapJudgement bit) := of_decide_eq_true hm
      obtain ⟨ho,hp,ha,hc,he,hh,hend,hpack⟩ := gapInput_fields s endpoint _ env i hi
      obtain ⟨hk,hnew,hj,hd⟩ := gapPacket_fields s endpoint key _ J d env i hi
      have hcheck := Tree.Run.call (Tree.Run.fork hp (Tree.Run.fork hj hd))
        (show gapReceiverProg[5]? = some gtChkF from rfl)
        (gapRun_append (gtChk_run gapPresentation d J) [gapReceiverF])
      apply gapGuard_run hi hcheck
      · intro hc env i hi
        simpa only [hmeta,hc,and_self,true_and,ite_true] using gapFunded_run s endpoint key bit J d env i hi
      · intro hc env i hi
        simpa only [hmeta,hc,Bool.false_eq_true,and_false,false_and,ite_false] using hold env i hi
    · intro hm env i hi
      have hmeta : gtJ J ≠ gtJ (gapJudgement bit) := of_decide_eq_false hm
      simpa only [hmeta,false_and,ite_false] using hold env i hi
  have hchoose : ∀ env i, env[i]? = some input →
      Tree.Run gapReceiverProg env (gapChooseF i)
        (gapStateCode (if gtJ J = gtJ (gapJudgement bit) ∧ check gapPresentation J d = true ∧
          0 < s.allowance then gapAfter s bit (gapPacket key (r15LoopCapability bit) J d) else s)) := by
    intro env i hi
    have hc := (gapPacket_fields s endpoint key _ J d env i hi).2.1
    apply gapGuard_run hi (gapEq_run hc (Tree.quoteFO_run _ _ _))
    · intro he env i hi
      have hb : bit = false := by
        cases bit with
        | false => rfl
        | true => exact False.elim (gapCapability_ne true false (by decide) (of_decide_eq_true he))
      subst bit; exact hev env i hi
    · intro he env i hi
      have hb : bit = true := by
        cases bit <;> simp_all
      subst bit
      have hc := (gapPacket_fields s endpoint key _ J d env i hi).2.1
      apply gapGuard_run hi (gapEq_run hc (Tree.quoteFO_run _ _ _))
      · intro _ env i hi; exact hev env i hi
      · intro hf; simp at hf
  have hkey : ∀ env i, env[i]? = some input →
      Tree.Run gapReceiverProg env
        (gapGuard (fun i => gapEqF (gapPacketKeyF i) (gapExpectedKeyF i)) gapChooseF gapOldF i)
        (gapStateCode (gapOfferResult s endpoint key bit J d)) := by
    intro env i hi
    obtain ⟨ho,hp,ha,hc,he,hh,hend,hpack⟩ := gapInput_fields s endpoint _ env i hi
    have hk := (gapPacket_fields s endpoint key _ J d env i hi).1
    apply gapGuard_run hi (gapEq_run hk (.fork hend (.fork hc he)))
    · intro hk env i hi
      have hk' : key = gapKey s endpoint := of_decide_eq_true hk
      simpa only [gapOfferResult,gapOfferOK,hk',true_and] using hchoose env i hi
    · intro hk env i hi
      have hk' : key ≠ gapKey s endpoint := of_decide_eq_false hk
      simpa only [gapOfferResult,gapOfferOK,hk',false_and,ite_false] using hold env i hi
  have hr : Tree.Run gapReceiverProg [input] gapReceiverF
      (gapStateCode (gapOfferResult s endpoint key bit J d)) := by
    have hp := (gapInput_fields s endpoint _ [input] 0 rfl).2.1
    apply gapGuard_run (input := input) (i := 0) rfl (gapEq_run hp (Tree.quoteFO_run _ _ _))
    · intro _ env i hi
      have hp := (gapInput_fields s endpoint _ env i hi).2.1
      have hw := Tree.Run.call (Tree.Run.fork hp (Tree.quoteFO_run _ _ _))
        (show gapReceiverProg[30]? = some gtPresF from rfl)
        (gapRun_append (gtPres_run gapPresentation (autoPres gapPresentation)) [gapReceiverF])
      rw [gapPresentation_checked] at hw
      apply gapGuard_run hi hw
      · intro _ env i hi; exact hkey env i hi
      · intro hf; cases hf
    · intro hf; simp at hf
  obtain ⟨k,n,hrc⟩ := Tree.gcRunC_of_run hr
  exact ⟨n+18,gcEntry_sim (f := 31) (show gapReceiverProg[31]? = some gapReceiverF from rfl) hrc⟩

theorem gapReceiver_accept (s : gapState) (endpoint : Tree) (bit : Bool) (hf : 0 < s.allowance) :
    ∃ n, Tree.EvalC gapReceiver
      (.fork (gapStateCode s) (.fork endpoint (gapGoodPacket s endpoint bit)))
      (gapStateCode (gapAfter s bit (gapGoodPacket s endpoint bit))) n := by
  simpa only [gapGoodPacket,gapOfferResult,gapOfferOK,eq_self,true_and,
    gapCertificate_checked,hf,ite_true] using
    gapReceiver_offer s endpoint (gapKey s endpoint) bit (gapJudgement bit) gapCertificate

theorem gapReceiver_reject (s : gapState) (endpoint key : Tree) (bit : Bool) (J : Judgement) (d : Deriv)
    (h : ¬ gapOfferOK s endpoint key bit J d) :
    ∃ n, Tree.EvalC gapReceiver
      (.fork (gapStateCode s) (.fork endpoint (gapPacket key (r15LoopCapability bit) J d)))
      (gapStateCode s) n := by
  simpa only [gapOfferResult,h,ite_false] using gapReceiver_offer s endpoint key bit J d

theorem gapReceiver_underfunded (s : gapState) (endpoint : Tree) (bit : Bool) (hf : s.allowance = 0) :
    ∃ n, Tree.EvalC gapReceiver
      (.fork (gapStateCode s) (.fork endpoint (gapGoodPacket s endpoint bit))) (gapStateCode s) n := by
  apply gapReceiver_reject
  intro h
  have := h.2.2.2
  omega

theorem gapAfter_anchor (s : gapState) (bit : Bool) (packet : Tree) :
    Tree.EvalC (gapInstalled (gapAfter s bit packet)) .leaf r15LoopAnchor 1 :=
  r15LoopProgram_anchor _

theorem gapAfter_task (s : gapState) (bit : Bool) (packet : Tree) :
    Tree.EvalC (gapInstalled (gapAfter s bit packet)) r15LoopTarget (gtBool bit) 2 :=
  r15LoopProgram_target _

theorem gapStale_key (s : gapState) (bit : Bool) (packet endpoint oldEndpoint : Tree) :
    gapKey s oldEndpoint ≠ gapKey (gapAfter s bit packet) endpoint := by
  intro h
  have hn := Tree.num_injective s.epoch (s.epoch+1)
    (Tree.fork.inj (Tree.fork.inj h).2).2
  omega

theorem gapReceiver_stale (s : gapState) (oldBit bit : Bool) (packet oldEndpoint endpoint : Tree)
    (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gapReceiver
      (.fork (gapStateCode (gapAfter s oldBit packet))
        (.fork endpoint (gapPacket (gapKey s oldEndpoint) (r15LoopCapability bit) J d)))
      (gapStateCode (gapAfter s oldBit packet)) n := by
  apply gapReceiver_reject
  intro h
  exact gapStale_key s oldBit packet endpoint oldEndpoint h.1

theorem gapReceiver_bad_certificate (s : gapState) (endpoint : Tree) (bit : Bool) :
    ∃ n, Tree.EvalC gapReceiver
      (.fork (gapStateCode s) (.fork endpoint
        (gapPacket (gapKey s endpoint) (r15LoopCapability bit) (gapJudgement bit) .teleNil)))
      (gapStateCode s) n := by
  apply gapReceiver_reject
  intro h
  have hc : check gapPresentation (gapJudgement bit) .teleNil = false := by cases bit <;> rfl
  have bad := h.2.2.1
  rw [hc] at bad
  cases bad

/-- The key rejection path is independent of all remaining alleged syntax. -/
theorem gapReceiver_bad_key (s : gapState) (endpoint packet key : Tree)
    (hk : ∀ env i, env[i]? = some (.fork (gapStateCode s) (.fork endpoint packet)) →
      Tree.Run gapReceiverProg env (gapPacketKeyF i) key)
    (hne : key ≠ gapKey s endpoint) :
    ∃ n, Tree.EvalC gapReceiver (.fork (gapStateCode s) (.fork endpoint packet)) (gapStateCode s) n := by
  let input : Tree := .fork (gapStateCode s) (.fork endpoint packet)
  have hold : ∀ env i, env[i]? = some input →
      Tree.Run gapReceiverProg env (gapOldF i) (gapStateCode s) := by
    intro env i hi; exact (gapInput_fields s endpoint packet env i hi).1
  have hr : Tree.Run gapReceiverProg [input] gapReceiverF (gapStateCode s) := by
    have hp := (gapInput_fields s endpoint packet [input] 0 rfl).2.1
    apply gapGuard_run (input := input) (i := 0) rfl (gapEq_run hp (Tree.quoteFO_run _ _ _))
    · intro _ env i hi
      have hp := (gapInput_fields s endpoint packet env i hi).2.1
      have hw := Tree.Run.call (Tree.Run.fork hp (Tree.quoteFO_run _ _ _))
        (show gapReceiverProg[30]? = some gtPresF from rfl)
        (gapRun_append (gtPres_run gapPresentation (autoPres gapPresentation)) [gapReceiverF])
      rw [gapPresentation_checked] at hw
      apply gapGuard_run hi hw
      · intro _ env i hi
        obtain ⟨ho,hp,ha,hc,he,hh,hend,hpack⟩ := gapInput_fields s endpoint packet env i hi
        apply gapGuard_run hi (gapEq_run (hk env i hi) (.fork hend (.fork hc he)))
        · intro hf; exact False.elim (hne (of_decide_eq_true hf))
        · intro _ env i hi; exact hold env i hi
      · intro hf; cases hf
    · intro hf; simp at hf
  obtain ⟨k,n,hrc⟩ := Tree.gcRunC_of_run hr
  exact ⟨n+18,gcEntry_sim (f := 31) (show gapReceiverProg[31]? = some gapReceiverF from rfl) hrc⟩

theorem gapReceiver_malformed_leaf (s : gapState) (endpoint : Tree) :
    ∃ n, Tree.EvalC gapReceiver (.fork (gapStateCode s) (.fork endpoint .leaf)) (gapStateCode s) n := by
  apply gapReceiver_bad_key s endpoint .leaf .leaf
  · intro env i hi
    have hp := (gapInput_fields s endpoint .leaf env i hi).2.2.2.2.2.2.2
    exact .caseLeaf hp .leaf
  · intro h; cases h

theorem gapReceiver_malformed_stem (s : gapState) (endpoint junk : Tree) :
    ∃ n, Tree.EvalC gapReceiver (.fork (gapStateCode s) (.fork endpoint (.stem junk))) (gapStateCode s) n := by
  apply gapReceiver_bad_key s endpoint (.stem junk) .leaf
  · intro env i hi
    have hp := (gapInput_fields s endpoint (.stem junk) env i hi).2.2.2.2.2.2.2
    exact .caseStem hp .leaf
  · intro h; cases h

end Gat
end TreeCalculus

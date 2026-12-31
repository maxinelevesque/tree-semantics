/-
# A paid receiver for the accepted Item6 generated-code channel

The original irpAdmission validates the actual received environment and AST,
transforms/compiles/closes them and returns the literal AST/executable pair.
Only that actual returned pair is installed. A native predecessor debit and
archive update occur on successful funded admission; all other paths retain
the old state. Subsequent use invokes the actual stored generated executable.

Not proved here. This is a separate declared source/code channel, not a
simulation-only arena policy or an Item7 literal soundness certificate. The
receipt key is caller-supplied provenance and is NOT reused as current proof.
It has no endpoint authentication or Item2 vocabulary-change bridge. This
module does not claim the pending Item4 heap/readback result.
-/
import TreeCalculus.GatAdaptivePushEpisode
import TreeCalculus.IntRecPushCosts

namespace TreeCalculus
namespace Gat

def gapGenState (allowance : Nat) (anchor history ast exe : Tree) : Tree :=
  .fork (.fork (Tree.num allowance) (.fork anchor history)) (.fork ast exe)

def gapGenOldF (i : Nat) : Tree.FO := gapFst (.var i)
def gapGenGuardF (i : Nat) : Tree.FO := gapFst (gapGenOldF i)
def gapGenAllowanceF (i : Nat) : Tree.FO := gapFst (gapGenGuardF i)
def gapGenAnchorF (i : Nat) : Tree.FO := gapFst (gapSnd (gapGenGuardF i))
def gapGenArchiveF (i : Nat) : Tree.FO := gapSnd (gapSnd (gapGenGuardF i))

/-- Function 11: original admission at 9, then debit and installation of its
actual return. The archive retains the actual key/environment/AST request. -/
def gapGenReceiveF : Tree.FO :=
  .case (.call 9 (gapSnd (gapSnd (.var 0)))) (gapGenOldF 0) (gapGenOldF 1)
    (.case (gapGenAllowanceF 2) (gapGenOldF 2)
      (.fork (.fork (.var 0) (.fork (gapGenAnchorF 3)
        (.fork (gapSnd (.var 3)) (gapGenArchiveF 3)))) (.fork (.var 2) (.var 1)))
      (gapGenOldF 4))

def gapGenProgram : List Tree.FO := irpReceiverProgram ++ [gapGenReceiveF]
def gapGenReceive : Tree := Tree.fxEntry gapGenProgram 11
def gapGenObserved : Tree := gfbComp (gapPair Tree.idT irpQuery) gapGenReceive

def gapGenResult (allowance : Nat) (anchor history oldAst oldExe key env raw : Tree) : Tree :=
  match allowance, irpAdmissionResult env raw with
  | n+1, .fork ast exe =>
      gapGenState n anchor (.fork (.fork key (.fork env raw)) history) ast exe
  | _, _ => gapGenState allowance anchor history oldAst oldExe

theorem gapGen_fields (allowance : Nat) (anchor history ast exe key env raw : Tree)
    (E : List Tree) (i : Nat)
    (hi : E[i]? = some (.fork (gapGenState allowance anchor history ast exe) (.fork key (.fork env raw)))) :
    Tree.Run gapGenProgram E (gapGenOldF i) (gapGenState allowance anchor history ast exe) ∧
    Tree.Run gapGenProgram E (gapGenAllowanceF i) (Tree.num allowance) ∧
    Tree.Run gapGenProgram E (gapGenAnchorF i) anchor ∧
    Tree.Run gapGenProgram E (gapGenArchiveF i) history := by
  have old := gapFst_run (P := gapGenProgram) (Tree.Run.var hi)
  have guard := gapFst_run old
  have rest := gapSnd_run guard
  exact ⟨old,gapFst_run guard,gapFst_run rest,gapSnd_run rest⟩

/-- Arbitrary raw environment/AST inputs are processed by the accepted
original validator/compiler, rather than by a substituted success predicate. -/
theorem gapGen_receive (allowance : Nat) (anchor history oldAst oldExe key env raw : Tree) :
    ∃ n, Tree.EvalC gapGenReceive
      (.fork (gapGenState allowance anchor history oldAst oldExe) (.fork key (.fork env raw)))
      (gapGenResult allowance anchor history oldAst oldExe key env raw) n := by
  let input : Tree := .fork (gapGenState allowance anchor history oldAst oldExe) (.fork key (.fork env raw))
  have hx : Tree.Run gapGenProgram [input] (.var 0) input := .var rfl
  have old := gapFst_run hx
  have args := gapSnd_run hx
  have admission := Tree.Run.call (gapSnd_run args)
    (show gapGenProgram[9]? = some irpAdmitBody from rfl)
    (irpRun_append (irpAdmit_run env raw) [gapGenReceiveF])
  have hr : Tree.Run gapGenProgram [input] gapGenReceiveF
      (gapGenResult allowance anchor history oldAst oldExe key env raw) := by
    cases had : irpAdmissionResult env raw with
    | leaf =>
      cases allowance <;> simp only [gapGenResult,had]
      all_goals
        exact .caseLeaf (by simpa only [had] using admission) old
    | stem junk =>
      cases allowance <;> simp only [gapGenResult,had]
      all_goals
        exact .caseStem (by simpa only [had] using admission)
          (gapGen_fields _ anchor history oldAst oldExe key env raw _ 1 rfl).1
    | fork ast exe =>
      apply Tree.Run.caseFork (by simpa only [had] using admission)
      obtain ⟨ho,ht,ha,hh⟩ := gapGen_fields allowance anchor history oldAst oldExe key env raw
        [exe,ast,input] 2 rfl
      cases hn : allowance with
      | zero =>
        simp only [gapGenResult]
        rw [hn] at ho
        exact .caseLeaf (by simpa only [hn,Tree.num] using ht) ho
      | succ n =>
        simp only [gapGenResult,had]
        apply Tree.Run.caseStem (by simpa only [hn,Tree.num] using ht)
        obtain ⟨ho,ht,ha,hh⟩ := gapGen_fields (n+1) anchor history oldAst oldExe key env raw
          [Tree.num n,exe,ast,input] 3 (by simp only [input,hn]; rfl)
        have hinput : Tree.Run gapGenProgram [Tree.num n,exe,ast,input] (.var 3) input := .var rfl
        exact .fork (.fork (.var rfl) (.fork ha (.fork (gapSnd_run hinput) hh)))
          (.fork (.var rfl) (.var rfl))
  obtain ⟨k,n,hn⟩ := Tree.gcRunC_of_run hr
  exact ⟨n+18,gcEntry_sim (f := 11) rfl hn⟩

def gapGenAst (ns : List Nat) (e : irpNat) : Tree :=
  irpCloseAst ns (irs14TmCode (irpNatSource (irpNatFold e)))
def gapGenExe (ns : List Nat) (e : irpNat) : Tree :=
  irpCloseCode ns (irpNatCompile (irpNatFold e))

theorem gapGen_accept (n : Nat) (anchor history oldAst oldExe key : Tree)
    (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) :
    ∃ R, Tree.EvalC gapGenReceive
      (.fork (gapGenState (n+1) anchor history oldAst oldExe)
        (.fork key (.fork (irpEnvBytes ns) (irs14TmCode (irpNatSource e)))))
      (gapGenState n anchor
        (.fork (.fork key (.fork (irpEnvBytes ns) (irs14TmCode (irpNatSource e)))) history)
        (gapGenAst ns e) (gapGenExe ns e)) R := by
  simpa only [gapGenResult,irpAdmissionResult,irpEnvRead_complete,irpRead_complete e ns.length hd,
    gapGenAst,gapGenExe] using
    gapGen_receive (n+1) anchor history oldAst oldExe key (irpEnvBytes ns) (irs14TmCode (irpNatSource e))

theorem gapGen_underfunded (anchor history oldAst oldExe key env raw : Tree) :
    ∃ n, Tree.EvalC gapGenReceive
      (.fork (gapGenState 0 anchor history oldAst oldExe) (.fork key (.fork env raw)))
      (gapGenState 0 anchor history oldAst oldExe) n := by
  simpa only [gapGenResult] using gapGen_receive 0 anchor history oldAst oldExe key env raw

theorem gapGen_reject (allowance : Nat) (anchor history oldAst oldExe key env raw : Tree)
    (h : irpAdmissionResult env raw = .leaf) :
    ∃ n, Tree.EvalC gapGenReceive
      (.fork (gapGenState allowance anchor history oldAst oldExe) (.fork key (.fork env raw)))
      (gapGenState allowance anchor history oldAst oldExe) n := by
  have hr := gapGen_receive allowance anchor history oldAst oldExe key env raw
  cases allowance <;> simpa only [gapGenResult,h] using hr

/-- Source identity/typing are DERIVED from the admitted raw bytes, not
supplied as success fields on a generated-code endpoint. -/
theorem gapGen_same_source (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) :
    gapGenAst ns e = irs14TmCode (irpCloseSource ns (irpTransform (irpNatSource e))) ∧
    gapGenExe ns e = irs14FullC (fun _ => .leaf) (irpCloseSource ns (irpTransform (irpNatSource e))) ∧
    irs14Has [] [] (irpCloseSource ns (irpTransform (irpNatSource e))) .nat :=
  irpCaptured_sameSource ns e hd

theorem gapGen_use (allowance : Nat) (anchor history : Tree) (ns : List Nat) (e : irpNat)
    (hd : irpNatNeed e ≤ ns.length) :
    ∃ E, Tree.EvalC irpQuery (gapGenState allowance anchor history (gapGenAst ns e) (gapGenExe ns e))
      (Tree.num (irpNatValue (irpCloseValues ns (fun _ => 0)) e)) (E+22) := by
  obtain ⟨E,hE⟩ := (irpCaptured_run ns e hd).cost
  exact ⟨E,irpQuery_counted hE⟩

theorem gapGen_anchor (allowance : Nat) (anchor history ast exe : Tree) :
    Tree.Eval (gfbComp Tree.fstT (gfbComp Tree.sndT Tree.fstT))
      (gapGenState allowance anchor history ast exe) anchor :=
  gfbComp_eval (gfbComp_eval (Tree.gcFst _ _).eval (Tree.gcSnd _ _).eval) (Tree.gcFst _ _).eval

/-- One closed paid receiver really executes the executable just returned by
original generated-code admission. R and E are actual native charges. -/
theorem gapGen_observed (n : Nat) (anchor history oldAst oldExe key : Tree)
    (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) :
    let history' : Tree := .fork (.fork key (.fork (irpEnvBytes ns) (irs14TmCode (irpNatSource e)))) history
    let out := gapGenState n anchor history' (gapGenAst ns e) (gapGenExe ns e)
    ∃ R E,
      Tree.EvalC gapGenReceive
        (.fork (gapGenState (n+1) anchor history oldAst oldExe)
          (.fork key (.fork (irpEnvBytes ns) (irs14TmCode (irpNatSource e))))) out R ∧
      Tree.EvalC gapGenObserved
        (.fork (gapGenState (n+1) anchor history oldAst oldExe)
          (.fork key (.fork (irpEnvBytes ns) (irs14TmCode (irpNatSource e)))))
        (.fork out (Tree.num (irpNatValue (irpCloseValues ns (fun _ => 0)) e))) (R+E+33) := by
  obtain ⟨R,hR⟩ := gapGen_accept n anchor history oldAst oldExe key ns e hd
  obtain ⟨E,hE⟩ := gapGen_use n anchor _ ns e hd
  exact ⟨R,E,hR,(r15LoopCompose hR (gapPair_run (gapId_run _) hE)).cast (by omega)⟩

def gapGenHistory1 (key : Tree) : Tree :=
  .fork (.fork key (.fork (irpEnvBytes [2]) (irs14TmCode (irpNatSource (irpNatFamily 4))))) .leaf

def gapGenFirst (anchor key : Tree) : Tree :=
  gapGenState 1 anchor (gapGenHistory1 key) (gapGenAst [2] (irpNatFamily 4)) (gapGenExe [2] (irpNatFamily 4))

def gapGenSecond (anchor firstKey secondKey : Tree) : Tree :=
  gapGenState 0 anchor
    (.fork (.fork secondKey (.fork (irpEnvBytes [8]) (irs14TmCode (irpNatSource (irpNatFamily 4)))))
      (gapGenHistory1 firstKey))
    (gapGenAst [8] (irpNatFamily 4)) (gapGenExe [8] (irpNatFamily 4))

/-- Two different generated outputs, threaded allowance 2 -> 1 -> 0. The
second receiver input is the exact first returned state, not a host reset. -/
theorem gapGen_two (anchor firstKey secondKey : Tree) :
    ∃ n m,
      Tree.EvalC gapGenObserved
        (.fork (gapGenState 2 anchor .leaf .leaf (.fork .leaf .leaf))
          (.fork firstKey (.fork (irpEnvBytes [2]) (irs14TmCode (irpNatSource (irpNatFamily 4))))))
        (.fork (gapGenFirst anchor firstKey) (Tree.num 4)) n ∧
      Tree.EvalC gapGenObserved
        (.fork (gapGenFirst anchor firstKey)
          (.fork secondKey (.fork (irpEnvBytes [8]) (irs14TmCode (irpNatSource (irpNatFamily 4))))))
        (.fork (gapGenSecond anchor firstKey secondKey) (Tree.num 10)) m ∧
      (¬ Tree.Eval (gapGenExe [2] (irpNatFamily 4)) .leaf (Tree.num 10)) ∧
      (¬ Tree.Eval (gapGenExe [8] (irpNatFamily 4)) .leaf (Tree.num 4)) := by
  obtain ⟨R,E,_,h1⟩ := gapGen_observed 1 anchor .leaf .leaf (.fork .leaf .leaf) firstKey [2]
    (irpNatFamily 4) (by decide)
  obtain ⟨S,F,_,h2⟩ := gapGen_observed 0 anchor (gapGenHistory1 firstKey)
    (gapGenAst [2] (irpNatFamily 4)) (gapGenExe [2] (irpNatFamily 4)) secondKey [8]
    (irpNatFamily 4) (by decide)
  refine ⟨_,_,h1,h2,?_,?_⟩
  · intro h
    have he := Tree.Eval.det h irpCaptured_different_environments.1
    have hn := Tree.num_injective 10 4 he
    omega
  · intro h
    have he := Tree.Eval.det h irpCaptured_different_environments.2
    have hn := Tree.num_injective 4 10 he
    omega

end Gat
end TreeCalculus

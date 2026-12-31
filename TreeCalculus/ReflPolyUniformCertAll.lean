/-
# A checked-program assembly for every finite local certificate grammar

**`rpu14CertAll_run`** executes the finite local predicate at every subtree,
threads only a Boolean verdict, and retains the whole certificate as a
normal parameter. **`rpu14CertAll_entry`** gives the exact result of the
actual assembled entry on every tree. Equality, escaped-field decoding and
all traversal calls occur in its literal function table.

Not proved here. This generic traversal must be instantiated with the full
resource/compilation rule grammar before it validates an own-tier descriptor.
-/
import TreeCalculus.ReflPolyUniformCertTermCheck

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14CertBaseDefs : List RptDef :=
  rptExDefs++rpu14RelocDefs rptExDefs.length rpu14DecodeDefs

def rpu14CertBaseSigs : List RptSig := rptExSigs++rpu14DecodeSigs

theorem rpu14CertBase_checked : rptCheck rpu14CertBaseDefs=some rpu14CertBaseSigs :=
  rpu14Reloc_checked rptEx_check rpu14Decode_checked

def rpu14CertHandler (p : Rpu14CertPred) : FO :=
  .case (.var 0) .leaf (p.code 7 15 2) .leaf

def rpu14CertEntryFO : FO :=
  .call 17 (.fork (.fork (.var 1) (.var 1)) (.stem .leaf))

def rpu14CertMore (p : Rpu14CertPred) : List RptDef :=
  [.plain (rpu14CertHandler p),.fold 16 16 16 .keep .keep .keep,.plain rpu14CertEntryFO]

def rpu14CertDefs (p : Rpu14CertPred) : List RptDef :=
  rpu14CertBaseDefs++rpu14CertMore p

def rpu14CertProg (p : Rpu14CertPred) : List FO := rptProg (rpu14CertDefs p)

def rpu14CertAllValue (pred : Rpu14CertPred) (parameter : Tree) : Tree → Bool
  | leaf => pred.value (fork leaf parameter)
  | stem u => rpu14CertAllValue pred parameter u && pred.value (fork (stem u) parameter)
  | fork u v => (rpu14CertAllValue pred parameter u && rpu14CertAllValue pred parameter v) &&
      pred.value (fork (fork u v) parameter)

def rpu14CertEqBody : FO := (RptDef.plain (.call 6 (.fork (.var 1) (.stem .leaf)))).body 7

def rpu14CertDecodeBody : FO :=
  (rpu14RelocDef 10 (.plain rpu14DecodeOutFO)).body 15

theorem rpu14CertEq_lookup (pred : Rpu14CertPred) :
    (rpu14CertProg pred)[7]?=some rpu14CertEqBody := by
  apply rpc14MachineProg_prefix
  apply rpc14MachineProg_prefix
  rfl

theorem rpu14CertDecode_lookup (pred : Rpu14CertPred) :
    (rpu14CertProg pred)[15]?=some rpu14CertDecodeBody := by
  apply rpc14MachineProg_prefix
  apply rptProg_get
  rfl

theorem rpu14CertEq_run (pred : Rpu14CertPred) (x y : Tree) :
    Run (rpu14CertProg pred) [fork (fork x y) leaf] rpu14CertEqBody (rptB (decide (x=y))) :=
  rpc14MachineRun_prefix (rpu14CertMore pred)
    (rpc14MachineRun_prefix (rpu14RelocDefs rptExDefs.length rpu14DecodeDefs) (rptEx_f7 x y leaf))

theorem rpu14CertDecode_run (pred : Rpu14CertPred) (word : Tree) :
    Run (rpu14CertProg pred) [fork word leaf] rpu14CertDecodeBody (rpu14DecodeValue word) := by
  have h := rpu14RelocProgram_run (rpu14Decode_total_run word leaf) rptExDefs
  rw [rpu14Reloc_body] at h
  exact rpc14MachineRun_prefix (rpu14CertMore pred) h

theorem rpu14CertHandler_run (pred : Rpu14CertPred) (n : Tree) (a : Bool) :
    Run (rpu14CertProg pred) [fork n (rptB a)]
      ((RptDef.plain (rpu14CertHandler pred)).body 16) (rptB (a && pred.value n)) := by
  have hp := rpu14CertPred_run (rpu14CertEq_lookup pred) (rpu14CertDecode_lookup pred)
    (rpu14CertEq_run pred) (rpu14CertDecode_run pred) pred
    (env:=[leaf,stem leaf,n,fork n (stem leaf)]) (i:=2) rfl
  cases a with
  | false =>
    apply Run.caseFork (.var rfl)
    exact .caseLeaf (.var rfl) .leaf
  | true =>
    apply Run.caseFork (.var rfl)
    simpa only [rpu14CertHandler,rptB,Bool.true_and,ite_true] using
      Run.caseStem (e0:=FO.leaf) (e2:=FO.leaf) (Run.var rfl) hp

theorem rpu14CertAll_run (pred : Rpu14CertPred) : ∀ (x parameter : Tree) (a : Bool),
    Run (rpu14CertProg pred) [fork (fork x parameter) (rptB a)]
      (rptFoldBody 17 16 16 16 .keep .keep .keep)
      (rptB (a && rpu14CertAllValue pred parameter x))
  | leaf,parameter,a => by
    have hs := rpu14CertHandler_run pred (fork leaf parameter) a
    repeat rpt_step
  | stem u,parameter,a => by
    have hu := rpu14CertAll_run pred u parameter a
    have hs := rpu14CertHandler_run pred (fork (stem u) parameter)
      (a && rpu14CertAllValue pred parameter u)
    have he : Run (rpu14CertProg pred) [fork (fork (stem u) parameter) (rptB a)]
        (rptFoldBody 17 16 16 16 .keep .keep .keep)
        (rptB ((a && rpu14CertAllValue pred parameter u) && pred.value (fork (stem u) parameter))) := by
      repeat rpt_step
    simpa only [rpu14CertAllValue,Bool.and_assoc] using he
  | fork u v,parameter,a => by
    have hu := rpu14CertAll_run pred u parameter a
    have hv := rpu14CertAll_run pred v parameter (a && rpu14CertAllValue pred parameter u)
    have hs := rpu14CertHandler_run pred (fork (fork u v) parameter)
      ((a && rpu14CertAllValue pred parameter u) && rpu14CertAllValue pred parameter v)
    have he : Run (rpu14CertProg pred) [fork (fork (fork u v) parameter) (rptB a)]
        (rptFoldBody 17 16 16 16 .keep .keep .keep)
        (rptB (((a && rpu14CertAllValue pred parameter u) && rpu14CertAllValue pred parameter v) &&
          pred.value (fork (fork u v) parameter))) := by
      repeat rpt_step
    simpa only [rpu14CertAllValue,Bool.and_assoc] using he

theorem rpu14CertAll_entry (pred : Rpu14CertPred) (tree s : Tree) :
    Run (rpu14CertProg pred) [fork tree s] ((RptDef.plain rpu14CertEntryFO).body 18)
      (rptB (rpu14CertAllValue pred tree tree)) := by
  have h := rpu14CertAll_run pred tree tree true
  simp only [Bool.true_and] at h
  repeat rpt_step

end Tree
end TreeCalculus

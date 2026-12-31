/-
# Total behavior of the fixed certificate-field decoder

**`rpu14Decode_total_run`** identifies the exact result of the actual checked
field decoder on every word, including malformed words and stacks.
**`rpu14DecodeValue_field`** recovers every canonical escaped field exactly.
No host decoding result is trusted by the executable program.

Not proved here. This total decoder is a component of the local certificate
validator; it does not itself validate the source resource derivation.
-/
import TreeCalculus.ReflPolyUniformCertDecodeProg

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def rpu14DecodeFinish : Tree → Tree
  | fork leaf (fork leaf (fork t leaf)) => t
  | _ => leaf

def rpu14DecodeValue (word : Tree) : Tree :=
  rpu14DecodeFinish (rpu14WordIter (rpu14WordCount word)
    (rpu14WordWork word (rpu14DecodeReady leaf)))

theorem rpu14DecodeValue_field (t : Tree) : rpu14DecodeValue (rpu14FieldCode t)=t := by
  unfold rpu14DecodeValue
  rw [rpu14WordDecode_tree]
  rfl

theorem rpu14Decode_total_run (word s : Tree) :
    Run rpu14DecodeProg [fork word s] ((RptDef.plain rpu14DecodeOutFO).body 5)
      (rpu14DecodeValue word) := by
  have hf := rpu14DecodeFold_run word leaf
    (rpu14WordWork word (rpu14DecodeReady leaf))
  unfold rpu14DecodeValue
  generalize hc : rpu14WordIter (rpu14WordCount word)
    (rpu14WordWork word (rpu14DecodeReady leaf))=c at hf ⊢
  apply Run.caseFork (.var rfl)
  cases c with
  | leaf =>
    exact .caseLeaf (.call (.fork (.fork (.var rfl) .leaf)
      (.fork (.var rfl) (.fork .leaf .leaf))) rfl hf) .leaf
  | stem c =>
    exact .caseStem (.call (.fork (.fork (.var rfl) .leaf)
      (.fork (.var rfl) (.fork .leaf .leaf))) rfl hf) .leaf
  | fork w cfg =>
    apply Run.caseFork
      (.call (.fork (.fork (.var rfl) .leaf) (.fork (.var rfl) (.fork .leaf .leaf))) rfl hf)
    cases w with
    | stem w => repeat rpt_step
    | fork a b => repeat rpt_step
    | leaf =>
      cases cfg with
      | leaf => repeat rpt_step
      | stem cfg => repeat rpt_step
      | fork phase stk =>
        cases phase with
        | stem phase => repeat rpt_step
        | fork a b => repeat rpt_step
        | leaf =>
          cases stk with
          | leaf => repeat rpt_step
          | stem stk => repeat rpt_step
          | fork t rest => cases rest <;> repeat rpt_step

theorem rpu14Decode_total_eval (word s : Tree) :
    Eval rpu14DecodeTree (fork word s) (rpu14DecodeValue word) :=
  (rpt_eval_iff rpu14Decode_checked
    (show rpu14DecodeDefs[5]?=some (.plain rpu14DecodeOutFO) from rfl) _ _).1
    (rpu14Decode_total_run word s)

end Tree
end TreeCalculus

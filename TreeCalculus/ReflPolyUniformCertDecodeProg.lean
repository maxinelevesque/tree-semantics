/-
# The escaped-field decoder as a checked fixed tree

**`rpu14Decode_checked`** accepts the finite token/stack machine and its
structural clock. **`rpu14Decode_eval`** decodes every escaped tree field to
the literal original tree by the actual compiled entry. The full word,
stack, generated constructors and output inspection belong to this program.
**`rpu14Decode_cost`** derives a uniform linear bound for actual compiled
tree rule steps, including all input decoding and output construction.

Not proved here. The full proof-carrying descriptor validator and its
composition with the all-rule interpreter remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertDecode

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
def rpu14DecodeFalseFO : FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) (.fork .leaf (.fork .leaf (.var 0))) (.case (.var 0) (.case (.var 1) .leaf .leaf (.fork .leaf (.fork (.stem (.var 1)) (.var 0)))) .leaf .leaf) .leaf))

def rpu14DecodeTrueFO : FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) (.fork (.stem .leaf) (.var 0)) (.case (.var 0) (.case (.var 1) .leaf .leaf (.case (.var 0) .leaf .leaf (.fork .leaf (.fork (.fork (.var 1) (.var 3)) (.var 0))))) .leaf .leaf) .leaf))

def rpu14DecodeStepFO : FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 1) (.fork .leaf (.var 0)) (.fork (.var 0) (.call 0 (.fork .leaf (.var 1)))) (.case (.var 1) (.fork (.var 0) (.call 1 (.fork .leaf (.var 2)))) .leaf .leaf)))

def rpu14DecodeOutFO : FO :=
  (.case (.call 4 (.fork (.fork (.var 1) .leaf) (.fork (.var 1) (.fork .leaf .leaf)))) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 1) (.case (.var 0) .leaf .leaf (.case (.var 0) (.var 1) .leaf .leaf)) .leaf .leaf)) .leaf .leaf))

def rpu14DecodeDefs : List RptDef :=
  [.plain rpu14DecodeFalseFO,.plain rpu14DecodeTrueFO,.plain rpu14DecodeStepFO,
    .plain (.var 0),.fold 3 2 2 .keep .keep .keep,.plain rpu14DecodeOutFO]

def rpu14DecodeProg : List FO := rptProg rpu14DecodeDefs
def rpu14DecodeSigs : List RptSig := (rptCheck rpu14DecodeDefs).getD []

theorem rpu14Decode_checked : rptCheck rpu14DecodeDefs=some rpu14DecodeSigs := by decide +kernel

def rpu14DecodeTree : Tree := fxEntry rpu14DecodeProg 5

theorem rpu14DecodeFalse_run (n c : Tree) :
    Run rpu14DecodeProg [fork n c] ((RptDef.plain rpu14DecodeFalseFO).body 0)
      (rpu14DecodeToken false c) := by
  cases c with
  | leaf => repeat rpt_step
  | stem c => repeat rpt_step
  | fork phase stk =>
    cases phase with
    | leaf => repeat rpt_step
    | fork a b => repeat rpt_step
    | stem tag =>
      cases tag with
      | leaf => cases stk <;> repeat rpt_step
      | stem tag => repeat rpt_step
      | fork a b => repeat rpt_step

theorem rpu14DecodeTrue_run (n c : Tree) :
    Run rpu14DecodeProg [fork n c] ((RptDef.plain rpu14DecodeTrueFO).body 1)
      (rpu14DecodeToken true c) := by
  cases c with
  | leaf => repeat rpt_step
  | stem c => repeat rpt_step
  | fork phase stk =>
    cases phase with
    | leaf => repeat rpt_step
    | fork a b => repeat rpt_step
    | stem tag =>
      cases tag with
      | leaf =>
        cases stk with
        | leaf => repeat rpt_step
        | stem stk => repeat rpt_step
        | fork u rest => cases rest <;> repeat rpt_step
      | stem tag => repeat rpt_step
      | fork a b => repeat rpt_step

theorem rpu14DecodeStep_run (n c : Tree) :
    Run rpu14DecodeProg [fork n c] ((RptDef.plain rpu14DecodeStepFO).body 2) (rpu14WordStep c) := by
  cases c with
  | leaf => repeat rpt_step
  | stem c => repeat rpt_step
  | fork word cfg =>
    cases word with
    | leaf => repeat rpt_step
    | stem rest =>
      have hf := rpu14DecodeFalse_run leaf cfg
      repeat rpt_step
    | fork tag rest =>
      cases tag with
      | leaf =>
        have ht := rpu14DecodeTrue_run leaf cfg
        repeat rpt_step
      | stem tag => repeat rpt_step
      | fork a b => repeat rpt_step

theorem rpu14DecodeFold_run : ∀ (x p c : Tree),
    Run rpu14DecodeProg [fork (fork x p) c] (rptFoldBody 4 3 2 2 .keep .keep .keep)
      (rpu14WordIter (rpu14WordCount x) c)
  | leaf,p,c => by
    have hid : Run rpu14DecodeProg [fork (fork leaf p) c] ((RptDef.plain (.var 0)).body 3) c := by repeat rpt_step
    repeat rpt_step
  | stem t,p,c => by
    have ih := rpu14DecodeFold_run t p c
    have hs := rpu14DecodeStep_run (fork (stem t) p) (rpu14WordIter (rpu14WordCount t) c)
    repeat rpt_step
  | fork u v,p,c => by
    have hu := rpu14DecodeFold_run u p c
    have hv := rpu14DecodeFold_run v p (rpu14WordIter (rpu14WordCount u) c)
    have hs := rpu14DecodeStep_run (fork (fork u v) p)
      (rpu14WordIter (rpu14WordCount v) (rpu14WordIter (rpu14WordCount u) c))
    have he : Run rpu14DecodeProg [fork (fork (fork u v) p) c]
        (rptFoldBody 4 3 2 2 .keep .keep .keep)
        (rpu14WordStep (rpu14WordIter (rpu14WordCount v) (rpu14WordIter (rpu14WordCount u) c))) := by
      repeat rpt_step
    simpa only [rpu14WordCount,rpu14WordIter,rpu14WordIter_add] using he

theorem rpu14DecodeOut_run (t s : Tree) :
    Run rpu14DecodeProg [fork (rpu14FieldCode t) s]
      ((RptDef.plain rpu14DecodeOutFO).body 5) t := by
  have hf := rpu14DecodeFold_run (rpu14FieldCode t) leaf
    (rpu14WordWork (rpu14FieldCode t) (rpu14DecodeReady leaf))
  rw [rpu14WordDecode_tree] at hf
  apply Run.caseFork (.var rfl)
  apply Run.caseFork
    (.call (.fork (.fork (.var rfl) .leaf) (.fork (.var rfl) (.fork .leaf .leaf))) rfl hf)
  repeat rpt_step

theorem rpu14Decode_eval (t s : Tree) : Eval rpu14DecodeTree (fork (rpu14FieldCode t) s) t := by
  apply (rpt_eval_iff rpu14Decode_checked
    (show rpu14DecodeDefs[5]?=some (.plain rpu14DecodeOutFO) from rfl) _ _).1
  exact rpu14DecodeOut_run t s

def rpu14DecodeSig : RptSig := (rpu14DecodeSigs[5]?).getD ⟨.c 0,.c 0,0⟩

theorem rpu14Decode_signature : rpu14DecodeSigs[5]?=some rpu14DecodeSig ∧
    rpu14DecodeSig.st.deg=1 ∧ rpu14DecodeSig.sz.deg=1 ∧ rpu14DecodeSig.c=0 := by decide +kernel

def rpu14DecodeCost : Nat := 4*(rptW rpu14DecodeProg*rpu14DecodeSig.st.coef)

theorem rpu14Decode_cost (t s : Tree) : ∃ m,
    EvalC rpu14DecodeTree (fork (rpu14FieldCode t) s) t m ∧
      m≤rpu14DecodeCost*(t.size+1)+18 := by
  obtain ⟨r,m,he,hm⟩ := rpt_poly_deg rpu14Decode_checked rpu14Decode_signature.1 (rpu14FieldCode t) s
  rw [rpu14Decode_signature.2.1,Nat.pow_one] at hm
  have er := Eval.det he.eval (rpu14Decode_eval t s)
  subst r
  have hs := rpu14Field_word_size t
  have hsize : (rpu14FieldCode t).size+1≤4*(t.size+1) := by omega
  have hbound := Nat.mul_le_mul_left (rptW rpu14DecodeProg*rpu14DecodeSig.st.coef) hsize
  refine ⟨m,he,?_⟩
  calc
    m≤(rptW rpu14DecodeProg*rpu14DecodeSig.st.coef)*((rpu14FieldCode t).size+1)+18 := hm
    _ ≤(rptW rpu14DecodeProg*rpu14DecodeSig.st.coef)*(4*(t.size+1))+18 := Nat.add_le_add_right hbound _
    _ = rpu14DecodeCost*(t.size+1)+18 := by unfold rpu14DecodeCost;ac_rfl

end Tree
end TreeCalculus

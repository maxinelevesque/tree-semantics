/-
# Executable finite constraints for resource certificates

**`rpu14CertTerm_run`** compiles literal construction, projection and escaped
field decoding into actual first-order calls. **`rpu14CertPred_run`** compiles
finite equality/Boolean constraints and proves their result on every input,
including malformed data. The equality and decoder interfaces are source
executions of fixed components, not host decision procedures passed at run time.

Not proved here. The resource derivation's finite rule set, its canonical
certificate generator and the assembled validator's accepted signature are
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertDecodeTotal
import TreeCalculus.ReflPolyUniformRelocate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

inductive Rpu14CertTerm where
  | input : Rpu14CertTerm
  | literal : Tree → Rpu14CertTerm
  | stem : Rpu14CertTerm → Rpu14CertTerm
  | fork : Rpu14CertTerm → Rpu14CertTerm → Rpu14CertTerm
  | proj : RptMode → Rpu14CertTerm → Rpu14CertTerm
  | decode : Rpu14CertTerm → Rpu14CertTerm

def rpu14LiteralFO : Tree → FO
  | leaf => .leaf
  | stem t => .stem (rpu14LiteralFO t)
  | fork u v => .fork (rpu14LiteralFO u) (rpu14LiteralFO v)

theorem rpu14Literal_run (P : List FO) (env : List Tree) (t : Tree) :
    Run P env (rpu14LiteralFO t) t := by
  induction t with
  | leaf => exact .leaf
  | stem t ih => exact .stem ih
  | fork u v ihu ihv => exact .fork ihu ihv

def Rpu14CertTerm.value (n : Tree) : Rpu14CertTerm → Tree
  | .input => n
  | .literal t => t
  | .stem t => Tree.stem (t.value n)
  | .fork a b => Tree.fork (a.value n) (b.value n)
  | .proj m e => rptProj m (e.value n)
  | .decode e => rpu14DecodeValue (e.value n)

def Rpu14CertTerm.code (decodeIndex i : Nat) : Rpu14CertTerm → FO
  | .input => .var i
  | .literal t => rpu14LiteralFO t
  | .stem t => .stem (t.code decodeIndex i)
  | .fork a b => .fork (a.code decodeIndex i) (b.code decodeIndex i)
  | .proj m e => rptDesc m (e.code decodeIndex i)
  | .decode e => .call decodeIndex (.fork (e.code decodeIndex i) .leaf)

theorem rpu14Proj_run {P env e t} (h : Run P env e t) (m : RptMode) :
    Run P env (rptDesc m e) (rptProj m t) := by
  cases m with
  | keep => exact h
  | fst => cases t with
    | leaf => exact .caseLeaf h .leaf
    | stem t => exact .caseStem h (.var rfl)
    | fork a b => exact .caseFork h (.var rfl)
  | snd => cases t with
    | leaf => exact .caseLeaf h .leaf
    | stem t => exact .caseStem h (.var rfl)
    | fork a b => exact .caseFork h (.var rfl)

theorem rpu14CertTerm_run {P : List FO} {decodeIndex : Nat} {decodeBody : FO}
    (hd : P[decodeIndex]?=some decodeBody)
    (hdec : ∀ word, Run P [fork word leaf] decodeBody (rpu14DecodeValue word))
    (e : Rpu14CertTerm) : ∀ {env i n}, env[i]?=some n →
      Run P env (e.code decodeIndex i) (e.value n) := by
  induction e with
  | input => intro env i n hv;exact .var hv
  | literal t => intro env i n hv;exact rpu14Literal_run P env t
  | stem e ih => intro env i n hv;exact .stem (ih hv)
  | fork a b iha ihb => intro env i n hv;exact .fork (iha hv) (ihb hv)
  | proj m e ih => intro env i n hv;exact rpu14Proj_run (ih hv) m
  | decode e ih => intro env i n hv;exact .call (.fork (ih hv) .leaf) hd (hdec _)

inductive Rpu14CertPred where
  | equal : Rpu14CertTerm → Rpu14CertTerm → Rpu14CertPred
  | conj : Rpu14CertPred → Rpu14CertPred → Rpu14CertPred
  | disj : Rpu14CertPred → Rpu14CertPred → Rpu14CertPred
  | neg : Rpu14CertPred → Rpu14CertPred

def Rpu14CertPred.value (n : Tree) : Rpu14CertPred → Bool
  | .equal a b => decide (a.value n=b.value n)
  | .conj p q => p.value n && q.value n
  | .disj p q => p.value n || q.value n
  | .neg p => !(p.value n)

def Rpu14CertPred.code (eqIndex decodeIndex i : Nat) : Rpu14CertPred → FO
  | .equal a b => .call eqIndex (.fork (.fork (a.code decodeIndex i) (b.code decodeIndex i)) .leaf)
  | .conj p q => .case (p.code eqIndex decodeIndex i) .leaf (q.code eqIndex decodeIndex (i+1)) .leaf
  | .disj p q => .case (p.code eqIndex decodeIndex i) (q.code eqIndex decodeIndex i) (.stem .leaf) .leaf
  | .neg p => .case (p.code eqIndex decodeIndex i) (.stem .leaf) .leaf .leaf

theorem rpu14CertPred_run {P : List FO} {eqIndex decodeIndex : Nat} {eqBody decodeBody : FO}
    (he : P[eqIndex]?=some eqBody) (hd : P[decodeIndex]?=some decodeBody)
    (heq : ∀ x y, Run P [fork (fork x y) leaf] eqBody (rptB (decide (x=y))))
    (hdec : ∀ word, Run P [fork word leaf] decodeBody (rpu14DecodeValue word))
    (p : Rpu14CertPred) : ∀ {env i n}, env[i]?=some n →
      Run P env (p.code eqIndex decodeIndex i) (rptB (p.value n)) := by
  induction p with
  | equal a b =>
    intro env i n hv
    exact .call (.fork (.fork (rpu14CertTerm_run hd hdec a hv)
      (rpu14CertTerm_run hd hdec b hv)) .leaf) he (heq _ _)
  | conj p q ihp ihq =>
    intro env i n hv
    have hp := ihp hv
    cases hb : p.value n with
    | false =>
      simp only [hb,rptB] at hp
      simpa only [Rpu14CertPred.code,Rpu14CertPred.value,hb,Bool.false_and,rptB,Bool.false_eq_true,ite_false,ite_true]
        using Run.caseLeaf (e1:=q.code eqIndex decodeIndex (i+1)) (e2:=FO.leaf) hp Run.leaf
    | true =>
      simp only [hb,rptB] at hp
      have hq := ihq (env:=leaf::env) (i:=i+1) (by simpa using hv)
      simpa only [Rpu14CertPred.code,Rpu14CertPred.value,hb,Bool.true_and]
        using Run.caseStem (e0:=FO.leaf) (e2:=FO.leaf) hp hq
  | disj p q ihp ihq =>
    intro env i n hv
    have hp := ihp hv
    cases hb : p.value n with
    | false =>
      simp only [hb,rptB] at hp
      simpa only [Rpu14CertPred.code,Rpu14CertPred.value,hb,Bool.false_or]
        using Run.caseLeaf (e1:=FO.stem FO.leaf) (e2:=FO.leaf) hp (ihq hv)
    | true =>
      simp only [hb,rptB] at hp
      simpa only [Rpu14CertPred.code,Rpu14CertPred.value,hb,Bool.true_or,rptB,Bool.false_eq_true,ite_false,ite_true]
        using Run.caseStem (e0:=q.code eqIndex decodeIndex i) (e2:=FO.leaf) hp (Run.stem Run.leaf)
  | neg p ih =>
    intro env i n hv
    have hp := ih hv
    cases hb : p.value n with
    | false =>
      simp only [hb,rptB] at hp
      simpa only [Rpu14CertPred.code,Rpu14CertPred.value,hb,Bool.not_false,rptB,Bool.false_eq_true,ite_false,ite_true]
        using Run.caseLeaf (e1:=FO.leaf) (e2:=FO.leaf) hp (Run.stem Run.leaf)
    | true =>
      simp only [hb,rptB] at hp
      simpa only [Rpu14CertPred.code,Rpu14CertPred.value,hb,Bool.not_true,rptB,Bool.false_eq_true,ite_false,ite_true]
        using Run.caseStem (e0:=FO.stem FO.leaf) (e2:=FO.leaf) hp Run.leaf

end Tree
end TreeCalculus

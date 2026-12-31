/-
# N3: an input-derived installer for presentation updates

`GatDescentPushController` baked its source and target states into the
program (`n3pController P Q F ds S0 S1` compares the state against a constant
`S0` and returns a constant `S1`). This file replaces those constants with an
executed first-order program that derives the next state from the state and
request it is given.

**State schema** (`n3pIState`): a five-field tree

  `fork code (fork (gtPres P) (fork allowance (fork (gtJ J) (gtDeriv d))))`

with the stored code, the encoded presentation, the allowance, and one piece
of evidence: an encoded judgement and derivation in that presentation. The
evidence is part of the schema. It is not in Controller2's evidence-free
triple.

**Request schema** (`n3pIReq`): `fork (gtPres Q) (fork (guMorph F) (gtDerivs ds))`.

**Installer** (`n3pInstF`, compiled `n3pInstT`, appended to `guProg`). It
reads P, the allowance, the code, J and d from the actual state, and Q, F and
ds from the actual request. It then:
1. refuses a zero allowance (`leaf`), or a fork allowance, and otherwise takes
   the predecessor `a` of a `stem a` allowance;
2. runs the source checker `check P J d`;
3. runs `gmCheck P Q F ds`;
4. runs `gmRegular P ds`;
5. runs the translations `gmJ F J` and `gmD P Q F ds J d`;
6. runs the target checker `check Q (gmJ F J) (gmD …)`.

It returns `fork tt (n3pIState code Q a (gmJ F J) (gmD …))` on success. On
any failed check or malformed layout it returns `fork ff s`, where `s` is the
whole input state (or the whole input, if that is not a pair).

**Numeral scope.** The installer decrements any `stem a` allowance to `a`. It
does not check that `a` is a canonical numeral `Tree.num t`; theorems about
counts are stated for canonical numerals. A malformed allowance below the
top constructor is not rejected.

**Use** (`n3pUseF`, compiled `n3pUseT`). On `fork state payload` it reads the
presentation from the state and runs the original checker `gtChkF` on
`fork (gtPres P) payload`. On a proof pair `(J, d)` this answers
`gtBool (check P J d)`.

**Dispatch and trust domain.** `n3pIDisp` applies the code stored in the
state to `fork state payload`. The installer copies the code through without
inspecting it. `n3pIDisp_exec` transfers any execution of the stored code
(an arbitrary tree) exactly, with 13 extra steps. It makes no termination or
answer claim for arbitrary code. Outcome claims below hold only on the
domain `code = n3pUseT`: a fixed compiled generic use program, copied
through unchanged, whose application reads the newly installed P (and the
later payload). This installs target data. It does **not** generate new code:
no presentation-specific code tree is produced. Fresh presentation-specific
code production remains a residual.

**Costs.** `n3pInst_trace` is an exact recurrence for the success path on the
same program and input:
`weight = 8677 + w_src + w_morph + w_reg + w_J + w_D + w_tgt`,
with EvalC count `weight + 18`. The component weights are those of the actual
component runs. Concrete component weights for the two-step chain are
computed by `Tree.gcFOW` on `guProg` (kernel evaluation), not quoted.
`n3pUse_trace` gives `1629 + w_chk` for the use. Flow and chain counts add 47
combinator steps. Host-side work (`n3pOblD`, search for `ds`) is unpriced.
EvalC counts are tree-calculus steps. They are not FO weights, rule counts,
serialized sizes or physical costs.

**Not claimed.** No authentication, no global ledger, no replay protection
beyond the allowance carried in a state copy: an old state copy still
replays. Every refusal theorem is about an actual run. Malformed-input
coverage is limited to the listed layout cases. There is no closed bound in
input size.

Status: source draft, not compiled.
-/
import TreeCalculus.GatDescentPushCost

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Schemas -/

/-- The installed state: stored code, presentation, allowance, evidence. -/
def n3pIState (code : Tree) (P : Pres) (al : Tree) (J : Judgement) (d : Deriv) : Tree :=
  .fork code (.fork (gtPres P) (.fork al (.fork (gtJ J) (gtDeriv d))))

/-- The migration request: target presentation, morphism, obligation derivations. -/
def n3pIReq (Q : Pres) (F : GmMorph) (ds : List Deriv) : Tree :=
  .fork (gtPres Q) (.fork (guMorph F) (gtDerivs ds))

/-! ## The installer and use programs -/

/-- Refusal: verdict `ff` and the variable holding the whole input state. -/
def n3pIRef (i : Nat) : Tree.FO := .fork .leaf (.var i)

/-- The installer body. Environment layout (innermost first) after the seven
destructuring cases: `[dst, Fm, q2, Qt, dt, Jt, r3, al, r2, Pt, r1, code, q, s, x]`.
Each successful `case` on a checker answer `tt = stem leaf` pushes one `leaf`. -/
def n3pInstF : Tree.FO :=
  .case (.var 0) (n3pIRef 0) (n3pIRef 1)                    -- x = fork s q
  (.case (.var 1) (n3pIRef 1) (n3pIRef 2)                   -- s = fork code r1
  (.case (.var 0) (n3pIRef 3) (n3pIRef 4)                   -- r1 = fork Pt r2
  (.case (.var 0) (n3pIRef 5) (n3pIRef 6)                   -- r2 = fork al r3
  (.case (.var 0) (n3pIRef 7) (n3pIRef 8)                   -- r3 = fork Jt dt
  (.case (.var 8) (n3pIRef 9) (n3pIRef 10)                  -- q = fork Qt q2
  (.case (.var 0) (n3pIRef 11) (n3pIRef 12)                 -- q2 = fork Fm dst
  (.case (.var 7) (n3pIRef 13)                              -- allowance: zero refused
    (.case (.call 5 (.fork (.var 10) (.fork (.var 6) (.var 5))))          -- check P J d
      (n3pIRef 14)
      (.case (.call 45 (.fork (.var 11) (.fork (.var 5) (.fork (.var 3) (.var 2)))))  -- gmCheck
        (n3pIRef 15)
        (.case (.call 47 (.fork (.var 12) (.var 3)))                     -- gmRegular
          (n3pIRef 16)
          (.case (.fork (.call 41 (.fork (.var 5) (.var 9)))               -- gmJ F J
                   (.call 75 (.fork (.fork (.var 13) (.fork (.var 7) (.fork (.var 5) (.var 4))))
                                    (.fork (.var 9) (.var 8)))))           -- gmD P Q F ds J d
            (n3pIRef 17) (n3pIRef 18)
            (.case (.call 5 (.fork (.var 9) (.fork (.var 1) (.var 0))))     -- target check
              (n3pIRef 19)
              (.fork (.stem .leaf)
                (.fork (.var 18) (.fork (.var 10) (.fork (.var 6) (.fork (.var 2) (.var 1))))))
              (n3pIRef 21)))
          (n3pIRef 18))
        (n3pIRef 17))
      (n3pIRef 16))
    (n3pIRef 15))))))))

/-- The generic use body: presentation from the state, original checker on the payload. -/
def n3pUseF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.call 5 (.fork (.var 1) (.var 4)))))

def n3pIProg : List Tree.FO := guProg ++ [n3pInstF, n3pUseF]

def n3pInstT : Tree := Tree.fxEntry n3pIProg guProg.length
def n3pUseT : Tree := Tree.fxEntry n3pIProg (guProg.length + 1)

theorem n3pInst_index : n3pIProg[guProg.length]? = some n3pInstF := by
  unfold n3pIProg
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem n3pUse_index : n3pIProg[guProg.length + 1]? = some n3pUseF := by
  unfold n3pIProg
  rw [List.getElem?_append_right (by omega)]
  simp

/-! ## Lifting `guProg` runs and weighted traces -/

theorem n3pILift {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run guProg env e r) :
    Tree.Run n3pIProg env e r := by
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
    unfold n3pIProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

/-- Call weights depend on the function index only, so lifting keeps weights. -/
theorem n3pIGcLift {env : List Tree} {e : Tree.FO} {r : Tree} {k n : Nat}
    (h : Tree.gcRunC guProg env e r k n) : Tree.gcRunC n3pIProg env e r k n := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.gcRunC.call ia _ ib
    unfold n3pIProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem n3pIgcW {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree} {k n m : Nat}
    (h : Tree.gcRunC P env e r k n) (hn : n = m) : Tree.gcRunC P env e r k m := hn ▸ h

/-! ## Success, derived from the actual state and request -/

/-- The success run, given the four checker verdicts. The target verdict is
an input here; `n3pInst_ok` derives it from `gmD_ok`. -/
theorem n3pInst_core (code a : Tree) {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    {J : Judgement} {d : Deriv} (hc : check P J d = true) (hF : gmCheck P Q F ds = true)
    (hR : gmRegular P ds = true) (hT : check Q (gmJ F J) (gmD P Q F ds J d) = true) :
    Tree.Run n3pIProg [.fork (n3pIState code P (.stem a) J d) (n3pIReq Q F ds)] n3pInstF
      (.fork (gtBool true) (n3pIState code Q a (gmJ F J) (gmD P Q F ds J d))) := by
  have hs := n3pILift (guChk_run P J d)
  rw [hc] at hs
  have hm := n3pILift (guCheck_run P Q F ds)
  rw [hF] at hm
  have hr := n3pILift (guReg_run P ds)
  rw [hR] at hr
  have hj := n3pILift (guJ_run F J)
  have hd := n3pILift (guD_run P Q F ds d J)
  have ht := n3pILift (guChk_run Q (gmJ F J) (gmD P Q F ds J d))
  rw [hT] at ht
  unfold n3pInstF n3pIRef n3pIState n3pIReq
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))))
    rfl hm) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))
    rfl hr) ?_
  refine Tree.Run.caseFork (Tree.Run.fork
    (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hj)
    (Tree.Run.call (Tree.Run.fork
      (Tree.Run.fork (Tree.Run.var rfl)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))))
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hd)) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ht) ?_
  exact Tree.Run.fork (Tree.Run.stem Tree.Run.leaf)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl)
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)))))

/-- **Input-derived installation.** Along a checked, regular morphism between
scoped presentations, with a source-accepted evidence pair whose judgement
satisfies `gmArgsOK`, the executed installer returns the target presentation,
the translated evidence, the predecessor allowance and the same stored code.
The target verdict is derived by `gmD_ok`; it is not assumed. -/
theorem n3pInst_ok (code a : Tree) {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    {J : Judgement} {d : Deriv} (hP : P.scoped = true) (hQ : Q.scoped = true)
    (hc : check P J d = true) (hF : gmCheck P Q F ds = true) (hR : gmRegular P ds = true)
    (hJ : gmArgsOK J) :
    Tree.Run n3pIProg [.fork (n3pIState code P (.stem a) J d) (n3pIReq Q F ds)] n3pInstF
      (.fork (gtBool true) (n3pIState code Q a (gmJ F J) (gmD P Q F ds J d))) :=
  n3pInst_core code a hc hF hR (gmD_ok hP hQ hF hR d hc hJ)

/-- With a canonical numeral allowance `t + 1`, the returned allowance is `t`. -/
theorem n3pInst_ok_num (code : Tree) (t : Nat) {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    {J : Judgement} {d : Deriv} (hP : P.scoped = true) (hQ : Q.scoped = true)
    (hc : check P J d = true) (hF : gmCheck P Q F ds = true) (hR : gmRegular P ds = true)
    (hJ : gmArgsOK J) :
    Tree.Run n3pIProg [.fork (n3pIState code P (Tree.num (t + 1)) J d) (n3pIReq Q F ds)] n3pInstF
      (.fork (gtBool true) (n3pIState code Q (Tree.num t) (gmJ F J) (gmD P Q F ds J d))) :=
  n3pInst_ok code (Tree.num t) hP hQ hc hF hR hJ

/-! ## Refusals: the whole input state is returned -/

/-- Zero allowance, for arbitrary trees in every other field. -/
theorem n3pInst_zero (code Pt Jt dt Qt Fm dst : Tree) :
    Tree.Run n3pIProg
      [.fork (.fork code (.fork Pt (.fork .leaf (.fork Jt dt)))) (.fork Qt (.fork Fm dst))]
      n3pInstF (.fork (gtBool false) (.fork code (.fork Pt (.fork .leaf (.fork Jt dt))))) := by
  unfold n3pInstF n3pIRef
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-- A fork in the allowance position is refused. -/
theorem n3pInst_allowFork (code Pt u v Jt dt Qt Fm dst : Tree) :
    Tree.Run n3pIProg
      [.fork (.fork code (.fork Pt (.fork (.fork u v) (.fork Jt dt)))) (.fork Qt (.fork Fm dst))]
      n3pInstF
      (.fork (gtBool false) (.fork code (.fork Pt (.fork (.fork u v) (.fork Jt dt))))) := by
  unfold n3pInstF n3pIRef
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-- Source certificate rejected. -/
theorem n3pInst_badSource (code a : Tree) {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    {J : Judgement} {d : Deriv} (hc : check P J d = false) :
    Tree.Run n3pIProg [.fork (n3pIState code P (.stem a) J d) (n3pIReq Q F ds)] n3pInstF
      (.fork (gtBool false) (n3pIState code P (.stem a) J d)) := by
  have hs := n3pILift (guChk_run P J d)
  rw [hc] at hs
  unfold n3pInstF n3pIRef n3pIState n3pIReq
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
  refine Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-- Morphism check fails (for instance a missing or wrong law obligation). -/
theorem n3pInst_missingLaw (code a : Tree) {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    {J : Judgement} {d : Deriv} (hc : check P J d = true) (hF : gmCheck P Q F ds = false) :
    Tree.Run n3pIProg [.fork (n3pIState code P (.stem a) J d) (n3pIReq Q F ds)] n3pInstF
      (.fork (gtBool false) (n3pIState code P (.stem a) J d)) := by
  have hs := n3pILift (guChk_run P J d)
  rw [hc] at hs
  have hm := n3pILift (guCheck_run P Q F ds)
  rw [hF] at hm
  unfold n3pInstF n3pIRef n3pIState n3pIReq
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) ?_
  refine Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))))
    rfl hm) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-- Regularity fails. -/
theorem n3pInst_nonRegular (code a : Tree) {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    {J : Judgement} {d : Deriv} (hc : check P J d = true) (hF : gmCheck P Q F ds = true)
    (hR : gmRegular P ds = false) :
    Tree.Run n3pIProg [.fork (n3pIState code P (.stem a) J d) (n3pIReq Q F ds)] n3pInstF
      (.fork (gtBool false) (n3pIState code P (.stem a) J d)) := by
  have hs := n3pILift (guChk_run P J d)
  rw [hc] at hs
  have hm := n3pILift (guCheck_run P Q F ds)
  rw [hF] at hm
  have hr := n3pILift (guReg_run P ds)
  rw [hR] at hr
  unfold n3pInstF n3pIRef n3pIState n3pIReq
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))))
    rfl hm) ?_
  refine Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))
    rfl hr) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-- The executed target check fails. This branch is unreachable under the
hypotheses of `n3pInst_ok`, but it is executed, not assumed away. -/
theorem n3pInst_targetRefused (code a : Tree) {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    {J : Judgement} {d : Deriv} (hc : check P J d = true) (hF : gmCheck P Q F ds = true)
    (hR : gmRegular P ds = true) (hT : check Q (gmJ F J) (gmD P Q F ds J d) = false) :
    Tree.Run n3pIProg [.fork (n3pIState code P (.stem a) J d) (n3pIReq Q F ds)] n3pInstF
      (.fork (gtBool false) (n3pIState code P (.stem a) J d)) := by
  have hs := n3pILift (guChk_run P J d)
  rw [hc] at hs
  have hm := n3pILift (guCheck_run P Q F ds)
  rw [hF] at hm
  have hr := n3pILift (guReg_run P ds)
  rw [hR] at hr
  have hj := n3pILift (guJ_run F J)
  have hd := n3pILift (guD_run P Q F ds d J)
  have ht := n3pILift (guChk_run Q (gmJ F J) (gmD P Q F ds J d))
  rw [hT] at ht
  unfold n3pInstF n3pIRef n3pIState n3pIReq
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))))
    rfl hm) ?_
  refine Tree.Run.caseStem (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))
    rfl hr) ?_
  refine Tree.Run.caseFork (Tree.Run.fork
    (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hj)
    (Tree.Run.call (Tree.Run.fork
      (Tree.Run.fork (Tree.Run.var rfl)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))))
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hd)) ?_
  refine Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ht) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-! ### Layout refusals (the listed shapes only) -/

/-- The input is not a pair: it is returned whole. -/
theorem n3pInst_layout_input : Tree.Run n3pIProg [.leaf] n3pInstF (.fork (gtBool false) .leaf) := by
  unfold n3pInstF n3pIRef
  refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-- The state is a leaf. -/
theorem n3pInst_layout_state (q : Tree) :
    Tree.Run n3pIProg [.fork .leaf q] n3pInstF (.fork (gtBool false) .leaf) := by
  unfold n3pInstF n3pIRef
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-- The state's tail is a stem rather than a presentation pair. -/
theorem n3pInst_layout_tail (code u q : Tree) :
    Tree.Run n3pIProg [.fork (.fork code (.stem u)) q] n3pInstF
      (.fork (gtBool false) (.fork code (.stem u))) := by
  unfold n3pInstF n3pIRef
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-- A well-shaped state with a leaf request. -/
theorem n3pInst_layout_request (code Pt al Jt dt : Tree) :
    Tree.Run n3pIProg [.fork (.fork code (.fork Pt (.fork al (.fork Jt dt)))) .leaf] n3pInstF
      (.fork (gtBool false) (.fork code (.fork Pt (.fork al (.fork Jt dt))))) := by
  unfold n3pInstF n3pIRef
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
  exact Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)

/-! ## Use: the installed presentation, read from the state -/

theorem n3pUse_run (code rest : Tree) (P : Pres) (J : Judgement) (d : Deriv) :
    Tree.Run n3pIProg [.fork (.fork code (.fork (gtPres P) rest)) (r15NetProofPair J d)] n3pUseF
      (gtBool (check P J d)) := by
  have hc := n3pILift (guChk_run P J d)
  unfold n3pUseF r15NetProofPair
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hc

/-! ## Compiled execution: existence, exact count, uniqueness, linear bound -/

theorem n3pInstF_vars : Tree.gcVarsLe n3pCV n3pInstF = true := by decide +kernel
theorem n3pUseF_vars : Tree.gcVarsLe n3pCV n3pUseF = true := by decide +kernel

theorem n3pIProg_vars : ∀ (f : Nat) (body : Tree.FO), n3pIProg[f]? = some body →
    Tree.gcVarsLe n3pCV body = true := by
  intro f body hf
  have hm := List.mem_of_getElem? hf
  unfold n3pIProg at hm
  rcases List.mem_append.1 hm with hm | hm
  · exact List.all_eq_true.1 n3pGuProg_vars body hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact n3pInstF_vars
    · exact n3pUseF_vars

theorem n3pIProg_length : n3pIProg.length + 162 ≤ n3pCW := by
  have h := n3pGuProg_length
  unfold n3pIProg
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- **Every installer run, success or refusal, executes compiled.** The count
is exactly the run's weight plus 18, it is the only count and answer, and the
weight is linear in first-order steps. -/
theorem n3pInstT_exec {x r : Tree} (h : Tree.Run n3pIProg [x] n3pInstF r) :
    ∃ k w, Tree.gcRunC n3pIProg [x] n3pInstF r k w ∧
      Tree.EvalC n3pInstT x r (w + 18) ∧ k ≤ w ∧ w ≤ n3pCW * k ∧
      ∀ r' m, Tree.EvalC n3pInstT x r' m → r' = r ∧ m = w + 18 := by
  obtain ⟨k, w, hw⟩ := Tree.gcRunC_of_run h
  have he : Tree.EvalC n3pInstT x r (w + 18) := gcEntry_sim n3pInst_index hw
  have hb := Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    n3pIProg_length n3pIProg_vars hw n3pInstF_vars
  refine ⟨k, w, hw, he, hb.1, hb.2, ?_⟩
  intro r' m hm
  exact hm.det he

theorem n3pUseT_exec {y r : Tree} (h : Tree.Run n3pIProg [y] n3pUseF r) :
    ∃ k w, Tree.gcRunC n3pIProg [y] n3pUseF r k w ∧
      Tree.EvalC n3pUseT y r (w + 18) ∧ k ≤ w ∧ w ≤ n3pCW * k ∧
      ∀ r' m, Tree.EvalC n3pUseT y r' m → r' = r ∧ m = w + 18 := by
  obtain ⟨k, w, hw⟩ := Tree.gcRunC_of_run h
  have he : Tree.EvalC n3pUseT y r (w + 18) := gcEntry_sim n3pUse_index hw
  have hb := Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    n3pIProg_length n3pIProg_vars hw n3pUseF_vars
  refine ⟨k, w, hw, he, hb.1, hb.2, ?_⟩
  intro r' m hm
  exact hm.det he

/-- Deterministic output of the first-order installer. -/
theorem n3pInst_det {x r r' : Tree} (h : Tree.Run n3pIProg [x] n3pInstF r)
    (h' : Tree.Run n3pIProg [x] n3pInstF r') : r = r' :=
  Tree.Run.det h h'

/-! ## Exact recurrences on the same program and input -/

/-- The success-path weight: 8677 for the installer's own steps plus the
weights of the six component runs. -/
def n3pIInstW (ws wm wr wj wd wt : Nat) : Nat := 8677 + ws + wm + wr + wj + wd + wt

/-- **Exact recurrence for a successful installation.** -/
theorem n3pInst_trace (code a : Tree) (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (J : Judgement) (d : Deriv) {ks km kr kj kd kt ws wm wr wj wd wt : Nat}
    (hs : Tree.gcRunC n3pIProg [gtEnc P J d] gtChkF (gtBool true) ks ws)
    (hm : Tree.gcRunC n3pIProg [guEncM P Q F ds] guCheckF (gtBool true) km wm)
    (hr : Tree.gcRunC n3pIProg [guEncR P ds] guRegF (gtBool true) kr wr)
    (hj : Tree.gcRunC n3pIProg [guEncJ F J] guJF (gtJ (gmJ F J)) kj wj)
    (hd : Tree.gcRunC n3pIProg [guArgD P Q F ds J (gtDeriv d)] guDF
      (gtDeriv (gmD P Q F ds J d)) kd wd)
    (ht : Tree.gcRunC n3pIProg [gtEnc Q (gmJ F J) (gmD P Q F ds J d)] gtChkF
      (gtBool true) kt wt) :
    ∃ k, Tree.gcRunC n3pIProg [.fork (n3pIState code P (.stem a) J d) (n3pIReq Q F ds)]
      n3pInstF (.fork (gtBool true) (n3pIState code Q a (gmJ F J) (gmD P Q F ds J d)))
      k (n3pIInstW ws wm wr wj wd wt) := by
  unfold n3pInstF n3pIRef n3pIState n3pIReq n3pIInstW
  apply Exists.intro
  apply n3pIgcW
  · apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseStem (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseStem (Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var rfl)
      (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl))) rfl hs)
    apply Tree.gcRunC.caseStem (Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var rfl)
      (Tree.gcRunC.fork (Tree.gcRunC.var rfl)
        (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl)))) rfl hm)
    apply Tree.gcRunC.caseStem (Tree.gcRunC.call
      (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl)) rfl hr)
    apply Tree.gcRunC.caseFork (Tree.gcRunC.fork
      (Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl)) rfl hj)
      (Tree.gcRunC.call (Tree.gcRunC.fork
        (Tree.gcRunC.fork (Tree.gcRunC.var rfl)
          (Tree.gcRunC.fork (Tree.gcRunC.var rfl)
            (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl))))
        (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl))) rfl hd))
    apply Tree.gcRunC.caseStem (Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var rfl)
      (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl))) rfl ht)
    exact Tree.gcRunC.fork (Tree.gcRunC.stem Tree.gcRunC.leaf)
      (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.fork (Tree.gcRunC.var rfl)
        (Tree.gcRunC.fork (Tree.gcRunC.var rfl)
          (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl)))))
  · omega

/-- The compiled installer's exact count on a successful installation. -/
theorem n3pInst_exact (code a : Tree) (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (J : Judgement) (d : Deriv) {ks km kr kj kd kt ws wm wr wj wd wt : Nat}
    (hs : Tree.gcRunC n3pIProg [gtEnc P J d] gtChkF (gtBool true) ks ws)
    (hm : Tree.gcRunC n3pIProg [guEncM P Q F ds] guCheckF (gtBool true) km wm)
    (hr : Tree.gcRunC n3pIProg [guEncR P ds] guRegF (gtBool true) kr wr)
    (hj : Tree.gcRunC n3pIProg [guEncJ F J] guJF (gtJ (gmJ F J)) kj wj)
    (hd : Tree.gcRunC n3pIProg [guArgD P Q F ds J (gtDeriv d)] guDF
      (gtDeriv (gmD P Q F ds J d)) kd wd)
    (ht : Tree.gcRunC n3pIProg [gtEnc Q (gmJ F J) (gmD P Q F ds J d)] gtChkF
      (gtBool true) kt wt) :
    Tree.EvalC n3pInstT (.fork (n3pIState code P (.stem a) J d) (n3pIReq Q F ds))
      (.fork (gtBool true) (n3pIState code Q a (gmJ F J) (gmD P Q F ds J d)))
      (n3pIInstW ws wm wr wj wd wt + 18) := by
  obtain ⟨_, h⟩ := n3pInst_trace code a P Q F ds J d hs hm hr hj hd ht
  exact gcEntry_sim n3pInst_index h

/-- **Exact recurrence for the use.** -/
theorem n3pUse_trace (code rest : Tree) (P : Pres) (J : Judgement) (d : Deriv) {b : Bool}
    {kc wc : Nat} (hc : Tree.gcRunC n3pIProg [gtEnc P J d] gtChkF (gtBool b) kc wc) :
    ∃ k, Tree.gcRunC n3pIProg [.fork (.fork code (.fork (gtPres P) rest)) (r15NetProofPair J d)]
      n3pUseF (gtBool b) k (1629 + wc) := by
  unfold n3pUseF r15NetProofPair
  apply Exists.intro
  apply n3pIgcW
  · apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    apply Tree.gcRunC.caseFork (Tree.gcRunC.var rfl)
    exact Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var rfl) (Tree.gcRunC.var rfl)) rfl hc
  · omega

theorem n3pUse_exact (code rest : Tree) (P : Pres) (J : Judgement) (d : Deriv) {b : Bool}
    {kc wc : Nat} (hc : Tree.gcRunC n3pIProg [gtEnc P J d] gtChkF (gtBool b) kc wc) :
    Tree.EvalC n3pUseT (.fork (.fork code (.fork (gtPres P) rest)) (r15NetProofPair J d))
      (gtBool b) (1629 + wc + 18) := by
  obtain ⟨_, h⟩ := n3pUse_trace code rest P J d hc
  exact gcEntry_sim n3pUse_index h

/-! ## Dispatch through the stored code, and the install-then-use flow -/

/-- Fetch the stored code: the first field of the state, the first field of the input. -/
def n3pIFetch : Tree := gfbComp Tree.fstT Tree.fstT

/-- Apply the code stored in the state to `fork state payload`. -/
def n3pIDisp : Tree := .fork (.stem n3pIFetch) gtiI

/-- **Dispatch transfers any execution of the stored code.** No assumption is
made about the code. This is a transfer statement, not a termination claim. -/
theorem n3pIDisp_exec {code rest pay r : Tree} {n : Nat}
    (h : Tree.EvalC code (.fork (.fork code rest) pay) r n) :
    Tree.EvalC n3pIDisp (.fork (.fork code rest) pay) r (n + 13) :=
  (Tree.EvalC.s (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _)) (gtiI_run _) h).cast
    (by omega)

def n3pIPair (A B : Tree) : Tree := .fork (.stem (gfbComp .leaf A)) B

theorem n3pIPair_exec {A B x a b : Tree} {m n : Nat} (hA : Tree.EvalC A x a m)
    (hB : Tree.EvalC B x b n) : Tree.EvalC (n3pIPair A B) x (.fork a b) (m + n + 5) :=
  (Tree.EvalC.s (r15NetCompose_cost hA (Tree.EvalC.leaf a)) hB (Tree.EvalC.stem a b)).cast
    (by omega)

/-- `fork (fork s q) pay ↦` the state returned by the installer on `fork s q`. -/
def n3pIFirst : Tree := gfbComp Tree.sndT (gfbComp n3pInstT Tree.fstT)
def n3pIStage : Tree := n3pIPair n3pIFirst Tree.sndT
def n3pIAnswer : Tree := n3pIPair Tree.fstT n3pIDisp

/-- **Install, then use the returned state on a later payload.** -/
def n3pIFlow : Tree := gfbComp n3pIAnswer n3pIStage

theorem n3pIFlow_exec {s q b code rest pay r : Tree} {ni nu : Nat}
    (hi : Tree.EvalC n3pInstT (.fork s q) (.fork b (.fork code rest)) ni)
    (hu : Tree.EvalC code (.fork (.fork code rest) pay) r nu) :
    Tree.EvalC n3pIFlow (.fork (.fork s q) pay) (.fork (.fork code rest) r) (ni + nu + 47) := by
  have h1 : Tree.EvalC n3pIFirst (.fork (.fork s q) pay) (.fork code rest) (ni + 13) :=
    (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) hi) (Tree.gcSnd _ _)).cast
      (by omega)
  have h2 : Tree.EvalC n3pIStage (.fork (.fork s q) pay) (.fork (.fork code rest) pay)
      (ni + 24) :=
    (n3pIPair_exec h1 (Tree.gcSnd _ _)).cast (by omega)
  have h3 : Tree.EvalC n3pIAnswer (.fork (.fork code rest) pay) (.fork (.fork code rest) r)
      (nu + 21) :=
    (n3pIPair_exec (Tree.gcFst _ _) (n3pIDisp_exec hu)).cast (by omega)
  exact (r15NetCompose_cost h2 h3).cast (by omega)

/-- Two migrations in one program. The second consumes the state actually
returned by the first flow. Input:
`fork (fork (fork s0 req1) pay1) (fork req2 pay2)`. The first flow's answer
is computed and then dropped; the output is the second flow's. -/
def n3pIBuild : Tree :=
  n3pIPair
    (n3pIPair (gfbComp Tree.fstT (gfbComp n3pIFlow Tree.fstT)) (gfbComp Tree.fstT Tree.sndT))
    (gfbComp Tree.sndT Tree.sndT)

def n3pIChain : Tree := gfbComp n3pIFlow n3pIBuild

theorem n3pIChain_exec {i1 req2 pay2 s1 a1 out : Tree} {n1 n2 : Nat}
    (h1 : Tree.EvalC n3pIFlow i1 (.fork s1 a1) n1)
    (h2 : Tree.EvalC n3pIFlow (.fork (.fork s1 req2) pay2) out n2) :
    Tree.EvalC n3pIChain (.fork i1 (.fork req2 pay2)) out (n1 + n2 + 47) := by
  have hb1 : Tree.EvalC (gfbComp Tree.fstT (gfbComp n3pIFlow Tree.fstT))
      (.fork i1 (.fork req2 pay2)) s1 (n1 + 10) :=
    (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) h1) (Tree.gcFst _ _)).cast
      (by omega)
  have hb2 : Tree.EvalC (gfbComp Tree.fstT Tree.sndT) (.fork i1 (.fork req2 pay2)) req2 11 :=
    (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcFst _ _)).cast (by omega)
  have hb3 : Tree.EvalC (gfbComp Tree.sndT Tree.sndT) (.fork i1 (.fork req2 pay2)) pay2 14 :=
    (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)).cast (by omega)
  have hb : Tree.EvalC n3pIBuild (.fork i1 (.fork req2 pay2)) (.fork (.fork s1 req2) pay2)
      (n1 + 45) :=
    (n3pIPair_exec (n3pIPair_exec hb1 hb2) hb3).cast (by omega)
  exact (r15NetCompose_cost hb h2).cast (by omega)

/-! ## The concrete two-step chain on the controller data -/

def n3pIS0 : Tree := n3pIState n3pUseT n3pKP0 (Tree.num 2) n3pKJ0 n3pKC0
def n3pIS1 : Tree := n3pIState n3pUseT n3pKP1 (Tree.num 1) n3pKJ1 n3pKC1
def n3pIS2 : Tree := n3pIState n3pUseT n3pKP2 (Tree.num 0) n3pKJ2 n3pKC2
def n3pIR1 : Tree := n3pIReq n3pKP1 n3pKF1 n3pKD1
def n3pIR2 : Tree := n3pIReq n3pKP2 n3pKF2 n3pKD2

theorem n3pKP0_scoped : n3pKP0.scoped = true := Pres.scoped_of_WF (n3pPres_WF 1 n3pKLaws0)
theorem n3pKP1_scoped : n3pKP1.scoped = true := Pres.scoped_of_WF (n3pPres_WF 2 n3pKLaws1)
theorem n3pKP2_scoped : n3pKP2.scoped = true := Pres.scoped_of_WF (n3pPres_WF 2 n3pKLaws2)

/-- First migration: derived from the actual `S0` and `R1`. -/
theorem n3pIStep1 :
    Tree.Run n3pIProg [.fork n3pIS0 n3pIR1] n3pInstF (.fork (gtBool true) n3pIS1) :=
  n3pInst_ok n3pUseT (Tree.num 1) n3pKP0_scoped n3pKP1_scoped n3pKC0_checked n3pKF1_checked
    n3pKF1_regular trivial

/-- Second migration: consumes the state the first returned. -/
theorem n3pIStep2 :
    Tree.Run n3pIProg [.fork n3pIS1 n3pIR2] n3pInstF (.fork (gtBool true) n3pIS2) :=
  n3pInst_ok n3pUseT (Tree.num 0) n3pKP1_scoped n3pKP2_scoped n3pKC1_checked n3pKF2_checked
    n3pKF2_regular trivial

/-- A third migration from the final state is refused at zero, for any
well-shaped request, and the state is returned unchanged. -/
theorem n3pIStep3_zero (Q : Pres) (F : GmMorph) (ds : List Deriv) :
    Tree.Run n3pIProg [.fork n3pIS2 (n3pIReq Q F ds)] n3pInstF (.fork (gtBool false) n3pIS2) :=
  n3pInst_zero n3pUseT (gtPres n3pKP2) (gtJ n3pKJ2) (gtDeriv n3pKC2) (gtPres Q) (guMorph F)
    (gtDerivs ds)

theorem n3pIOld_unchecked : gmCheck n3pKP1 n3pKP1 n3pKF1 n3pKD1 = false := by decide +kernel

/-- The old request, replayed at the new state, is refused by the executed
morphism check. The state is returned unchanged. -/
theorem n3pIOld_at_S1 :
    Tree.Run n3pIProg [.fork n3pIS1 n3pIR1] n3pInstF (.fork (gtBool false) n3pIS1) :=
  n3pInst_missingLaw n3pUseT (Tree.num 0) n3pKC1_checked n3pIOld_unchecked

/-- An old state copy still replays: `S0` is a value and the installer has no
global ledger. This is `n3pIStep1` restated after the chain. It is not an
anti-replay claim. -/
theorem n3pIS0_copy_replays :
    Tree.Run n3pIProg [.fork n3pIS0 n3pIR1] n3pInstF (.fork (gtBool true) n3pIS1) := n3pIStep1

/-! ### Use: answers depend on the installed presentation -/

/-- A later task in the first target, distinct from the installed certificate:
the second law of `P1` by its own axiom. -/
def n3pITaskJ : Judgement :=
  .tmEq [r15DescSort] (n3pWord ([0] : List (Fin 2))) (n3pWord ([0, 0] : List (Fin 2))) r15DescSort

theorem n3pITask_P1 : check n3pKP1 n3pITaskJ (r15DescAxD 4) = true := by decide +kernel
theorem n3pITask_P1_wrong : check n3pKP1 n3pITaskJ (r15DescAxD 3) = false := by decide +kernel
theorem n3pITask_P2 : check n3pKP2 n3pITaskJ (r15DescAxD 4) = false := by decide +kernel
theorem n3pIKC1_P0 : check n3pKP0 n3pKJ1 n3pKC1 = false := by decide +kernel

/-- **Fixed payload, different presentation, different answer.** The same
payload `(J1, C1)` is rejected under the state `S0` and accepted under `S1`. -/
theorem n3pIUse_presentation :
    Tree.Run n3pIProg [.fork n3pIS0 (r15NetProofPair n3pKJ1 n3pKC1)] n3pUseF (gtBool false) ∧
      Tree.Run n3pIProg [.fork n3pIS1 (r15NetProofPair n3pKJ1 n3pKC1)] n3pUseF (gtBool true) := by
  have h0 := n3pUse_run n3pUseT (.fork (Tree.num 2) (.fork (gtJ n3pKJ0) (gtDeriv n3pKC0)))
    n3pKP0 n3pKJ1 n3pKC1
  have h1 := n3pUse_run n3pUseT (.fork (Tree.num 1) (.fork (gtJ n3pKJ1) (gtDeriv n3pKC1)))
    n3pKP1 n3pKJ1 n3pKC1
  rw [n3pIKC1_P0] at h0
  rw [n3pKC1_checked] at h1
  exact ⟨h0, h1⟩

/-- The later task with its tt/ff controls under `S1`, and its rejection under `S2`. -/
theorem n3pIUse_task :
    Tree.Run n3pIProg [.fork n3pIS1 (r15NetProofPair n3pITaskJ (r15DescAxD 4))] n3pUseF
        (gtBool true) ∧
      Tree.Run n3pIProg [.fork n3pIS1 (r15NetProofPair n3pITaskJ (r15DescAxD 3))] n3pUseF
        (gtBool false) ∧
      Tree.Run n3pIProg [.fork n3pIS2 (r15NetProofPair n3pITaskJ (r15DescAxD 4))] n3pUseF
        (gtBool false) := by
  have h1 := n3pUse_run n3pUseT (.fork (Tree.num 1) (.fork (gtJ n3pKJ1) (gtDeriv n3pKC1)))
    n3pKP1 n3pITaskJ (r15DescAxD 4)
  have h2 := n3pUse_run n3pUseT (.fork (Tree.num 1) (.fork (gtJ n3pKJ1) (gtDeriv n3pKC1)))
    n3pKP1 n3pITaskJ (r15DescAxD 3)
  have h3 := n3pUse_run n3pUseT (.fork (Tree.num 0) (.fork (gtJ n3pKJ2) (gtDeriv n3pKC2)))
    n3pKP2 n3pITaskJ (r15DescAxD 4)
  rw [n3pITask_P1] at h1
  rw [n3pITask_P1_wrong] at h2
  rw [n3pITask_P2] at h3
  exact ⟨h1, h2, h3⟩

/-! ### Concrete component weights (kernel-evaluated, not quoted) -/

def n3pIGc (body : Tree.FO) (a : Tree) : Option (Tree × Nat × Nat) :=
  Tree.gcFOW guProg n3pCFuel [a] body

def n3pIK (o : Option (Tree × Nat × Nat)) : Nat := match o with | some (_, k, _) => k | none => 0
def n3pIW (o : Option (Tree × Nat × Nat)) : Nat := match o with | some (_, _, w) => w | none => 0

/-- A kernel-evaluated component run, kept under its own name `o`. -/
theorem n3pIGc_trace {body : Tree.FO} {a r : Tree} {o : Option (Tree × Nat × Nat)}
    (h : o = some (r, n3pIK o, n3pIW o)) (ho : o = n3pIGc body a) :
    Tree.gcRunC n3pIProg [a] body r (n3pIK o) (n3pIW o) := by
  subst ho
  exact n3pIGcLift (Tree.gcFOW_sound _ _ _ _ _ _ _ h)

-- Step 1 components.
def n3pI1s : Option (Tree × Nat × Nat) := n3pIGc gtChkF (gtEnc n3pKP0 n3pKJ0 n3pKC0)
def n3pI1m : Option (Tree × Nat × Nat) := n3pIGc guCheckF (guEncM n3pKP0 n3pKP1 n3pKF1 n3pKD1)
def n3pI1r : Option (Tree × Nat × Nat) := n3pIGc guRegF (guEncR n3pKP0 n3pKD1)
def n3pI1j : Option (Tree × Nat × Nat) := n3pIGc guJF (guEncJ n3pKF1 n3pKJ0)
def n3pI1d : Option (Tree × Nat × Nat) :=
  n3pIGc guDF (guArgD n3pKP0 n3pKP1 n3pKF1 n3pKD1 n3pKJ0 (gtDeriv n3pKC0))
def n3pI1t : Option (Tree × Nat × Nat) := n3pIGc gtChkF (gtEnc n3pKP1 n3pKJ1 n3pKC1)

theorem n3pI1s_eq : n3pI1s = some (gtBool true, n3pIK n3pI1s, n3pIW n3pI1s) := by decide +kernel
theorem n3pI1m_eq : n3pI1m = some (gtBool true, n3pIK n3pI1m, n3pIW n3pI1m) := by decide +kernel
theorem n3pI1r_eq : n3pI1r = some (gtBool true, n3pIK n3pI1r, n3pIW n3pI1r) := by decide +kernel
theorem n3pI1j_eq : n3pI1j = some (gtJ n3pKJ1, n3pIK n3pI1j, n3pIW n3pI1j) := by decide +kernel
theorem n3pI1d_eq : n3pI1d = some (gtDeriv n3pKC1, n3pIK n3pI1d, n3pIW n3pI1d) := by
  decide +kernel
theorem n3pI1t_eq : n3pI1t = some (gtBool true, n3pIK n3pI1t, n3pIW n3pI1t) := by decide +kernel

-- Step 2 components.
def n3pI2s : Option (Tree × Nat × Nat) := n3pIGc gtChkF (gtEnc n3pKP1 n3pKJ1 n3pKC1)
def n3pI2m : Option (Tree × Nat × Nat) := n3pIGc guCheckF (guEncM n3pKP1 n3pKP2 n3pKF2 n3pKD2)
def n3pI2r : Option (Tree × Nat × Nat) := n3pIGc guRegF (guEncR n3pKP1 n3pKD2)
def n3pI2j : Option (Tree × Nat × Nat) := n3pIGc guJF (guEncJ n3pKF2 n3pKJ1)
def n3pI2d : Option (Tree × Nat × Nat) :=
  n3pIGc guDF (guArgD n3pKP1 n3pKP2 n3pKF2 n3pKD2 n3pKJ1 (gtDeriv n3pKC1))
def n3pI2t : Option (Tree × Nat × Nat) := n3pIGc gtChkF (gtEnc n3pKP2 n3pKJ2 n3pKC2)

theorem n3pI2s_eq : n3pI2s = some (gtBool true, n3pIK n3pI2s, n3pIW n3pI2s) := by decide +kernel
theorem n3pI2m_eq : n3pI2m = some (gtBool true, n3pIK n3pI2m, n3pIW n3pI2m) := by decide +kernel
theorem n3pI2r_eq : n3pI2r = some (gtBool true, n3pIK n3pI2r, n3pIW n3pI2r) := by decide +kernel
theorem n3pI2j_eq : n3pI2j = some (gtJ n3pKJ2, n3pIK n3pI2j, n3pIW n3pI2j) := by decide +kernel
theorem n3pI2d_eq : n3pI2d = some (gtDeriv n3pKC2, n3pIK n3pI2d, n3pIW n3pI2d) := by
  decide +kernel
theorem n3pI2t_eq : n3pI2t = some (gtBool true, n3pIK n3pI2t, n3pIW n3pI2t) := by decide +kernel

-- The later task under `S1`, accepted and rejected.
def n3pIUa : Option (Tree × Nat × Nat) := n3pIGc gtChkF (gtEnc n3pKP1 n3pITaskJ (r15DescAxD 4))
def n3pIUb : Option (Tree × Nat × Nat) := n3pIGc gtChkF (gtEnc n3pKP1 n3pITaskJ (r15DescAxD 3))

theorem n3pIUa_eq : n3pIUa = some (gtBool true, n3pIK n3pIUa, n3pIW n3pIUa) := by decide +kernel
theorem n3pIUb_eq : n3pIUb = some (gtBool false, n3pIK n3pIUb, n3pIW n3pIUb) := by decide +kernel

/-- Exact EvalC counts of the two concrete installations. -/
def n3pIC1 : Nat :=
  n3pIInstW (n3pIW n3pI1s) (n3pIW n3pI1m) (n3pIW n3pI1r) (n3pIW n3pI1j) (n3pIW n3pI1d)
    (n3pIW n3pI1t) + 18
def n3pIC2 : Nat :=
  n3pIInstW (n3pIW n3pI2s) (n3pIW n3pI2m) (n3pIW n3pI2r) (n3pIW n3pI2j) (n3pIW n3pI2d)
    (n3pIW n3pI2t) + 18

theorem n3pIStep1_exact :
    Tree.EvalC n3pInstT (.fork n3pIS0 n3pIR1) (.fork (gtBool true) n3pIS1) n3pIC1 :=
  n3pInst_exact n3pUseT (Tree.num 1) n3pKP0 n3pKP1 n3pKF1 n3pKD1 n3pKJ0 n3pKC0
    (n3pIGc_trace n3pI1s_eq rfl) (n3pIGc_trace n3pI1m_eq rfl) (n3pIGc_trace n3pI1r_eq rfl)
    (n3pIGc_trace n3pI1j_eq rfl) (n3pIGc_trace n3pI1d_eq rfl) (n3pIGc_trace n3pI1t_eq rfl)

theorem n3pIStep2_exact :
    Tree.EvalC n3pInstT (.fork n3pIS1 n3pIR2) (.fork (gtBool true) n3pIS2) n3pIC2 :=
  n3pInst_exact n3pUseT (Tree.num 0) n3pKP1 n3pKP2 n3pKF2 n3pKD2 n3pKJ1 n3pKC1
    (n3pIGc_trace n3pI2s_eq rfl) (n3pIGc_trace n3pI2m_eq rfl) (n3pIGc_trace n3pI2r_eq rfl)
    (n3pIGc_trace n3pI2j_eq rfl) (n3pIGc_trace n3pI2d_eq rfl) (n3pIGc_trace n3pI2t_eq rfl)

/-- Payloads for the flows. -/
def n3pIPayA : Tree := r15NetProofPair n3pITaskJ (r15DescAxD 4)
def n3pIPayB : Tree := r15NetProofPair n3pITaskJ (r15DescAxD 3)
def n3pIPay2 : Tree := r15NetProofPair n3pKJ2 n3pKC2

/-- **One executed flow: install from `S0`, then the distinct later task.**
The task is accepted (`tt`); the wrong-axiom control is rejected (`ff`). Both
use the state returned by the installer, at exact counts. -/
theorem n3pIFlow1 :
    Tree.EvalC n3pIFlow (.fork (.fork n3pIS0 n3pIR1) n3pIPayA) (.fork n3pIS1 (gtBool true))
        (n3pIC1 + (1629 + n3pIW n3pIUa + 18) + 47) ∧
      Tree.EvalC n3pIFlow (.fork (.fork n3pIS0 n3pIR1) n3pIPayB) (.fork n3pIS1 (gtBool false))
        (n3pIC1 + (1629 + n3pIW n3pIUb + 18) + 47) := by
  have hu1 := n3pUse_exact n3pUseT (.fork (Tree.num 1) (.fork (gtJ n3pKJ1) (gtDeriv n3pKC1)))
    n3pKP1 n3pITaskJ (r15DescAxD 4) (n3pIGc_trace n3pIUa_eq rfl)
  have hu2 := n3pUse_exact n3pUseT (.fork (Tree.num 1) (.fork (gtJ n3pKJ1) (gtDeriv n3pKC1)))
    n3pKP1 n3pITaskJ (r15DescAxD 3) (n3pIGc_trace n3pIUb_eq rfl)
  exact ⟨n3pIFlow_exec n3pIStep1_exact hu1,
    n3pIFlow_exec n3pIStep1_exact hu2⟩

/-- **Both migrations in one executed program.** The second flow consumes
the state returned by the first. Its payload, the migrated certificate, is
accepted under `P2`. -/
theorem n3pIChain_concrete :
    Tree.EvalC n3pIChain (.fork (.fork (.fork n3pIS0 n3pIR1) n3pIPayA) (.fork n3pIR2 n3pIPay2))
      (.fork n3pIS2 (gtBool true))
      ((n3pIC1 + (1629 + n3pIW n3pIUa + 18) + 47) +
        (n3pIC2 + (1629 + n3pIW n3pI2t + 18) + 47) + 47) := by
  have hu := n3pUse_exact n3pUseT (.fork (Tree.num 0) (.fork (gtJ n3pKJ2) (gtDeriv n3pKC2)))
    n3pKP2 n3pKJ2 n3pKC2 (n3pIGc_trace n3pI2t_eq rfl)
  have hf2 : Tree.EvalC n3pIFlow (.fork (.fork n3pIS1 n3pIR2) n3pIPay2)
      (.fork n3pIS2 (gtBool true)) (n3pIC2 + (1629 + n3pIW n3pI2t + 18) + 47) :=
    n3pIFlow_exec n3pIStep2_exact hu
  exact n3pIChain_exec n3pIFlow1.1 hf2

end TreeCalculus.Gat

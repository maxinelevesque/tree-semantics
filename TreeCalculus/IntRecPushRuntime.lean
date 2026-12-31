/-
# Raw open syntax recognition and actual tree code production

UNCOMPILED draft. The finite first-order program below reads the existing
irs14TmCode bytes. It checks exact tags and Nat annotations, validates unary
indices against the actual supplied context depth, traverses let bodies at
depth+1, folds literal arithmetic and constructs executable trees from their
constructors. Input executable slots are neither accepted nor consulted.

Not proved here. The admitted runtime grammar is irpNat, not all source terms.
Scope depth is the ordinary Nat context length. Modal closure, arbitrary
recursive output termination, categorical laws and physical byte costs are
not consequences of this compiler.
-/
import TreeCalculus.IntRecPushOpen
import TreeCalculus.IntRecTransform15Validate
import TreeCalculus.GatCostSim

namespace TreeCalculus
open Tree

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- A total unary decoder. Its use as a number is guarded by an actual test. -/
def irpUnary : Tree → Nat
  | .stem t => irpUnary t + 1
  | _ => 0

theorem irpUnary_num (n) : irpUnary (num n) = n := by
  induction n <;> simp_all [num, irpUnary]

def irpScope : Nat → Tree → Bool
  | 0, _ => false
  | _ + 1, .leaf => true
  | d + 1, .stem t => irpScope d t
  | _ + 1, .fork _ _ => false

theorem irpScope_spec (d : Nat) (t : Tree) :
    irpScope d t = true ↔ ∃ i, t = num i ∧ i < d := by
  induction d generalizing t with
  | zero => simp [irpScope]
  | succ d ih =>
      cases t with
      | leaf =>
          constructor
          · intro _; exact ⟨0, rfl, Nat.zero_lt_succ _⟩
          · intro _; rfl
      | stem t =>
          constructor
          · intro h
            obtain ⟨i, hi, hd⟩ := (ih t).mp h
            exact ⟨i+1, congrArg Tree.stem hi, Nat.succ_lt_succ hd⟩
          · rintro ⟨i, hi, hd⟩
            cases i with
            | zero => cases hi
            | succ i => exact (ih t).mpr ⟨i, Tree.stem.inj hi, by omega⟩
      | fork a b =>
          constructor
          · intro h; cases h
          · rintro ⟨i, hi, _⟩; cases i <;> cases hi

/-- The raw parser has no assumed compiler-correctness payload. -/
def irpRead (d : Nat) : Tree → Option irpNat
  | .fork tag p =>
      if tag = num 1 then
        if irpScope d p then some (.var (irpUnary p)) else none
      else if tag = num 14 then
        if r15CodeIsNum p then some (.lit (irpUnary p)) else none
      else if tag = num 3 then
        match p with
        | .fork f a =>
            if f = irs14TmCode .succ then (irpRead d a).map irpNat.succ
            else if f = irs14TmCode .pred then (irpRead d a).map irpNat.pred
            else match f with
            | .fork lt (.fork ty b) =>
                if lt = num 2 ∧ ty = irs14TyCode .nat then do
                  let a' ← irpRead d a
                  let b' ← irpRead (d+1) b
                  pure (.letE a' b')
                else none
            | _ => none
        | _ => none
      else none
  | _ => none

/-- Expose the outer raw-data equation before proof-rule unification unfolds
the result wrapper. No environment or correctness witness occurs here. -/
theorem irpRead_fork (d : Nat) (tag p : Tree) : irpRead d (.fork tag p) =
    (if tag = num 1 then
      if irpScope d p then some (.var (irpUnary p)) else none
    else if tag = num 14 then
      if r15CodeIsNum p then some (.lit (irpUnary p)) else none
    else if tag = num 3 then
      match p with
      | .fork f a =>
        if f = irs14TmCode .succ then (irpRead d a).map irpNat.succ
        else if f = irs14TmCode .pred then (irpRead d a).map irpNat.pred
        else match f with
        | .fork lt (.fork ty b) =>
          if lt = num 2 ∧ ty = irs14TyCode .nat then do
            let a' ← irpRead d a
            let b' ← irpRead (d+1) b
            pure (.letE a' b')
          else none
        | _ => none
      | _ => none
    else none) := by
  conv =>
    lhs
    unfold irpRead

def irpPacket (e : irpNat) : Tree :=
  .fork (irs14TmCode (irpNatSource (irpNatFold e))) (irpNatCompile (irpNatFold e))

def irpResult : Option irpNat → Tree
  | none => .leaf
  | some e => irpPacket e

/-- Literal constants in the already verified first-order compiler. -/
def irpFOConst : Tree → FO
  | .leaf => .leaf
  | .stem t => .stem (irpFOConst t)
  | .fork a b => .fork (irpFOConst a) (irpFOConst b)

theorem irpFOConst_run (P : List FO) (env : List Tree) (t : Tree) :
    Run P env (irpFOConst t) t := by
  induction t with
  | leaf => exact .leaf
  | stem t ih => exact .stem ih
  | fork a b ih ih' => exact .fork ih ih'

/-- Capture-avoiding renaming of first-order environment slots. -/
def irpFORen (ξ : Nat → Nat) : FO → FO
  | .var i => .var (ξ i)
  | .leaf => .leaf
  | .stem e => .stem (irpFORen ξ e)
  | .fork e f => .fork (irpFORen ξ e) (irpFORen ξ f)
  | .case e l s f => .case (irpFORen ξ e) (irpFORen ξ l)
      (irpFORen (ircLift ξ) s) (irpFORen (ircLift (ircLift ξ)) f)
  | .call i e => .call i (irpFORen ξ e)

theorem irpFORen_run {P env e r} (h : Run P env e r) :
    ∀ {env' : List Tree} ξ, (∀ i t, env[i]? = some t → env'[ξ i]? = some t) →
      Run P env' (irpFORen ξ e) r := by
  induction h with
  | var hi => intro env' ξ hξ; exact .var (hξ _ _ hi)
  | leaf => intro env' ξ hξ; exact .leaf
  | stem h ih => intro env' ξ hξ; exact .stem (ih ξ hξ)
  | fork h h' ih ih' => intro env' ξ hξ; exact .fork (ih ξ hξ) (ih' ξ hξ)
  | caseLeaf h h' ih ih' => intro env' ξ hξ; exact .caseLeaf (ih ξ hξ) (ih' ξ hξ)
  | caseStem h h' ih ih' =>
      intro env' ξ hξ
      refine .caseStem (ih ξ hξ) (ih' (ircLift ξ) ?_)
      intro i t hi
      cases i with
      | zero => simpa [ircLift] using hi
      | succ i => simpa [ircLift] using hξ i t (by simpa using hi)
  | caseFork h h' ih ih' =>
      intro env' ξ hξ
      refine .caseFork (ih ξ hξ) (ih' (ircLift (ircLift ξ)) ?_)
      intro i t hi
      cases i with
      | zero => simpa [ircLift] using hi
      | succ i =>
          cases i with
          | zero => simpa [ircLift] using hi
          | succ i => simpa [ircLift] using hξ i t (by simpa using hi)
  | call h hP h' ih ih' => intro env' ξ hξ; exact .call (ih ξ hξ) hP h'

def irpFOIf (c t f : FO) : FO := .case c f (irpFORen Nat.succ t) .leaf

theorem irpFOIf_run {P env c t f r} (b : Bool)
    (hc : Run P env c (r15CodeBit b))
    (ht : b = true → Run P env t r) (hf : b = false → Run P env f r) :
    Run P env (irpFOIf c t f) r := by
  cases b with
  | false => exact .caseLeaf hc (hf rfl)
  | true => exact .caseStem hc (irpFORen_run (ht rfl) Nat.succ (by intro i u hi; simpa using hi))

/-- A finite constant test inspects constructor shape, including all leaves. -/
def irpFOExact (k : Tree) (e : FO) : FO :=
  match k with
  | .leaf => .case e (.stem .leaf) .leaf .leaf
  | .stem k => .case e .leaf (irpFOExact k (.var 0)) .leaf
  | .fork a b => .case e .leaf .leaf
      (irpFOIf (irpFOExact a (.var 1)) (irpFOExact b (.var 0)) .leaf)

theorem irpFOExact_run {P env e t} (he : Run P env e t) (k : Tree) :
    Run P env (irpFOExact k e) (r15CodeBit (decide (t = k))) := by
  induction k generalizing env e t with
  | leaf => cases t <;> first
      | exact .caseLeaf he (.stem .leaf)
      | exact .caseStem he .leaf
      | exact .caseFork he .leaf
  | stem k ih =>
      cases t with
      | leaf => exact .caseLeaf he .leaf
      | stem t =>
          simpa [irpFOExact, r15CodeBit, tt, ff] using
            (Run.caseStem he (ih (show Run P (t :: env) (.var 0) t from .var rfl)))
      | fork a b => exact .caseFork he .leaf
  | fork a b ih ih' =>
      cases t with
      | leaf => exact .caseLeaf he .leaf
      | stem t => exact .caseStem he .leaf
      | fork x y =>
          apply Run.caseFork he
          apply irpFOIf_run (decide (x = a)) (ih (.var rfl))
          · intro hx
            have hx' : x = a := of_decide_eq_true hx
            simpa [hx', r15CodeBit] using ih' (show Run P (y :: x :: env) (.var 0) y from .var rfl)
          · intro hx
            have hx' : x ≠ a := of_decide_eq_false hx
            simpa [r15CodeBit, hx', ff] using (show Run P (y :: x :: env) .leaf .leaf from .leaf)

def irpFOK (e : FO) : FO := .fork .leaf e
def irpFOS (f a : FO) : FO := .fork (.stem f) a
def irpFOThunk (e : FO) : FO := irpFOS (irpFOK (.stem e)) (irpFOConst idT)
def irpFOLam (e : FO) : FO := .fork (.stem (irpFOK (.stem (.stem (irpFOK e))))) .leaf
def irpFOApply (f a : FO) : FO := irpFOS f (irpFOThunk a)

/-- Helper0: exact unary index < unary depth. Helper1: unary recognition.
Helper2: executable projection construction. Helper3: the recursive compiler.
Helpers4/5 fold or residualize succ/pred; helper6 assembles ordinary let. -/
def irpScopeBody : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf
      (.case (.var 2) (.stem .leaf) (.call 0 (.fork (.var 0) (.var 1))) .leaf) .leaf)

def irpNumBody : FO := .case (.var 0) (.stem .leaf) (.call 1 (.var 0)) .leaf

def irpProjBody : FO := .case (.var 0) (irpFOConst sndT)
  (.fork (.stem (.fork .leaf (.call 2 (.var 0)))) (irpFOConst fstT)) .leaf

def irpEmitBody (pred : Bool) : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (irpFOIf (irpFOExact (num 14) (.var 1))
        (let n := if pred then .case (.var 0) .leaf (.var 0) .leaf else .stem (.var 0)
         .fork (.fork (irpFOConst (num 14)) n) (irpFOK n))
        (.fork (.fork (irpFOConst (num 3))
          (.fork (irpFOConst (irs14TmCode (if pred then .pred else .succ))) (.var 3)))
          (irpFOApply (irpFOConst (irpK (irs14NatThunk (if pred then irs14NatPred else .leaf))))
            (.var 2)))))

def irpLetBody : FO := .case (.var 0) .leaf .leaf
  (.case (.var 1) .leaf .leaf
    (.case (.var 2) .leaf .leaf
      (.fork (.fork (irpFOConst (num 3))
        (.fork (.fork (irpFOConst (num 2))
          (.fork (irpFOConst (irs14TyCode .nat)) (.var 3))) (.var 1)))
        (irpFOApply (irpFOLam (.var 2)) (.var 0)))))

def irpLambdaBody : FO :=
  .case (.var 1) .leaf .leaf
    (irpFOIf (irpFOExact (num 2) (.var 1))
      (.case (.var 0) .leaf .leaf
        (irpFOIf (irpFOExact (irs14TyCode .nat) (.var 1))
          (.call 6 (.fork (.call 3 (.fork (.stem (.var 9)) (.var 0)))
            (.call 3 (.fork (.var 9) (.var 4))))) .leaf)) .leaf)

def irpApplicationBody : FO :=
  .case (.var 0) .leaf .leaf
    (irpFOIf (irpFOExact (irs14TmCode .succ) (.var 1))
      (.call 4 (.call 3 (.fork (.var 5) (.var 0))))
      (irpFOIf (irpFOExact (irs14TmCode .pred) (.var 1))
        (.call 5 (.call 3 (.fork (.var 5) (.var 0)))) irpLambdaBody))

def irpCompileBody : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (irpFOIf (irpFOExact (num 1) (.var 1))
        (irpFOIf (.call 0 (.fork (.var 0) (.var 3)))
          (.fork (.fork (irpFOConst (num 1)) (.var 0))
            (irpFOS (irpFOConst (irpK irs14Force)) (.call 2 (.var 0)))) .leaf)
        (irpFOIf (irpFOExact (num 14) (.var 1))
          (irpFOIf (.call 1 (.var 0))
            (.fork (.fork (irpFOConst (num 14)) (.var 0)) (irpFOK (.var 0))) .leaf)
          (irpFOIf (irpFOExact (num 3) (.var 1)) irpApplicationBody .leaf))))

def irpProgram : List FO :=
  [irpScopeBody, irpNumBody, irpProjBody, irpCompileBody,
    irpEmitBody false, irpEmitBody true, irpLetBody]

/-- The actual fixed executable. First-order code is compiled by fxCompile;
this is not evaluation of irpRead by the host. -/
def irpCompiler : Tree := fxEntry irpProgram 3

theorem irpScope_run (d : Nat) (t : Tree) :
    Run irpProgram [.fork t (num d)] irpScopeBody (r15CodeBit (irpScope d t)) := by
  induction d generalizing t with
  | zero => exact .caseFork (.var rfl) (.caseLeaf (.var rfl) .leaf)
  | succ d ih =>
      apply Run.caseFork (.var rfl)
      apply Run.caseStem (.var rfl)
      cases t with
      | leaf => exact .caseLeaf (.var rfl) (.stem .leaf)
      | stem t => exact .caseStem (.var rfl) (.call (.fork (.var rfl) (.var rfl)) rfl (ih t))
      | fork a b => exact .caseFork (.var rfl) .leaf

theorem irpNum_run (t : Tree) :
    Run irpProgram [t] irpNumBody (r15CodeBit (r15CodeIsNum t)) := by
  induction t with
  | leaf => exact .caseLeaf (.var rfl) (.stem .leaf)
  | stem t ih => exact .caseStem (.var rfl) (.call (.var rfl) rfl ih)
  | fork a b ih ih' => exact .caseFork (.var rfl) .leaf

theorem irpProj_run (n : Nat) : Run irpProgram [num n] irpProjBody (ircProj n) := by
  induction n with
  | zero => exact .caseLeaf (.var rfl) (irpFOConst_run _ _ _)
  | succ n ih =>
      exact .caseStem (.var rfl)
        (.fork (.stem (.fork .leaf (.call (.var rfl) rfl ih))) (irpFOConst_run _ _ _))

/-- Constructor-only code production, including every literal compiler node. -/
syntax "irp_build" : tactic
macro_rules
  | `(tactic| irp_build) => `(tactic| repeat first
      | exact irpFOConst_run _ _ _
      | exact Run.var rfl
      | exact Run.leaf
      | apply Run.stem
      | apply Run.fork)

theorem irpEmit_reject (p : Bool) :
    Run irpProgram [.leaf] (irpEmitBody p) .leaf := .caseLeaf (.var rfl) .leaf

theorem irpEmit_residual (p : Bool) (tag tail c : Tree) (ht : tag ≠ num 14) :
    Run irpProgram [.fork (.fork tag tail) c] (irpEmitBody p)
      (.fork (.fork (num 3) (.fork (irs14TmCode (if p then .pred else .succ)) (.fork tag tail)))
        (irpApply (irpK (irs14NatThunk (if p then irs14NatPred else .leaf))) c)) := by
  apply Run.caseFork (.var rfl)
  apply Run.caseFork (.var rfl)
  apply irpFOIf_run false
    (by simpa [r15CodeBit, ht] using
      irpFOExact_run (show Run irpProgram [tail, tag, c, .fork tag tail,
        .fork (.fork tag tail) c] (.var 1) tag from .var rfl) (num 14))
  · intro h; cases h
  · intro h; irp_build

theorem irpEmit_literal (p : Bool) (n : Nat) :
    Run irpProgram [.fork (irs14TmCode (.numeral n)) (irpK (num n))] (irpEmitBody p)
      (.fork (irs14TmCode (.numeral (if p then n-1 else n+1)))
        (irpK (num (if p then n-1 else n+1)))) := by
  apply Run.caseFork (.var rfl)
  apply Run.caseFork (.var rfl)
  apply irpFOIf_run true
    (by simpa [r15CodeBit] using
      irpFOExact_run (show Run irpProgram [num n, num 14, irpK (num n),
        irs14TmCode (.numeral n), .fork (irs14TmCode (.numeral n)) (irpK (num n))]
        (.var 1) (num 14) from .var rfl) (num 14))
  · intro h
    cases p with
    | false => irp_build
    | true =>
        have hn : ∀ env : List Tree, env[0]? = some (num n) →
            Run irpProgram env (.case (.var 0) .leaf (.var 0) .leaf) (num (n-1)) := by
          intro env he
          cases n with
          | zero => exact .caseLeaf (.var he) .leaf
          | succ n => exact .caseStem (.var he) (.var rfl)
        exact .fork (.fork (irpFOConst_run _ _ _) (hn _ rfl)) (.fork .leaf (hn _ rfl))
  · intro h; cases h

theorem irpEmit_run (p : Bool) (e : Option irpNat) :
    Run irpProgram [irpResult e] (irpEmitBody p)
      (irpResult (e.map (if p then irpNat.pred else irpNat.succ))) := by
  cases e with
  | none => exact irpEmit_reject p
  | some e =>
      cases p with
      | false =>
          change Run irpProgram [irpPacket e] (irpEmitBody false) (irpPacket (.succ e))
          simp only [irpPacket, irpNatFold]
          generalize hq : irpNatFold e = q
          cases q with
          | lit n => exact irpEmit_literal false n
          | var i => exact irpEmit_residual false (num 1) (num i) (irpVar i) (by decide)
          | succ q =>
              exact irpEmit_residual false (num 3)
                (.fork (irs14TmCode .succ) (irs14TmCode (irpNatSource q)))
                (irpNatCompile (.succ q)) (by decide)
          | pred q =>
              exact irpEmit_residual false (num 3)
                (.fork (irs14TmCode .pred) (irs14TmCode (irpNatSource q)))
                (irpNatCompile (.pred q)) (by decide)
          | letE a b =>
              exact irpEmit_residual false (num 3)
                (.fork (irs14TmCode (.lam .nat (irpNatSource b))) (irs14TmCode (irpNatSource a)))
                (irpNatCompile (.letE a b)) (by decide)
      | true =>
          change Run irpProgram [irpPacket e] (irpEmitBody true) (irpPacket (.pred e))
          simp only [irpPacket, irpNatFold]
          generalize hq : irpNatFold e = q
          cases q with
          | lit n => exact irpEmit_literal true n
          | var i => exact irpEmit_residual true (num 1) (num i) (irpVar i) (by decide)
          | succ q =>
              exact irpEmit_residual true (num 3)
                (.fork (irs14TmCode .succ) (irs14TmCode (irpNatSource q)))
                (irpNatCompile (.succ q)) (by decide)
          | pred q =>
              exact irpEmit_residual true (num 3)
                (.fork (irs14TmCode .pred) (irs14TmCode (irpNatSource q)))
                (irpNatCompile (.pred q)) (by decide)
          | letE a b =>
              exact irpEmit_residual true (num 3)
                (.fork (irs14TmCode (.lam .nat (irpNatSource b))) (irs14TmCode (irpNatSource a)))
                (irpNatCompile (.letE a b)) (by decide)

theorem irpLet_run (a b : Option irpNat) :
    Run irpProgram [.fork (irpResult b) (irpResult a)] irpLetBody
      (irpResult (do let a' ← a; let b' ← b; pure (.letE a' b'))) := by
  cases b with
  | none =>
      cases a <;> exact .caseFork (.var rfl) (.caseLeaf (.var rfl) .leaf)
  | some b =>
      cases a with
      | none => exact .caseFork (.var rfl) (.caseFork (.var rfl) (.caseLeaf (.var rfl) .leaf))
      | some a =>
          apply Run.caseFork (.var rfl)
          apply Run.caseFork (.var rfl)
          apply Run.caseFork (.var rfl)
          irp_build

theorem irpFOIf_yes {P env c t f r} (hc : Run P env c tt) (ht : Run P env t r) :
    Run P env (irpFOIf c t f) r :=
  irpFOIf_run true hc (fun _ => ht) (by intro h; cases h)

theorem irpFOIf_no {P env c t f r} (hc : Run P env c ff) (hf : Run P env f r) :
    Run P env (irpFOIf c t f) r :=
  irpFOIf_run false hc (by intro h; cases h) (fun _ => hf)

theorem irpFOExact_yes {P env e t} (h : Run P env e t) :
    Run P env (irpFOExact t e) tt := by simpa [r15CodeBit] using irpFOExact_run h t

theorem irpFOExact_no {P env e t k} (h : Run P env e t) (hne : t ≠ k) :
    Run P env (irpFOExact k e) ff := by simpa [r15CodeBit, hne] using irpFOExact_run h k

theorem irpFOExact_eq {P env e t k} (h : Run P env e t) (he : t = k) :
    Run P env (irpFOExact k e) tt := by
  subst k
  exact irpFOExact_yes h

/-- Every finite raw AST is traversed by the SAME closed tree program.
Malformed syntax returns a leaf; valid zero is a fork package. Preparation
recurses only on syntax and does not invoke any generated executable. -/
theorem irpRead_run (t : Tree) (d : Nat) :
    Run irpProgram [.fork (num d) t] irpCompileBody (irpResult (irpRead d t)) := by
  have key : ∀ N (u : Tree), u.size ≤ N → ∀ d,
      Run irpProgram [.fork (num d) u] irpCompileBody (irpResult (irpRead d u)) := by
    intro N
    induction N using Nat.strongRecOn with
    | _ N ih =>
      intro u hsize d
      cases u with
      | leaf => exact .caseFork (.var rfl) (.caseLeaf (.var rfl) .leaf)
      | stem u => exact .caseFork (.var rfl) (.caseStem (.var rfl) .leaf)
      | fork tag p =>
        rw [irpRead_fork]
        apply Run.caseFork (.var rfl)
        apply Run.caseFork (.var rfl)
        by_cases h1 : tag = num 1
        · simp only [ite_eq_left h1]
          apply irpFOIf_yes (irpFOExact_eq (.var rfl) h1)
          cases hs : irpScope d p with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, irpResult]
              exact irpFOIf_no (.call (.fork (.var rfl) (.var rfl)) rfl
                (by simpa [hs, r15CodeBit] using irpScope_run d p)) .leaf
          | true =>
              obtain ⟨i, rfl, hi⟩ := (irpScope_spec d p).mp hs
              simp only [↓reduceIte, irpResult, irpPacket, irpNatFold,
                irpUnary_num, irpNatSource, irpNatCompile, irs14TmCode]
              apply irpFOIf_yes (.call (.fork (.var rfl) (.var rfl)) rfl
                (by simpa [hs, r15CodeBit] using irpScope_run d (num i)))
              exact .fork (.fork (irpFOConst_run _ _ _) (.var rfl))
                (.fork (.stem (irpFOConst_run _ _ _)) (.call (.var rfl) rfl (irpProj_run i)))
        · apply irpFOIf_no (irpFOExact_no (.var rfl) h1)
          by_cases h14 : tag = num 14
          · simp only [ite_eq_right h1, ite_eq_left h14]
            apply irpFOIf_yes (irpFOExact_eq (.var rfl) h14)
            cases hn : r15CodeIsNum p with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, irpResult]
                exact irpFOIf_no (.call (.var rfl) rfl
                  (by simpa [hn, r15CodeBit] using irpNum_run p)) .leaf
            | true =>
                obtain ⟨n, rfl⟩ := (r15CodeIsNum_spec p).mp hn
                simp only [↓reduceIte, irpResult, irpPacket, irpNatFold,
                  irpUnary_num, irpNatSource, irpNatCompile]
                apply irpFOIf_yes (.call (.var rfl) rfl
                  (by simpa [hn, r15CodeBit] using irpNum_run (num n)))
                irp_build
          · apply irpFOIf_no (irpFOExact_no (.var rfl) h14)
            by_cases h3 : tag = num 3
            · apply irpFOIf_yes (irpFOExact_eq (.var rfl) h3)
              cases p with
              | leaf =>
                  simpa only [irpRead, ite_eq_right h1, ite_eq_right h14, ite_eq_left h3, irpResult] using
                    (show Run irpProgram [.leaf, tag, .fork tag .leaf, num d,
                      .fork (num d) (.fork tag .leaf)] irpApplicationBody .leaf from
                      .caseLeaf (.var rfl) .leaf)
              | stem p =>
                  simpa only [irpRead, ite_eq_right h1, ite_eq_right h14, ite_eq_left h3, irpResult] using
                    (show Run irpProgram [.stem p, tag, .fork tag (.stem p), num d,
                      .fork (num d) (.fork tag (.stem p))] irpApplicationBody .leaf from
                      .caseStem (.var rfl) .leaf)
              | fork f a =>
                have ha : a.size < N := by simp only [Tree.size] at hsize ⊢; omega
                have hrunA := ih a.size ha a (Nat.le_refl _) d
                apply Run.caseFork (.var rfl)
                by_cases hs : f = irs14TmCode .succ
                · simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_left h3, ite_eq_left hs]
                  apply irpFOIf_yes (irpFOExact_eq (.var rfl) hs)
                  exact .call (.call (.fork (.var rfl) (.var rfl)) rfl hrunA) rfl
                    (irpEmit_run false (irpRead d a))
                · apply irpFOIf_no (irpFOExact_no (.var rfl) hs)
                  by_cases hp : f = irs14TmCode .pred
                  · simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_left h3, ite_eq_right hs, ite_eq_left hp]
                    apply irpFOIf_yes (irpFOExact_eq (.var rfl) hp)
                    exact .call (.call (.fork (.var rfl) (.var rfl)) rfl hrunA) rfl
                      (irpEmit_run true (irpRead d a))
                  · apply irpFOIf_no (irpFOExact_no (.var rfl) hp)
                    cases f with
                    | leaf =>
                        simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_left h3, ite_eq_right hs, ite_eq_right hp, irpResult]
                        exact .caseLeaf (.var rfl) .leaf
                    | stem f =>
                        simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_left h3, ite_eq_right hs, ite_eq_right hp, irpResult]
                        exact .caseStem (.var rfl) .leaf
                    | fork lt lp =>
                      apply Run.caseFork (.var rfl)
                      by_cases hl : lt = num 2
                      · apply irpFOIf_yes (irpFOExact_eq (.var rfl) hl)
                        cases lp with
                        | leaf =>
                            simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_left h3,
                              ite_eq_right hs, ite_eq_right hp, irpResult]
                            exact .caseLeaf (.var rfl) .leaf
                        | stem lp =>
                            simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_left h3,
                              ite_eq_right hs, ite_eq_right hp, irpResult]
                            exact .caseStem (.var rfl) .leaf
                        | fork ty b =>
                          apply Run.caseFork (.var rfl)
                          by_cases hty : ty = irs14TyCode .nat
                          · simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_left h3,
                            ite_eq_right hs, ite_eq_right hp,
                            ite_eq_left (show lt = num 2 ∧ ty = irs14TyCode .nat from ⟨hl, hty⟩)]
                            apply irpFOIf_yes (irpFOExact_eq (.var rfl) hty)
                            have hb : b.size < N := by simp only [Tree.size] at hsize ⊢; omega
                            exact .call (.fork
                              (.call (.fork (.stem (.var rfl)) (.var rfl)) rfl
                                (ih b.size hb b (Nat.le_refl _) (d+1)))
                              (.call (.fork (.var rfl) (.var rfl)) rfl hrunA)) rfl
                              (irpLet_run (irpRead d a) (irpRead (d+1) b))
                          · simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_left h3,
                              ite_eq_right hs, ite_eq_right hp,
                              ite_eq_right (show ¬ (lt = num 2 ∧ ty = irs14TyCode .nat) from fun h => hty h.2), irpResult]
                            exact irpFOIf_no (irpFOExact_no (.var rfl) hty) .leaf
                      · have hparse : (match Tree.fork lt lp with
                            | .fork lt' (.fork ty b) =>
                                if lt' = num 2 ∧ ty = irs14TyCode .nat then do
                                  let a' ← irpRead d a
                                  let b' ← irpRead (d+1) b
                                  pure (.letE a' b')
                                else none
                            | _ => none) = (none : Option irpNat) := by
                          cases lp <;> simp [hl]
                        simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_left h3, ite_eq_right hs, ite_eq_right hp,
                          hparse, irpResult]
                        exact irpFOIf_no (irpFOExact_no (.var rfl) hl) .leaf
            · simp only [ite_eq_right h1, ite_eq_right h14, ite_eq_right h3, irpResult]
              exact irpFOIf_no (irpFOExact_no (.var rfl) h3) .leaf
  exact key t.size t (Nat.le_refl _) d

theorem irpCompiler_exact (t : Tree) (d : Nat) :
    Eval irpCompiler (.fork (num d) t) (irpResult (irpRead d t)) := by
  obtain ⟨k, n, hn⟩ := gcRunC_of_run (irpRead_run t d)
  have h := gcEntry (gcSim hn)
  simpa only [irpCompiler, fxEntry, show irpProgram[3]? = some irpCompileBody from rfl,
    Option.getD_some] using h.eval

/-- Actual weighted FO run and actual compiled tree count. The weight charges
scope checking, projection generation, traversal, binder dispatch, and every
output constructor. No closed-arithmetic linear bound is imported. -/
theorem irpCompiler_counted (t : Tree) (d : Nat) :
    ∃ k n, gcRunC irpProgram [.fork (num d) t] irpCompileBody
      (irpResult (irpRead d t)) k n ∧
      EvalC irpCompiler (.fork (num d) t) (irpResult (irpRead d t)) (n + 18) := by
  obtain ⟨k, n, hn⟩ := gcRunC_of_run (irpRead_run t d)
  refine ⟨k, n, hn, ?_⟩
  have h := gcEntry (gcSim hn)
  simpa only [irpCompiler, fxEntry, show irpProgram[3]? = some irpCompileBody from rfl,
    Option.getD_some] using h

end TreeCalculus

/-
# Counted execution of the unchanged arithmetic code transformer

The bounds count actual `EvalC` rule applications, including bracket
abstraction, fixed-point dispatch, tag tests, composition, code construction,
and invocation. They are derived by counted constructors, not `Eval.cost`.
`r15CodeEvalBudget` is an explicit structural recurrence. Encoded unary
payload and constructor sizes give closed bounds for the existing client.

Not proved here. Rule counts do not measure allocation, copying bytes,
live/peak heap, host compilation or writing an expanded output. Arbitrary
input validation and a paid gate are provided in separate new modules;
full/open-language transformation remains an active separate goal.
-/
import TreeCalculus.IntRecTransform15Client

namespace TreeCalculus
open Tree Expr

def r15CodeCounted (f x y : Tree) (B : Nat) : Prop :=
  ∃ n, EvalC f x y n ∧ n ≤ B

def r15CodeExprCounted {V : Type} (ρ : V → Tree) (e : Expr V) (y : Tree) (B : Nat) : Prop :=
  ∃ n, EvC ρ e y n ∧ n ≤ B

theorem r15CodeCounted_eval {f x y : Tree} {B : Nat} (h : r15CodeCounted f x y B) : Eval f x y :=
  h.choose_spec.1.eval

theorem r15CodeCounted_mono {f x y : Tree} {B C : Nat}
    (h : r15CodeCounted f x y B) (hBC : B ≤ C) : r15CodeCounted f x y C := by
  obtain ⟨n, hn, hB⟩ := h
  exact ⟨n, hn, Nat.le_trans hB hBC⟩

theorem r15CodeExprCounted_mono {V : Type} {ρ : V → Tree} {e : Expr V} {y : Tree} {B C : Nat}
    (h : r15CodeExprCounted ρ e y B) (hBC : B ≤ C) : r15CodeExprCounted ρ e y C := by
  obtain ⟨n, hn, hB⟩ := h
  exact ⟨n, hn, Nat.le_trans hB hBC⟩

theorem r15CodeEVar {V : Type} (ρ : V → Tree) (v : V) :
    r15CodeExprCounted ρ (.var v) (ρ v) 0 := ⟨0, .var v, Nat.le_refl _⟩

theorem r15CodeEConst {V : Type} (ρ : V → Tree) (v : Tree) :
    r15CodeExprCounted ρ (.const v) v 0 := ⟨0, .const v, Nat.le_refl _⟩

theorem r15CodeEApp {V : Type} {ρ : V → Tree} {p q : Expr V} {f x y : Tree} {A B C : Nat}
    (hp : r15CodeExprCounted ρ p f A) (hq : r15CodeExprCounted ρ q x B)
    (h : r15CodeCounted f x y C) : r15CodeExprCounted ρ (.app p q) y (A + B + C) := by
  obtain ⟨a, ha, hA⟩ := hp
  obtain ⟨b, hb, hB⟩ := hq
  obtain ⟨c, hc, hC⟩ := h
  exact ⟨a+b+c, .app ha hb hc, by omega⟩

theorem r15CodeCLam {V : Type} {ρ : V → Tree} {e : Expr (Option V)} {x y : Tree} {B : Nat}
    (h : r15CodeExprCounted (ext ρ x) e y B) :
    r15CodeCounted (lam ρ e) x y (B + overhead e) := by
  obtain ⟨n, hn, hB⟩ := h
  exact ⟨_, lam_cost hn, by omega⟩

def r15CodeAbsSteps {V : Type} : Expr (Option V) → Nat
  | .var none => 0
  | .var (some _) => 1
  | .const _ => 0
  | .app p q => r15CodeAbsSteps p + r15CodeAbsSteps q + 3

theorem r15CodeEvCCast {V : Type} {ρ : V → Tree} {e : Expr V} {y : Tree} {a b : Nat}
    (h : EvC ρ e y a) (he : a = b) : EvC ρ e y b := he ▸ h

theorem r15CodeAbsC {V : Type} (ρ : V → Tree) : ∀ e : Expr (Option V),
    EvC ρ (abs e) (lam ρ e) (r15CodeAbsSteps e)
  | .var none => .const _
  | .var (some v) => .app (.const _) (.var v) (.stem _ _)
  | .const _ => .const _
  | .app p q => r15CodeEvCCast
      (.app (.app (.const _) (.app (.const _) (r15CodeAbsC ρ p) (.leaf _)) (.leaf _))
        (r15CodeAbsC ρ q) (.stem _ _)) (by simp only [r15CodeAbsSteps]; omega)

def r15CodeCurrySteps {V : Type} (e : Expr (Option (Option V))) : Nat :=
  r15CodeAbsSteps e + overhead (abs e)

theorem r15CodeCurryC {V : Type} (ρ : V → Tree) (e : Expr (Option (Option V))) (x : Tree) :
    r15CodeCounted (lam ρ (abs e)) x (lam (ext ρ x) e) (r15CodeCurrySteps e) :=
  ⟨_, lam_cost (r15CodeAbsC (ext ρ x) e), Nat.le_refl _⟩

theorem r15CodeIdC (x : Tree) : r15CodeCounted idT x x 4 :=
  ⟨4, .s (.stem _ _) (.leaf _) (.k _ _), by omega⟩

theorem r15CodeFstC (a b : Tree) : r15CodeCounted fstT (.fork a b) a 3 :=
  ⟨3, .tfork (.stem _ _) (.k _ _), by omega⟩

theorem r15CodeSndC (a b : Tree) : r15CodeCounted sndT (.fork a b) b 6 :=
  ⟨6, .tfork (.k _ _) (.s (.stem _ _) (.leaf _) (.k _ _)), by omega⟩

theorem r15CodeKC (a x : Tree) : r15CodeCounted (.fork .leaf a) x a 1 :=
  ⟨1, .k _ _, Nat.le_refl _⟩

theorem r15CodeLeafC (x : Tree) : r15CodeCounted .leaf x (.stem x) 1 :=
  ⟨1, .leaf _, Nat.le_refl _⟩

theorem r15CodeStemC (a x : Tree) : r15CodeCounted (.stem a) x (.fork a x) 1 :=
  ⟨1, .stem _ _, Nat.le_refl _⟩

theorem r15CodeThenC {f g x y z : Tree} {A B : Nat}
    (hg : r15CodeCounted g x y A) (hf : r15CodeCounted f y z B) :
    r15CodeCounted (r15CodeThen f g) x z (A+B+8) := by
  have h := r15CodeCLam (ρ := ρ0) (r15CodeEApp (r15CodeEConst _ _)
    (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) hg) hf)
  simpa only [r15CodeThen, overhead, Nat.zero_add, Nat.add_zero] using h

def r15CodePredSteps (n : Nat) : Nat := if n = 0 then 1 else 5

theorem r15CodePredC (n : Nat) :
    r15CodeCounted irs14NatPred (num n) (num (n-1)) (r15CodePredSteps n) := by
  cases n with
  | zero => exact ⟨1, .tleaf _ _ _, by decide⟩
  | succ n => exact ⟨5, .tstem (.s (.stem _ _) (.leaf _) (.k _ _)), by simp [r15CodePredSteps]⟩

theorem r15CodePredC_le (n : Nat) :
    r15CodeCounted irs14NatPred (num n) (num (n-1)) 5 :=
  r15CodeCounted_mono (r15CodePredC n) (by unfold r15CodePredSteps; split <;> omega)

theorem r15CodeZeroC (n : Nat) :
    r15CodeCounted irs14NatZero (num n) (if n = 0 then tt else ff) 2 := by
  cases n with
  | zero => exact ⟨1, .tleaf _ _ _, by omega⟩
  | succ n => exact ⟨2, .tstem (.k _ _), by omega⟩

theorem r15CodeDropC (k n : Nat) :
    r15CodeCounted (r15CodeDrop k) (num n) (num (n-k)) (13*k+4) := by
  induction k with
  | zero => exact r15CodeIdC _
  | succ k ih =>
    have h := r15CodeThenC ih (r15CodePredC_le (n-k))
    simpa only [r15CodeDrop, Nat.sub_sub, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using h

theorem r15CodeIsAppC (f a : irs14Tm) :
    r15CodeCounted r15CodeIsApp (irs14TmCode (.app f a)) tt 64 := by
  exact r15CodeCounted_mono
    (r15CodeThenC (r15CodeThenC (r15CodeFstC _ _) (r15CodeDropC 3 3)) (r15CodeZeroC 0)) (by decide)

theorem r15CodeIsLitC (n : Nat) :
    r15CodeCounted r15CodeIsApp (irs14TmCode (.numeral n)) ff 64 := by
  exact r15CodeCounted_mono
    (r15CodeThenC (r15CodeThenC (r15CodeFstC _ _) (r15CodeDropC 3 14)) (r15CodeZeroC 11)) (by decide)

theorem r15CodeOpTagC (f a : irs14Tm) (tag p : Tree) (hf : irs14TmCode f = .fork tag p) :
    r15CodeCounted r15CodeOpTag (irs14TmCode (.app f a)) tag 28 := by
  have hp : r15CodeCounted fstT (irs14TmCode f) tag 3 := by
    rw [hf]
    exact r15CodeFstC tag p
  exact r15CodeThenC
    (r15CodeThenC (r15CodeSndC (num 3) (.fork (irs14TmCode f) (irs14TmCode a)))
      (r15CodeFstC (irs14TmCode f) (irs14TmCode a))) hp

theorem r15CodeIsSuccC (a : irs14Tm) :
    r15CodeCounted r15CodeIsSucc (irs14TmCode (.app .succ a)) tt 245 :=
  r15CodeThenC (r15CodeThenC (r15CodeOpTagC .succ a (num 15) .leaf rfl)
    (r15CodeDropC 15 15)) (r15CodeZeroC 0)

theorem r15CodeIsPredC (a : irs14Tm) :
    r15CodeCounted r15CodeIsSucc (irs14TmCode (.app .pred a)) ff 245 :=
  r15CodeThenC (r15CodeThenC (r15CodeOpTagC .pred a (num 16) .leaf rfl)
    (r15CodeDropC 15 16)) (r15CodeZeroC 1)

theorem r15CodeArgC (f a : irs14Tm) :
    r15CodeCounted r15CodeArg (irs14TmCode (.app f a)) (irs14TmCode a) 20 :=
  r15CodeThenC (r15CodeSndC _ _) (r15CodeSndC _ _)

theorem r15CodeTriEC {V : Type} {ρ : V → Tree} {p q s : Expr V} {a b c : Tree} {A B C : Nat}
    (hp : r15CodeExprCounted ρ p a A) (hq : r15CodeExprCounted ρ q b B)
    (hs : r15CodeExprCounted ρ s c C) :
    r15CodeExprCounted ρ (tri p q s) (.fork (.fork a b) c) (A+B+C+4) := by
  have h := r15CodeEApp (r15CodeEApp (r15CodeEConst _ _)
    (r15CodeEApp (r15CodeEApp (r15CodeEConst _ _) hp (r15CodeLeafC _)) hq
      (r15CodeStemC _ _)) (r15CodeLeafC _)) hs (r15CodeStemC _ _)
  obtain ⟨n, hn, hB⟩ := h
  exact ⟨n, hn, by omega⟩

theorem r15CodeSelectEC {V : Type} {ρ : V → Tree} {p q s : Expr V} {a b : Tree} {A B C : Nat}
    (flag : Bool) (hp : r15CodeExprCounted ρ p (if flag then tt else ff) A)
    (hq : r15CodeExprCounted ρ q a B) (hs : r15CodeExprCounted ρ s b C) :
    r15CodeExprCounted ρ (r15CodeSelectE p q s) (if flag then a else b) (A+B+C+7) := by
  have ht := r15CodeTriEC hs (r15CodeEApp (r15CodeEConst _ _) hq (r15CodeStemC .leaf a))
    (r15CodeEConst _ .leaf)
  cases flag with
  | false =>
    have h := r15CodeEApp ht hp (show r15CodeCounted _ ff b 1 from ⟨1, .tleaf _ _ _, by omega⟩)
    obtain ⟨n, hn, hB⟩ := h
    exact ⟨n, hn, by omega⟩
  | true =>
    have h := r15CodeEApp ht hp (show r15CodeCounted _ tt a 2 from ⟨2, .tstem (.k _ _), by omega⟩)
    obtain ⟨n, hn, hB⟩ := h
    exact ⟨n, hn, by omega⟩

def r15CodeFixSteps : Nat := r15CodeAbsSteps selfApp + overhead omegaBody + overhead selfApp

theorem r15CodeFixC {f fx x y : Tree} {A B : Nat}
    (hf : r15CodeCounted f (fixOf f) fx A) (h : r15CodeCounted fx x y B) :
    r15CodeCounted (fixOf f) x y (A+B+41) := by
  have habs : r15CodeExprCounted (ext (ext ρ0 f) (omegaOf f)) (abs selfApp)
      (fixOf f) (r15CodeAbsSteps selfApp) :=
    ⟨_, r15CodeAbsC _ _, Nat.le_refl _⟩
  have homega := r15CodeCLam (ρ := ext ρ0 f) (r15CodeEApp (r15CodeEVar _ (some none)) habs hf)
  have hout := r15CodeCLam (ρ := ext (ext ρ0 f) (omegaOf f)) (r15CodeEApp
    (r15CodeEApp (r15CodeEVar _ (some none)) (r15CodeEVar _ (some none)) homega)
    (r15CodeEVar _ none) h)
  obtain ⟨n, hn, hB⟩ := hout
  refine ⟨n, hn, ?_⟩
  simp only [Tree.selfApp, abs, r15CodeAbsSteps, overhead] at hB
  omega

theorem r15CodeStepC {rec : Tree} {e : r15CodeNat} {B : Nat}
    (hr : r15CodeCounted rec (irs14TmCode (r15CodeSource e)) (num (r15CodeValue e)) B)
    (op : Bool) : r15CodeCounted (lam (ext ρ0 rec) r15CodeStepBody)
      (irs14TmCode (r15CodeSource (if op then .succ e else .pred e)))
      (num (r15CodeValue (if op then .succ e else .pred e))) (B+304) := by
  cases op with
  | false =>
    have h := r15CodeCLam (ρ := ext ρ0 rec) (r15CodeEApp
      (r15CodeSelectEC false (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) (r15CodeIsPredC _))
        (r15CodeEConst _ .leaf) (r15CodeEConst _ irs14NatPred))
      (r15CodeEApp (r15CodeEVar _ (some none))
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) (r15CodeArgC .pred _)) hr)
      (r15CodePredC_le _))
    obtain ⟨n, hn, hB⟩ := h
    refine ⟨n, hn, ?_⟩
    simp only [overhead, r15CodeSelectE, tri] at hB
    omega
  | true =>
    have h := r15CodeCLam (ρ := ext ρ0 rec) (r15CodeEApp
      (r15CodeSelectEC true (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) (r15CodeIsSuccC _))
        (r15CodeEConst _ .leaf) (r15CodeEConst _ irs14NatPred))
      (r15CodeEApp (r15CodeEVar _ (some none))
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) (r15CodeArgC .succ _)) hr)
      (r15CodeLeafC _))
    obtain ⟨n, hn, hB⟩ := h
    refine ⟨n, hn, ?_⟩
    simp only [overhead, r15CodeSelectE, tri] at hB
    omega

def r15CodeEvalBudget : r15CodeNat → Nat
  | .lit _ => 328
  | .succ e | .pred e => r15CodeEvalBudget e + 626

/-- An explicit recurrence for the SAME fixed tree, including self-dispatch. -/
theorem r15CodeEvalC (e : r15CodeNat) :
    r15CodeCounted r15CodeEval (irs14TmCode (r15CodeSource e)) (num (r15CodeValue e))
      (r15CodeEvalBudget e) := by
  have first (rec : Tree) : r15CodeCounted r15CodeEvalF rec (lam (ext ρ0 rec) r15CodeEvalBody) 88 :=
    r15CodeCurryC ρ0 r15CodeEvalBody rec
  have step (rec : Tree) : r15CodeCounted r15CodeStepF rec (lam (ext ρ0 rec) r15CodeStepBody) 97 :=
    r15CodeCurryC ρ0 r15CodeStepBody rec
  induction e with
  | lit n =>
    have h := r15CodeFixC (first r15CodeEval) (r15CodeCLam (ρ := ext ρ0 r15CodeEval) (r15CodeEApp
      (r15CodeSelectEC false
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) (r15CodeIsLitC n))
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ (some none)) (step _))
        (r15CodeEConst _ _)) (r15CodeEVar _ none) (r15CodeSndC _ _)))
    obtain ⟨k, hk, hB⟩ := h
    refine ⟨k, hk, ?_⟩
    exact hB
  | succ e ih =>
    have h := r15CodeFixC (first r15CodeEval) (r15CodeCLam (ρ := ext ρ0 r15CodeEval) (r15CodeEApp
      (r15CodeSelectEC true
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) (r15CodeIsAppC .succ _))
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ (some none)) (step _))
        (r15CodeEConst _ _)) (r15CodeEVar _ none) (r15CodeStepC ih true)))
    obtain ⟨k, hk, hB⟩ := h
    refine ⟨k, hk, ?_⟩
    simp only [r15CodeEvalBudget]
    simp only [r15CodeEvalBody, r15CodeSelectE, tri, overhead] at hB
    set_option maxRecDepth 4096 in
      omega
  | pred e ih =>
    have h := r15CodeFixC (first r15CodeEval) (r15CodeCLam (ρ := ext ρ0 r15CodeEval) (r15CodeEApp
      (r15CodeSelectEC true
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) (r15CodeIsAppC .pred _))
        (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ (some none)) (step _))
        (r15CodeEConst _ _)) (r15CodeEVar _ none) (r15CodeStepC ih false)))
    obtain ⟨k, hk, hB⟩ := h
    refine ⟨k, hk, ?_⟩
    simp only [r15CodeEvalBudget]
    simp only [r15CodeEvalBody, r15CodeSelectE, tri, overhead] at hB
    set_option maxRecDepth 4096 in
      omega

theorem r15CodeForkEC {V : Type} {ρ : V → Tree} {p q : Expr V} {a b : Tree} {A B : Nat}
    (hp : r15CodeExprCounted ρ p a A) (hq : r15CodeExprCounted ρ q b B) :
    r15CodeExprCounted ρ (r15CodeForkE p q) (.fork a b) (A+B+2) := by
  have h := r15CodeEApp (r15CodeEApp (r15CodeEConst _ _) hp (r15CodeLeafC _)) hq (r15CodeStemC _ _)
  obtain ⟨n, hn, hB⟩ := h
  exact ⟨n, hn, by omega⟩

theorem r15CodePackC (n : Nat) :
    r15CodeCounted r15CodePack (num n) (.fork (irs14TmCode (.numeral n)) (.fork .leaf (num n))) 25 :=
  r15CodeCLam (ρ := ρ0) (r15CodeForkEC (r15CodeForkEC (r15CodeEConst _ _) (r15CodeEVar _ none))
    (r15CodeForkEC (r15CodeEConst _ _) (r15CodeEVar _ none)))

theorem r15CodeTransformC (e : r15CodeNat) (δ : Nat → Tree) :
    r15CodeCounted r15CodeTransform (irs14TmCode (r15CodeSource e))
      (.fork (irs14TmCode (r15CodeFolded e)) (irs14FullC δ (r15CodeFolded e)))
      (r15CodeEvalBudget e+33) := by
  simpa only [r15CodeTransform, r15CodeFolded, irs14FullC, irs14FullTmpl, ircK,
    IrcT.plug, IrcT.plug_ofTree, Nat.add_assoc] using r15CodeThenC (r15CodeEvalC e) (r15CodePackC _)

theorem r15CodeRunC {ast exe y : Tree} {B : Nat} (h : r15CodeCounted exe .leaf y B) :
    r15CodeCounted r15CodeRun (.fork ast exe) y (B+14) := by
  have hc := r15CodeCLam (ρ := ρ0) (x := .fork ast exe) (r15CodeEApp
    (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) (r15CodeSndC ast exe))
    (r15CodeEConst _ _) h)
  obtain ⟨n, hn, hB⟩ := hc
  refine ⟨n, hn, ?_⟩
  try simp only [overhead] at hB
  omega

theorem r15CodeQuoteC (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    r15CodeCounted (irs14FullC δ (.box (r15CodeSource e))) γ (r15CodeQuote e δ) 1 := by
  refine ⟨1, ?_, by omega⟩
  have h : EvalC (irs14FullC δ (.box (r15CodeSource e))) γ
      (.fork ((irs14FullAstT 0 (r15CodeSource e)).plug δ) (irs14FullC δ (r15CodeSource e))) 1 := .k _ _
  simpa only [r15CodeQuote, r15CodeSource_ast] using h

theorem r15CodeClientC (e : r15CodeNat) (δ : Nat → Tree) :
    r15CodeCounted r15CodeClient (r15CodeQuote e δ) (num (r15CodeValue e))
      (r15CodeEvalBudget e+67) := by
  have hk : r15CodeCounted (irs14FullC δ (r15CodeFolded e)) .leaf (num (r15CodeValue e)) 1 := by
    simpa only [r15CodeFolded, irs14FullC, irs14FullTmpl, ircK, IrcT.plug,
      IrcT.plug_ofTree] using r15CodeKC (num (r15CodeValue e)) .leaf
  have h := r15CodeThenC
    (r15CodeThenC (r15CodeFstC (irs14TmCode (r15CodeSource e)) (irs14FullC δ (r15CodeSource e)))
      (r15CodeTransformC e δ))
    (r15CodeRunC (ast := irs14TmCode (r15CodeFolded e)) hk)
  obtain ⟨n, hn, hB⟩ := h
  exact ⟨n, hn, by omega⟩

theorem r15CodeReflectC (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    r15CodeCounted (r15CodeReflect e δ) γ (num (r15CodeValue e)) (r15CodeEvalBudget e+76) := by
  obtain ⟨n, hn, hB⟩ := r15CodeThenC (r15CodeQuoteC e δ γ) (r15CodeClientC e δ)
  exact ⟨n, hn, by omega⟩

def r15CodeDepth : r15CodeNat → Nat
  | .lit _ => 0
  | .succ e | .pred e => r15CodeDepth e + 1

def r15CodeLiteral : r15CodeNat → Nat
  | .lit n => n
  | .succ e | .pred e => r15CodeLiteral e

def r15CodeSuccs : r15CodeNat → Nat
  | .lit _ => 0
  | .succ e => r15CodeSuccs e + 1
  | .pred e => r15CodeSuccs e

theorem r15CodeSuccs_leDepth (e : r15CodeNat) : r15CodeSuccs e ≤ r15CodeDepth e := by
  induction e <;> simp_all [r15CodeSuccs, r15CodeDepth] <;> omega

theorem r15CodeValue_le (e : r15CodeNat) : r15CodeValue e ≤ r15CodeLiteral e+r15CodeSuccs e := by
  induction e <;> simp_all [r15CodeValue, r15CodeLiteral, r15CodeSuccs] <;> omega

inductive r15CodeBelow : r15CodeNat → r15CodeNat → Prop where
  | refl (e) : r15CodeBelow e e
  | succ {a e} : r15CodeBelow a e → r15CodeBelow a (.succ e)
  | pred {a e} : r15CodeBelow a e → r15CodeBelow a (.pred e)

/-- Every intermediate unary numeral is bounded by the initial payload plus
the number of successor constructors, even through saturating predecessors. -/
theorem r15CodeIntermediate_le {a e : r15CodeNat} (h : r15CodeBelow a e) :
    r15CodeValue a ≤ r15CodeLiteral e+r15CodeSuccs e := by
  induction h with
  | refl => exact r15CodeValue_le _
  | succ h ih => simp only [r15CodeLiteral, r15CodeSuccs]; omega
  | pred h ih => exact ih

theorem r15CodeNumSize (n : Nat) : (num n).size = n+1 := by
  induction n <;> simp_all [num, Tree.size]

/-- Exact encoded source size, including unary payload and all tested tags. -/
theorem r15CodeSourceSize (e : r15CodeNat) :
    (irs14TmCode (r15CodeSource e)).size+r15CodeSuccs e =
      r15CodeLiteral e+17+25*r15CodeDepth e := by
  induction e <;>
    simp_all [r15CodeSource, irs14TmCode, Tree.size, r15CodeNumSize,
      r15CodeLiteral, r15CodeDepth, r15CodeSuccs] <;> omega

theorem r15CodeSourceSize_lower (e : r15CodeNat) :
    24*r15CodeDepth e + r15CodeLiteral e + 17 ≤ (irs14TmCode (r15CodeSource e)).size := by
  induction e <;>
    simp_all [r15CodeSource, irs14TmCode, Tree.size, r15CodeNumSize,
      r15CodeLiteral, r15CodeDepth] <;> omega

/-- Expanded output-tree size is separate from rule count and heap allocation.
The two delivered numeral occurrences are both included in this size. -/
theorem r15CodeExpandedOutput_le (e : r15CodeNat) (δ : Nat → Tree) :
    (Tree.fork (irs14TmCode (r15CodeFolded e)) (irs14FullC δ (r15CodeFolded e))).size ≤
      2*(irs14TmCode (r15CodeSource e)).size := by
  have hv := r15CodeValue_le e
  have hc := r15CodeSuccs_leDepth e
  have hs := r15CodeSourceSize_lower e
  simp only [r15CodeFolded, irs14TmCode, irs14FullC, irs14FullTmpl, ircK,
    IrcT.plug, IrcT.plug_ofTree, Tree.size, r15CodeNumSize]
  omega

theorem r15CodeEvalBudget_closed (e : r15CodeNat) : r15CodeEvalBudget e = 626*r15CodeDepth e+328 := by
  induction e <;> simp_all [r15CodeEvalBudget, r15CodeDepth] <;> omega

/-- A closed semantic-step bound funds the actual quote/transform/invoke client.
This counts invocation of the newly generated executable, not just production. -/
theorem r15CodeReflect_sourceSize (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    r15CodeCounted (r15CodeReflect e δ) γ (num (r15CodeValue e))
      (32*(irs14TmCode (r15CodeSource e)).size) := by
  apply r15CodeCounted_mono (r15CodeReflectC e δ γ)
  have hs := r15CodeSourceSize_lower e
  rw [r15CodeEvalBudget_closed]
  omega

end TreeCalculus

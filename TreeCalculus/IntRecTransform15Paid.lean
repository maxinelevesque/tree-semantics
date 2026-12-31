/-
# Counted validated transformation and actual generated-code use

The checked gate calls the unchanged reviewed transformer. The paid receiver
then invokes its returned executable and retains the exact output AST beside
the result. Invalid arbitrary trees return leaf, distinct from every success
pair. Explicit source-size allowances fund these actual `EvalC` runs and
provide sufficient native interpreter fuel. No payment/cost field assumes
an endpoint, and source equality is not used to manufacture a runtime bound.

Not proved here. This is a semantic-step allowance, not external payment
authentication, controller integration, allocation, peak space, physical
time, or open/full-language compilation. Those goals remain active.
-/
import TreeCalculus.IntRecTransform15Validate

namespace TreeCalculus
open Tree Expr

theorem r15CodeRecognize_bad (t : Tree)
    (hbad : ¬ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e)) :
    r15CodeRecognize t = false := by
  cases h : r15CodeRecognize t
  · rfl
  · exact False.elim (hbad ((r15CodeRecognize_spec t).mp h))

theorem r15CodeCheckedC_valid (e : r15CodeNat) (δ : Nat → Tree) :
    r15CodeCounted r15CodeChecked (irs14TmCode (r15CodeSource e))
      (.fork (irs14TmCode (r15CodeFolded e)) (irs14FullC δ (r15CodeFolded e)))
      (10000*(irs14TmCode (r15CodeSource e)).size+r15CodeEvalBudget e+63) := by
  have hv : r15CodeCounted r15CodeValidateT (irs14TmCode (r15CodeSource e)) tt
      (10000*(irs14TmCode (r15CodeSource e)).size) := by
    simpa [r15CodeRecognize_complete, r15CodeBit] using
      r15CodeValidateC (irs14TmCode (r15CodeSource e))
  have h := r15CodeCLam (ρ := ρ0) (r15CodeEApp
    (r15CodeSelectEC true (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) hv)
      (r15CodeEConst _ r15CodeTransform) (r15CodeEConst _ (.fork .leaf .leaf)))
    (r15CodeEVar _ none) (r15CodeTransformC e δ))
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  simp only [overhead, r15CodeSelectE, tri] at hB
  omega

theorem r15CodeCheckedC_reject (t : Tree)
    (hbad : ¬ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e)) :
    r15CodeCounted r15CodeChecked t .leaf (10000*t.size+31) := by
  have hv : r15CodeCounted r15CodeValidateT t ff (10000*t.size) := by
    simpa [r15CodeRecognize_bad t hbad, r15CodeBit] using r15CodeValidateC t
  have h := r15CodeCLam (ρ := ρ0) (r15CodeEApp
    (r15CodeSelectEC false (r15CodeEApp (r15CodeEConst _ _) (r15CodeEVar _ none) hv)
      (r15CodeEConst _ r15CodeTransform) (r15CodeEConst _ (.fork .leaf .leaf)))
    (r15CodeEVar _ none) (r15CodeKC .leaf t))
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  simp only [overhead, r15CodeSelectE, tri] at hB
  omega

def r15CodeGateAllowance (t : Tree) : Nat := 10032*t.size+100

theorem r15CodeGateC (t : Tree) : ∃ r, r15CodeCounted r15CodeChecked t r (r15CodeGateAllowance t) ∧
    (r = .leaf ↔ ¬ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e)) := by
  cases h : r15CodeRecognize t
  · have hb : ¬ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e) := by
      intro he; have ht := (r15CodeRecognize_spec t).mpr he; simp_all
    exact ⟨.leaf, r15CodeCounted_mono (r15CodeCheckedC_reject t hb) (by unfold r15CodeGateAllowance; omega),
      ⟨fun _ => hb, fun _ => rfl⟩⟩
  · obtain ⟨e, he⟩ := (r15CodeRecognize_spec t).mp h
    subst t
    refine ⟨_, r15CodeCounted_mono (r15CodeCheckedC_valid e (fun _ => .leaf)) ?_, ?_⟩
    · have hs := r15CodeSourceSize_lower e
      rw [r15CodeEvalBudget_closed]
      unfold r15CodeGateAllowance
      omega
    · constructor
      · intro he; cases he
      · intro hbad; exact False.elim (hbad ⟨e, rfl⟩)

/-- The receiver derives source identity, typing and the same-source executable
from its actual checked return; none is an assumed installation field. -/
theorem r15CodeChecked_typed (δ : Nat → Tree) {t ast exe : Tree}
    (h : Eval r15CodeChecked t (.fork ast exe)) :
    ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e) ∧
      ast = irs14TmCode (r15CodeFolded e) ∧ exe = irs14FullC δ (r15CodeFolded e) ∧
      irs14Has [] [] (r15CodeFolded e) .nat ∧
      irs14FullObsEq irs14FullC [] [] (r15CodeSource e) (r15CodeFolded e) .nat := by
  obtain ⟨e, he⟩ := r15CodeChecked_noFalseAccept t ast exe h
  subst t
  have hv := Tree.fork.inj (h.det (r15CodeChecked_valid e δ))
  exact ⟨e, rfl, hv.1, hv.2, r15CodeFolded_typed e [] [], r15CodeObservation_preserved e [] []⟩

/-- Invoke the generated executable and retain the actual associated AST. -/
def r15CodeInvokeBody : Expr (Option (Option Empty)) :=
  r15CodeForkE (.var (some none)) (.app (.var none) (.const .leaf))
def r15CodeInvokePair : Tree := lam ρ0 (abs r15CodeInvokeBody)

/-- Leaf rejection does not execute any code. Malformed stems are also rejected. -/
def r15CodeSafeRun : Tree := .fork (.fork .leaf (.fork .leaf .leaf)) r15CodeInvokePair

theorem r15CodeSafeRunC {ast exe y : Tree} {B : Nat}
    (h : r15CodeCounted exe .leaf y B) :
    r15CodeCounted r15CodeSafeRun (.fork ast exe) (.fork ast y) (B+47) := by
  have hs := r15CodeCLam (ρ := ext ρ0 ast) (r15CodeForkEC (r15CodeEVar _ (some none))
    (r15CodeEApp (r15CodeEVar _ none) (r15CodeEConst _ _) h))
  have hc := r15CodeTForkC (w := .leaf) (p := .fork .leaf .leaf)
    (r15CodeCurryC ρ0 r15CodeInvokeBody ast) hs
  obtain ⟨n, hn, hB⟩ := hc
  refine ⟨n, hn, ?_⟩
  simp only [r15CodeCurrySteps, r15CodeInvokeBody, r15CodeForkE, abs,
    r15CodeAbsSteps, overhead] at hB
  omega

theorem r15CodeSafeRun_rejectC : r15CodeCounted r15CodeSafeRun .leaf .leaf 1 :=
  ⟨1, .tleaf _ _ _, Nat.le_refl _⟩

def r15CodePaid : Tree := r15CodeThen r15CodeSafeRun r15CodeChecked
def r15CodePaidAllowance (t : Tree) : Nat := 10032*t.size+300

/-- Validation, the SAME transform, AST construction, and actual invocation are
all charged. The output is a success pair, never the leaf rejection marker. -/
theorem r15CodePaidC_valid (e : r15CodeNat) (δ : Nat → Tree) :
    r15CodeCounted r15CodePaid (irs14TmCode (r15CodeSource e))
      (.fork (irs14TmCode (r15CodeFolded e)) (num (r15CodeValue e)))
      (r15CodePaidAllowance (irs14TmCode (r15CodeSource e))) := by
  have hk : r15CodeCounted (irs14FullC δ (r15CodeFolded e)) .leaf (num (r15CodeValue e)) 1 := by
    simpa only [r15CodeFolded, irs14FullC, irs14FullTmpl, ircK, IrcT.plug,
      IrcT.plug_ofTree] using r15CodeKC (num (r15CodeValue e)) .leaf
  apply r15CodeCounted_mono (r15CodeThenC (r15CodeCheckedC_valid e δ) (r15CodeSafeRunC hk))
  have hs := r15CodeSourceSize_lower e
  rw [r15CodeEvalBudget_closed]
  unfold r15CodePaidAllowance
  omega

theorem r15CodePaidC_reject (t : Tree)
    (hbad : ¬ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e)) :
    r15CodeCounted r15CodePaid t .leaf (r15CodePaidAllowance t) := by
  apply r15CodeCounted_mono (r15CodeThenC (r15CodeCheckedC_reject t hbad) r15CodeSafeRun_rejectC)
  unfold r15CodePaidAllowance
  omega

/-- A closed actual receiver allowance for arbitrary trees, including malformed
ones. The statement supplies a run/count, not an assumed totality field. -/
theorem r15CodePaid_totalC (t : Tree) : ∃ r, r15CodeCounted r15CodePaid t r (r15CodePaidAllowance t) := by
  cases h : r15CodeRecognize t
  · have hb : ¬ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e) := by
      intro he; have ht := (r15CodeRecognize_spec t).mpr he; simp_all
    exact ⟨.leaf, r15CodePaidC_reject t hb⟩
  · obtain ⟨e, he⟩ := (r15CodeRecognize_spec t).mp h
    subst t
    exact ⟨_, r15CodePaidC_valid e (fun _ => .leaf)⟩

theorem r15CodePaid_noFalseAccept (t ast y : Tree) (h : Eval r15CodePaid t (.fork ast y)) :
    ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e) ∧
      ast = irs14TmCode (r15CodeFolded e) ∧ y = num (r15CodeValue e) := by
  cases hr : r15CodeRecognize t
  · have hb : ¬ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e) := by
      intro he; have ht := (r15CodeRecognize_spec t).mpr he; simp_all
    cases h.det (r15CodeCounted_eval (r15CodePaidC_reject t hb))
  · obtain ⟨e, he⟩ := (r15CodeRecognize_spec t).mp hr
    subst t
    have hv := Tree.fork.inj (h.det (r15CodeCounted_eval (r15CodePaidC_valid e (fun _ => .leaf))))
    exact ⟨e, rfl, hv.1, hv.2⟩

/-- An explicit sufficient interpreter budget; no code equality substitutes
for this counted derivation. Smaller allowances are not promised to succeed. -/
theorem r15CodePaid_fuel (e : r15CodeNat) (δ : Nat → Tree) :
    Tree.ap (r15CodePaidAllowance (irs14TmCode (r15CodeSource e))) r15CodePaid
      (irs14TmCode (r15CodeSource e)) =
      some (.fork (irs14TmCode (r15CodeFolded e)) (num (r15CodeValue e))) := by
  obtain ⟨n, hn, hB⟩ := r15CodePaidC_valid e δ
  exact Tree.ap_mono_le hB hn.ap

theorem r15CodePaid_rejectFuel (t : Tree)
    (hbad : ¬ ∃ e : r15CodeNat, t = irs14TmCode (r15CodeSource e)) :
    Tree.ap (r15CodePaidAllowance t) r15CodePaid t = some .leaf := by
  obtain ⟨n, hn, hB⟩ := r15CodePaidC_reject t hbad
  exact Tree.ap_mono_le hB hn.ap

/-- The original native quotation is charged before the validated receiver.
Its old executable is ignored; actual received ASTs go through the gate. -/
def r15CodePaidClient : Tree := r15CodeThen r15CodePaid fstT
noncomputable def r15CodePaidReflect (e : r15CodeNat) (δ : Nat → Tree) : Tree :=
  r15CodeThen r15CodePaidClient (irs14FullC δ (.box (r15CodeSource e)))

theorem r15CodePaidReflectC (e : r15CodeNat) (δ : Nat → Tree) (γ : Tree) :
    r15CodeCounted (r15CodePaidReflect e δ) γ
      (.fork (irs14TmCode (r15CodeFolded e)) (num (r15CodeValue e)))
      (10032*(irs14TmCode (r15CodeSource e)).size+320) := by
  have h := r15CodeThenC (r15CodeQuoteC e δ γ)
    (r15CodeThenC (r15CodeFstC _ _) (r15CodePaidC_valid e δ))
  obtain ⟨n, hn, hB⟩ := h
  refine ⟨n, hn, ?_⟩
  unfold r15CodePaidAllowance at hB
  set_option maxRecDepth 4096 in
    omega

/-- The review's lower-tag false-positive is now rejected by an actual run. -/
def r15CodeBadTag : Tree := .fork (num 2)
  (.fork (irs14TmCode .succ) (irs14TmCode (.numeral 0)))

theorem r15CodeBadTag_reject :
    r15CodeCounted r15CodePaid r15CodeBadTag .leaf (r15CodePaidAllowance r15CodeBadTag) := by
  apply r15CodePaidC_reject
  intro he
  have hr := (r15CodeRecognize_spec r15CodeBadTag).mpr he
  have hf : r15CodeRecognize r15CodeBadTag = false := by decide
  simp_all

theorem r15CodePaidC_false (t : Tree) (hf : r15CodeRecognize t = false) :
    r15CodeCounted r15CodePaid t .leaf (r15CodePaidAllowance t) := by
  apply r15CodePaidC_reject
  intro he
  have hr := (r15CodeRecognize_spec t).mpr he
  simp_all

/-- Wrong nullary operator payload, despite the correct successor tag. -/
def r15CodeBadOp : Tree := .fork (num 3)
  (.fork (.fork (num 15) (.stem .leaf)) (irs14TmCode (.numeral 0)))

/-- Correct numeral tag with a non-unary numeral payload. -/
def r15CodeBadNumeral : Tree := .fork (num 14) (.fork .leaf .leaf)

theorem r15CodeBadOp_reject :
    r15CodeCounted r15CodePaid r15CodeBadOp .leaf (r15CodePaidAllowance r15CodeBadOp) :=
  r15CodePaidC_false _ (by decide)

theorem r15CodeBadNumeral_reject :
    r15CodeCounted r15CodePaid r15CodeBadNumeral .leaf (r15CodePaidAllowance r15CodeBadNumeral) :=
  r15CodePaidC_false _ (by decide)

theorem r15CodePaidExample (δ : Nat → Tree) (γ : Tree) :
    r15CodeCounted (r15CodePaidReflect r15CodeExample δ) γ
      (.fork (irs14TmCode (.numeral 8)) (num 8))
      (10032*(irs14TmCode (r15CodeSource r15CodeExample)).size+320) := by
  simpa only [r15CodeFolded, r15CodeExample, r15CodeValue] using r15CodePaidReflectC r15CodeExample δ γ

end TreeCalculus

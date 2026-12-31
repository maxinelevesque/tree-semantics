/-
# Own-box adequacy and computed-sentence evaluation

**`gbe14OwnBox_true`** identifies the separately named own box with the
new checker's bounded proofs, under unchanged `gpwTrue gpbAx` truth.
**`gbe14OwnComputed_eval`** is an evaluator-then-search wrapper: it runs
`f x` to obtain the sentence and then searches the own checker. It is not a
quoted-sentence abbreviation. **`gbe14OwnCon_boxed`** proves an actual own
reflection theorem and then boxes it using an actual own certificate.

Own monotonicity, distribution and inner necessitation have checked object
certificates, with exact costs in the stored binary numerals and sentences.
The separately named `*_true` results also record their semantic meaning.

Not proved here. No `GpwSys` instance, cheap computed-sentence object
congruence, object diagonal directions or new-system sixteen-cell table.
These require further checked object rules, not reinterpretation of old boxes.
-/
import TreeCalculus.GatBoundConExecOwnProg

namespace TreeCalculus
namespace Gat

/-- **Object own-box monotonicity**, with literal checked certificate cost. -/
theorem gbe14OwnMono_prv (S : Tree) {a b : Nat} (φ : Tree) (hab : a ≤ b) :
    gbe14OwnPrv S (φ.size + (gpwN a).size + (gpwN b).size + 11)
      (gpwImp (gbe14OwnBox S a φ) (gbe14OwnBox S b φ)) := by
  let pl := Tree.fork .leaf (.fork (gpwN a) (.fork (gpwN b) φ))
  have hc : gbe14OwnLawC S (gbe14OwnLaw pl) pl =
      some (gpwImp (gbe14OwnBox S a φ) (gbe14OwnBox S b φ),(gbe14OwnLaw pl).size) := by
    simp [pl,gbe14OwnLawC,gbe14OwnBox,gpwVal_N,hab]
  refine ⟨_,_,.law hc,?_⟩
  simp only [pl,gbe14OwnLaw,Tree.num,Tree.size]
  omega

/-- **Object distribution**, checked using MP's exact grade arithmetic. -/
theorem gbe14OwnDist_prv (S : Tree) (a b : Nat) (φ ψ : Tree) :
    gbe14OwnPrv S (φ.size + ψ.size + (gpwN a).size + (gpwN b).size
      + (gpwN (a+b+5)).size + 14)
      (gpwImp (gbe14OwnBox S a (gpwImp φ ψ))
        (gpwImp (gbe14OwnBox S b φ) (gbe14OwnBox S (a+b+5) ψ))) := by
  let pl := Tree.fork (.stem .leaf) (.fork (gpwN a) (.fork (gpwN b)
    (.fork (gpwN (a+b+5)) (.fork φ ψ))))
  have hc : gbe14OwnLawC S (gbe14OwnLaw pl) pl =
      some (gpwImp (gbe14OwnBox S a (gpwImp φ ψ))
        (gpwImp (gbe14OwnBox S b φ) (gbe14OwnBox S (a+b+5) ψ)),(gbe14OwnLaw pl).size) := by
    simp [pl,gbe14OwnLawC,gbe14OwnBox,gpwVal_N]
  refine ⟨_,_,.law hc,?_⟩
  simp only [pl,gbe14OwnLaw,Tree.num,Tree.size]
  omega

/-- **Object inner necessitation**, from a numerically checked grade guard. -/
theorem gbe14OwnInner_prv (S : Tree) (k : Nat) (φ : Tree) :
    gbe14OwnPrv S (φ.size + (gpwN k).size + (gpwN (k+(gpwN k).size+6)).size + 13)
      (gpwImp (gbe14OwnBox S k φ)
        (gbe14OwnBox S (k+(gpwN k).size+6) (gbe14OwnBox S k φ))) := by
  let pl := Tree.fork (.stem (.stem .leaf))
    (.fork (gpwN k) (.fork (gpwN (k+(gpwN k).size+6)) φ))
  have hc : gbe14OwnLawC S (gbe14OwnLaw pl) pl =
      some (gpwImp (gbe14OwnBox S k φ)
        (gbe14OwnBox S (k+(gpwN k).size+6) (gbe14OwnBox S k φ)),(gbe14OwnLaw pl).size) := by
    simp [pl,gbe14OwnLawC,gbe14OwnBox,gpwVal_N]
  refine ⟨_,_,.law hc,?_⟩
  simp only [pl,gbe14OwnLaw,Tree.num,Tree.size]
  omega

/-- Propositional infrastructure in the separate own system. -/
def gbe14OwnProp (S : Tree) : GpwProp where
  Sen := Tree
  imp := gpwImp
  Pf := gbe14OwnPrv S
  mono := fun h p => gbe14OwnPrv_mono h p
  sz := Tree.size
  κI := 3
  szImp := fun φ ψ => by simp only [gpwImp,Tree.size]; omega
  cMP := 5
  mp := gbe14OwnPrv_mp
  κK := 3
  axK := fun φ ψ => gbe14OwnInclude (gbsInclude (gpwPrv_K gpbAx φ ψ))
  κS := 5
  axS := fun φ ψ χ => gbe14OwnInclude (gbsInclude (gpwPrv_S gpbAx φ ψ χ))

/-- **Adequacy for the final quoted own box.** -/
theorem gbe14OwnBox_true (k : Nat) (φ : Tree) :
    gpwTrue gpbAx (gbe14OwnBox gbe14OwnSearchT k φ) ↔
      gbe14OwnPrv gbe14OwnSearchT k φ := by
  change (∃ n, Tree.ap n gbe14OwnSearchT (.fork (gpwN k) φ) = some Tree.tt) ↔ _
  rw [← Tree.eval_iff_ap, gbe14OwnSearch_tt, gpwVal_N]

/-- **Adequacy for computed sentences**, including divergent computations. -/
theorem gbe14OwnComputed_true (kN f x : Tree) :
    gpwTrue gpbAx (gbe14OwnComputedQ gbe14OwnSearchT kN f x) ↔
      ∃ φ, Tree.Eval f x φ ∧ gbe14OwnPrv gbe14OwnSearchT (gpwVal kN) φ := by
  change (∃ n, Tree.ap n (gbe14OwnComputedT gbe14OwnSearchT kN) (.fork f x) = some Tree.tt) ↔ _
  rw [← Tree.eval_iff_ap, gbe14OwnComputed_eval]
  constructor
  · rintro ⟨φ,hφ,hS⟩
    exact ⟨φ,hφ,(gbe14OwnSearch_tt _ _).1 hS⟩
  · rintro ⟨φ,hφ,hS⟩
    exact ⟨φ,hφ,(gbe14OwnSearch_tt _ _).2 hS⟩

/-- Semantic monotonicity follows from own certificates, never from old boxes. -/
theorem gbe14OwnMono_true {a b : Nat} (φ : Tree) (hab : a ≤ b) :
    gpwTrue gpbAx (gpwImp (gbe14OwnBox gbe14OwnSearchT a φ)
      (gbe14OwnBox gbe14OwnSearchT b φ)) := by
  intro h
  exact (gbe14OwnBox_true _ _).2 (gbe14OwnPrv_mono hab ((gbe14OwnBox_true _ _).1 h))

/-- Semantic distribution uses the own MP constructor's exact five-node overhead. -/
theorem gbe14OwnDist_true (a b : Nat) (φ ψ : Tree) :
    gpwTrue gpbAx (gpwImp (gbe14OwnBox gbe14OwnSearchT a (gpwImp φ ψ))
      (gpwImp (gbe14OwnBox gbe14OwnSearchT b φ)
        (gbe14OwnBox gbe14OwnSearchT (a+b+5) ψ))) := by
  intro h1 h2
  exact (gbe14OwnBox_true _ _).2 (gbe14OwnPrv_mp
    ((gbe14OwnBox_true _ _).1 h1) ((gbe14OwnBox_true _ _).1 h2))

/-- Semantic inner necessitation has a grade overhead bounded by numeral size. -/
theorem gbe14OwnInner_true (k : Nat) (φ : Tree) :
    gpwTrue gpbAx (gpwImp (gbe14OwnBox gbe14OwnSearchT k φ)
      (gbe14OwnBox gbe14OwnSearchT (k+(gpwN k).size+6)
        (gbe14OwnBox gbe14OwnSearchT k φ))) := by
  intro h
  exact (gbe14OwnBox_true _ _).2
    (gbe14OwnNec_prv ((gbe14OwnBox_true _ _).1 h) (Nat.le_refl k))

/-- An actual own-reflection theorem is boxed with an actual own certificate. -/
theorem gbe14OwnCon_boxed (k : Nat) :
    let m := k + (gpwN k).size + 10
    gbe14OwnPrv gbe14OwnSearchT (m + (gpwN m).size + 6)
      (gbe14OwnBox gbe14OwnSearchT m (gbe14OwnCon gbe14OwnSearchT k)) := by
  dsimp only
  exact gbe14OwnNec_prv (gbe14OwnCon_prv gbe14OwnSearchT k) (Nat.le_refl _)

/-- A concrete inhabited own-system example, after guard checking and search adequacy. -/
theorem gbe14OwnExample :
    gbe14OwnPrv gbe14OwnSearchT (0 + (gpwN 0).size + 10)
      (gbe14OwnCon gbe14OwnSearchT 0) ∧
    Tree.Eval gbe14OwnSearchT
      (.fork (gpwN (0 + (gpwN 0).size + 10)) (gbe14OwnCon gbe14OwnSearchT 0)) Tree.tt := by
  have h := gbe14OwnCon_prv gbe14OwnSearchT 0
  exact ⟨h,(gbe14OwnSearch_tt _ _).2 (by simpa only [gpwVal_N] using h)⟩
/-- The new reflection certificate is not an old S₁ certificate. -/
theorem gbe14OwnRefl_oldChk_none (kN φ w : Tree) :
    gpwChk gpbAx .leaf (gbe14OwnRefl kN φ w) = none := by
  rfl

/-- Old necessitation explicitly rejects that same new reflection certificate.
The separate own necessitation theorem does not supply an old S₁ box. -/
theorem gbe14OwnRefl_oldNec_none (a kN φ w : Tree) :
    gpwChk gpbAx .leaf (gpwPNec a (gbe14OwnRefl kN φ w)) = none := by
  rfl


end Gat
end TreeCalculus

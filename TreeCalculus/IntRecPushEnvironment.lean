/-
# The actual environment closes source AST and executable together

UNCOMPILED draft. Capturing a finite ordinary Nat environment is represented
by source lambda/application, in nearest-variable-first order, and by the
literal matching compiler constructors. This avoids expanding beta
substitution: output syntax retains the bindings. The environment numbers
occur in BOTH actual output slots. A direct CBN proof interprets arbitrary
realizing thunk environments, not merely syntactically closed numerals.

Not proved here. This capture representation is not a categorical exposure
law; modal capture is outside the runtime grammar. Rule counts and expanded
output sizes are distinct from physical copying and allocation.
-/
import TreeCalculus.IntRecPushCertified

namespace TreeCalculus
open Tree

def irpRealizes (d : Nat) (ρ : Nat → Nat) (γ : Tree) : Prop :=
  ∀ i, i < d → ∃ a, Eval (ircProj i) γ a ∧ Eval irs14Force a (num (ρ i))

/-- Direct CBN source execution under arbitrary actual realizing thunks. -/
theorem irpNatSource_run (e : irpNat) : ∀ d, irpNatNeed e ≤ d →
    ∀ ρ γ, irpRealizes d ρ γ → ∀ δ,
      Eval (irs14FullC δ (irpNatSource e)) γ (num (irpNatValue ρ e)) := by
  induction e with
  | var i =>
      intro d hd ρ γ hγ δ
      obtain ⟨a, ha, hv⟩ := hγ i (by change i+1 ≤ d at hd; omega)
      simpa only [irpNatSource, irpNatValue, irs14FullC, irs14FullTmpl, ircS, ircK,
        IrcT.plug, IrcT.plug_ofTree] using (Eval.s (Eval.k irs14Force γ) ha hv)
  | lit n => intro d hd ρ γ hγ δ; exact irs14Full_numeral δ γ n
  | succ e ih =>
      intro d hd ρ γ hγ δ
      apply irs14Full_app
      · exact Eval.k _ _
      · exact irs14FullNatSucc _ (irs14Force_eval (ih d hd ρ γ hγ δ))
  | pred e ih =>
      intro d hd ρ γ hγ δ
      apply irs14Full_app
      · exact Eval.k _ _
      · exact irs14FullNatPred _ (irs14Force_eval (ih d hd ρ γ hγ δ))
  | letE a b ih ih' =>
      intro d hd ρ γ hγ δ
      have ha : irpNatNeed a ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
      have hb : irpNatNeed b ≤ d+1 := by
        have := Nat.le_trans (Nat.le_max_right (irpNatNeed a) (irpNatNeed b - 1)) hd
        omega
      have hγ' : irpRealizes (d+1) (irpNatCons (irpNatValue ρ a) ρ)
          (.fork γ (.fork (irs14FullC δ (irpNatSource a)) γ)) := by
        intro i hi
        cases i with
        | zero => exact ⟨_, ircProj_eval_zero _ _, irs14Force_eval (ih d ha ρ γ hγ δ)⟩
        | succ i =>
            obtain ⟨v, hv, hval⟩ := hγ i (by omega)
            exact ⟨v, ircProj_eval_succ hv, hval⟩
      exact irs14Full_beta (ih' (d+1) hb _ _ hγ' δ)

theorem irpNatCompile_run (e : irpNat) (d : Nat) (hd : irpNatNeed e ≤ d)
    (ρ : Nat → Nat) (γ : Tree) (hγ : irpRealizes d ρ γ) :
    Eval (irpNatCompile e) γ (num (irpNatValue ρ e)) := by
  rw [irpNatCompile_source e (fun _ => .leaf)]
  exact irpNatSource_run e d hd ρ γ hγ _

/-- Environment capture is an explicit source binding, not an unproved
literal optimizer/substitution-natural law. -/
def irpCloseSource : List Nat → irs14Tm → irs14Tm
  | [], M => M
  | n :: ns, M => irpCloseSource ns (.app (.lam .nat M) (.numeral n))

def irpCloseNat : List Nat → irpNat → irpNat
  | [], e => e
  | n :: ns, e => irpCloseNat ns (.letE (.lit n) e)

def irpCloseCode : List Nat → Tree → Tree
  | [], c => c
  | n :: ns, c => irpCloseCode ns (irpApply (irpLam c) (irpK (num n)))

def irpWrapAst (n ast : Tree) : Tree :=
  .fork (num 3) (.fork (.fork (num 2) (.fork (irs14TyCode .nat) ast)) (.fork (num 14) n))

def irpCloseAst : List Nat → Tree → Tree
  | [], ast => ast
  | n :: ns, ast => irpCloseAst ns (irpWrapAst (num n) ast)

def irpCloseValues : List Nat → (Nat → Nat) → Nat → Nat
  | [], ρ => ρ
  | n :: ns, ρ => irpNatCons n (irpCloseValues ns ρ)

theorem irpCloseNat_source (ns : List Nat) (e : irpNat) :
    irpNatSource (irpCloseNat ns e) = irpCloseSource ns (irpNatSource e) := by
  induction ns generalizing e <;> simp_all [irpCloseNat, irpCloseSource, irpNatSource]

theorem irpCloseNat_compile (ns : List Nat) (e : irpNat) :
    irpNatCompile (irpCloseNat ns e) = irpCloseCode ns (irpNatCompile e) := by
  induction ns generalizing e <;> simp_all [irpCloseNat, irpCloseCode, irpNatCompile]

theorem irpCloseNat_value (ns : List Nat) (e : irpNat) (ρ : Nat → Nat) :
    irpNatValue ρ (irpCloseNat ns e) = irpNatValue (irpCloseValues ns ρ) e := by
  induction ns generalizing e <;> simp_all [irpCloseNat, irpCloseValues, irpNatValue]

theorem irpCloseNat_need (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) :
    irpNatNeed (irpCloseNat ns e) = 0 := by
  induction ns generalizing e with
  | nil => simpa only [irpCloseNat] using Nat.eq_zero_of_le_zero hd
  | cons n ns ih =>
      apply ih
      simp only [irpNatNeed, List.length_cons] at hd ⊢
      omega

theorem irpCloseAst_source (ns : List Nat) (M : irs14Tm) :
    irpCloseAst ns (irs14TmCode M) = irs14TmCode (irpCloseSource ns M) := by
  induction ns generalizing M with
  | nil => rfl
  | cons n ns ih =>
      change irpCloseAst ns (irs14TmCode (.app (.lam .nat M) (.numeral n))) =
        irs14TmCode (irpCloseSource ns (.app (.lam .nat M) (.numeral n)))
      exact ih _

theorem irpCloseCode_source (ns : List Nat) (M : irs14Tm) (δ : Nat → Tree) :
    irpCloseCode ns (irs14FullC δ M) = irs14FullC δ (irpCloseSource ns M) := by
  induction ns generalizing M with
  | nil => rfl
  | cons n ns ih =>
      have hw : irpApply (irpLam (irs14FullC δ M)) (irpK (num n)) =
          irs14FullC δ (.app (.lam .nat M) (.numeral n)) := by
        simp [irpApply, irpLam, irpThunk, irpK, irpS, irs14FullC, irs14FullTmpl,
          irs14ThunkT, ircLamT, ircK, ircS, IrcT.plug, IrcT.plug_ofTree]
      simp only [irpCloseCode, irpCloseSource, hw, ih]

/-- Actual captured source is closed and typed, with the same source in both slots. -/
theorem irpCaptured_sameSource (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) :
    irpCloseAst ns (irs14TmCode (irpNatSource (irpNatFold e))) =
        irs14TmCode (irpCloseSource ns (irpTransform (irpNatSource e))) ∧
    irpCloseCode ns (irpNatCompile (irpNatFold e)) =
        irs14FullC (fun _ => .leaf) (irpCloseSource ns (irpTransform (irpNatSource e))) ∧
    irs14Has [] [] (irpCloseSource ns (irpTransform (irpNatSource e))) .nat := by
  have hf : irpNatNeed (irpNatFold e) ≤ ns.length := Nat.le_trans (irpNatFold_need e) hd
  refine ⟨?_, ?_, ?_⟩
  · rw [irpCloseAst_source, irpNatFold_source]
  · rw [irpNatCompile_source _ (fun _ => .leaf), irpCloseCode_source, irpNatFold_source]
  · have ht := irpNat_typed (irpCloseNat ns (irpNatFold e)) 0
        (by rw [irpCloseNat_need ns _ hf]; omega)
    simpa only [List.replicate_zero, irpCloseNat_source, irpNatFold_source] using ht

/-- No supplied executable-correctness hypothesis: this runs the constructed
closed code and proves the independent protected numerical observation. -/
theorem irpCaptured_run (ns : List Nat) (e : irpNat) (hd : irpNatNeed e ≤ ns.length) :
    Eval (irpCloseCode ns (irpNatCompile (irpNatFold e))) .leaf
      (num (irpNatValue (irpCloseValues ns (fun _ => 0)) e)) := by
  have hf : irpNatNeed (irpNatFold e) ≤ ns.length := Nat.le_trans (irpNatFold_need e) hd
  have hr := irpNatCompile_run (irpCloseNat ns (irpNatFold e)) 0
    (by rw [irpCloseNat_need ns _ hf]; omega) (fun _ => 0) .leaf (by intro i hi; omega)
  simpa only [irpCloseNat_compile, irpCloseNat_value, irpNatFold_value] using hr

/-- Environment capture changes both the literal AST and actual result. -/
theorem irpCaptured_different_environments :
    Eval (irpCloseCode [2] (irpNatCompile (irpNatFold (irpNatFamily 4)))) .leaf (num 4) ∧
    Eval (irpCloseCode [8] (irpNatCompile (irpNatFold (irpNatFamily 4)))) .leaf (num 10) :=
  ⟨irpCaptured_run [2] (irpNatFamily 4) (by decide),
    irpCaptured_run [8] (irpNatFamily 4) (by decide)⟩

end TreeCalculus

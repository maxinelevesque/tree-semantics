/-
# A checked extension retaining the base system's boxes

The old boxes keep their original interpretation, `gpwTrue gpbAx`. The
executable scheme `gbsAx` emits every old R1–R4 instance on a stem input and
priced reflection `gbkR5` on a fork input. Its proof checker `gbsChk` accepts
old proof trees literally and adds two previously unused tags for modus
ponens and scheme instances. In particular, extension proofs cannot be
necessitated into an old box: only the original checker can introduce one.

**`gbsInclude`** preserves every old theorem and budget. More strongly,
**`gbsInclude_checked`** preserves its very proof tree and exact checked cost.
**`gbsChk_iff`** identifies the executable checker with the inference rules;
**`gbsR_size`** proves that checked costs are tree sizes. **`gbsSound`** proves
truth with the old boxes, so **`gbsConsistent`** excludes bottom.

This is a two-level extension, in the familiar stronger-system/old-reflection
pattern (Cook 1975, PV and EF reflection [Rec, round12-lit §K]). Reflection is
primitive, not a Pudlák partial-truth derivation (Pudlák 1986; 1998 §6 [F in
the literature survey]). The guard charges a witness linear in the numerical
grade, whose numeral is binary. No new arithmetic interpretation is asserted.

Not proved here. This system is not `gpwPrv gbsAx`: that would reinterpret
the old boxes and invalidate the intended inclusion argument. The later
`GatBoundConExec` and `GatBoundConExecBots` compile this checker and its search
and construct bots searching it. Own-box necessitation and reflection are
separate obligations, not consequences of frozen old-box reflection.
-/
import TreeCalculus.GatBoundConSys

namespace TreeCalculus
namespace Gat

/-- The reflection expression in its grade and pair arguments. -/
def gbsB5 : Tree.Expr (Option (Option Empty)) :=
  gfbImpE
    (gfbEvE (.const gbkGT) (gpvMkF (.var (some none)) (gfbSndE (.var none)))
      (.const Tree.tt))
    (gfbImpE (gfbQE (.var (some none)) (gfbFstE (.var none))) (gfbFstE (.var none)))

/-- The two-argument reflection emitter. -/
def gbsB5T : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs gbsB5)

/-- The scheme: old instances on stems, reflection on forks. -/
def gbsAx : Tree := .fork (.fork (gpwImp .leaf .leaf) gpbAx) gbsB5T

/-- The scheme's total output function. -/
def gbsOut : Tree → Tree
  | .leaf => gpwImp .leaf .leaf
  | .stem Y => gpbOut gpwSearchT Y
  | .fork t v => gbkR5 t (gfbFst v) (gfbSnd v)

theorem gbsB5_ev (t v : Tree) : ∃ n, n ≤ 100 ∧
    Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v) gbsB5
      (gbkR5 t (gfbFst v) (gfbSnd v)) n := by
  have ht : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v)
      (.var (some none)) t 0 := Tree.Expr.EvC.var _
  have hv : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 t) v)
      (.var none) v 0 := Tree.Expr.EvC.var _
  have h := gfbImpE_ev
    (gfbEvE_ev (Tree.Expr.EvC.const gbkGT) (gpvMkF_ev ht (gfbSndE_ev hv))
      (Tree.Expr.EvC.const Tree.tt))
    (gfbImpE_ev (gfbQE_ev ht (gfbFstE_ev hv)) (gfbFstE_ev hv))
  have := gpbFstC_le v
  have := gpbSndC_le v
  exact ⟨_, by omega, h⟩

theorem gbsRun5 (t v : Tree) : ∃ n, n ≤ 20000 ∧
    Tree.EvalC gbsAx (.fork t v) (gbkR5 t (gfbFst v) (gfbSnd v)) n := by
  obtain ⟨n, hn, h⟩ := gbsB5_ev t v
  have h1 : Tree.EvalC gbsB5T t (Tree.Expr.lam (Tree.Expr.ext gfbE0 t) gbsB5)
      (gfbAbsCost gbsB5 + Tree.Expr.overhead (Tree.Expr.abs gbsB5)) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 t) gbsB5)
  have h2 := Tree.Expr.lam_cost h
  refine ⟨_, ?_, Tree.EvalC.tfork h1 h2⟩
  simp only [gbsB5, gfbImpE, gfbQE, gfbEvE, gfbFstE, gfbSndE, gpvMkF,
    gfbAbsCost, Tree.Expr.abs, Tree.Expr.overhead]
  omega

/-- Every old scheme output is emitted verbatim. -/
theorem gbsAx_old (Y : Tree) : Tree.Eval gbsAx (.stem Y) (gpbOut gpwSearchT Y) :=
  Tree.Eval.tstem (gpbAx_eval gpwSearchT Y)

/-- **The new scheme is total and its outputs are as advertised.** -/
theorem gbsAx_eval (Y : Tree) : Tree.Eval gbsAx Y (gbsOut Y) := by
  cases Y with
  | leaf => exact Tree.Eval.tleaf _ _ _
  | stem Y => exact gbsAx_old Y
  | fork t v => obtain ⟨_, _, h⟩ := gbsRun5 t v; exact h.eval

/-- **Every emitted sentence is true under the original interpretation.** -/
theorem gbsAx_true (n : Nat) (Y s : Tree) (h : Tree.ap n gbsAx Y = some s) :
    gpwTrue gpbAx s := by
  have e := Tree.Eval.det (Tree.ap_sound _ _ _ _ h) (gbsAx_eval Y)
  subst e
  cases Y with
  | leaf => exact fun x => x
  | stem Y =>
    obtain ⟨c, hc⟩ := (gpbAx_eval gpwSearchT Y).cost
    exact gpbAx_true _ _ _ hc.ap
  | fork t v =>
    show gpwTrue gpbAx (gpwEv gbkGT (.fork t (gfbSnd v)) Tree.tt) →
      gpwTrue gpbAx (gpwQ t (gfbFst v)) → gpwTrue gpbAx (gfbFst v)
    intro _ hb
    exact gpwSound_prv gpbAx_true (gpwQ_true.1 hb)

/-- New MP uses an old-checker-invalid tag of size three. -/
def gbsPMP (p q : Tree) : Tree := .fork (.fork .leaf .leaf) (.fork p q)

/-- New axioms use an old-checker-invalid tag of size nine. -/
def gbsPAx (n Y : Tree) : Tree := .fork (.fork .leaf (Tree.num 6)) (.fork n Y)

/-- A total checker. The catch-all runs the original checker, unchanged. -/
def gbsChk : Tree → Option (Tree × Nat)
  | .fork tag pl =>
    if tag = .fork .leaf .leaf then
      match pl with
      | .fork p q => gpwMPC (gbsChk p) (gbsChk q)
      | _ => none
    else if tag = .fork .leaf (Tree.num 6) then gpwAxC gbsAx pl
    else gpwChk gpbAx .leaf (.fork tag pl)
  | t => gpwChk gpbAx .leaf t

/-- The extension's inference rules with literal tree certificates. -/
inductive gbsChkR : Tree → Tree → Nat → Prop where
  | old {t s : Tree} {c : Nat} : GpwChkR gpbAx .leaf t s c → gbsChkR t s c
  | mp {p q φ ψ : Tree} {a b : Nat} : gbsChkR p (gpwImp φ ψ) a →
      gbsChkR q φ b → gbsChkR (gbsPMP p q) ψ (a + b + 5)
  | ax {n Y s : Tree} : Tree.ap (gpwFuel n) gbsAx Y = some s →
      gbsChkR (gbsPAx n Y) s (n.size + Y.size + 11)

/-- **An old proof remains the same tree at exactly the same cost.** -/
theorem gbsInclude_checked {t s : Tree} {c : Nat} (h : GpwChkR gpbAx .leaf t s c) :
    gbsChk t = some (s, c) := by
  have hc := gpwChk_of_R h
  cases h <;> first
  | simpa [gbsChk, gpwPK, gpwPS, gpwPMP, gpwPRun, gpwPNec, gpwPBc,
      gpwPSeal, gpwPHyp, gpwPAx, Tree.num] using hc
  | simp [gpwNth] at *

/-- Rules imply acceptance by the executable checker. -/
theorem gbsChk_of_R {t s : Tree} {c : Nat} (h : gbsChkR t s c) :
    gbsChk t = some (s, c) := by
  induction h with
  | old h => exact gbsInclude_checked h
  | mp _ _ ih1 ih2 => simp [gbsPMP, gbsChk, ih1, ih2, gpwMPC, gpwImp]
  | ax h => simp [gbsPAx, Tree.num, gbsChk, gpwAxC, h]

/-- Executable acceptance implies the inference rules. -/
theorem gbsR_of_chk : ∀ (t s : Tree) (c : Nat), gbsChk t = some (s, c) → gbsChkR t s c := by
  intro t s c h
  cases t with
  | leaf => exact .old (gpwR_of_chk _ _ _ _ _ h)
  | stem t => exact .old (gpwR_of_chk _ _ _ _ _ h)
  | fork tag pl =>
    by_cases hm : tag = .fork .leaf .leaf
    · subst tag
      cases pl with
      | leaf => simp [gbsChk] at h
      | stem _ => simp [gbsChk] at h
      | fork p q =>
        simp only [gbsChk, ite_true] at h
        obtain ⟨φ, a, b, h1, h2, rfl⟩ := gpwMPC_inv h
        exact .mp (gbsR_of_chk p _ _ h1) (gbsR_of_chk q _ _ h2)
    · by_cases ha : tag = .fork .leaf (Tree.num 6)
      · subst tag
        cases pl with
        | leaf => simp [gbsChk, Tree.num, gpwAxC] at h
        | stem _ => simp [gbsChk, Tree.num, gpwAxC] at h
        | fork n Y =>
          cases he : Tree.ap (gpwFuel n) gbsAx Y with
          | none => simp [gbsChk, Tree.num, gpwAxC, he] at h
          | some s' =>
            unfold gbsChk at h
            simp only [hm, ite_false, ite_true, gpwAxC, he,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .ax he
      · apply gbsChkR.old
        apply gpwR_of_chk _ _ _ _ _
        unfold gbsChk at h
        simpa only [hm, ha, ite_false] using h
termination_by t => t.size
decreasing_by all_goals (simp_all only [Tree.size] <;> omega)

/-- **The total checker and the rules coincide.** -/
theorem gbsChk_iff (t s : Tree) (c : Nat) : gbsChk t = some (s, c) ↔ gbsChkR t s c :=
  ⟨gbsR_of_chk t s c, gbsChk_of_R⟩

/-- **Cost is certificate size, including reflected grades and witnesses.** -/
theorem gbsR_size {t s : Tree} {c : Nat} (h : gbsChkR t s c) : c = t.size := by
  induction h with
  | old h => exact gpwR_size h rfl
  | mp _ _ ih1 ih2 => simp only [gbsPMP, Tree.size]; omega
  | ax => simp only [gbsPAx, Tree.size, Tree.num]; omega

/-- Bounded provability in the extension. -/
def gbsPrv (k : Nat) (s : Tree) : Prop := ∃ t c, gbsChkR t s c ∧ c ≤ k

theorem gbsPrv_mono {k l : Nat} {s : Tree} (h : k ≤ l) : gbsPrv k s → gbsPrv l s
  | ⟨t, c, ht, hc⟩ => ⟨t, c, ht, by omega⟩

/-- **Literal inclusion of S₁, preserving its budget and sentences.** -/
theorem gbsInclude {k : Nat} {s : Tree} : gpwPrv gpbAx k s → gbsPrv k s
  | ⟨t, c, ht, hc⟩ => ⟨t, c, .old ht, hc⟩

/-- Every accepted certificate proves an old-true sentence. -/
theorem gbsR_sound {t s : Tree} {c : Nat} (h : gbsChkR t s c) : gpwTrue gpbAx s := by
  induction h with
  | old h => exact gpwSound gpbAx_true h rfl
  | mp _ _ ih1 ih2 => exact ih1 ih2
  | ax h => exact gbsAx_true _ _ _ h

/-- **Soundness under S₁'s unchanged box interpretation.** -/
theorem gbsSound {k : Nat} {s : Tree} : gbsPrv k s → gpwTrue gpbAx s
  | ⟨_, _, h, _⟩ => gbsR_sound h

/-- **Consistency at every budget.** -/
theorem gbsConsistent (k : Nat) : ¬ gbsPrv k .leaf := fun h => gbsSound h

theorem gbsPrv_mp {a b : Nat} {φ ψ : Tree} (h1 : gbsPrv a (gpwImp φ ψ))
    (h2 : gbsPrv b φ) : gbsPrv (a + b + 5) ψ := by
  obtain ⟨p, c, hp, hc⟩ := h1
  obtain ⟨q, d, hq, hd⟩ := h2
  exact ⟨_, _, .mp hp hq, by omega⟩

theorem gbsPrv_ax {Y s : Tree} {n : Nat} (h : Tree.ap n gbsAx Y = some s) :
    gbsPrv (n + Y.size + 12) s := by
  have h' : Tree.ap (gpwFuel (Tree.num n)) gbsAx Y = some s := by
    rw [gpwFuel_num]; exact h
  exact ⟨_, _, .ax h', by rw [gpwNum_size]; omega⟩

end Gat
end TreeCalculus

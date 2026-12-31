/-
# Demanded work survives the literal compiler's K-discard

**`rps14Lam_demand`** constructs an actual `EvalDisp` run and preserves the
marked applications of a bracket-abstracted expression. A skipped argument
must have zero marked work. The premise is checked locally against the
intermediate function value; it is not a source runtime annotation.
**`rps14Lam_app_demand`** additionally pays one dispatch when that function
is not a written K literal. These lemmas support an ordinary compiled lower
bound independently of strict execution and output-size equations [disp].

Not proved here. The fixed-program exponential recurrence still needs its
compiled case/entry wrappers instantiated. Memo-polynomial upper bounds
use the separate complete-key trace construction, not this demand relation.
-/
import TreeCalculus.ReflPolyShareTraceCompiler

namespace TreeCalculus
namespace Tree
open Expr

/-- Locally marked actual applications. Only zero-mark arguments may be
skipped by K-discard; primitive unmarked work may be conservatively ignored. -/
inductive rps14EvDemand {V : Type} (ρ : V → Tree) : Expr V → Tree → Nat → Prop where
  | var (x) : rps14EvDemand ρ (.var x) (ρ x) 0
  | const (t) : rps14EvDemand ρ (.const t) t 0
  | app {p q a b r i j w n} : rps14EvDemand ρ p a i → rps14EvDemand ρ q b j →
      EvalDisp a b r n → w ≤ n → (∀ z, a=.fork .leaf z → j=0) →
      rps14EvDemand ρ (.app p q) r (i+j+w)

/-- Any local strict expression has an unmarked actual evaluation. -/
theorem rps14EvDemand_zero {V : Type} {ρ : V → Tree} {e : Expr V} {r : Tree} {n : Nat}
    (h : Expr.EvC ρ e r n) : rps14EvDemand ρ e r 0 := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ h3 ih1 ih2 =>
    obtain ⟨m,hd,_⟩ := LaterStep.evalC_disp_le h3
    exact .app ih1 ih2 hd (Nat.zero_le _) (fun _ _ => rfl)

/-- Marked work is never lost to the compiler's branch read-off fast path. -/
theorem rps14Lam_demand {V : Type} {ρ : V → Tree} {e : Expr (Option V)}
    {v r : Tree} {w : Nat} (h : rps14EvDemand (Expr.ext ρ v) e r w) :
    ∃ n, EvalDisp (Expr.lam ρ e) v r n ∧ w ≤ kc (Expr.lam ρ e) n := by
  induction e generalizing r w with
  | var x =>
    cases x with
    | none =>
      cases h
      refine ⟨_,EvalDisp.sk (EvalDisp.stem .leaf v),?_⟩
      simp only [kc,Expr.lam,isKLit,Bool.false_eq_true,ite_false]
      omega
    | some x => cases h; exact ⟨1,.k _ _,Nat.zero_le _⟩
  | const t => cases h; exact ⟨1,.k _ _,Nat.zero_le _⟩
  | app p q ih1 ih2 =>
    cases h with
    | @app _ _ a b r i j w n h1 h2 h3 hw hskip =>
      obtain ⟨n1,ht1,hn1⟩ := ih1 h1
      obtain ⟨n2,ht2,hn2⟩ := ih2 h2
      by_cases hk : ∃ z, a=.fork .leaf z
      · obtain ⟨z,rfl⟩ := hk
        have hz := hskip z rfl
        cases h3
        refine ⟨_,EvalDisp.sk ht1,?_⟩
        simp only [Expr.lam,kc,isKLit,Bool.false_eq_true,ite_false]
        simp only [kc,isKLit] at hn1 hn2
        omega
      · have hn : ∀ z, a ≠ .fork .leaf z := fun z he => hk ⟨z,he⟩
        refine ⟨_,EvalDisp.s ht1 hn ht2 h3,?_⟩
        simp only [Expr.lam,kc,isKLit,Bool.false_eq_true,ite_false]
        simp only [kc,isKLit] at hn1 hn2
        omega

/-- A non-K intermediate function forces both branches and an extra S dispatch. -/
theorem rps14Lam_app_demand {V : Type} {ρ : V → Tree} {p q : Expr (Option V)}
    {v a b r : Tree} {i j w n : Nat}
    (h1 : rps14EvDemand (Expr.ext ρ v) p a i)
    (h2 : rps14EvDemand (Expr.ext ρ v) q b j)
    (h3 : EvalDisp a b r n) (hw : w ≤ n) (hn : ∀ z, a ≠ .fork .leaf z) :
    ∃ m, EvalDisp (Expr.lam ρ (.app p q)) v r m ∧ i+j+w+1 ≤ m := by
  obtain ⟨n1,ht1,hn1⟩ := rps14Lam_demand h1
  obtain ⟨n2,ht2,hn2⟩ := rps14Lam_demand h2
  exact ⟨_,EvalDisp.s ht1 hn ht2 h3,by omega⟩

/-- Applying a constant body to an unmarked constructed argument retains
all actual body dispatches, even when the body happens to be K literal. -/
theorem rps14Disp_arg {V : Type} {ρ : V → Tree} {e : Expr (Option V)}
    {v a f r : Tree} {k n : Nat} (ha : Expr.EvC (Expr.ext ρ v) e a k)
    (hb : EvalDisp f a r n) :
    ∃ m, EvalDisp (Expr.lam ρ (.app (.const f) e)) v r m ∧ n ≤ m := by
  have hd := rps14EvDemand.app (rps14EvDemand.const f) (rps14EvDemand_zero ha)
    hb (Nat.le_refl n) (fun _ _ => rfl)
  obtain ⟨m,hm,hw⟩ := rps14Lam_demand hd
  exact ⟨m,hm,by simpa only [Nat.zero_add,Expr.lam,kc,isKLit,Bool.false_eq_true,ite_false] using hw⟩

/-- A computed selector is unmarked; its selected body is fully demanded. -/
theorem rps14Disp_select {V : Type} {ρ : V → Tree} {p : Expr (Option V)}
    {v f r : Tree} {k n : Nat} (ha : Expr.EvC (Expr.ext ρ v) p f k)
    (hb : EvalDisp f v r n) :
    ∃ m, EvalDisp (Expr.lam ρ (.app p (.var none))) v r m ∧ n ≤ m := by
  have hd := rps14EvDemand.app (rps14EvDemand_zero ha) (rps14EvDemand.var none)
    hb (Nat.le_refl n) (fun _ _ => rfl)
  obtain ⟨m,hm,hw⟩ := rps14Lam_demand hd
  exact ⟨m,hm,by simpa only [Nat.zero_add,Expr.lam,kc,isKLit,Bool.false_eq_true,ite_false] using hw⟩

/-- Both literal compiled constructor arguments are forced, plus one S step. -/
theorem rps14Disp_fork {x envT u v : Tree} {a b : FO} {i j : Nat}
    (ha : EvalDisp (comp a) (.fork x envT) u i)
    (hb : EvalDisp (comp b) (.fork x envT) v j) :
    ∃ m, EvalDisp (comp (.fork a b)) (.fork x envT) (.fork u v) m ∧ i+j+1 ≤ m := by
  have hda := rps14EvDemand.app (rps14EvDemand.const (comp a)) (rps14EvDemand.var (ρ := Expr.ext ρ0 (.fork x envT)) none)
    ha (Nat.le_refl i) (fun _ _ => rfl)
  have hdb := rps14EvDemand.app (rps14EvDemand.const (comp b)) (rps14EvDemand.var (ρ := Expr.ext ρ0 (.fork x envT)) none)
    hb (Nat.le_refl j) (fun _ _ => rfl)
  have hleft := rps14EvDemand.app (rps14EvDemand.const .leaf) hda (EvalDisp.leaf u)
    (Nat.le_refl 0) (by intro z hz; cases hz)
  obtain ⟨m,hm,hw⟩ := rps14Lam_app_demand hleft hdb (EvalDisp.stem u v)
    (Nat.le_refl 0) (by intro z hz; cases hz)
  exact ⟨m,hm,by simpa only [Nat.zero_add,Nat.add_zero] using hw⟩

/-- The actual entry wrapper cannot discard its body execution. -/
theorem rps14Disp_entry {x a r : Tree} {body : FO} {n : Nat}
    (h : EvalDisp (comp body) (.fork x (.fork a .leaf)) r n) :
    ∃ m, EvalDisp (Expr.lam (Expr.ext ρ0 x) (.app (.const (comp body)) bodyArg)) a r m ∧ n ≤ m :=
  rps14Disp_arg (gcBodyArg x a) h

/-- Actual recursive-call work survives table dispatch and argument packaging. -/
theorem rps14Disp_call {P : List FO} {f : Nat} {body e : FO} {env : List Tree}
    {a r : Tree} {k n : Nat} (hf : P[f]? = some body)
    (ha : EvalC (comp e) (.fork (fxCompile P) (encEnv env)) a k)
    (hb : EvalDisp (comp body) (.fork (fxCompile P) (.fork a .leaf)) r n) :
    ∃ m, EvalDisp (comp (.call f e)) (.fork (fxCompile P) (encEnv env)) r m ∧ n ≤ m := by
  obtain ⟨m,hm,hw⟩ := rps14Disp_entry hb
  have hfun := Expr.EvC.app
    (Expr.EvC.app (Expr.EvC.const fstT) (Expr.EvC.var (ρ := Expr.ext ρ0 (.fork (fxCompile P) (encEnv env))) none) (gcFst _ _))
    (Expr.EvC.const (num f)) (gcTable P hf)
  have harg := Expr.EvC.app (Expr.EvC.const (comp e)) (Expr.EvC.var (ρ := Expr.ext ρ0 (.fork (fxCompile P) (encEnv env))) none) ha
  have hd := rps14EvDemand.app (rps14EvDemand_zero hfun) (rps14EvDemand_zero harg)
    hm hw (fun _ _ => rfl)
  obtain ⟨m',hm',hw'⟩ := rps14Lam_demand hd
  exact ⟨m',hm',by simpa only [Nat.zero_add,Expr.lam,kc,isKLit,Bool.false_eq_true,ite_false] using hw'⟩

/-- Binary case closure construction and packaging preserve the selected body. -/
theorem rps14Disp_caseFork {x envT u v r : Tree} {e e0 e1 e2 : FO} {k n : Nat}
    (hs : EvalC (comp e) (.fork x envT) (.fork u v) k)
    (hb : EvalDisp (comp e2) (.fork x (.fork v (.fork u envT))) r n) :
    ∃ m, EvalDisp (comp (.case e e0 e1 e2)) (.fork x envT) r m ∧ n ≤ m := by
  have h1 := Expr.lam_cost (gcAbs_cost (Expr.ext ρ0 u)
    (Expr.abs (.app (.const (comp e2)) branch2Arg)))
  have h2 := Expr.lam_cost (gcAbs_cost (Expr.ext (Expr.ext ρ0 u) v)
    (.app (.const (comp e2)) branch2Arg))
  obtain ⟨m,hm,hw⟩ := rps14Disp_arg (gcBranch2Arg x u v envT) hb
  change EvalC (branch2 (comp e2)) u _ _ at h1
  have hsel := Expr.EvC.app (gcTri (Expr.ext ρ0 (.fork x envT)) (comp e0) (branch1 (comp e1)) (branch2 (comp e2)))
    (Expr.EvC.app (Expr.EvC.const (comp e)) (Expr.EvC.var (ρ := Expr.ext ρ0 (.fork x envT)) none) hs) (EvalC.tfork h1 h2)
  obtain ⟨m',hm',hw'⟩ := rps14Disp_select hsel hm
  exact ⟨m',hm',Nat.le_trans hw hw'⟩

/-- Unary case closure construction preserves the selected recursive body. -/
theorem rps14Disp_caseStem {x envT u r : Tree} {e e0 e1 e2 : FO} {k n : Nat}
    (hs : EvalC (comp e) (.fork x envT) (.stem u) k)
    (hb : EvalDisp (comp e1) (.fork x (.fork u envT)) r n) :
    ∃ m, EvalDisp (comp (.case e e0 e1 e2)) (.fork x envT) r m ∧ n ≤ m := by
  have h1 := Expr.lam_cost (gcAbs_cost (Expr.ext ρ0 u) (.app (.const (comp e1)) branch1Arg))
  change EvalC (branch1 (comp e1)) u _ _ at h1
  obtain ⟨m,hm,hw⟩ := rps14Disp_arg (gcBranch1Arg x u envT) hb
  have hsel := Expr.EvC.app (gcTri (Expr.ext ρ0 (.fork x envT)) (comp e0) (branch1 (comp e1)) (branch2 (comp e2)))
    (Expr.EvC.app (Expr.EvC.const (comp e)) (Expr.EvC.var (ρ := Expr.ext ρ0 (.fork x envT)) none) hs) (EvalC.tstem h1)
  obtain ⟨m',hm',hw'⟩ := rps14Disp_select hsel hm
  exact ⟨m',hm',Nat.le_trans hw hw'⟩

end Tree
end TreeCalculus

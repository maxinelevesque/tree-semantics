/-
# disp's count of compiled code, from below

`GatMemoCheckSim` bounds disp's count of a compiled first-order program
above by `EvalC`'s exact weights. This module bounds it below by the number
of first-order steps: a run of `k` steps costs disp at least `(k - 1) / 3`
dispatches, memo off. This is the converse that `GatShareCache` left open (a
bound of the `EvalC` count of the checker by its disp count), for the
checker tree and every compiled program.

**Why a third.** disp charges a closure application at least one more than
its body (`lam_disp_conv` of `Disp`), and every first-order construct other
than a leaf and a variable is compiled to a closure whose body applies the
compiled sub-expressions. A sub-expression `leaf` may be read off for free
(it compiles to the constant function `△ △ △`, which disp's S rule does not
apply) and a variable may cost one dispatch. A run with `k` steps has at
most `2c + 1` leaf and variable steps if it has `c` other steps, each of
which costs at least one dispatch outside its sub-runs; so `k ≤ 3m + 1`
(`gmoLow`). Each step of the proof inverts disp's run of the closure
(`EvKD`, disp's evaluation of an expression) and identifies the
intermediate values with those of `EvalC`'s run (`gmoVal`), which
`GatCostSim` computes.

**The checker.** A run of the checker tree with `k` first-order steps
costs disp at least `(k + 2) / 3` (`gmoCheckT_disp_lower`). With the node
bound of `GatCostSize` (at least 2,500 `EvalC` weight per derivation node)
and at most 437 weight per step: every accepting disp run (memo off) on a
derivation of `s` nodes costs at least `2500 s / 1311`
(`gmoCheckT_disp_size`). In monoids, accepting the context of `n` copies costs
disp at least `2500 (4 · 2ⁿ − 3) / 1311` dispatches with the memo off
(`gmoMon_disp_lower`), and at most `(n + 1)(n + 6)(34960 n + 1127469)` with it
(`gmoMon_memo`): exponential against cubic, both on disp's count
(`gmoMon_disp_contrast` at `n = 30`).

* `gmoEvC_evK`, `gmoVal`            `EvalC`'s expression runs fix the values of disp's
* `gmoComp_K`, `gmoKof`, `gmoLam_nK`, `gmoTleaf`, `gmoTstem`, `gmoTfork`, `gmoTriInv`, `gmoCtxApp`
* **`gmoLow`**                     **`gcRunC P env e r k n →
                                   EvalDisp (comp e) (fork (fxCompile P) (encEnv env)) r m →
                                   k ≤ 3 m + 1`**
* **`gmoCheckT_disp_lower`**       **`gcRunC gtProg [a] gtChkF r k n → EvalDisp gxCheckT a r m →
                                   k + 2 ≤ 3 m`**
* **`gmoCheckT_disp_size`**        **`EvalDisp gxCheckT (gtEnc P J d) tt m →
                                   2500 · gxDerivSize d ≤ 1311 · m`**
* **`gmoMon_disp_lower`**, **`gmoMon_disp_contrast`**
* `gmoProv_of_glProv`, `gmoProv_of_disp`, **`gmoMon_prov_contrast`**   budgeted provability with
                                   the memo extends the `EvalC` and memo-off notions, and at
                                   `n = 30` strictly: provable with the memo within
                                   2,428,716,204 dispatches, not within that budget memo off

Not proved here. The constant 3 is what the argument gives, not the exact
ratio (on the examples of `GatRun` most first-order steps cost disp far more
than one dispatch). Nothing about disp with the memo on is a lower bound
here: the memo's count is bounded above only (`GatMemoCheckMon`).
-/
import TreeCalculus.GatMemoCheckMon

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Values -/

/-- An `EvalC` run of an expression is a run with the K-discard. -/
theorem gmoEvC_evK {V : Type} {ρ : V → Tree} {e : Expr V} {r : Tree} {n : Nat} (h : EvC ρ e r n) :
    EvK ρ e r := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | @app e1 e2 a b r n1 n2 n3 _ _ h3 ih1 ih2 =>
    by_cases hk : ∃ w, a = fork Tree.leaf w
    · obtain ⟨w, rfl⟩ := hk
      cases h3
      exact .appK ih1
    · exact .app ih1 (fun w e => hk ⟨w, e⟩) ih2 h3.eval.evalD

/-- **Values are fixed by `EvalC`'s run.** -/
theorem gmoVal {V : Type} {ρ : V → Tree} {e : Expr V} {v r : Tree} {m n : Nat}
    (h : EvKD ρ e v m) (h' : EvC ρ e r n) : v = r :=
  EvK.det h.evK (gmoEvC_evK h')

/-- Only the leaf compiles to a constant function. -/
theorem gmoComp_K {e : FO} {w : Tree} (h : comp e = fork Tree.leaf w) : e = .leaf := by
  cases e <;> simp [comp, lam] at h ⊢

theorem gmoKof {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k n : Nat}
    (h : gcRunC P env e r k n) : ∀ w, comp e = fork Tree.leaf w → k ≤ 1 := by
  intro w hw
  have e' := gmoComp_K hw
  subst e'
  cases h
  exact Nat.le_refl _

theorem gmoLam_nK {V : Type} {ρ : V → Tree} {p q : Expr (Option V)} {w : Tree} :
    lam ρ (.app p q) ≠ fork Tree.leaf w := by
  simp [lam]

theorem gmoTleaf {w x y r : Tree} {n : Nat} (h : EvalDisp (fork (fork w x) y) Tree.leaf r n) :
    r = w ∧ n = 1 := by
  cases h; exact ⟨rfl, rfl⟩

theorem gmoTstem {w x y u r : Tree} {n : Nat} (h : EvalDisp (fork (fork w x) y) (stem u) r n) :
    ∃ n', EvalDisp x u r n' ∧ n = n' + 1 := by
  cases h with
  | tstem h1 => exact ⟨_, h1, rfl⟩

theorem gmoTfork {w x y u v r : Tree} {n : Nat} (h : EvalDisp (fork (fork w x) y) (fork u v) r n) :
    ∃ yu n1 n2, EvalDisp y u yu n1 ∧ EvalDisp yu v r n2 ∧ n = n1 + n2 + 1 := by
  cases h with
  | tfork h1 h2 => exact ⟨_, _, _, h1, h2, rfl⟩

/-- The triage of a `case`, applied to its scrutinee. -/
theorem gmoTriInv {V : Type} {σ : V → Tree} {c0 c1 c2 v : Tree} {S : Expr V} {mm : Nat}
    (h : EvKD σ (.app (tri (.const c0) (.const c1) (.const c2)) S) v mm) :
    ∃ s mb mc, EvKD σ S s mb ∧ EvalDisp (fork (fork c0 c1) c2) s v mc ∧ mb + mc ≤ mm := by
  cases h with
  | appK hT => have := gmoVal hT (gcTri σ c0 c1 c2); cases this
  | app hT _ hS hD =>
    have e := gmoVal hT (gcTri σ c0 c1 c2)
    subst e
    exact ⟨_, _, _, hS, hD, by omega⟩

/-- **A compiled sub-expression applied in context**: its value is the run's
result, and the run's steps are at most three times the dispatches plus one. -/
theorem gmoCtxApp {V : Type} {σ : V → Tree} {c : Tree} {X : Expr V} {st v r' : Tree} {m k' : Nat}
    (hX : ∀ b mX, EvKD σ X b mX → b = st) (hsim : EvalD c st r')
    (hK : ∀ w, c = fork Tree.leaf w → k' ≤ 1)
    (IH : ∀ m, EvalDisp c st r' m → k' ≤ 3 * m + 1)
    (h : EvKD σ (.app (.const c) X) v m) : v = r' ∧ k' ≤ 3 * m + 1 := by
  cases h with
  | appK h1 =>
    cases h1
    cases hsim
    exact ⟨rfl, by have := hK _ rfl; omega⟩
  | app h1 _ h2 h3 =>
    cases h1
    have e := hX _ _ h2
    subst e
    have e' := EvalD.det h3.evalD hsim
    subst e'
    have := IH _ h3
    exact ⟨rfl, by omega⟩

theorem gmoVarNone {V : Type} {σ : Option V → Tree} {b : Tree} {m : Nat}
    (h : EvKD σ (.var none) b m) : b = σ none ∧ m = 0 := by
  cases h; exact ⟨rfl, rfl⟩

/-! ## The lower bound -/

/-- **disp's count of compiled code, from below**: a first-order run of `k`
steps costs disp at least `(k − 1) / 3` dispatches, memo off. -/
theorem gmoLow {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k n : Nat}
    (h : gcRunC P env e r k n) :
    ∀ m, EvalDisp (comp e) (fork (fxCompile P) (encEnv env)) r m → k ≤ 3 * m + 1 := by
  induction h with
  | var _ => intro m _; omega
  | leaf => intro m _; omega
  | @stem env e t k n h1 ih =>
    intro m hm
    obtain ⟨m0, hb, hlt⟩ := lam_disp_conv (ρ := ρ0) (e := .app (.const Tree.leaf)
      (.app (.const (comp e)) (.var none))) hm
    cases hb with
    | appK h1' => cases h1'
    | app h1' _ h2' _ =>
      cases h1'
      obtain ⟨_, hk⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h1).eval.evalD
        (gmoKof h1) ih h2'
      omega
  | @fork env e1 e2 t1 t2 k1 k2 n1 n2 h1 h2 ih1 ih2 =>
    intro m hm
    obtain ⟨m0, hb, hlt⟩ := lam_disp_conv (ρ := ρ0)
      (e := .app (.app (.const Tree.leaf) (.app (.const (comp e1)) (.var none)))
        (.app (.const (comp e2)) (.var none))) hm
    cases hb with
    | appK h1' =>
      cases h1' with
      | appK h => cases h
      | app h _ _ h3 => cases h; cases h3
    | app h1' _ h2' _ =>
      cases h1' with
      | appK h => cases h
      | app h _ hX1 _ =>
        cases h
        obtain ⟨_, hk1⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h1).eval.evalD
          (gmoKof h1) ih1 hX1
        obtain ⟨_, hk2⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h2).eval.evalD
          (gmoKof h2) ih2 h2'
        omega
  | @caseLeaf env e e0 e1 e2 r k k' n n' h0 h1 ih ih0 =>
    intro m hm
    obtain ⟨m0, hb, hlt⟩ := lam_disp_conv (ρ := ρ0)
      (e := .app (.app (tri (.const (comp e0)) (.const (branch1 (comp e1)))
        (.const (branch2 (comp e2)))) (.app (.const (comp e)) (.var none))) (.var none)) hm
    cases hb with
    | appK hE =>
      obtain ⟨s, mb, mc, hS, hD, hle⟩ := gmoTriInv hE
      obtain ⟨hs, hk⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h0).eval.evalD
        (gmoKof h0) ih hS
      subst hs
      obtain ⟨hv, hmc⟩ := gmoTleaf hD
      have := gmoKof h1 _ hv.symm
      omega
    | app hE _ hV hD' =>
      obtain ⟨s, mb, mc, hS, hD, hle⟩ := gmoTriInv hE
      obtain ⟨hs, hk⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h0).eval.evalD
        (gmoKof h0) ih hS
      subst hs
      obtain ⟨hv, hmc⟩ := gmoTleaf hD
      obtain ⟨hb', hm2⟩ := gmoVarNone hV
      subst hv hb'
      have := ih0 _ hD'
      omega
  | @caseStem env e e0 e1 e2 u r k k' n n' h0 h1 ih ih1 =>
    intro m hm
    obtain ⟨m0, hb, hlt⟩ := lam_disp_conv (ρ := ρ0)
      (e := .app (.app (tri (.const (comp e0)) (.const (branch1 (comp e1)))
        (.const (branch2 (comp e2)))) (.app (.const (comp e)) (.var none))) (.var none)) hm
    have hs1 := gcSim h1
    have hcl := (gcBranch1 hs1).1
    have hcl2 := (gcBranch1 hs1).2
    cases hb with
    | appK hE =>
      obtain ⟨s, mb, mc, hS, hD, hle⟩ := gmoTriInv hE
      obtain ⟨hs, hk⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h0).eval.evalD
        (gmoKof h0) ih hS
      subst hs
      obtain ⟨n'', hD1, _⟩ := gmoTstem hD
      have e := EvalD.det hD1.evalD hcl.eval.evalD
      exact absurd e.symm gmoLam_nK
    | app hE _ hV hD' =>
      obtain ⟨s, mb, mc, hS, hD, hle⟩ := gmoTriInv hE
      obtain ⟨hs, hk⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h0).eval.evalD
        (gmoKof h0) ih hS
      subst hs
      obtain ⟨n'', hD1, hn''⟩ := gmoTstem hD
      have e := EvalD.det hD1.evalD hcl.eval.evalD
      subst e
      obtain ⟨hb', hm2⟩ := gmoVarNone hV
      subst hb'
      obtain ⟨m3, hb3, hlt3⟩ := lam_disp_conv hD'
      obtain ⟨_, hk1⟩ := gmoCtxApp (fun b mX hX => gmoVal hX (gcBranch1Arg _ _ _))
        hs1.eval.evalD (gmoKof h1) ih1 hb3
      omega
  | @caseFork env e e0 e1 e2 u v r k k' n n' h0 h2 ih ih2 =>
    intro m hm
    obtain ⟨m0, hb, hlt⟩ := lam_disp_conv (ρ := ρ0)
      (e := .app (.app (tri (.const (comp e0)) (.const (branch1 (comp e1)))
        (.const (branch2 (comp e2)))) (.app (.const (comp e)) (.var none))) (.var none)) hm
    have hs2 := gcSim h2
    have hc1 := lam_cost (ρ := ρ0) (v := u)
      (gcAbs_cost (ext ρ0 u) (abs (.app (.const (comp e2)) branch2Arg)))
    have hc2 := lam_cost (ρ := ext ρ0 u) (v := v)
      (gcAbs_cost (ext (ext ρ0 u) v) (.app (.const (comp e2)) branch2Arg))
    cases hb with
    | appK hE =>
      obtain ⟨s, mb, mc, hS, hD, hle⟩ := gmoTriInv hE
      obtain ⟨hs, hk⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h0).eval.evalD
        (gmoKof h0) ih hS
      subst hs
      obtain ⟨yu, n1, n2, hD1, hD2, _⟩ := gmoTfork hD
      have e1 := EvalD.det hD1.evalD hc1.eval.evalD
      subst e1
      have e2 := EvalD.det hD2.evalD hc2.eval.evalD
      exact absurd e2.symm gmoLam_nK
    | app hE _ hV hD' =>
      obtain ⟨s, mb, mc, hS, hD, hle⟩ := gmoTriInv hE
      obtain ⟨hs, hk⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h0).eval.evalD
        (gmoKof h0) ih hS
      subst hs
      obtain ⟨yu, n1, n2, hD1, hD2, hn⟩ := gmoTfork hD
      have e1 := EvalD.det hD1.evalD hc1.eval.evalD
      subst e1
      have e2 := EvalD.det hD2.evalD hc2.eval.evalD
      subst e2
      obtain ⟨hb', hm2⟩ := gmoVarNone hV
      subst hb'
      obtain ⟨m3, hb3, hlt3⟩ := lam_disp_conv hD'
      obtain ⟨_, hk2⟩ := gmoCtxApp (fun b mX hX => gmoVal hX (gcBranch2Arg _ _ _ _))
        hs2.eval.evalD (gmoKof h2) ih2 hb3
      omega
  | @call env f e a body r k k' n n' h0 hP hb ih ihb =>
    intro m hm
    obtain ⟨m0, hbd, hlt⟩ := lam_disp_conv (ρ := ρ0)
      (e := .app (.app (.app (.const fstT) (.var none)) (.const (num f)))
        (.app (.const (comp e)) (.var none))) hm
    have hG : EvC (ext ρ0 (fork (fxCompile P) (encEnv env)))
        (.app (.app (.const fstT) (.var none)) (.const (num f)))
        (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) _ :=
      EvC.app (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _)) (EvC.const _) (gcTable _ hP)
    cases hbd with
    | appK hE => exact absurd (gmoVal hE hG).symm gmoLam_nK
    | app hE _ hX hD =>
      have e1 := gmoVal hE hG
      subst e1
      obtain ⟨hv, hk⟩ := gmoCtxApp (fun b mX hX => (gmoVarNone hX).1) (gcSim h0).eval.evalD
        (gmoKof h0) ih hX
      subst hv
      obtain ⟨m3, hb3, hlt3⟩ := lam_disp_conv hD
      obtain ⟨_, hk'⟩ := gmoCtxApp (fun b mX hX => gmoVal hX (gcBodyArg _ _))
        (gcSim hb).eval.evalD (gmoKof hb) ihb hb3
      omega

end Tree

namespace Gat
open Examples

/-- **disp's count of the checker tree, from below**: a run with `k`
first-order steps costs at least `(k + 2) / 3` dispatches, memo off. -/
theorem gmoCheckT_disp_lower {a r : Tree} {k n m : Nat} (h : Tree.gcRunC gtProg [a] gtChkF r k n)
    (hd : Tree.EvalDisp gxCheckT a r m) : k + 2 ≤ 3 * m := by
  rw [gcCheckT_eq] at hd
  obtain ⟨m3, hb3, hlt3⟩ := Tree.Expr.lam_disp_conv hd
  obtain ⟨_, hk⟩ := Tree.gmoCtxApp (fun b mX hX => Tree.gmoVal hX (Tree.gcBodyArg _ _))
    (Tree.gcSim h).eval.evalD (Tree.gmoKof h) (Tree.gmoLow h) hb3
  omega

/-- **Every accepting disp run of the checker tree, memo off, costs at least
`2500 / 1311` dispatches per derivation node.** -/
theorem gmoCheckT_disp_size {P : Pres} {J : Judgement} {d : Deriv} {m : Nat}
    (hd : Tree.EvalDisp gxCheckT (gtEnc P J d) Tree.tt m) : 2500 * gxDerivSize d ≤ 1311 * m := by
  have hc : check P J d = true := by
    have e := Tree.EvalD.det hd.evalD (gxCheckT_total P J d).evalD
    cases hc : check P J d with
    | true => rfl
    | false => rw [hc] at e; simp [gtBool, Tree.tt] at e
  obtain ⟨k, n, hrun, hw⟩ := (gzChk_lb P d J hc).toRunC
  rw [hc] at hrun
  have hb := Tree.gcRunC_le (V := 30) (W := 437) (by omega) (by omega) (by decide +kernel)
    gcProg_vars hrun (by decide +kernel)
  have := gmoCheckT_disp_lower hrun hd
  omega

/-- **Accepting the context of `n` copies of `M` costs disp, memo off, at
least `2500 (4 · 2ⁿ − 3) / 1311` dispatches**, whatever the derivation. -/
theorem gmoMon_disp_lower {n m : Nat} {d : Deriv}
    (hd : Tree.EvalDisp gxCheckT (gtEnc Mon.pres (.ctx (List.replicate n Mon.M)) d) Tree.tt m) :
    2500 * (4 * 2 ^ n - 3) ≤ 1311 * m := by
  have h1 := gmoCheckT_disp_size hd
  have hc : check Mon.pres (.ctx (List.replicate n Mon.M)) d = true := by
    have e := Tree.EvalD.det hd.evalD (gxCheckT_total Mon.pres _ d).evalD
    cases hc : check Mon.pres (.ctx (List.replicate n Mon.M)) d with
    | true => rfl
    | false => rw [hc] at e; simp [gtBool, Tree.tt] at e
  have h2 := gzMonCtx_nodes n d hc
  omega

/-- **Memo on against memo off, both on disp's count**, for the context of
thirty copies: with the memo, at most 2,428,716,204 dispatches; without it,
at least 8,190,250,369, for every accepted derivation. The gap grows as `2ⁿ`
against `n³`; `n = 29` is the first length at which the two bounds separate. -/
theorem gmoMon_disp_contrast {d : Deriv} {m : Nat}
    (hd : Tree.EvalDisp gxCheckT (gtEnc Mon.pres (.ctx (List.replicate 30 Mon.M)) d) Tree.tt m) :
    8190250369 ≤ m ∧
      ∀ r m' M', Tree.EvalMS .app [] gxCheckT (gtEnc Mon.pres (.ctx (List.replicate 30 Mon.M)) d)
        r m' M' → m' ≤ 2428716204 := by
  have hc : check Mon.pres (.ctx (List.replicate 30 Mon.M)) d = true := by
    have e := Tree.EvalD.det hd.evalD (gxCheckT_total Mon.pres _ d).evalD
    cases hc : check Mon.pres (.ctx (List.replicate 30 Mon.M)) d with
    | true => rfl
    | false => rw [hc] at e; simp [gtBool, Tree.tt] at e
  refine ⟨?_, fun r m' M' h => by have := (gmoMon_memo hc).2 r m' M' h; omega⟩
  have := gmoMon_disp_lower hd
  have e : 2500 * (4 * 2 ^ 30 - 3) = 10737418232500 := by decide
  omega

/-- Budgeted provability with the memo extends provability on `EvalC`'s count. -/
theorem gmoProv_of_glProv {P : Pres} {k : Nat} {J : Judgement} (h : glProv P k J) :
    gmoProv P k J := by
  obtain ⟨d, m, hm, hc⟩ := h
  obtain ⟨m', hm', hd⟩ := gshDisp_of_evalC hc
  obtain ⟨n, M', hms⟩ := hd.memoS Tree.MemoOK.nil
  obtain ⟨_, hn⟩ := hms.le_disp Tree.MemoOK.nil hd
  exact ⟨d, n, M', hms, by omega⟩

/-- Budgeted provability with the memo extends provability on disp's count with
the memo off. -/
theorem gmoProv_of_disp {P : Pres} {k : Nat} {J : Judgement} (h : gshProvM Tree.noCache P k J) :
    gmoProv P k J := by
  obtain ⟨d, m, hm, he⟩ := h
  have hd := Tree.EvalM.evalDisp he
  obtain ⟨n, M', hms⟩ := hd.memoS Tree.MemoOK.nil
  obtain ⟨_, hn⟩ := hms.le_disp Tree.MemoOK.nil hd
  exact ⟨d, n, M', hms, by omega⟩

/-- **Budgeted provability, memo on against memo off**: the context of thirty
copies of `M` is provable within 2,428,716,204 dispatches with disp's memo, and
not within that budget with the memo off. -/
theorem gmoMon_prov_contrast :
    gmoProv Mon.pres 2428716204 (.ctx (List.replicate 30 Mon.M)) ∧
      ¬ gshProvM Tree.noCache Mon.pres 2428716204 (.ctx (List.replicate 30 Mon.M)) := by
  refine ⟨gmoProv_mon 30, fun h => ?_⟩
  obtain ⟨d, m, hm, he⟩ := h
  have := (gmoMon_disp_contrast (Tree.EvalM.evalDisp he)).1
  omega

end Gat
end TreeCalculus

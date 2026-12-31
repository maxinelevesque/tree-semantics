/-
# Independent lazy source closures and actual tree execution

**`irs14CbnSourceEval`** is a source closure semantics with delayed ordinary
arguments and product fields, explicit modal code closures, unrestricted
fix, and the direct compiler's declared executable-code equality signature.
It contains no tree-evaluation premise. **`irs14CbnSource_sound`** translates
every source derivation into an actual tree run, including code equality,
modal forcing and recursive unfolding. Source closures retain their captured
environments, so the correspondence does not identify unrelated closure trees.

Not proved here. The reverse adequacy direction, source-equation soundness,
injective source quotation and Nat are not established by this module.
The new full-ground syntax and injective representation are separate from
this direct compiler's existing Boolean/product fragment.
-/
import TreeCalculus.IntRecSourceCbnModal

namespace TreeCalculus

open Tree
open Expr

mutual
/-- A source code closure carries no ordinary environment. -/
inductive irs14CbnCode where
  | mk : IrcTm → irs14CbnModEnv → irs14CbnCode
/-- Modal source-code environments. -/
inductive irs14CbnModEnv where
  | nil
  | cons : irs14CbnCode → irs14CbnModEnv → irs14CbnModEnv
end

mutual
/-- A delayed ordinary source computation. -/
inductive irs14CbnClos where
  | mk : IrcTm → irs14CbnModEnv → irs14CbnOrdEnv → irs14CbnClos
/-- Ordinary environments contain thunks, not evaluated source values. -/
inductive irs14CbnOrdEnv where
  | nil
  | cons : irs14CbnClos → irs14CbnOrdEnv → irs14CbnOrdEnv
end

def irs14CbnCodeAt : irs14CbnModEnv → Nat → Option irs14CbnCode
  | .nil, _ => none
  | .cons c _, 0 => some c
  | .cons _ δ, i + 1 => irs14CbnCodeAt δ i

def irs14CbnClosAt : irs14CbnOrdEnv → Nat → Option irs14CbnClos
  | .nil, _ => none
  | .cons c _, 0 => some c
  | .cons _ γ, i + 1 => irs14CbnClosAt γ i

mutual
noncomputable def irs14CbnCodeTree : irs14CbnCode → Tree
  | .mk M δ => irs14CbnC (irs14CbnModalTree δ) M
noncomputable def irs14CbnModalTree : irs14CbnModEnv → Nat → Tree
  | .nil, _ => .leaf
  | .cons c _, 0 => irs14CbnCodeTree c
  | .cons _ δ, i + 1 => irs14CbnModalTree δ i
end

mutual
noncomputable def irs14CbnClosTree : irs14CbnClos → Tree
  | .mk M δ γ => .fork (irs14CbnC (irs14CbnModalTree δ) M) (irs14CbnOrdTree γ)
noncomputable def irs14CbnOrdTree : irs14CbnOrdEnv → Tree
  | .nil => .leaf
  | .cons c γ => .fork (irs14CbnOrdTree γ) (irs14CbnClosTree c)
end

/-- Literal backend assignment after extending a source modal environment. -/
theorem irs14CbnModalTree_cons (c : irs14CbnCode) (δ : irs14CbnModEnv) :
    irs14CbnModalTree (.cons c δ) = ircCons (irs14CbnCodeTree c) (irs14CbnModalTree δ) := by
  funext i
  cases i <;> rfl

/-- Source weak-head results, with functions and pairs retaining lazy closures. -/
inductive irs14CbnVal where
  | tru | fls
  | fn : IrcTy → IrcTm → irs14CbnModEnv → irs14CbnOrdEnv → irs14CbnVal
  | pair : irs14CbnClos → irs14CbnClos → irs14CbnVal
  | code : irs14CbnCode → irs14CbnVal
  | eq0 : IrcTy → irs14CbnVal
  | eq1 : IrcTy → irs14CbnClos → irs14CbnVal

noncomputable def irs14CbnValTree : irs14CbnVal → Tree
  | .tru => tt
  | .fls => ff
  | .fn _ M δ γ => ircClo (irs14CbnC (irs14CbnModalTree δ) M) (irs14CbnOrdTree γ)
  | .pair a b => .fork (irs14CbnClosTree a) (irs14CbnClosTree b)
  | .code c => irs14CbnCodeTree c
  | .eq0 _ => irs14EqThunk
  | .eq1 _ a => lam (ext ρ0 (irs14CbnClosTree a)) irs14EqThunkBody

/-- An independent source closure evaluator. No constructor assumes a
backend tree run. Equality is the explicitly declared direct-code primitive. -/
inductive irs14CbnSourceEval : irs14CbnClos → irs14CbnVal → Prop where
  | mv {i δ γ M δ' r} : irs14CbnCodeAt δ i = some (.mk M δ') →
      irs14CbnSourceEval (.mk M δ' γ) r → irs14CbnSourceEval (.mk (.mv i) δ γ) r
  | var {i δ γ a r} : irs14CbnClosAt γ i = some a →
      irs14CbnSourceEval a r → irs14CbnSourceEval (.mk (.v i) δ γ) r
  | lam {A M δ γ} : irs14CbnSourceEval (.mk (.lam A M) δ γ) (.fn A M δ γ)
  | appFn {A M N L δ γ δ' γ' r} :
      irs14CbnSourceEval (.mk M δ γ) (.fn A L δ' γ') →
      irs14CbnSourceEval (.mk L δ' (.cons (.mk N δ γ) γ')) r →
      irs14CbnSourceEval (.mk (.app M N) δ γ) r
  | pair {M N δ γ} : irs14CbnSourceEval (.mk (.pair M N) δ γ)
      (.pair (.mk M δ γ) (.mk N δ γ))
  | fst {M δ γ a b r} : irs14CbnSourceEval (.mk M δ γ) (.pair a b) →
      irs14CbnSourceEval a r → irs14CbnSourceEval (.mk (.fst M) δ γ) r
  | snd {M δ γ a b r} : irs14CbnSourceEval (.mk M δ γ) (.pair a b) →
      irs14CbnSourceEval b r → irs14CbnSourceEval (.mk (.snd M) δ γ) r
  | tru {δ γ} : irs14CbnSourceEval (.mk .tru δ γ) .tru
  | fls {δ γ} : irs14CbnSourceEval (.mk .fls δ γ) .fls
  | iteTrue {M N P δ γ r} : irs14CbnSourceEval (.mk M δ γ) .tru →
      irs14CbnSourceEval (.mk N δ γ) r → irs14CbnSourceEval (.mk (.ite M N P) δ γ) r
  | iteFalse {M N P δ γ r} : irs14CbnSourceEval (.mk M δ γ) .fls →
      irs14CbnSourceEval (.mk P δ γ) r → irs14CbnSourceEval (.mk (.ite M N P) δ γ) r
  | box {M δ γ} : irs14CbnSourceEval (.mk (.box M) δ γ) (.code (.mk M δ))
  | letbox {M N δ γ c r} : irs14CbnSourceEval (.mk M δ γ) (.code c) →
      irs14CbnSourceEval (.mk N (.cons c δ) γ) r →
      irs14CbnSourceEval (.mk (.letbox M N) δ γ) r
  | fix {A M δ γ r} :
      irs14CbnSourceEval (.mk M δ (.cons (.mk (.box (.fix A M)) δ .nil) .nil)) r →
      irs14CbnSourceEval (.mk (.fix A M) δ γ) r
  | eqc {A δ γ} : irs14CbnSourceEval (.mk (.eqc A) δ γ) (.eq0 A)
  | eqFirst {A M N δ γ} : irs14CbnSourceEval (.mk M δ γ) (.eq0 A) →
      irs14CbnSourceEval (.mk (.app M N) δ γ) (.eq1 A (.mk N δ γ))
  | eqTrue {A M N δ γ a c d} :
      irs14CbnSourceEval (.mk M δ γ) (.eq1 A a) → irs14CbnSourceEval a (.code c) →
      irs14CbnSourceEval (.mk N δ γ) (.code d) → irs14CbnCodeTree c = irs14CbnCodeTree d →
      irs14CbnSourceEval (.mk (.app M N) δ γ) .tru
  | eqFalse {A M N δ γ a c d} :
      irs14CbnSourceEval (.mk M δ γ) (.eq1 A a) → irs14CbnSourceEval a (.code c) →
      irs14CbnSourceEval (.mk N δ γ) (.code d) → irs14CbnCodeTree c ≠ irs14CbnCodeTree d →
      irs14CbnSourceEval (.mk (.app M N) δ γ) .fls

/-- Modal lookup is literally the code supplied to the backend. -/
theorem irs14CbnCodeAt_tree : ∀ {δ : irs14CbnModEnv} {i : Nat} {c : irs14CbnCode},
    irs14CbnCodeAt δ i = some c → irs14CbnModalTree δ i = irs14CbnCodeTree c
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => by cases h; rfl
  | .cons _ δ, i + 1, _, h => irs14CbnCodeAt_tree (δ := δ) h

/-- Ordinary lookup returns a delayed source closure's literal tree pair. -/
theorem irs14CbnClosAt_tree : ∀ {γ : irs14CbnOrdEnv} {i : Nat} {a : irs14CbnClos},
    irs14CbnClosAt γ i = some a →
      Eval (ircProj i) (irs14CbnOrdTree γ) (irs14CbnClosTree a)
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => by cases h; exact ircProj_eval_zero _ _
  | .cons _ γ, i + 1, _, h => ircProj_eval_succ (irs14CbnClosAt_tree (γ := γ) h)

/-- The direct recursive tree is an explicit fixed point of the thunked body. -/
theorem irs14Cbn_fix_code (δ : Nat → Tree) (A : IrcTy) (M : IrcTm) :
    irs14CbnC δ (.fix A M) =
      fixOf (ircFixFT (.fork (.stem (.fork .leaf (irs14CbnC δ M))) irs14DelayEnv)) := by
  simp only [irs14CbnC, irs14CbnTmpl, irs14CbnFixT, ircFixT, ircFixF, ircFixFT,
    ircS, ircK, IrcT.plug, IrcT.plug_ofTree]
  rfl

/-- Exact recursive unfolding into the source machine's diagonal thunk. -/
theorem irs14CbnFix_unfold {δ : Nat → Tree} {A : IrcTy} {M : IrcTm} {γ r : Tree} :
    Eval (irs14CbnC δ (.fix A M)) γ r ↔
      Eval (irs14CbnC δ M)
        (.fork .leaf (.fork (.fork .leaf (irs14CbnC δ (.fix A M))) .leaf)) r := by
  rw [irs14Cbn_fix_code]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.cost
    obtain ⟨f, k, hf, hk, _⟩ := fixT_unfold hn
    cases hf.det (ircFixFT_eval _ _)
    have hw := ircInner_iff.mp hk.eval
    cases hw with
    | s h1 h2 h3 =>
      cases h1
      cases h2.det (irs14DelayEnv_eval _)
      exact h3
  · intro h
    apply fixT_fold (ircFixFT_eval _ _)
    apply ircInner_iff.mpr
    exact Eval.s (Eval.k _ _) (irs14DelayEnv_eval _) h

/-- Source closure interpretation, expressed as execution of its code. -/
def irs14CbnClosRuns (a : irs14CbnClos) (r : Tree) : Prop :=
  match a with
  | .mk M δ γ => Eval (irs14CbnC (irs14CbnModalTree δ) M) (irs14CbnOrdTree γ) r

/-- A source closure run forces its literal delayed representation. -/
theorem irs14CbnClos_force {a : irs14CbnClos} {r : Tree} (h : irs14CbnClosRuns a r) :
    Eval irs14Force (irs14CbnClosTree a) r := by
  cases a with
  | mk M δ γ => exact irs14Force_eval h

/-- **Every independent source derivation produces an actual tree run.** -/
theorem irs14CbnSource_sound {a : irs14CbnClos} {v : irs14CbnVal}
    (h : irs14CbnSourceEval a v) : irs14CbnClosRuns a (irs14CbnValTree v) := by
  induction h with
  | mv hi h ih =>
    change Eval (irs14CbnModalTree _ _) _ _
    rw [irs14CbnCodeAt_tree hi]
    exact ih
  | var hi h ih =>
    simpa only [irs14CbnClosRuns, irs14CbnC, irs14CbnTmpl, ircS, ircK,
      IrcT.plug, IrcT.plug_ofTree] using
      (Eval.s (Eval.k irs14Force _) (irs14CbnClosAt_tree hi) (irs14CbnClos_force ih))
  | lam => exact irs14Cbn_lam _ _ _ _
  | appFn hf hb ihf ihb => exact irs14Cbn_app ihf (ircClo_apply ihb)
  | pair => exact irs14Cbn_pair _ _ _ _
  | @fst M δ γ a b r hp ha ihp iha =>
    cases a with
    | mk L δ' γ' => exact irs14Cbn_fst ihp iha
  | @snd M δ γ a b r hp hb ihp ihb =>
    cases b with
    | mk L δ' γ' => exact irs14Cbn_snd ihp ihb
  | tru => exact irs14Cbn_tru _ _
  | fls => exact irs14Cbn_fls _ _
  | iteTrue hc hb ihc ihb =>
    exact Eval.s (Eval.s (Eval.k _ _) ihc (Eval.tstem (Eval.k _ _))) (idT_eval _) ihb
  | iteFalse hc hb ihc ihb =>
    exact Eval.s (Eval.s (Eval.k _ _) ihc (Eval.tleaf _ _ _)) (idT_eval _) ihb
  | box => exact irs14Cbn_box _ _ _
  | letbox hc hb ihc ihb =>
    apply irs14CbnLetbox.mpr
    exact ⟨_, ihc, by simpa only [irs14CbnClosRuns, irs14CbnModalTree_cons, irs14CbnValTree] using ihb⟩
  | fix hb ihb => exact irs14CbnFix_unfold.mpr ihb
  | eqc => exact irs14Cbn_eqc _ _ _
  | eqFirst hf ihf => exact irs14Cbn_app ihf (irs14EqThunk_first _)
  | @eqTrue A M N δ γ a c d hf ha hb he ihf iha ihb =>
    have hx := irs14EqThunk_second (irs14CbnClos_force iha) (irs14Force_eval ihb)
    have hcond : irs14CbnValTree (.code c) = irs14CbnValTree (.code d) := he
    rw [ite_eq_left hcond] at hx
    exact irs14Cbn_app ihf hx
  | @eqFalse A M N δ γ a c d hf ha hb he ihf iha ihb =>
    have hx := irs14EqThunk_second (irs14CbnClos_force iha) (irs14Force_eval ihb)
    have hcond : irs14CbnValTree (.code c) ≠ irs14CbnValTree (.code d) := he
    rw [ite_eq_right hcond] at hx
    exact irs14Cbn_app ihf hx

/-- A nonvacuous source derivation for ignored divergence. -/
theorem irs14CbnSourceIgnored :
    irs14CbnSourceEval (.mk irbCBVRedex .nil .nil) .tru :=
  .appFn .lam .tru

end TreeCalculus

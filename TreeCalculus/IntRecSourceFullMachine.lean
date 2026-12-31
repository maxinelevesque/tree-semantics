/-
# Independent full-ground lazy source closures and paired code

**`irs14FullSourceEval`** evaluates the full Bool/Nat/product/arrow/box source
language with delayed ordinary arguments, unrestricted fix and syntactic
equality of closed captured source code. No rule assumes a backend run.
**`irs14FullCodeAst_eq`** proves each quotation carries the AST of that same
captured source closure. **`irs14FullSource_sound`** translates every source
derivation into actual execution of the paired-code compiler.

Not proved here. Reverse adequacy, the closure's source typing invariants and
full permitted-context equation soundness are separate obligations. AST
comparison is the new explicit signature, not old executable-code equality.
-/
import TreeCalculus.IntRecSourceFullEval

namespace TreeCalculus

open Tree
open Expr

mutual
/-- A source code closure carries no ordinary environment. -/
inductive irs14FullCode where
  | mk : irs14Tm → irs14FullModEnv → irs14FullCode
/-- Modal source-code environments. -/
inductive irs14FullModEnv where
  | nil
  | cons : irs14FullCode → irs14FullModEnv → irs14FullModEnv
end

mutual
/-- A delayed ordinary source computation. -/
inductive irs14FullClos where
  | mk : irs14Tm → irs14FullModEnv → irs14FullOrdEnv → irs14FullClos
/-- Ordinary environments contain thunks, not evaluated source values. -/
inductive irs14FullOrdEnv where
  | nil
  | cons : irs14FullClos → irs14FullOrdEnv → irs14FullOrdEnv
end

def irs14FullCodeAt : irs14FullModEnv → Nat → Option irs14FullCode
  | .nil, _ => none
  | .cons c _, 0 => some c
  | .cons _ δ, i + 1 => irs14FullCodeAt δ i

def irs14FullClosAt : irs14FullOrdEnv → Nat → Option irs14FullClos
  | .nil, _ => none
  | .cons c _, 0 => some c
  | .cons _ γ, i + 1 => irs14FullClosAt γ i

mutual
/-- The source represented by a code closure after closing its captured modal variables. -/
def irs14FullCodeSource : irs14FullCode → irs14Tm
  | .mk M δ => irs14CloseAt 0 (irs14FullModalSource δ) M
def irs14FullModalSource : irs14FullModEnv → Nat → irs14Tm
  | .nil, _ => .tru
  | .cons c _, 0 => irs14FullCodeSource c
  | .cons _ δ, i + 1 => irs14FullModalSource δ i
end

def irs14FullCodeAst (c : irs14FullCode) : Tree := irs14TmCode (irs14FullCodeSource c)

mutual
noncomputable def irs14FullCodeExec : irs14FullCode → Tree
  | .mk M δ => irs14FullC (irs14FullModalTree δ) M
/-- The same finite source code closure supplies an AST and executable slot. -/
noncomputable def irs14FullModalTree : irs14FullModEnv → Nat → Tree
  | .nil, k => if k % 2 = 0 then irs14TmCode .tru else .fork .leaf tt
  | .cons c _, 0 => irs14FullCodeAst c
  | .cons c _, 1 => irs14FullCodeExec c
  | .cons _ δ, i + 2 => irs14FullModalTree δ i
end

noncomputable def irs14FullCodeTree (c : irs14FullCode) : Tree :=
  .fork (irs14FullCodeAst c) (irs14FullCodeExec c)

/-- Every AST slot is the representation of its captured source closure. -/
theorem irs14FullModalTree_ast (δ : irs14FullModEnv) (i : Nat) :
    irs14FullModalTree δ (2 * i) = irs14TmCode (irs14FullModalSource δ i) := by
  induction i generalizing δ with
  | zero => cases δ <;> rfl
  | succ i ih =>
    cases δ with
    | nil => simp [irs14FullModalTree, irs14FullModalSource, show (2 * (i + 1)) % 2 = 0 by omega]
    | cons c δ => simpa only [Nat.mul_add, Nat.add_assoc, irs14FullModalTree,
        irs14FullModalSource] using ih δ

/-- Quoted metadata is exactly the AST of the closed source closure. -/
theorem irs14FullCodeAst_eq (M : irs14Tm) (δ : irs14FullModEnv) :
    (irs14FullAstT 0 M).plug (irs14FullModalTree δ) = irs14FullCodeAst (.mk M δ) :=
  irs14FullAst_close M 0 (irs14FullModalSource δ) (irs14FullModalTree δ)
    (irs14FullModalTree_ast δ)

mutual
noncomputable def irs14FullClosTree : irs14FullClos → Tree
  | .mk M δ γ => .fork (irs14FullC (irs14FullModalTree δ) M) (irs14FullOrdTree γ)
noncomputable def irs14FullOrdTree : irs14FullOrdEnv → Tree
  | .nil => .leaf
  | .cons c γ => .fork (irs14FullOrdTree γ) (irs14FullClosTree c)
end

/-- Extending a source modal environment extends both literal slots. -/
theorem irs14FullModalTree_cons (c : irs14FullCode) (δ : irs14FullModEnv) :
    irs14FullModalTree (.cons c δ) =
      ircCons (irs14FullCodeAst c) (ircCons (irs14FullCodeExec c) (irs14FullModalTree δ)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

/-- Source weak-head results, with functions and pairs retaining lazy closures. -/
inductive irs14FullVal where
  | tru | fls
  | nat : Nat → irs14FullVal
  | succ | pred | iszero
  | fn : irs14Ty → irs14Tm → irs14FullModEnv → irs14FullOrdEnv → irs14FullVal
  | pair : irs14FullClos → irs14FullClos → irs14FullVal
  | code : irs14FullCode → irs14FullVal
  | eq0 : irs14Ty → irs14FullVal
  | eq1 : irs14Ty → irs14FullClos → irs14FullVal

noncomputable def irs14FullValTree : irs14FullVal → Tree
  | .tru => tt
  | .fls => ff
  | .nat n => num n
  | .succ => irs14NatThunk .leaf
  | .pred => irs14NatThunk irs14NatPred
  | .iszero => irs14NatThunk irs14NatZero
  | .fn _ M δ γ => ircClo (irs14FullC (irs14FullModalTree δ) M) (irs14FullOrdTree γ)
  | .pair a b => .fork (irs14FullClosTree a) (irs14FullClosTree b)
  | .code c => irs14FullCodeTree c
  | .eq0 _ => irs14AstEqThunk
  | .eq1 _ a => lam (ext ρ0 (irs14FullClosTree a)) irs14AstEqBody

/-- An independent source closure evaluator. No constructor assumes a
backend tree run. Equality is the explicitly declared direct-code primitive. -/
inductive irs14FullSourceEval : irs14FullClos → irs14FullVal → Prop where
  | mv {i δ γ M δ' r} : irs14FullCodeAt δ i = some (.mk M δ') →
      irs14FullSourceEval (.mk M δ' γ) r → irs14FullSourceEval (.mk (.mv i) δ γ) r
  | var {i δ γ a r} : irs14FullClosAt γ i = some a →
      irs14FullSourceEval a r → irs14FullSourceEval (.mk (.v i) δ γ) r
  | lam {A M δ γ} : irs14FullSourceEval (.mk (.lam A M) δ γ) (.fn A M δ γ)
  | appFn {A M N L δ γ δ' γ' r} :
      irs14FullSourceEval (.mk M δ γ) (.fn A L δ' γ') →
      irs14FullSourceEval (.mk L δ' (.cons (.mk N δ γ) γ')) r →
      irs14FullSourceEval (.mk (.app M N) δ γ) r
  | pair {M N δ γ} : irs14FullSourceEval (.mk (.pair M N) δ γ)
      (.pair (.mk M δ γ) (.mk N δ γ))
  | fst {M δ γ a b r} : irs14FullSourceEval (.mk M δ γ) (.pair a b) →
      irs14FullSourceEval a r → irs14FullSourceEval (.mk (.fst M) δ γ) r
  | snd {M δ γ a b r} : irs14FullSourceEval (.mk M δ γ) (.pair a b) →
      irs14FullSourceEval b r → irs14FullSourceEval (.mk (.snd M) δ γ) r
  | tru {δ γ} : irs14FullSourceEval (.mk .tru δ γ) .tru
  | fls {δ γ} : irs14FullSourceEval (.mk .fls δ γ) .fls
  | iteTrue {M N P δ γ r} : irs14FullSourceEval (.mk M δ γ) .tru →
      irs14FullSourceEval (.mk N δ γ) r → irs14FullSourceEval (.mk (.ite M N P) δ γ) r
  | iteFalse {M N P δ γ r} : irs14FullSourceEval (.mk M δ γ) .fls →
      irs14FullSourceEval (.mk P δ γ) r → irs14FullSourceEval (.mk (.ite M N P) δ γ) r
  | box {M δ γ} : irs14FullSourceEval (.mk (.box M) δ γ) (.code (.mk M δ))
  | letbox {M N δ γ c r} : irs14FullSourceEval (.mk M δ γ) (.code c) →
      irs14FullSourceEval (.mk N (.cons c δ) γ) r →
      irs14FullSourceEval (.mk (.letbox M N) δ γ) r
  | fix {A M δ γ r} :
      irs14FullSourceEval (.mk M δ (.cons (.mk (.box (.fix A M)) δ .nil) .nil)) r →
      irs14FullSourceEval (.mk (.fix A M) δ γ) r
  | eqc {A δ γ} : irs14FullSourceEval (.mk (.eqc A) δ γ) (.eq0 A)
  | eqFirst {A M N δ γ} : irs14FullSourceEval (.mk M δ γ) (.eq0 A) →
      irs14FullSourceEval (.mk (.app M N) δ γ) (.eq1 A (.mk N δ γ))
  | eqTrue {A M N δ γ a c d} :
      irs14FullSourceEval (.mk M δ γ) (.eq1 A a) → irs14FullSourceEval a (.code c) →
      irs14FullSourceEval (.mk N δ γ) (.code d) → irs14FullCodeSource c = irs14FullCodeSource d →
      irs14FullSourceEval (.mk (.app M N) δ γ) .tru
  | eqFalse {A M N δ γ a c d} :
      irs14FullSourceEval (.mk M δ γ) (.eq1 A a) → irs14FullSourceEval a (.code c) →
      irs14FullSourceEval (.mk N δ γ) (.code d) → irs14FullCodeSource c ≠ irs14FullCodeSource d →
      irs14FullSourceEval (.mk (.app M N) δ γ) .fls

  | numeral {δ γ} (n : Nat) : irs14FullSourceEval (.mk (.numeral n) δ γ) (.nat n)
  | succ {δ γ} : irs14FullSourceEval (.mk .succ δ γ) .succ
  | pred {δ γ} : irs14FullSourceEval (.mk .pred δ γ) .pred
  | iszero {δ γ} : irs14FullSourceEval (.mk .iszero δ γ) .iszero
  | appSucc {M N δ γ n} : irs14FullSourceEval (.mk M δ γ) .succ →
      irs14FullSourceEval (.mk N δ γ) (.nat n) →
      irs14FullSourceEval (.mk (.app M N) δ γ) (.nat (n + 1))
  | appPred {M N δ γ n} : irs14FullSourceEval (.mk M δ γ) .pred →
      irs14FullSourceEval (.mk N δ γ) (.nat n) →
      irs14FullSourceEval (.mk (.app M N) δ γ) (.nat (n - 1))
  | appZeroTrue {M N δ γ} : irs14FullSourceEval (.mk M δ γ) .iszero →
      irs14FullSourceEval (.mk N δ γ) (.nat 0) →
      irs14FullSourceEval (.mk (.app M N) δ γ) .tru
  | appZeroFalse {M N δ γ n} : irs14FullSourceEval (.mk M δ γ) .iszero →
      irs14FullSourceEval (.mk N δ γ) (.nat (n + 1)) →
      irs14FullSourceEval (.mk (.app M N) δ γ) .fls

/-- Modal forcing uses the executable slot of that same source closure. -/
theorem irs14FullCodeAt_exec : ∀ {δ : irs14FullModEnv} {i : Nat} {c : irs14FullCode},
    irs14FullCodeAt δ i = some c → irs14FullModalTree δ (2 * i + 1) = irs14FullCodeExec c
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => by cases h; rfl
  | .cons _ δ, i + 1, _, h => by
    simpa only [Nat.mul_add, Nat.add_assoc, irs14FullModalTree] using
      irs14FullCodeAt_exec (δ := δ) h

/-- Ordinary lookup returns a delayed source closure's literal tree pair. -/
theorem irs14FullClosAt_tree : ∀ {γ : irs14FullOrdEnv} {i : Nat} {a : irs14FullClos},
    irs14FullClosAt γ i = some a →
      Eval (ircProj i) (irs14FullOrdTree γ) (irs14FullClosTree a)
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => by cases h; exact ircProj_eval_zero _ _
  | .cons _ γ, i + 1, _, h => ircProj_eval_succ (irs14FullClosAt_tree (γ := γ) h)

/-- Source closure interpretation, expressed as execution of its code. -/
def irs14FullClosRuns (a : irs14FullClos) (r : Tree) : Prop :=
  match a with
  | .mk M δ γ => Eval (irs14FullC (irs14FullModalTree δ) M) (irs14FullOrdTree γ) r

/-- A source closure run forces its literal delayed representation. -/
theorem irs14FullClos_force {a : irs14FullClos} {r : Tree} (h : irs14FullClosRuns a r) :
    Eval irs14Force (irs14FullClosTree a) r := by
  cases a with
  | mk M δ γ => exact irs14Force_eval h

/-- **Every independent source derivation produces an actual tree run.** -/
theorem irs14FullSource_sound {a : irs14FullClos} {v : irs14FullVal}
    (h : irs14FullSourceEval a v) : irs14FullClosRuns a (irs14FullValTree v) := by
  induction h with
  | mv hi h ih =>
    change Eval (irs14FullModalTree _ _) _ _
    rw [irs14FullCodeAt_exec hi]
    exact ih
  | var hi h ih =>
    simpa only [irs14FullClosRuns, irs14FullC, irs14FullTmpl, ircS, ircK,
      IrcT.plug, IrcT.plug_ofTree] using
      (Eval.s (Eval.k irs14Force _) (irs14FullClosAt_tree hi) (irs14FullClos_force ih))
  | lam => exact irs14Full_lam _ _ _ _
  | appFn hf hb ihf ihb => exact irs14Full_app ihf (ircClo_apply ihb)
  | pair => exact irs14Full_pair _ _ _ _
  | @fst M δ γ a b r hp ha ihp iha =>
    cases a with
    | mk L δ' γ' =>
      exact Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) ihp (fstT_eval _ _)) (irs14Force_eval iha)
  | @snd M δ γ a b r hp hb ihp ihb =>
    cases b with
    | mk L δ' γ' =>
      exact Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) ihp (sndT_eval _ _)) (irs14Force_eval ihb)
  | tru => exact irs14Full_tru _ _
  | fls => exact irs14Full_fls _ _
  | iteTrue hc hb ihc ihb =>
    exact Eval.s (Eval.s (Eval.k _ _) ihc (Eval.tstem (Eval.k _ _))) (idT_eval _) ihb
  | iteFalse hc hb ihc ihb =>
    exact Eval.s (Eval.s (Eval.k _ _) ihc (Eval.tleaf _ _ _)) (idT_eval _) ihb
  | @box M δ γ =>
    simpa only [irs14FullClosRuns, irs14FullValTree, irs14FullCodeTree,
      irs14FullCodeExec, irs14FullCodeAst_eq] using irs14Full_box (irs14FullModalTree δ) M (irs14FullOrdTree γ)
  | letbox hc hb ihc ihb =>
    apply irs14FullLetbox ihc
    simpa only [irs14FullClosRuns, irs14FullModalTree_cons] using ihb
  | fix hb ihb =>
    apply irs14FullFix_unfold.mpr
    simpa only [irs14FullClosRuns, irs14FullOrdTree, irs14FullClosTree,
      irs14FullDiagonalEnv, irs14FullC, irs14FullTmpl, ircK, IrcT.plug,
      irs14FullCodeAst_eq] using ihb
  | eqc =>
    simp only [irs14FullClosRuns, irs14FullValTree, irs14FullC, irs14FullTmpl,
      ircK, IrcT.plug, IrcT.plug_ofTree]
    exact Eval.k _ _
  | eqFirst hf ihf => exact irs14Full_app ihf (irs14AstEq_first _)
  | @eqTrue A M N δ γ a c d hf ha hb he ihf iha ihb =>
    have hx := irs14AstEq_second (irs14FullClos_force iha) (irs14Force_eval ihb)
    have hcond : irs14FullCodeAst c = irs14FullCodeAst d := congrArg irs14TmCode he
    rw [ite_eq_left hcond] at hx
    exact irs14Full_app ihf hx
  | @eqFalse A M N δ γ a c d hf ha hb he ihf iha ihb =>
    have hx := irs14AstEq_second (irs14FullClos_force iha) (irs14Force_eval ihb)
    have hcond : irs14FullCodeAst c ≠ irs14FullCodeAst d := by
      intro hh; exact he ((irs14TmCode_inj _ _).mp hh)
    rw [ite_eq_right hcond] at hx
    exact irs14Full_app ihf hx
  | numeral n => exact irs14Full_numeral _ _ n
  | succ => exact Eval.k _ _
  | pred => exact Eval.k _ _
  | iszero => exact Eval.k _ _
  | appSucc hf hn ihf ihn => exact irs14Full_app ihf (irs14FullNatSucc _ (irs14Force_eval ihn))
  | appPred hf hn ihf ihn => exact irs14Full_app ihf (irs14FullNatPred _ (irs14Force_eval ihn))
  | appZeroTrue hf hn ihf ihn =>
    apply irs14Full_app ihf
    simpa only [irs14FullValTree, ite_true] using irs14FullNatZero 0 (irs14Force_eval ihn)
  | appZeroFalse hf hn ihf ihn =>
    apply irs14Full_app ihf
    simpa only [irs14FullValTree, Nat.succ_ne_zero, ite_false] using irs14FullNatZero _ (irs14Force_eval ihn)

/-- A nonvacuous source derivation for ignored divergence. -/
theorem irs14FullSourceIgnored :
    irs14FullSourceEval (.mk (irs14Embed irbCBVRedex) .nil .nil) .tru :=
  .appFn .lam .tru

end TreeCalculus

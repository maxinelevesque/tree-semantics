/-
# Paired source-AST and executable quotation for full-ground CBN syntax

**`irs14Build2_eval`** fills a modal binder's AST and executable template
slots together, using two applications of the existing verified runtime
paster. **`irs14Build2_subst`** proves literal paired-slot substitution.
**`irs14FullAst_close`** identifies binder-aware quoted AST templates with
the representation of the source after closing its outer modal variables.
The full compiler includes Nat, delayed arguments/products, paired quotation
and AST equality; its source metadata retains every annotation.

Not proved here. Full-ground compiler adequacy, all typing/equation
constructors and paired AST/executable closing coherence are not inferred
from these construction lemmas. The AST primitive has deliberately different
semantics from old compiled-code equality, whose collision is proved in
`IntRecSourceReify`; no categorical model claim is made.
-/
import TreeCalculus.IntRecSourceReify

namespace TreeCalculus

open Tree
open Expr

/-- Literal source-data node as a template. -/
def irs14AstNode (tag : Nat) (payload : IrcT) : IrcT := .fk (IrcT.ofTree (num tag)) payload

/-- Binder-aware source closing. Substituends are intended to be modal-closed
source terms; ordinary binders do not affect modal indices. -/
def irs14CloseAt (d : Nat) (τ : Nat → irs14Tm) : irs14Tm → irs14Tm
  | .mv i => if i < d then .mv i else τ (i - d)
  | .v i => .v i
  | .lam A M => .lam A (irs14CloseAt d τ M)
  | .app M N => .app (irs14CloseAt d τ M) (irs14CloseAt d τ N)
  | .pair M N => .pair (irs14CloseAt d τ M) (irs14CloseAt d τ N)
  | .fst M => .fst (irs14CloseAt d τ M)
  | .snd M => .snd (irs14CloseAt d τ M)
  | .tru => .tru
  | .fls => .fls
  | .ite M N P => .ite (irs14CloseAt d τ M) (irs14CloseAt d τ N) (irs14CloseAt d τ P)
  | .box M => .box (irs14CloseAt d τ M)
  | .letbox M N => .letbox (irs14CloseAt d τ M) (irs14CloseAt (d + 1) τ N)
  | .fix A M => .fix A (irs14CloseAt d τ M)
  | .eqc A => .eqc A
  | .numeral n => .numeral n
  | .succ => .succ
  | .pred => .pred
  | .iszero => .iszero

/-- AST template with two slots per free modal variable. Even slots carry
source ASTs; odd slots carry executable programs and are unused here. -/
def irs14FullAstT (d : Nat) : irs14Tm → IrcT
  | .mv i => if i < d then IrcT.ofTree (irs14TmCode (.mv i)) else .hole (2 * (i - d))
  | .v i => IrcT.ofTree (irs14TmCode (.v i))
  | .lam A M => irs14AstNode 2 (.fk (IrcT.ofTree (irs14TyCode A)) (irs14FullAstT d M))
  | .app M N => irs14AstNode 3 (.fk (irs14FullAstT d M) (irs14FullAstT d N))
  | .pair M N => irs14AstNode 4 (.fk (irs14FullAstT d M) (irs14FullAstT d N))
  | .fst M => irs14AstNode 5 (irs14FullAstT d M)
  | .snd M => irs14AstNode 6 (irs14FullAstT d M)
  | .tru => IrcT.ofTree (irs14TmCode .tru)
  | .fls => IrcT.ofTree (irs14TmCode .fls)
  | .ite M N P => irs14AstNode 9 (.fk (irs14FullAstT d M) (.fk (irs14FullAstT d N) (irs14FullAstT d P)))
  | .box M => irs14AstNode 10 (irs14FullAstT d M)
  | .letbox M N => irs14AstNode 11 (.fk (irs14FullAstT d M) (irs14FullAstT (d + 1) N))
  | .fix A M => irs14AstNode 12 (.fk (IrcT.ofTree (irs14TyCode A)) (irs14FullAstT d M))
  | .eqc A => IrcT.ofTree (irs14TmCode (.eqc A))
  | .numeral n => IrcT.ofTree (irs14TmCode (.numeral n))
  | .succ => IrcT.ofTree (irs14TmCode .succ)
  | .pred => IrcT.ofTree (irs14TmCode .pred)
  | .iszero => IrcT.ofTree (irs14TmCode .iszero)

/-- **Quoted ASTs literally represent the source with outer modal variables closed.** -/
theorem irs14FullAst_close (M : irs14Tm) : ∀ d τ δ,
    (∀ i, δ (2 * i) = irs14TmCode (τ i)) →
      (irs14FullAstT d M).plug δ = irs14TmCode (irs14CloseAt d τ M) := by
  induction M with
  | mv i =>
    intro d τ δ hδ
    by_cases hi : i < d
    · simp only [irs14FullAstT, irs14CloseAt, ite_eq_left hi, IrcT.plug_ofTree]
    · simp only [irs14FullAstT, irs14CloseAt, ite_eq_right hi, IrcT.plug, hδ]
  | v i => intro d τ δ hδ; exact IrcT.plug_ofTree δ _
  | lam A M ih => intro d τ δ hδ; simp [irs14FullAstT, irs14CloseAt, irs14TmCode, irs14AstNode, IrcT.plug, IrcT.plug_ofTree, ih d τ δ hδ]
  | app M N ih ih' => intro d τ δ hδ; simp [irs14FullAstT, irs14CloseAt, irs14TmCode, irs14AstNode, IrcT.plug, IrcT.plug_ofTree, ih d τ δ hδ, ih' d τ δ hδ]
  | pair M N ih ih' => intro d τ δ hδ; simp [irs14FullAstT, irs14CloseAt, irs14TmCode, irs14AstNode, IrcT.plug, IrcT.plug_ofTree, ih d τ δ hδ, ih' d τ δ hδ]
  | fst M ih => intro d τ δ hδ; simp [irs14FullAstT, irs14CloseAt, irs14TmCode, irs14AstNode, IrcT.plug, IrcT.plug_ofTree, ih d τ δ hδ]
  | snd M ih => intro d τ δ hδ; simp [irs14FullAstT, irs14CloseAt, irs14TmCode, irs14AstNode, IrcT.plug, IrcT.plug_ofTree, ih d τ δ hδ]
  | tru => intro d τ δ hδ; exact IrcT.plug_ofTree δ _
  | fls => intro d τ δ hδ; exact IrcT.plug_ofTree δ _
  | ite M N P ih ih' ih'' => intro d τ δ hδ; simp [irs14FullAstT, irs14CloseAt, irs14TmCode, irs14AstNode, IrcT.plug, IrcT.plug_ofTree, ih d τ δ hδ, ih' d τ δ hδ, ih'' d τ δ hδ]
  | box M ih => intro d τ δ hδ; simp [irs14FullAstT, irs14CloseAt, irs14TmCode, irs14AstNode, IrcT.plug, IrcT.plug_ofTree, ih d τ δ hδ]
  | letbox M N ih ih' => intro d τ δ hδ; simp [irs14FullAstT, irs14CloseAt, irs14TmCode, irs14AstNode, IrcT.plug, IrcT.plug_ofTree, ih d τ δ hδ, ih' (d+1) τ δ hδ]
  | fix A M ih => intro d τ δ hδ; simp [irs14FullAstT, irs14CloseAt, irs14TmCode, irs14AstNode, IrcT.plug, IrcT.plug_ofTree, ih d τ δ hδ]
  | eqc A => intro d τ δ hδ; exact IrcT.plug_ofTree δ _
  | numeral n => intro d τ δ hδ; exact IrcT.plug_ofTree δ _
  | succ => intro d τ δ hδ; exact IrcT.plug_ofTree δ _
  | pred => intro d τ δ hδ; exact IrcT.plug_ofTree δ _
  | iszero => intro d τ δ hδ; exact IrcT.plug_ofTree δ _

/-- Runtime filling of a pair of modal slots, AST first and execution second. -/
def irs14Build2 (t : IrcT) : IrcT :=
  ircS (ircS (ircK (ircBuild (ircBuild t))) (IrcT.ofTree sndT)) (IrcT.ofTree fstT)

/-- **Both modal slots are pasted literally by the actual tree program.** -/
theorem irs14Build2_eval (δ : Nat → Tree) (ast exe : Tree) (t : IrcT) :
    Eval ((irs14Build2 t).plug δ) (.fork ast exe) (t.plug (ircCons ast (ircCons exe δ))) := by
  simp only [irs14Build2, ircS, ircK, IrcT.plug, IrcT.plug_ofTree]
  exact Eval.s (Eval.s (Eval.k _ _) (sndT_eval ast exe) (ircBuild_eval δ exe _))
    (fstT_eval ast exe) (ircBuild_eval (ircCons exe δ) ast t)

/-- **Pair pasting commutes with literal substitution under two fresh slots.** -/
theorem irs14Build2_subst (σ : Nat → IrcT) (t : IrcT) :
    irs14Build2 (t.subst (ircTUp (ircTUp σ))) = (irs14Build2 t).subst σ := by
  simp only [irs14Build2, ircBuild_subst, ircS, ircK, IrcT.subst, IrcT.subst_ofTree]

/-- The executable diagonal thunk returns `(ASTfix, selfExecutable)`. -/
def irs14FullDelayT (ast : IrcT) : IrcT :=
  let q := ircS (ircK (.st ast)) (IrcT.ofTree sndT)
  let kq := ircS (ircK (.st .lf)) q
  let thunk := ircS (ircS (ircK .lf) kq) (ircK .lf)
  ircS (ircK (.st .lf)) thunk

/-- The diagonal packages finite source metadata alongside the recursive code. -/
theorem irs14FullDelay_eval (δ : Nat → Tree) (ast : IrcT) (c : Tree) :
    Eval ((irs14FullDelayT ast).plug δ) (.fork .leaf c)
      (.fork .leaf (.fork (.fork .leaf (.fork (ast.plug δ) c)) .leaf)) := by
  simp only [irs14FullDelayT, ircS, ircK, IrcT.plug, IrcT.plug_ofTree]
  exact Eval.s (Eval.k _ _)
    (Eval.s (Eval.s (Eval.k _ _)
      (Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) (sndT_eval .leaf c) (Eval.stem _ _)) (Eval.stem _ _))
      (Eval.leaf _)) (Eval.k _ _) (Eval.stem _ _)) (Eval.stem _ _)

noncomputable def irs14AstEqBody : Expr (Option (Option Empty)) :=
  .app (.app (.const eqT) (.app (.const fstT) (.app (.const irs14Force) (.var (some none)))))
    (.app (.const fstT) (.app (.const irs14Force) (.var none)))

noncomputable def irs14AstEqThunk : Tree := lam ρ0 (abs irs14AstEqBody)

/-- A unary Nat primitive expects its argument as a thunk. -/
def irs14NatThunk (op : Tree) : Tree :=
  lam ρ0 (.app (.const op) (.app (.const irs14Force) (.var none)))

def irs14NatPred : Tree := .fork (.fork .leaf idT) .leaf

def irs14NatZero : Tree := .fork (.fork tt (.fork .leaf ff)) .leaf

/-- Full-ground paired-code CBN compilation. AST slots are even, executable
slots are odd; one modal binder introduces two runtime template slots. -/
noncomputable def irs14FullTmpl : irs14Tm → IrcT
  | .mv i => .hole (2 * i + 1)
  | .v i => ircS (ircK (IrcT.ofTree irs14Force)) (IrcT.ofTree (ircProj i))
  | .lam _ M => ircLamT (irs14FullTmpl M)
  | .app M N => ircS (irs14FullTmpl M) (irs14ThunkT (irs14FullTmpl N))
  | .pair M N => ircS (ircS (ircK .lf) (irs14ThunkT (irs14FullTmpl M))) (irs14ThunkT (irs14FullTmpl N))
  | .fst M => ircS (ircK (IrcT.ofTree irs14Force)) (ircS (ircK (IrcT.ofTree fstT)) (irs14FullTmpl M))
  | .snd M => ircS (ircK (IrcT.ofTree irs14Force)) (ircS (ircK (IrcT.ofTree sndT)) (irs14FullTmpl M))
  | .tru => ircK (IrcT.ofTree tt)
  | .fls => ircK (IrcT.ofTree ff)
  | .ite M N P => ircS (ircS (ircK (ircTriT (irs14FullTmpl P) (ircK (irs14FullTmpl N)))) (irs14FullTmpl M)) (IrcT.ofTree idT)
  | .box M => ircK (.fk (irs14FullAstT 0 M) (irs14FullTmpl M))
  | .letbox M N => ircS (ircS (ircK (irs14Build2 (irs14FullTmpl N))) (irs14FullTmpl M)) (IrcT.ofTree idT)
  | .fix A M => ircFixT (ircS (ircK (irs14FullTmpl M)) (irs14FullDelayT (irs14FullAstT 0 (.fix A M))))
  | .eqc _ => ircK (IrcT.ofTree irs14AstEqThunk)
  | .numeral n => ircK (IrcT.ofTree (num n))
  | .succ => ircK (IrcT.ofTree (irs14NatThunk .leaf))
  | .pred => ircK (IrcT.ofTree (irs14NatThunk irs14NatPred))
  | .iszero => ircK (IrcT.ofTree (irs14NatThunk irs14NatZero))

noncomputable def irs14FullC (δ : Nat → Tree) (M : irs14Tm) : Tree := (irs14FullTmpl M).plug δ

end TreeCalculus

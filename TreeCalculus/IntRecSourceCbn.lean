/-
# A direct call-by-name tree compiler for the existing source syntax

**`irs14CbnIgnored`** executes the ignored-divergent-argument beta example
with the new compiler and returns true; **`irs14CbnIgnored_cbv_diverges`**
retains divergence of precisely the same source term with the existing CBV
compiler. Ordinary arguments and both product fields are delayed tree/environment
pairs. Modal variables still designate executable code, and let-box pastes
that code literally.

Not proved here. This direct compiler uses equality of its own compiled codes;
no claim that its equality primitive preserves the old `eqc` representation,
that quotation is injective source reification, or that it implements full
iPCF is made. Source substitution coherence, two-way operational adequacy,
Nat, the full equation theorem and categorical naturality remain obligations.
-/
import TreeCalculus.IntRecSourceFix

namespace TreeCalculus

open Tree
open Expr

/-- Force a delayed program/environment pair. -/
def irs14Force : Tree := .fork (.stem fstT) sndT

theorem irs14Force_eval {c γ r : Tree} (h : Eval c γ r) :
    Eval irs14Force (.fork c γ) r :=
  Eval.s (fstT_eval c γ) (sndT_eval c γ) h

/-- Build a thunk without executing its code. -/
def irs14ThunkT (c : IrcT) : IrcT :=
  ircS (ircK (.st c)) (IrcT.ofTree idT)

theorem irs14Thunk_eval (δ : Nat → Tree) (t : IrcT) (γ : Tree) :
    Eval ((irs14ThunkT t).plug δ) γ (.fork (t.plug δ) γ) := by
  simp only [irs14ThunkT, ircS, ircK, IrcT.plug, IrcT.plug_ofTree]
  exact Eval.s (Eval.k _ _) (idT_eval γ) (Eval.stem _ _)

/-- Repackage the diagonal variable supplied by `ircFixT` as a thunk of
`box self`: forcing it returns the literal recursive program. -/
def irs14DelayEnv : Tree :=
  lam ρ0 (.app (.const (Tree.stem Tree.leaf))
    (.app (.app (.const Tree.leaf)
      (.app (.const (Tree.stem Tree.leaf))
        (.app (.const sndT) (.var none)))) (.const Tree.leaf)))

theorem irs14DelayEnv_eval (c : Tree) :
    Eval irs14DelayEnv (.fork .leaf c) (.fork .leaf (.fork (.fork .leaf c) .leaf)) := by
  apply lam_spec
  exact Ev.app (.const _) (Ev.app
    (Ev.app (.const _) (Ev.app (.const _)
      (Ev.app (.const _) (Ev.var none) (sndT_eval .leaf c)) (Eval.stem _ _)) (Eval.leaf _))
    (.const _) (Eval.stem _ _)) (Eval.stem _ _)

/-- Wrap a CBN body in the thunk conversion expected by the fixed-point code. -/
def irs14CbnFixT (t : IrcT) : IrcT :=
  ircFixT (ircS (ircK t) (IrcT.ofTree irs14DelayEnv))

/-- The body of the curried intensional primitive forces both code arguments.
Its first application retains the first thunk, as a CBN lambda does. -/
noncomputable def irs14EqThunkBody : Expr (Option (Option Empty)) :=
  .app (.app (.const eqT) (.app (.const irs14Force) (.var (some none))))
    (.app (.const irs14Force) (.var none))

/-- Equality of executable CBN codes, with CBN calling convention. -/
noncomputable def irs14EqThunk : Tree := lam ρ0 (abs irs14EqThunkBody)

/-- The first argument is retained without forcing it. -/
theorem irs14EqThunk_first (a : Tree) :
    Eval irs14EqThunk a (lam (ext ρ0 a) irs14EqThunkBody) :=
  lam_spec (lam_ev _ _)

/-- The fully applied primitive compares the two forced literal code trees. -/
theorem irs14EqThunk_second {a b c d : Tree}
    (ha : Eval irs14Force a c) (hb : Eval irs14Force b d) :
    Eval (lam (ext ρ0 a) irs14EqThunkBody) b (if c = d then tt else ff) := by
  classical
  obtain ⟨p, hp, hspec⟩ := eqT_spec c
  apply lam_spec
  apply Ev.app
    (Ev.app (.const eqT) (Ev.app (.const irs14Force) (Ev.var (some none)) ha) hp)
    (Ev.app (.const irs14Force) (Ev.var none) hb)
  by_cases he : c = d
  · simpa only [ite_eq_left he] using (hspec d).1 he
  · simpa only [ite_eq_right he] using (hspec d).2 he

/-- The direct CBN compiler. `box` returns this compiler's executable code.
It has a different declared intensional representation from `ircTmpl`. -/
noncomputable def irs14CbnTmpl : IrcTm → IrcT
  | .mv i => .hole i
  | .v k => ircS (ircK (IrcT.ofTree irs14Force)) (IrcT.ofTree (ircProj k))
  | .lam _ M => ircLamT (irs14CbnTmpl M)
  | .app M N => ircS (irs14CbnTmpl M) (irs14ThunkT (irs14CbnTmpl N))
  | .pair M N => ircS (ircS (ircK .lf) (irs14ThunkT (irs14CbnTmpl M)))
      (irs14ThunkT (irs14CbnTmpl N))
  | .fst M => ircS (ircK (IrcT.ofTree irs14Force))
      (ircS (ircK (IrcT.ofTree fstT)) (irs14CbnTmpl M))
  | .snd M => ircS (ircK (IrcT.ofTree irs14Force))
      (ircS (ircK (IrcT.ofTree sndT)) (irs14CbnTmpl M))
  | .tru => ircK (IrcT.ofTree tt)
  | .fls => ircK (IrcT.ofTree ff)
  | .ite M N P =>
    ircS (ircS (ircK (ircTriT (irs14CbnTmpl P) (ircK (irs14CbnTmpl N))))
      (irs14CbnTmpl M)) (IrcT.ofTree idT)
  | .box M => ircK (irs14CbnTmpl M)
  | .letbox M N => ircS (ircS (ircK (ircBuild (irs14CbnTmpl N))) (irs14CbnTmpl M))
      (IrcT.ofTree idT)
  | .fix _ M => irs14CbnFixT (irs14CbnTmpl M)
  | .eqc _ => ircK (IrcT.ofTree irs14EqThunk)

/-- The actual tree entry for a term under a literal modal-code assignment. -/
noncomputable def irs14CbnC (δ : Nat → Tree) (M : IrcTm) : Tree :=
  (irs14CbnTmpl M).plug δ

theorem irs14Cbn_tru (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14CbnC δ .tru) γ tt := by
  change Eval (.fork .leaf ((IrcT.ofTree tt).plug δ)) γ tt
  rw [IrcT.plug_ofTree]
  exact Eval.k _ _

theorem irs14Cbn_fls (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14CbnC δ .fls) γ ff := by
  change Eval (.fork .leaf ((IrcT.ofTree ff).plug δ)) γ ff
  rw [IrcT.plug_ofTree]
  exact Eval.k _ _

theorem irs14Cbn_lam (δ : Nat → Tree) (A : IrcTy) (M : IrcTm) (γ : Tree) :
    Eval (irs14CbnC δ (.lam A M)) γ (ircClo (irs14CbnC δ M) γ) :=
  Eval.s (Eval.k _ _) (Eval.leaf _) (Eval.stem _ _)

/-- An application passes the argument's code/environment pair, not its value. -/
theorem irs14Cbn_app {δ : Nat → Tree} {M N : IrcTm} {γ f r : Tree}
    (hf : Eval (irs14CbnC δ M) γ f)
    (hb : Eval f (.fork (irs14CbnC δ N) γ) r) :
    Eval (irs14CbnC δ (.app M N)) γ r :=
  Eval.s hf (irs14Thunk_eval δ (irs14CbnTmpl N) γ) hb

/-- The argument need not terminate in the CBN semantic beta rule. -/
theorem irs14Cbn_beta {δ : Nat → Tree} {A : IrcTy} {M N : IrcTm} {γ r : Tree}
    (h : Eval (irs14CbnC δ M) (.fork γ (.fork (irs14CbnC δ N) γ)) r) :
    Eval (irs14CbnC δ (.app (.lam A M) N)) γ r :=
  irs14Cbn_app (irs14Cbn_lam δ A M γ) (ircClo_apply h)

/-- **Ignored divergence is compiled call by name** for the same typed source
redex used to refute unrestricted beta for the previous compiler. -/
theorem irs14CbnIgnored (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14CbnC δ irbCBVRedex) γ tt :=
  irs14Cbn_beta (irs14Cbn_tru δ _)

/-- The old compiler still diverges on exactly this source term. -/
theorem irs14CbnIgnored_cbv_diverges (δ : Nat → Tree) (γ r : Tree) :
    ¬ Eval (ircC δ irbCBVRedex) γ r := irbCBVRedex_diverges δ γ r

/-- Both fields of a source pair are lazy. -/
theorem irs14Cbn_pair (δ : Nat → Tree) (M N : IrcTm) (γ : Tree) :
    Eval (irs14CbnC δ (.pair M N)) γ
      (.fork (.fork (irs14CbnC δ M) γ) (.fork (irs14CbnC δ N) γ)) :=
  Eval.s (Eval.s (Eval.k _ _) (irs14Thunk_eval δ (irs14CbnTmpl M) γ) (Eval.leaf _))
    (irs14Thunk_eval δ (irs14CbnTmpl N) γ) (Eval.stem _ _)

/-- Projection forces only the selected component. -/
theorem irs14Cbn_fst {δ : Nat → Tree} {M : IrcTm} {γ c g d r : Tree}
    (hp : Eval (irs14CbnC δ M) γ (.fork (.fork c g) d)) (h : Eval c g r) :
    Eval (irs14CbnC δ (.fst M)) γ r := by
  have ht := irs14Force_eval h
  exact Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) hp (fstT_eval _ _)) ht

theorem irs14Cbn_snd {δ : Nat → Tree} {M : IrcTm} {γ c g d r : Tree}
    (hp : Eval (irs14CbnC δ M) γ (.fork d (.fork c g))) (h : Eval c g r) :
    Eval (irs14CbnC δ (.snd M)) γ r := by
  exact Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) hp (sndT_eval _ _)) (irs14Force_eval h)

/-- Lazy products can discard a divergent second field. -/
theorem irs14CbnLazyProduct (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14CbnC δ (.fst (.pair .tru (.fix .bool ircNegTm)))) γ tt :=
  irs14Cbn_fst (irs14Cbn_pair δ _ _ γ) (irs14Cbn_tru δ γ)

/-- Quotation does not execute its body, including a divergent one. -/
theorem irs14Cbn_box (δ : Nat → Tree) (M : IrcTm) (γ : Tree) :
    Eval (irs14CbnC δ (.box M)) γ (irs14CbnC δ M) := Eval.k _ _

/-- The primitive is returned as a function accepting delayed arguments. -/
theorem irs14Cbn_eqc (δ : Nat → Tree) (A : IrcTy) (γ : Tree) :
    Eval (irs14CbnC δ (.eqc A)) γ irs14EqThunk := by
  change Eval (.fork .leaf ((IrcT.ofTree irs14EqThunk).plug δ)) γ irs14EqThunk
  rw [IrcT.plug_ofTree]
  exact Eval.k _ _

/-- End-to-end equality of two quoted CBN programs. This compares the new
compiler's codes; it does not identify them with old compiled-code equality. -/
theorem irs14CbnEqCode (δ : Nat → Tree) (A : IrcTy) (M N : IrcTm) (γ : Tree) :
    Eval (irs14CbnC δ (.app (.app (.eqc A) (.box M)) (.box N))) γ
      (if irs14CbnC δ M = irs14CbnC δ N then tt else ff) := by
  apply irs14Cbn_app
    (irs14Cbn_app (irs14Cbn_eqc δ A γ) (irs14EqThunk_first _))
  exact irs14EqThunk_second (irs14Force_eval (irs14Cbn_box δ M γ))
    (irs14Force_eval (irs14Cbn_box δ N γ))

end TreeCalculus

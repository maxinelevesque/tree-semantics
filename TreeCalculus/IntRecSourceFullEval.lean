/-
# Actual execution of paired quotation and full-ground CBN primitives

**`irs14FullLetbox`** pastes both components of the returned code pair.
**`irs14FullFix_unfold`** and **`irs14FullFix_unfoldC`** expose the recursive
body on a delayed pair containing the finite source AST and its literal
recursive executable code. **`irs14FullNatSucc`**, **`irs14FullNatPred`** and
**`irs14FullNatZero`** execute the PCF Nat primitives; **`irs14FullQuotedNat`**
quotes a numeral and forces it through let-box. **`irs14FullIgnored`**
executes the ignored-divergent-argument example with the full-ground compiler.

Not proved here. These are actual tree equations and examples, not full
paired source substitution coherence, logical relation, two-way adequacy or
the full-ground source equation theorem.
-/
import TreeCalculus.IntRecSourceFullCode
import TreeCalculus.IntRecSourceFullSubst

namespace TreeCalculus

open Tree
open Expr

theorem irs14Full_tru (δ : Nat → Tree) (γ : Tree) : Eval (irs14FullC δ .tru) γ tt := by
  simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]
  exact Eval.k _ _

theorem irs14Full_fls (δ : Nat → Tree) (γ : Tree) : Eval (irs14FullC δ .fls) γ ff := by
  simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]
  exact Eval.k _ _

theorem irs14Full_numeral (δ : Nat → Tree) (γ : Tree) (n : Nat) :
    Eval (irs14FullC δ (.numeral n)) γ (num n) := by
  simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]
  exact Eval.k _ _

theorem irs14Full_lam (δ : Nat → Tree) (A : irs14Ty) (M : irs14Tm) (γ : Tree) :
    Eval (irs14FullC δ (.lam A M)) γ (ircClo (irs14FullC δ M) γ) :=
  Eval.s (Eval.k _ _) (Eval.leaf _) (Eval.stem _ _)

theorem irs14Full_app {δ : Nat → Tree} {M N : irs14Tm} {γ f r : Tree}
    (hf : Eval (irs14FullC δ M) γ f) (hb : Eval f (.fork (irs14FullC δ N) γ) r) :
    Eval (irs14FullC δ (.app M N)) γ r :=
  Eval.s hf (irs14Thunk_eval δ _ γ) hb

theorem irs14Full_beta {δ : Nat → Tree} {A : irs14Ty} {M N : irs14Tm} {γ r : Tree}
    (h : Eval (irs14FullC δ M) (.fork γ (.fork (irs14FullC δ N) γ)) r) :
    Eval (irs14FullC δ (.app (.lam A M) N)) γ r :=
  irs14Full_app (irs14Full_lam δ A M γ) (ircClo_apply h)

theorem irs14Full_pair (δ : Nat → Tree) (M N : irs14Tm) (γ : Tree) :
    Eval (irs14FullC δ (.pair M N)) γ
      (.fork (.fork (irs14FullC δ M) γ) (.fork (irs14FullC δ N) γ)) :=
  Eval.s (Eval.s (Eval.k _ _) (irs14Thunk_eval δ _ γ) (Eval.leaf _))
    (irs14Thunk_eval δ _ γ) (Eval.stem _ _)

/-- Quotation carries both source metadata and its executable interpretation. -/
theorem irs14Full_box (δ : Nat → Tree) (M : irs14Tm) (γ : Tree) :
    Eval (irs14FullC δ (.box M)) γ
      (.fork ((irs14FullAstT 0 M).plug δ) (irs14FullC δ M)) := Eval.k _ _

/-- **Let-box uses both slots of the returned source/executable code pair.** -/
theorem irs14FullLetbox {δ : Nat → Tree} {M N : irs14Tm} {γ ast exe r : Tree}
    (hc : Eval (irs14FullC δ M) γ (.fork ast exe))
    (hb : Eval (irs14FullC (ircCons ast (ircCons exe δ)) N) γ r) :
    Eval (irs14FullC δ (.letbox M N)) γ r :=
  Eval.s (Eval.s (Eval.k _ _) hc (irs14Build2_eval δ ast exe _)) (idT_eval γ) hb

/-- Recursive executable code, with finite AST metadata in its body transformer. -/
theorem irs14Full_fix_code (δ : Nat → Tree) (A : irs14Ty) (M : irs14Tm) :
    irs14FullC δ (.fix A M) = fixOf (ircFixFT
      (.fork (.stem (.fork .leaf (irs14FullC δ M)))
        ((irs14FullDelayT (irs14FullAstT 0 (.fix A M))).plug δ))) := by
  simp only [irs14FullC, irs14FullTmpl, ircFixT, ircFixF, ircFixFT,
    ircS, ircK, IrcT.plug, IrcT.plug_ofTree]
  rfl

/-- The ordinary singleton environment carrying a delayed paired quotation. -/
def irs14FullDiagonalEnv (ast exe : Tree) : Tree :=
  .fork .leaf (.fork (.fork .leaf (.fork ast exe)) .leaf)

/-- **Exact full-ground recursive unfolding, including source AST metadata.** -/
theorem irs14FullFix_unfold {δ : Nat → Tree} {A : irs14Ty} {M : irs14Tm} {γ r : Tree} :
    Eval (irs14FullC δ (.fix A M)) γ r ↔ Eval (irs14FullC δ M)
      (irs14FullDiagonalEnv ((irs14FullAstT 0 (.fix A M)).plug δ) (irs14FullC δ (.fix A M))) r := by
  rw [irs14Full_fix_code]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.cost
    obtain ⟨f, k, hf, hk, hkn⟩ := fixT_unfold hn
    cases hf.det (ircFixFT_eval _ _)
    have hw := ircInner_iff.mp hk.eval
    cases hw with
    | s h1 h2 h3 =>
      cases h1
      cases h2.det (irs14FullDelay_eval δ _ _)
      exact h3
  · intro h
    apply fixT_fold (ircFixFT_eval _ _)
    apply ircInner_iff.mpr
    exact Eval.s (Eval.k _ _) (irs14FullDelay_eval δ _ _) h

/-- **The full recursive body has strictly smaller actual tree cost.** -/
theorem irs14FullFix_unfoldC {δ : Nat → Tree} {A : irs14Ty} {M : irs14Tm} {γ r : Tree} {n : Nat}
    (h : EvalC (irs14FullC δ (.fix A M)) γ r n) :
    ∃ k, EvalC (irs14FullC δ M)
      (irs14FullDiagonalEnv ((irs14FullAstT 0 (.fix A M)).plug δ) (irs14FullC δ (.fix A M))) r k ∧ k < n := by
  rw [irs14Full_fix_code] at h ⊢
  obtain ⟨f, k, hf, hk, hkn⟩ := fixT_unfold h
  cases hf.det (ircFixFT_eval _ _)
  cases hk with
  | s h1 h2 h3 =>
    cases h1; cases h2
    cases h3 with
    | s g1 g2 g3 =>
      cases g1
      cases g2.eval.det (irs14FullDelay_eval δ _ _)
      exact ⟨_, g3, by omega⟩

/-- The AST equality primitive retains its first thunk lazily. -/
theorem irs14AstEq_first (a : Tree) :
    Eval irs14AstEqThunk a (lam (ext ρ0 a) irs14AstEqBody) := lam_spec (lam_ev _ _)

/-- The primitive compares source metadata, even when executable codes collide. -/
theorem irs14AstEq_second {a b ast exe ast' exe' : Tree}
    (ha : Eval irs14Force a (.fork ast exe)) (hb : Eval irs14Force b (.fork ast' exe')) :
    Eval (lam (ext ρ0 a) irs14AstEqBody) b (if ast = ast' then tt else ff) := by
  classical
  obtain ⟨p, hp, hs⟩ := eqT_spec ast
  apply lam_spec
  apply Ev.app
    (Ev.app (.const eqT)
      (Ev.app (.const fstT) (Ev.app (.const irs14Force) (Ev.var (some none)) ha) (fstT_eval ast exe)) hp)
    (Ev.app (.const fstT) (Ev.app (.const irs14Force) (Ev.var none) hb) (fstT_eval ast' exe'))
  by_cases he : ast = ast'
  · simpa only [ite_eq_left he] using (hs ast').1 he
  · simpa only [ite_eq_right he] using (hs ast').2 he

/-- A code comparison on two actual quotations. -/
theorem irs14FullEqCode (δ : Nat → Tree) (A : irs14Ty) (M N : irs14Tm) (γ : Tree) :
    Eval (irs14FullC δ (.app (.app (.eqc A) (.box M)) (.box N))) γ
      (if (irs14FullAstT 0 M).plug δ = (irs14FullAstT 0 N).plug δ then tt else ff) := by
  have heq : Eval (irs14FullC δ (.eqc A)) γ irs14AstEqThunk := by
    simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]
    exact Eval.k _ _
  apply irs14Full_app (irs14Full_app heq (irs14AstEq_first _))
  exact irs14AstEq_second (irs14Force_eval (irs14Full_box δ M γ))
    (irs14Force_eval (irs14Full_box δ N γ))

/-- An actual unary primitive applies its tree operation after forcing. -/
theorem irs14NatThunk_eval {op a n r : Tree} (ha : Eval irs14Force a n) (ho : Eval op n r) :
    Eval (irs14NatThunk op) a r :=
  lam_spec (Ev.app (.const op) (Ev.app (.const irs14Force) (Ev.var none) ha) ho)

/-- Successor on a delayed numeral. -/
theorem irs14FullNatSucc (n : Nat) {a : Tree} (h : Eval irs14Force a (num n)) :
    Eval (irs14NatThunk .leaf) a (num (n + 1)) :=
  irs14NatThunk_eval h (Eval.leaf _)

/-- Predecessor on a delayed numeral, with pred zero = zero. -/
theorem irs14FullNatPred (n : Nat) {a : Tree} (h : Eval irs14Force a (num n)) :
    Eval (irs14NatThunk irs14NatPred) a (num (n - 1)) := by
  cases n with
  | zero => exact irs14NatThunk_eval h (Eval.tleaf _ _ _)
  | succ n => exact irs14NatThunk_eval h (Eval.tstem (idT_eval _))

/-- Zero test on a delayed numeral. -/
theorem irs14FullNatZero (n : Nat) {a : Tree} (h : Eval irs14Force a (num n)) :
    Eval (irs14NatThunk irs14NatZero) a (if n = 0 then tt else ff) := by
  cases n with
  | zero => simpa only [irs14NatZero, ite_true] using irs14NatThunk_eval h (Eval.tleaf _ _ _)
  | succ n => simpa only [irs14NatZero, Nat.succ_ne_zero, ite_false] using irs14NatThunk_eval h (Eval.tstem (Eval.k _ _))

/-- End-to-end quotation and execution exercise both fresh modal slots. -/
theorem irs14FullQuotedNat (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (.letbox (.box (.numeral 4)) (.mv 0))) γ (num 4) := by
  apply irs14FullLetbox (irs14Full_box δ (.numeral 4) γ)
  exact irs14Full_numeral δ γ 4

/-- The full-ground compiler passes an ignored divergent argument as a thunk. -/
theorem irs14FullIgnored (δ : Nat → Tree) (γ : Tree) :
    Eval (irs14FullC δ (irs14Embed irbCBVRedex)) γ tt :=
  irs14Full_beta (irs14Full_tru δ _)

end TreeCalculus

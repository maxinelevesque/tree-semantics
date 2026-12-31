/-
# Literal source substitution for paired quotation

**`irs14FullAst_msubst`** substitutes the capture-avoiding source AST into
its even slots. **`irs14FullTmpl_msubst`** simultaneously substitutes each
source term's AST and executable interpretation, including the free-modal
fix case. **`irs14FullC_minst`** identifies actual box-beta source substitution
with the paired runtime assignment, without a quotient on code trees.

Not proved here. Full-ground two-way operational adequacy and permitted-context
equation soundness remain separate obligations. The AST equality primitive
has the new source-representation semantics declared by this compiler.
-/
import TreeCalculus.IntRecSourceFullRename

namespace TreeCalculus

open Tree

/-- Modal source renaming composes literally through both binder kinds. -/
theorem irs14FullMren_comp : ∀ (M : irs14Tm) (ξ ζ : Nat → Nat),
    (M.mren ξ).mren ζ = M.mren (fun i => ζ (ξ i))
  | .mv i, ξ, ζ => by
    simp only [irs14Tm.mren]
  | .v i, ξ, ζ => by
    simp only [irs14Tm.mren]
  | .lam A M, ξ, ζ => by
    simp only [irs14Tm.mren, irs14FullMren_comp M]
  | .app M N, ξ, ζ => by
    simp only [irs14Tm.mren, irs14FullMren_comp M, irs14FullMren_comp N]
  | .pair M N, ξ, ζ => by
    simp only [irs14Tm.mren, irs14FullMren_comp M, irs14FullMren_comp N]
  | .fst M, ξ, ζ => by
    simp only [irs14Tm.mren, irs14FullMren_comp M]
  | .snd M, ξ, ζ => by
    simp only [irs14Tm.mren, irs14FullMren_comp M]
  | .tru , ξ, ζ => by
    simp only [irs14Tm.mren]
  | .fls , ξ, ζ => by
    simp only [irs14Tm.mren]
  | .ite M N P, ξ, ζ => by
    simp only [irs14Tm.mren, irs14FullMren_comp M, irs14FullMren_comp N, irs14FullMren_comp P]
  | .box M, ξ, ζ => by
    simp only [irs14Tm.mren, irs14FullMren_comp M]
  | .letbox M N, ξ, ζ => by
    simp only [irs14Tm.mren, irs14FullMren_comp M, irs14FullMren_comp N]
    congr 2
    funext i
    cases i <;> rfl
  | .fix A M, ξ, ζ => by
    simp only [irs14Tm.mren, irs14FullMren_comp M]
  | .eqc A, ξ, ζ => by
    simp only [irs14Tm.mren]
  | .numeral n, ξ, ζ => by
    simp only [irs14Tm.mren]
  | .succ , ξ, ζ => by
    simp only [irs14Tm.mren]
  | .pred , ξ, ζ => by
    simp only [irs14Tm.mren]
  | .iszero , ξ, ζ => by
    simp only [irs14Tm.mren]

theorem irs14FullMren_id (M : irs14Tm) : M.mren (fun i => i) = M := by
  induction M with
  | mv i  =>
    simp only [irs14Tm.mren]
  | v i  =>
    simp only [irs14Tm.mren]
  | lam A M ih =>
    simp only [irs14Tm.mren, ih]
  | app M N ih ih' =>
    simp only [irs14Tm.mren, ih, ih']
  | pair M N ih ih' =>
    simp only [irs14Tm.mren, ih, ih']
  | fst M ih =>
    simp only [irs14Tm.mren, ih]
  | snd M ih =>
    simp only [irs14Tm.mren, ih]
  | tru   =>
    simp only [irs14Tm.mren]
  | fls   =>
    simp only [irs14Tm.mren]
  | ite M N P ih ih' ih'' =>
    simp only [irs14Tm.mren, ih, ih', ih'']
  | box M ih =>
    simp only [irs14Tm.mren, ih]
  | letbox M N ih ih' =>
    have he : ircLift (fun i => i) = (fun i => i) := by funext i; cases i <;> rfl
    simp only [irs14Tm.mren, he, ih, ih']
  | fix A M ih =>
    simp only [irs14Tm.mren, ih]
  | eqc A  =>
    simp only [irs14Tm.mren]
  | numeral n  =>
    simp only [irs14Tm.mren]
  | succ   =>
    simp only [irs14Tm.mren]
  | pred   =>
    simp only [irs14Tm.mren]
  | iszero   =>
    simp only [irs14Tm.mren]

theorem irs14IrcT_subst_id (t : IrcT) : t.subst IrcT.hole = t := by
  induction t <;> simp_all [IrcT.subst]

theorem irs14FullRen_id : irs14FullRen id = IrcT.hole := by
  apply irs14PairSlots_ext <;> intro i <;> simp [irs14FullRen]

theorem irs14FullRen_succ : irs14FullRen Nat.succ = fun i => .hole (i + 2) := by
  apply irs14PairSlots_ext <;> intro i <;>
    simp [irs14FullRen, Nat.mul_add, Nat.add_assoc]

theorem irs14IrcT_shift2 (t : IrcT) :
    t.shift.shift = t.subst (fun i => .hole (i + 2)) := by
  induction t <;> simp_all [IrcT.shift, IrcT.subst]

noncomputable def irs14FullSub (τ : Nat → irs14Tm) : Nat → IrcT :=
  irs14PairSlots (fun i => irs14FullAstT 0 (τ i)) (fun i => irs14FullTmpl (τ i))

@[simp] theorem irs14FullSub_even (τ : Nat → irs14Tm) (i : Nat) :
    irs14FullSub τ (2 * i) = irs14FullAstT 0 (τ i) := irs14PairSlots_even _ _ _

@[simp] theorem irs14FullSub_odd (τ : Nat → irs14Tm) (i : Nat) :
    irs14FullSub τ (2 * i + 1) = irs14FullTmpl (τ i) := irs14PairSlots_odd _ _ _

/-- Capture-avoiding source substitution under a finite modal prefix. -/
def irs14FullSubAt : Nat → (Nat → irs14Tm) → Nat → irs14Tm
  | 0, τ => τ
  | d + 1, τ => irs14FullMUp (irs14FullSubAt d τ)

theorem irs14FullSubAt_lookup (d : Nat) (τ : Nat → irs14Tm) (i : Nat) :
    irs14FullSubAt d τ i = if i < d then .mv i else (τ (i - d)).mren (fun i => i + d) := by
  induction d generalizing i with
  | zero => simpa [irs14FullSubAt] using (irs14FullMren_id (τ i)).symm
  | succ d ih =>
    cases i with
    | zero => simp [irs14FullSubAt, irs14FullMUp]
    | succ i =>
      by_cases hi : i < d
      · have hi' : i + 1 < d + 1 := by omega
        simp [irs14FullSubAt, irs14FullMUp, ih, hi, hi', irs14Tm.mren]
      · have hi' : ¬ i + 1 < d + 1 := by omega
        have hs : i + 1 - (d + 1) = i - d := by omega
        simp [irs14FullSubAt, irs14FullMUp, ih, hi, hi', hs,
          irs14FullMren_comp, Nat.add_assoc]

/-- Raising all outer modal indices adds no source-data binders. -/
theorem irs14FullAst_shift (M : irs14Tm) (d : Nat) :
    irs14FullAstT d (M.mren (fun i => i + d)) = irs14FullAstT 0 M := by
  have h := irs14FullAst_mren M 0 d id (Nat.zero_le d)
  have he : irs14DepthRen 0 d id = fun i => i + d := by
    funext i; simp [irs14DepthRen]
  simpa only [he, irs14FullRen_id, irs14IrcT_subst_id] using h

/-- Capture-avoiding modal source substitution pastes ASTs literally. -/
theorem irs14FullAst_msubst_aux (M : irs14Tm) : ∀ d τ,
    irs14FullAstT d (M.msubst (irs14FullSubAt d τ)) =
      (irs14FullAstT d M).subst (irs14FullSub τ) := by
  induction M with
  | mv i =>
    intro d τ
    by_cases hi : i < d
    · simp [irs14Tm.msubst, irs14FullSubAt_lookup, hi, irs14FullAstT, IrcT.subst_ofTree]
    · simp [irs14Tm.msubst, irs14FullSubAt_lookup, hi, irs14FullAstT,
        irs14FullAst_shift, IrcT.subst]
  | letbox M N ih ih' =>
    intro d τ
    have hN := ih' (d + 1) τ
    simp only [irs14FullSubAt] at hN
    simp [irs14Tm.msubst, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree,
      ih d τ, hN]
  | v i  => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, IrcT.subst_ofTree]
  | lam A M ih => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d τ]
  | app M N ih ih' => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d τ, ih' d τ]
  | pair M N ih ih' => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d τ, ih' d τ]
  | fst M ih => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d τ]
  | snd M ih => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d τ]
  | tru   => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, IrcT.subst_ofTree]
  | fls   => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, IrcT.subst_ofTree]
  | ite M N P ih ih' ih'' => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d τ, ih' d τ, ih'' d τ]
  | box M ih => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d τ]
  | fix A M ih => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d τ]
  | eqc A  => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, IrcT.subst_ofTree]
  | numeral n  => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, IrcT.subst_ofTree]
  | succ   => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, IrcT.subst_ofTree]
  | pred   => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, IrcT.subst_ofTree]
  | iszero   => intro d τ; simp [irs14Tm.msubst, irs14FullAstT, IrcT.subst_ofTree]

/-- **The quotation component preserves actual source modal substitution.** -/
theorem irs14FullAst_msubst (M : irs14Tm) (τ : Nat → irs14Tm) :
    irs14FullAstT 0 (M.msubst τ) = (irs14FullAstT 0 M).subst (irs14FullSub τ) :=
  irs14FullAst_msubst_aux M 0 τ

/-- A fresh modal variable introduces an AST slot and an execution slot. -/
theorem irs14FullSub_up (τ : Nat → irs14Tm) :
    irs14FullSub (irs14FullMUp τ) = ircTUp (ircTUp (irs14FullSub τ)) := by
  apply irs14PairSlots_ext
  · intro i
    cases i with
    | zero => rfl
    | succ i =>
      have ha := irs14FullAst_mren (τ i) 0 0 Nat.succ (Nat.le_refl 0)
      rw [irs14DepthRen_zero, irs14FullRen_succ] at ha
      rw [irs14FullSub_even]
      change irs14FullAstT 0 ((τ i).mren Nat.succ) = (irs14FullSub τ (2 * i)).shift.shift
      rw [irs14FullSub_even, irs14IrcT_shift2]
      exact ha
  · intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [irs14FullSub_odd]
      change irs14FullTmpl ((τ i).mren Nat.succ) = (irs14FullSub τ (2 * i + 1)).shift.shift
      rw [irs14FullSub_odd, irs14IrcT_shift2, ← irs14FullRen_succ]
      exact irs14FullTmpl_mren (τ i) Nat.succ

/-- **Both components compile the same capture-avoiding source substitution.** -/
theorem irs14FullTmpl_msubst : ∀ (M : irs14Tm) (τ : Nat → irs14Tm),
    irs14FullTmpl (M.msubst τ) = (irs14FullTmpl M).subst (irs14FullSub τ)
  | .mv i, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, IrcT.subst, irs14FullSub_odd]
  | .v i, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .lam A M, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircSubst_lamT, irs14FullTmpl_msubst M τ]
  | .app M N, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircS, ircK, irs14ThunkT, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_msubst M τ, irs14FullTmpl_msubst N τ]
  | .pair M N, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircS, ircK, irs14ThunkT, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_msubst M τ, irs14FullTmpl_msubst N τ]
  | .fst M, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_msubst M τ]
  | .snd M, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_msubst M τ]
  | .tru , τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .fls , τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .ite M N P, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircS, ircK, ircTriT, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_msubst M τ, irs14FullTmpl_msubst N τ, irs14FullTmpl_msubst P τ]
  | .box M, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircK, IrcT.subst, irs14FullTmpl_msubst M τ, irs14FullAst_msubst]
  | .letbox M N, τ => by
    have hN := irs14FullTmpl_msubst N (irs14FullMUp τ)
    rw [irs14FullSub_up] at hN
    simp [irs14Tm.msubst, irs14FullTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_msubst M τ, hN, ← irs14Build2_subst]
  | .fix A M, τ => by
    have ha := irs14FullAst_msubst (.fix A M) τ
    simp only [irs14Tm.msubst] at ha
    simp [irs14Tm.msubst, irs14FullTmpl, ircS, ircK, IrcT.subst, ircSubst_fixT, irs14FullDelay_subst, irs14FullTmpl_msubst M τ, ha]
  | .eqc A, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .numeral n, τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .succ , τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .pred , τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .iszero , τ => by
    simp [irs14Tm.msubst, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]

/-- **Box-beta substitutes the same source AST and executable in both slots.** -/
theorem irs14FullC_minst (δ : Nat → Tree) (M N : irs14Tm) :
    irs14FullC δ (N.msubst (irs14FullMInst M)) =
      irs14FullC (ircCons ((irs14FullAstT 0 M).plug δ) (ircCons (irs14FullC δ M) δ)) N := by
  simp only [irs14FullC, irs14FullTmpl_msubst, IrcT.plug_subst]
  congr 1
  apply irs14PairSlots_ext
  · intro i
    cases i with
    | zero => rfl
    | succ i => rw [irs14FullSub_even]; rfl
  · intro i
    cases i with
    | zero => rfl
    | succ i => rw [irs14FullSub_odd]; rfl

/-- Free-modal recursion obeys the same paired source substitution law. -/
theorem irs14FullModalFix (δ : Nat → Tree) (A : irs14Ty) (M N : irs14Tm) :
    irs14FullC δ (.fix A (M.msubst (irs14FullMInst N))) =
      irs14FullC (ircCons ((irs14FullAstT 0 N).plug δ) (ircCons (irs14FullC δ N) δ)) (.fix A M) :=
  irs14FullC_minst δ N (.fix A M)

end TreeCalculus

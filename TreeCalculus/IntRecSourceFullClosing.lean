/-
# The two quotation slots describe the same closed source

**`irs14FullCodeSource_bound`** proves that closing a finite captured modal
environment produces genuinely modal-closed syntax. **`irs14FullCodeExec_closed`**
identifies its executable slot literally with compilation of that same source;
**`irs14FullCodeTree_inj`** identifies equality of code pairs with equality of
the represented closed source. This includes closures containing free-modal
fix before their captured environment is closed.

Not proved here. These representation and closing invariants do not replace
two-way adequacy or permitted-context source-equation soundness.
-/
import TreeCalculus.IntRecSourceFullCoherence
import TreeCalculus.IntRecSourceFullMachine

namespace TreeCalculus

open Tree

/-- All free modal indices are contained in the displayed local prefix. -/
def irs14FullMBound (d : Nat) : irs14Tm → Prop
  | .mv i => i < d
  | .v _ => True
  | .lam _ M => irs14FullMBound d M
  | .app M N | .pair M N => irs14FullMBound d M ∧ irs14FullMBound d N
  | .fst M | .snd M | .box M | .fix _ M => irs14FullMBound d M
  | .ite M N P => irs14FullMBound d M ∧ irs14FullMBound d N ∧ irs14FullMBound d P
  | .letbox M N => irs14FullMBound d M ∧ irs14FullMBound (d + 1) N
  | .tru | .fls | .eqc _ | .numeral _ | .succ | .pred | .iszero => True

theorem irs14FullMBound_mono (M : irs14Tm) : ∀ {d e}, d ≤ e →
    irs14FullMBound d M → irs14FullMBound e M := by
  induction M with
  | mv i  => intro d e hde hm; exact Nat.lt_of_lt_of_le hm hde
  | v i  => intro d e hde hm; trivial
  | lam A M ih => intro d e hde hm; exact ih hde hm
  | app M N ih ih' => intro d e hde hm; exact ⟨ih hde hm.1, ih' hde hm.2⟩
  | pair M N ih ih' => intro d e hde hm; exact ⟨ih hde hm.1, ih' hde hm.2⟩
  | fst M ih => intro d e hde hm; exact ih hde hm
  | snd M ih => intro d e hde hm; exact ih hde hm
  | tru   => intro d e hde hm; trivial
  | fls   => intro d e hde hm; trivial
  | ite M N P ih ih' ih'' => intro d e hde hm; exact ⟨ih hde hm.1, ih' hde hm.2.1, ih'' hde hm.2.2⟩
  | box M ih => intro d e hde hm; exact ih hde hm
  | letbox M N ih ih' => intro d e hde hm; exact ⟨ih hde hm.1, ih' (by omega) hm.2⟩
  | fix A M ih => intro d e hde hm; exact ih hde hm
  | eqc A  => intro d e hde hm; trivial
  | numeral n  => intro d e hde hm; trivial
  | succ   => intro d e hde hm; trivial
  | pred   => intro d e hde hm; trivial
  | iszero   => intro d e hde hm; trivial

theorem irs14FullMren_bound (M : irs14Tm) : ∀ d ξ, irs14FullMBound d M →
    (∀ i, i < d → ξ i = i) → M.mren ξ = M := by
  induction M with
  | mv i => intro d ξ hm hξ; simp [irs14Tm.mren, hξ i hm]
  | letbox M N ih ih' =>
    intro d ξ hm hξ
    simp only [irs14FullMBound] at hm
    have hξ' : ∀ i, i < d + 1 → ircLift ξ i = i := by
      intro i hi
      cases i with
      | zero => rfl
      | succ i => simp [ircLift, hξ i (by omega)]
    simp [irs14Tm.mren, ih d ξ hm.1 hξ, ih' (d + 1) (ircLift ξ) hm.2 hξ']
  | v i  => intro d ξ hm hξ; rfl
  | lam A M ih => intro d ξ hm hξ; simp only [irs14Tm.mren, ih d ξ hm hξ]
  | app M N ih ih' => intro d ξ hm hξ; simp only [irs14Tm.mren, ih d ξ hm.1 hξ, ih' d ξ hm.2 hξ]
  | pair M N ih ih' => intro d ξ hm hξ; simp only [irs14Tm.mren, ih d ξ hm.1 hξ, ih' d ξ hm.2 hξ]
  | fst M ih => intro d ξ hm hξ; simp only [irs14Tm.mren, ih d ξ hm hξ]
  | snd M ih => intro d ξ hm hξ; simp only [irs14Tm.mren, ih d ξ hm hξ]
  | tru   => intro d ξ hm hξ; rfl
  | fls   => intro d ξ hm hξ; rfl
  | ite M N P ih ih' ih'' => intro d ξ hm hξ; simp only [irs14Tm.mren, ih d ξ hm.1 hξ, ih' d ξ hm.2.1 hξ, ih'' d ξ hm.2.2 hξ]
  | box M ih => intro d ξ hm hξ; simp only [irs14Tm.mren, ih d ξ hm hξ]
  | fix A M ih => intro d ξ hm hξ; simp only [irs14Tm.mren, ih d ξ hm hξ]
  | eqc A  => intro d ξ hm hξ; rfl
  | numeral n  => intro d ξ hm hξ; rfl
  | succ   => intro d ξ hm hξ; rfl
  | pred   => intro d ξ hm hξ; rfl
  | iszero   => intro d ξ hm hξ; rfl

theorem irs14FullCloseAt_bound (M : irs14Tm) : ∀ d τ,
    (∀ i, irs14FullMBound 0 (τ i)) → irs14FullMBound d (irs14CloseAt d τ M) := by
  induction M with
  | mv i =>
    intro d τ hτ
    by_cases hi : i < d
    · simpa only [irs14CloseAt, ite_eq_left hi, irs14FullMBound] using hi
    · simpa [irs14CloseAt, hi] using irs14FullMBound_mono (τ (i - d)) (Nat.zero_le d) (hτ _)
  | letbox M N ih ih' =>
    intro d τ hτ
    exact ⟨ih d τ hτ, ih' (d + 1) τ hτ⟩
  | v i  => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | lam A M ih => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | app M N ih ih' => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | pair M N ih ih' => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | fst M ih => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | snd M ih => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | tru   => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | fls   => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | ite M N P ih ih' ih'' => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | box M ih => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | fix A M ih => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | eqc A  => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | numeral n  => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | succ   => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | pred   => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]
  | iszero   => intro d τ hτ; simp_all [irs14CloseAt, irs14FullMBound]

mutual
/-- Every finite captured code closure represents modal-closed source. -/
theorem irs14FullCodeSource_bound : ∀ c : irs14FullCode,
    irs14FullMBound 0 (irs14FullCodeSource c)
  | .mk M δ => irs14FullCloseAt_bound M 0 _ (irs14FullModalSource_bound δ)
theorem irs14FullModalSource_bound : ∀ δ : irs14FullModEnv, ∀ i,
    irs14FullMBound 0 (irs14FullModalSource δ i)
  | .nil, _ => trivial
  | .cons c _, 0 => irs14FullCodeSource_bound c
  | .cons _ δ, i + 1 => irs14FullModalSource_bound δ i
end

/-- On modal-closed substituends, literal closing is capture-avoiding substitution. -/
theorem irs14FullCloseAt_msubst (M : irs14Tm) : ∀ d τ,
    (∀ i, irs14FullMBound 0 (τ i)) →
    irs14CloseAt d τ M = M.msubst (irs14FullSubAt d τ) := by
  induction M with
  | mv i =>
    intro d τ hτ
    by_cases hi : i < d
    · simp [irs14CloseAt, irs14Tm.msubst, irs14FullSubAt_lookup, hi]
    · have he := irs14FullMren_bound (τ (i - d)) 0 (fun i => i + d) (hτ _) (by
        intro i hi; omega)
      simp [irs14CloseAt, irs14Tm.msubst, irs14FullSubAt_lookup, hi, he]
  | letbox M N ih ih' =>
    intro d τ hτ
    have hN := ih' (d + 1) τ hτ
    simp only [irs14FullSubAt] at hN
    simp [irs14CloseAt, irs14Tm.msubst, ih d τ hτ, hN]
  | v i  => intro d τ hτ; rfl
  | lam A M ih => intro d τ hτ; simp [irs14CloseAt, irs14Tm.msubst, ih d τ hτ]
  | app M N ih ih' => intro d τ hτ; simp [irs14CloseAt, irs14Tm.msubst, ih d τ hτ, ih' d τ hτ]
  | pair M N ih ih' => intro d τ hτ; simp [irs14CloseAt, irs14Tm.msubst, ih d τ hτ, ih' d τ hτ]
  | fst M ih => intro d τ hτ; simp [irs14CloseAt, irs14Tm.msubst, ih d τ hτ]
  | snd M ih => intro d τ hτ; simp [irs14CloseAt, irs14Tm.msubst, ih d τ hτ]
  | tru   => intro d τ hτ; rfl
  | fls   => intro d τ hτ; rfl
  | ite M N P ih ih' ih'' => intro d τ hτ; simp [irs14CloseAt, irs14Tm.msubst, ih d τ hτ, ih' d τ hτ, ih'' d τ hτ]
  | box M ih => intro d τ hτ; simp [irs14CloseAt, irs14Tm.msubst, ih d τ hτ]
  | fix A M ih => intro d τ hτ; simp [irs14CloseAt, irs14Tm.msubst, ih d τ hτ]
  | eqc A  => intro d τ hτ; rfl
  | numeral n  => intro d τ hτ; rfl
  | succ   => intro d τ hτ; rfl
  | pred   => intro d τ hτ; rfl
  | iszero   => intro d τ hτ; rfl

/-- Modal-closed source metadata contains no backend holes. -/
theorem irs14FullAst_bound (M : irs14Tm) : ∀ d, irs14FullMBound d M →
    irs14FullAstT d M = IrcT.ofTree (irs14TmCode M) := by
  induction M with
  | mv i =>
    intro d hm
    change i < d at hm
    simp only [irs14FullAstT, ite_eq_left hm]
  | letbox M N ih ih' =>
    intro d hm
    simp only [irs14FullMBound] at hm
    simp [irs14FullAstT, irs14AstNode, irs14TmCode, IrcT.ofTree,
      ih d hm.1, ih' (d + 1) hm.2]
  | v i  => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14TmCode, IrcT.ofTree]
  | lam A M ih => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14AstNode, irs14TmCode, IrcT.ofTree]
  | app M N ih ih' => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14AstNode, irs14TmCode, IrcT.ofTree]
  | pair M N ih ih' => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14AstNode, irs14TmCode, IrcT.ofTree]
  | fst M ih => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14AstNode, irs14TmCode, IrcT.ofTree]
  | snd M ih => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14AstNode, irs14TmCode, IrcT.ofTree]
  | tru   => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14TmCode, IrcT.ofTree]
  | fls   => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14TmCode, IrcT.ofTree]
  | ite M N P ih ih' ih'' => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14AstNode, irs14TmCode, IrcT.ofTree]
  | box M ih => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14AstNode, irs14TmCode, IrcT.ofTree]
  | fix A M ih => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14AstNode, irs14TmCode, IrcT.ofTree]
  | eqc A  => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14TmCode, IrcT.ofTree]
  | numeral n  => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14TmCode, IrcT.ofTree]
  | succ   => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14TmCode, IrcT.ofTree]
  | pred   => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14TmCode, IrcT.ofTree]
  | iszero   => intro d hm; simp_all [irs14FullMBound, irs14FullAstT, irs14TmCode, IrcT.ofTree]

mutual
/-- **The executable is literally the compilation of the same closed source.** -/
theorem irs14FullCodeExec_closed : ∀ c : irs14FullCode,
    irs14FullCodeExec c = irs14FullC (irs14FullModalTree .nil) (irs14FullCodeSource c)
  | .mk M δ => by
    change irs14FullC (irs14FullModalTree δ) M =
      irs14FullC (irs14FullModalTree .nil) (irs14CloseAt 0 (irs14FullModalSource δ) M)
    rw [irs14FullCloseAt_msubst M 0 _ (irs14FullModalSource_bound δ)]
    simp only [irs14FullSubAt, irs14FullC, irs14FullTmpl_msubst, IrcT.plug_subst]
    congr 1
    rw [irs14FullModalTree_closed δ]
    apply irs14PairSlots_ext
    · intro i
      simp [irs14FullSub, irs14FullAst_bound _ 0 (irs14FullModalSource_bound δ i), IrcT.plug_ofTree]
    · intro i
      simp [irs14FullSub, irs14FullC]
/-- Both runtime slots are obtained from one closed-source assignment. -/
theorem irs14FullModalTree_closed : ∀ δ : irs14FullModEnv,
    irs14FullModalTree δ = irs14PairSlots
      (fun i => irs14TmCode (irs14FullModalSource δ i))
      (fun i => irs14FullC (irs14FullModalTree .nil) (irs14FullModalSource δ i))
  | .nil => by
    apply irs14PairSlots_ext
    · intro i
      simp [irs14FullModalTree, irs14FullModalSource,
        show 2 * i % 2 = 0 by omega]
    · intro i
      simp [irs14FullModalTree, irs14FullModalSource,
        irs14FullC, irs14FullTmpl,
        ircK, IrcT.plug, IrcT.plug_ofTree]
  | .cons c δ => by
    apply irs14PairSlots_ext
    · intro i
      rw [irs14PairSlots_even]
      cases i with
      | zero => rfl
      | succ i =>
        have h := congrFun (irs14FullModalTree_closed δ) (2 * i)
        simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, irs14FullModalTree,
          irs14FullModalSource, irs14PairSlots_even] using h
    · intro i
      rw [irs14PairSlots_odd]
      cases i with
      | zero => exact irs14FullCodeExec_closed c
      | succ i =>
        have h := congrFun (irs14FullModalTree_closed δ) (2 * i + 1)
        simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, irs14FullModalTree,
          irs14FullModalSource, irs14PairSlots_odd] using h
end

/-- **Code pairs are injective representations of their closed source.** -/
theorem irs14FullCodeTree_inj (c d : irs14FullCode) :
    irs14FullCodeTree c = irs14FullCodeTree d ↔ irs14FullCodeSource c = irs14FullCodeSource d := by
  constructor
  · intro h
    exact (irs14TmCode_inj _ _).mp (Tree.fork.inj h).1
  · intro h
    simp only [irs14FullCodeTree, irs14FullCodeAst, irs14FullCodeExec_closed, h]

end TreeCalculus

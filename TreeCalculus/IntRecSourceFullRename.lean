/-
# Literal paired-slot modal renaming

**`irs14FullAst_mren`** preserves binder-aware source metadata under modal
renaming, including quotation beneath let-box. **`irs14FullTmpl_mren`**
renames both source-AST and executable slots of the full compiler literally.
The fix case retains the renamed finite source AST in its diagonal wrapper.

Not proved here. General source substitution coherence, source/tree adequacy
and the full-ground equation theorem are separate obligations.
-/
import TreeCalculus.IntRecSourceFullCode
import TreeCalculus.IntRecSourceFullSubst

namespace TreeCalculus

open Tree

/-- Interleave the AST and executable components of a modal assignment. -/
def irs14PairSlots {α : Type} (a b : Nat → α) (k : Nat) : α :=
  if k % 2 = 0 then a (k / 2) else b (k / 2)

@[simp] theorem irs14PairSlots_even {α : Type} (a b : Nat → α) (i : Nat) :
    irs14PairSlots a b (2 * i) = a i := by
  have hm : 2 * i % 2 = 0 := by omega
  have hd : 2 * i / 2 = i := by omega
  simp [irs14PairSlots, hm, hd]

@[simp] theorem irs14PairSlots_odd {α : Type} (a b : Nat → α) (i : Nat) :
    irs14PairSlots a b (2 * i + 1) = b i := by
  have hm : (2 * i + 1) % 2 ≠ 0 := by omega
  have hd : (2 * i + 1) / 2 = i := by omega
  simp [irs14PairSlots, hd]

theorem irs14PairSlots_ext {α : Type} {f g : Nat → α}
    (he : ∀ i, f (2 * i) = g (2 * i)) (ho : ∀ i, f (2 * i + 1) = g (2 * i + 1)) : f = g := by
  funext k
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hk : k = 2 * (k / 2) := by omega
    rw [hk]; exact he _
  · have hk : k = 2 * (k / 2) + 1 := by omega
    rw [hk]; exact ho _

def irs14FullRen (ξ : Nat → Nat) : Nat → IrcT :=
  irs14PairSlots (fun i => .hole (2 * ξ i)) (fun i => .hole (2 * ξ i + 1))

@[simp] theorem irs14FullRen_even (ξ : Nat → Nat) (i : Nat) :
    irs14FullRen ξ (2 * i) = .hole (2 * ξ i) := irs14PairSlots_even _ _ _

@[simp] theorem irs14FullRen_odd (ξ : Nat → Nat) (i : Nat) :
    irs14FullRen ξ (2 * i + 1) = .hole (2 * ξ i + 1) := irs14PairSlots_odd _ _ _

/-- Renaming above a source-local modal prefix of length `d`, with an
optional larger target prefix `e`. Existing local binders keep their indices. -/
def irs14DepthRen (d e : Nat) (ξ : Nat → Nat) (i : Nat) : Nat :=
  if i < d then i else ξ (i - d) + e

theorem irs14DepthRen_lift (d e : Nat) (ξ : Nat → Nat) :
    ircLift (irs14DepthRen d e ξ) = irs14DepthRen (d + 1) (e + 1) ξ := by
  funext i
  cases i with
  | zero => simp [ircLift, irs14DepthRen]
  | succ i =>
    by_cases hi : i < d
    · have hi' : i + 1 < d + 1 := by omega
      simp [ircLift, irs14DepthRen, hi, hi']
    · have hi' : ¬ i + 1 < d + 1 := by omega
      have hs : i + 1 - (d + 1) = i - d := by omega
      simp [ircLift, irs14DepthRen, hi, hi', hs, Nat.add_assoc]

theorem irs14DepthRen_zero (ξ : Nat → Nat) : irs14DepthRen 0 0 ξ = ξ := by
  funext i; simp [irs14DepthRen]

/-- **AST renaming respects source-local modal binders literally.** -/
theorem irs14FullAst_mren (M : irs14Tm) : ∀ d e ξ, d ≤ e →
    irs14FullAstT e (M.mren (irs14DepthRen d e ξ)) =
      (irs14FullAstT d M).subst (irs14FullRen ξ) := by
  induction M with
  | mv i =>
    intro d e ξ hde
    by_cases hi : i < d
    · have hie : i < e := by omega
      simp [irs14Tm.mren, irs14DepthRen, hi, hie, irs14FullAstT, IrcT.subst_ofTree]
    · have hie : ¬ ξ (i - d) + e < e := by omega
      have hs : ξ (i - d) + e - e = ξ (i - d) := by omega
      simp [irs14Tm.mren, irs14DepthRen, hi, hie, irs14FullAstT, hs, IrcT.subst]
  | letbox M N ih ih' =>
    intro d e ξ hde
    simp [irs14Tm.mren, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree,
      irs14DepthRen_lift, ih d e ξ hde, ih' (d + 1) (e + 1) ξ (by omega)]
  | lam A M ih => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d e ξ hde]
  | fst M ih => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d e ξ hde]
  | snd M ih => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d e ξ hde]
  | box M ih => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d e ξ hde]
  | fix A M ih => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d e ξ hde]
  | app M N ih ih' => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d e ξ hde, ih' d e ξ hde]
  | pair M N ih ih' => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d e ξ hde, ih' d e ξ hde]
  | ite M N P ih ih' ih'' => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, irs14AstNode, IrcT.subst, IrcT.subst_ofTree, ih d e ξ hde, ih' d e ξ hde, ih'' d e ξ hde]
  | v i => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, IrcT.subst_ofTree]
  | tru  => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, IrcT.subst_ofTree]
  | fls  => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, IrcT.subst_ofTree]
  | eqc A => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, IrcT.subst_ofTree]
  | numeral n => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, IrcT.subst_ofTree]
  | succ  => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, IrcT.subst_ofTree]
  | pred  => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, IrcT.subst_ofTree]
  | iszero  => intro d e ξ hde; simp [irs14Tm.mren, irs14FullAstT, IrcT.subst_ofTree]

/-- The two new template slots are exactly one new source modal binder. -/
theorem irs14FullRen_lift (ξ : Nat → Nat) :
    irs14FullRen (ircLift ξ) = ircTUp (ircTUp (irs14FullRen ξ)) := by
  apply irs14PairSlots_ext
  · intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [irs14FullRen_even]
      change IrcT.hole (2 * (ξ i + 1)) = (irs14FullRen ξ (2 * i)).shift.shift
      rw [irs14FullRen_even]
      rfl
  · intro i
    cases i with
    | zero => rfl
    | succ i =>
      rw [irs14FullRen_odd]
      change IrcT.hole (2 * (ξ i + 1) + 1) = (irs14FullRen ξ (2 * i + 1)).shift.shift
      rw [irs14FullRen_odd]
      rfl

theorem irs14FullDelay_subst (σ : Nat → IrcT) (ast : IrcT) :
    (irs14FullDelayT ast).subst σ = irs14FullDelayT (ast.subst σ) := by
  simp [irs14FullDelayT, ircS, ircK, IrcT.subst, IrcT.subst_ofTree]

/-- **Both slots of full-ground compilation commute with modal renaming.** -/
theorem irs14FullTmpl_mren : ∀ (M : irs14Tm) (ξ : Nat → Nat),
    irs14FullTmpl (M.mren ξ) = (irs14FullTmpl M).subst (irs14FullRen ξ)
  | .mv i, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, IrcT.subst, irs14FullRen_odd]
  | .v k, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .lam A M, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircSubst_lamT, irs14FullTmpl_mren M ξ]
  | .app M N, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircS, ircK, irs14ThunkT, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_mren M ξ, irs14FullTmpl_mren N ξ]
  | .pair M N, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircS, ircK, irs14ThunkT, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_mren M ξ, irs14FullTmpl_mren N ξ]
  | .fst M, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_mren M ξ]
  | .snd M, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_mren M ξ]
  | .tru , ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .fls , ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .ite M N P, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircS, ircK, ircTriT, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_mren M ξ, irs14FullTmpl_mren N ξ, irs14FullTmpl_mren P ξ]
  | .box M, ξ => by
    have ha := irs14FullAst_mren M 0 0 ξ (Nat.le_refl 0)
    rw [irs14DepthRen_zero] at ha
    simp [irs14Tm.mren, irs14FullTmpl, ircK, IrcT.subst, irs14FullTmpl_mren M ξ, ha]
  | .letbox M N, ξ => by
    have hN := irs14FullTmpl_mren N (ircLift ξ)
    rw [irs14FullRen_lift] at hN
    simp [irs14Tm.mren, irs14FullTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, irs14FullTmpl_mren M ξ, hN, ← irs14Build2_subst]
  | .fix A M, ξ => by
    have ha := irs14FullAst_mren (.fix A M) 0 0 ξ (Nat.le_refl 0)
    rw [irs14DepthRen_zero] at ha
    simp only [irs14Tm.mren] at ha
    simp [irs14Tm.mren, irs14FullTmpl, ircS, ircK, IrcT.subst, ircSubst_fixT, irs14FullDelay_subst, irs14FullTmpl_mren M ξ, ha]
  | .eqc A, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .numeral n, ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .succ , ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .pred , ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .iszero , ξ => by
    simp [irs14Tm.mren, irs14FullTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]

end TreeCalculus

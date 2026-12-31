/-
# Full-ground binder-stable ordinary substitution views

**`irs14FullSubView_up`** extends the direct binary ordinary-substitution argument
to the full Bool/Nat/product/arrow/box source, retaining paired literal code
and unrestricted recursion. Ordinary arguments remain delayed, including
ones that diverge. Mixed binders use literal paired modal coherence.

Not proved here. No finite-index transitivity is assumed. Full permitted-context
equation soundness and categorical naturality remain separate obligations.
-/
import TreeCalculus.IntRecSourceFullOrdRename
import TreeCalculus.IntRecSourceFullCoherence

namespace TreeCalculus

open Tree

/-- Ordinary renaming composes literally, including both protected bodies. -/
theorem irs14FullOren_comp : ∀ (M : irs14Tm) (ξ ζ : Nat → Nat),
    (M.oren ξ).oren ζ = M.oren (fun i => ζ (ξ i))
  | .mv _, _, _ => rfl
  | .v _, _, _ => rfl
  | .lam A M, ξ, ζ => by
    simp only [irs14Tm.oren, irs14FullOren_comp M]
    congr 2
    funext i
    cases i <;> rfl
  | .app M N, ξ, ζ => by simp only [irs14Tm.oren, irs14FullOren_comp M, irs14FullOren_comp N]
  | .pair M N, ξ, ζ => by simp only [irs14Tm.oren, irs14FullOren_comp M, irs14FullOren_comp N]
  | .fst M, ξ, ζ => by simp only [irs14Tm.oren, irs14FullOren_comp M]
  | .snd M, ξ, ζ => by simp only [irs14Tm.oren, irs14FullOren_comp M]
  | .tru, _, _ => rfl
  | .fls, _, _ => rfl
  | .ite M N P, ξ, ζ => by
    simp only [irs14Tm.oren, irs14FullOren_comp M, irs14FullOren_comp N, irs14FullOren_comp P]
  | .box _, _, _ => rfl
  | .letbox M N, ξ, ζ => by simp only [irs14Tm.oren, irs14FullOren_comp M, irs14FullOren_comp N]
  | .fix _ _, _, _ => rfl
  | .eqc _, _, _ => rfl
  | .numeral _, _, _ => rfl
  | .succ, _, _ => rfl
  | .pred, _, _ => rfl
  | .iszero, _, _ => rfl

theorem irs14FullOren_id (M : irs14Tm) : M.oren id = M := by
  induction M with
  | mv i => rfl
  | v i => rfl
  | lam A M ih =>
    have he : ircLift id = id := by funext i; cases i <;> rfl
    simpa only [irs14Tm.oren, he] using congrArg (irs14Tm.lam A) ih
  | app M N ih ih' => simp only [irs14Tm.oren, ih, ih']
  | pair M N ih ih' => simp only [irs14Tm.oren, ih, ih']
  | fst M ih => simp only [irs14Tm.oren, ih]
  | snd M ih => simp only [irs14Tm.oren, ih]
  | tru => rfl
  | fls => rfl
  | ite M N P ih ih' ih'' => simp only [irs14Tm.oren, ih, ih', ih'']
  | box M ih => rfl
  | letbox M N ih ih' => simp only [irs14Tm.oren, ih, ih']
  | fix A M ih => rfl
  | eqc A => rfl
  | numeral n => rfl
  | succ => rfl
  | pred => rfl
  | iszero => rfl

theorem irs14FullOren_shift_succ (M : irs14Tm) (l : Nat) :
    (M.oren Nat.succ).oren (fun i => i + l) = M.oren (fun i => i + (l + 1)) := by
  rw [irs14FullOren_comp]
  congr 1
  funext i
  omega

/-- Modal and ordinary renaming commute literally. -/
theorem irs14FullMren_oren : ∀ (M : irs14Tm) (μ ξ : Nat → Nat),
    (M.mren μ).oren ξ = (M.oren ξ).mren μ
  | .mv _, _, _ => rfl
  | .v _, _, _ => rfl
  | .lam A M, μ, ξ => by simp only [irs14Tm.mren, irs14Tm.oren, irs14FullMren_oren M]
  | .app M N, μ, ξ => by simp only [irs14Tm.mren, irs14Tm.oren, irs14FullMren_oren M, irs14FullMren_oren N]
  | .pair M N, μ, ξ => by simp only [irs14Tm.mren, irs14Tm.oren, irs14FullMren_oren M, irs14FullMren_oren N]
  | .fst M, μ, ξ => by simp only [irs14Tm.mren, irs14Tm.oren, irs14FullMren_oren M]
  | .snd M, μ, ξ => by simp only [irs14Tm.mren, irs14Tm.oren, irs14FullMren_oren M]
  | .tru, _, _ => rfl
  | .fls, _, _ => rfl
  | .ite M N P, μ, ξ => by
    simp only [irs14Tm.mren, irs14Tm.oren, irs14FullMren_oren M, irs14FullMren_oren N, irs14FullMren_oren P]
  | .box _, _, _ => rfl
  | .letbox M N, μ, ξ => by simp only [irs14Tm.mren, irs14Tm.oren, irs14FullMren_oren M, irs14FullMren_oren N]
  | .fix _ _, _, _ => rfl
  | .eqc _, _, _ => rfl
  | .numeral _, _, _ => rfl
  | .succ, _, _ => rfl
  | .pred, _, _ => rfl
  | .iszero, _, _ => rfl

/-- A finite related prefix above fixed base environments. -/
inductive irs14FullPrefix (n : Nat) (γ γ' : Tree) : List irs14Ty → Tree → Tree → Prop where
  | nil : irs14FullPrefix n γ γ' [] γ γ'
  | cons {A Θ g g' a a'} : irs14FullPrefix n γ γ' Θ g g' →
      irs14Lazy (irs14FullRel A) n a a' → irs14FullPrefix n γ γ' (A :: Θ) (.fork g a) (.fork g' a')

theorem irs14FullPrefix_left {n : Nat} {γ γ' g g' : Tree} {Θ : List irs14Ty}
    (p : irs14FullPrefix n γ γ' Θ g g') {i : Nat} {a : Tree} (h : Eval (ircProj i) γ a) :
    Eval (ircProj (i + Θ.length)) g a := by
  induction p with
  | nil => simpa using h
  | cons hp ha ih => simpa only [List.length_cons, Nat.add_succ] using ircProj_eval_succ ih

theorem irs14FullPrefix_right {n : Nat} {γ γ' g g' : Tree} {Θ : List irs14Ty}
    (p : irs14FullPrefix n γ γ' Θ g g') {i : Nat} {a : Tree} (h : Eval (ircProj i) γ' a) :
    Eval (ircProj (i + Θ.length)) g' a := by
  induction p with
  | nil => simpa using h
  | cons hp ha ih => simpa only [List.length_cons, Nat.add_succ] using ircProj_eval_succ ih

theorem irs14FullPrefix_append {n : Nat} {γ γ' g g' h h' : Tree} {Θ Ξ : List irs14Ty}
    (p : irs14FullPrefix n g g' Θ h h') (q : irs14FullPrefix n γ γ' Ξ g g') :
    irs14FullPrefix n γ γ' (Θ ++ Ξ) h h' := by
  induction p with
  | nil => exact q
  | cons hp ha ih => exact .cons ih ha

/-- Direct simulation of two variables from directly related projected thunks. -/
theorem irs14FullVars {A : irs14Ty} {n i i' : Nat} {δ : Nat → Tree} {γ γ' a a' : Tree}
    (ha : Eval (ircProj i) γ a) (ha' : Eval (ircProj i') γ' a')
    (haa : irs14Lazy (irs14FullRel A) n a a') :
    irbRun (irs14FullRel A) n (irs14FullC δ (.v i)) γ (irs14FullC δ (.v i')) γ' := by
  intro r m hev hm
  simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev ⊢
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    cases e2.eval.det ha
    obtain ⟨s, hs, hrs⟩ := haa n (Nat.le_refl n) r _ e3 (by omega)
    exact ⟨s, Eval.s (Eval.k _ _) ha' hs, irs14FullRel_mono _ (by omega) hrs⟩

/-- Substitutions are related under all finite future ordinary binder prefixes. -/
def irs14FullSubView (Γ : List irs14Ty) (σ τ : Nat → irs14Tm) (n : Nat)
    (δ : Nat → Tree) (γ γ' : Tree) : Prop :=
  ∀ j, j ≤ n → ∀ Θ g g', irs14FullPrefix j γ γ' Θ g g' → ∀ i A, Γ[i]? = some A →
    irbRun (irs14FullRel A) j
      (irs14FullC δ ((σ i).oren (fun k => k + Θ.length))) g
      (irs14FullC δ ((τ i).oren (fun k => k + Θ.length))) g'

theorem irs14FullSubView_mono {Γ : List irs14Ty} {σ τ : Nat → irs14Tm} {m n : Nat}
    {δ : Nat → Tree} {γ γ' : Tree} (hmn : m ≤ n) (h : irs14FullSubView Γ σ τ n δ γ γ') :
    irs14FullSubView Γ σ τ m δ γ γ' :=
  fun j hj => h j (Nat.le_trans hj hmn)

/-- Ordinary binder stability uses a larger explicit prefix, not relation composition. -/
theorem irs14FullSubView_up {Γ : List irs14Ty} {A : irs14Ty} {σ τ : Nat → irs14Tm} {m n : Nat}
    {δ : Nat → Tree} {γ γ' a a' : Tree} (hmn : m ≤ n)
    (h : irs14FullSubView Γ σ τ n δ γ γ') (ha : irs14Lazy (irs14FullRel A) m a a') :
    irs14FullSubView (A :: Γ) (irs14FullOUp σ) (irs14FullOUp τ) m δ (.fork γ a) (.fork γ' a') := by
  intro j hj Θ g g' hp i B hi
  cases i with
  | zero =>
    simp at hi; subst hi
    exact irs14FullVars (irs14FullPrefix_left hp (ircProj_eval_zero γ a))
      (irs14FullPrefix_right hp (ircProj_eval_zero γ' a')) (irs14Lazy_mono hj ha)
  | succ i =>
    have hbase : irs14FullPrefix j γ γ' [A] (.fork γ a) (.fork γ' a') :=
      .cons .nil (irs14Lazy_mono hj ha)
    have hrun := h j (Nat.le_trans hj hmn) (Θ ++ [A]) g g'
      (irs14FullPrefix_append hp hbase) i B (by simpa using hi)
    simpa only [irs14FullOUp, irs14FullOren_shift_succ, List.length_append, List.length_singleton] using hrun

/-- Modal weakening skips the paired fresh AST/executable slots literally. -/
theorem irs14FullC_modal (δ : Nat → Tree) (ast exe : Tree) (M : irs14Tm) :
    irs14FullC (ircCons ast (ircCons exe δ)) (M.mren Nat.succ) = irs14FullC δ M := by
  simp only [irs14FullC, irs14FullTmpl_mren, irs14FullRen_succ, IrcT.plug_subst]
  rfl

theorem irs14FullSubView_modal {Γ : List irs14Ty} {σ τ : Nat → irs14Tm} {n : Nat}
    {δ : Nat → Tree} {γ γ' ast exe : Tree} (h : irs14FullSubView Γ σ τ n δ γ γ') :
    irs14FullSubView Γ (fun i => (σ i).mren Nat.succ) (fun i => (τ i).mren Nat.succ)
      n (ircCons ast (ircCons exe δ)) γ γ' := by
  intro j hj Θ g g' hp i A hi
  simp only [irs14FullMren_oren, irs14FullC_modal]
  exact h j hj Θ g g' hp i A hi

end TreeCalculus

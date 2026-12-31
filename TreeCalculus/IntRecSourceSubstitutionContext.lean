/-
# Kripke contexts for ordinary CBN substitution

**`irs14CbnSubView`** requires direct substitution simulations under every
finite related thunk prefix and every smaller index. **`irs14CbnSubView_up`**
proves ordinary-binder stability; **`irs14CbnSubView_modal`** proves literal
modal-binder stability. Neither step composes finite-index value simulations.

Not proved here. These hypotheses are infrastructure for the ordinary beta
substitution theorem, not the source equation-soundness theorem itself.
-/
import TreeCalculus.IntRecSourceRename

namespace TreeCalculus

open Tree

/-- Ordinary renaming composes literally, including both protected bodies. -/
theorem irs14Oren_comp : ∀ (M : IrcTm) (ξ ζ : Nat → Nat),
    (M.oren ξ).oren ζ = M.oren (fun i => ζ (ξ i))
  | .mv _, _, _ => rfl
  | .v _, _, _ => rfl
  | .lam A M, ξ, ζ => by
    simp only [IrcTm.oren, irs14Oren_comp M]
    congr 2
    funext i
    cases i <;> rfl
  | .app M N, ξ, ζ => by simp only [IrcTm.oren, irs14Oren_comp M, irs14Oren_comp N]
  | .pair M N, ξ, ζ => by simp only [IrcTm.oren, irs14Oren_comp M, irs14Oren_comp N]
  | .fst M, ξ, ζ => by simp only [IrcTm.oren, irs14Oren_comp M]
  | .snd M, ξ, ζ => by simp only [IrcTm.oren, irs14Oren_comp M]
  | .tru, _, _ => rfl
  | .fls, _, _ => rfl
  | .ite M N P, ξ, ζ => by
    simp only [IrcTm.oren, irs14Oren_comp M, irs14Oren_comp N, irs14Oren_comp P]
  | .box _, _, _ => rfl
  | .letbox M N, ξ, ζ => by simp only [IrcTm.oren, irs14Oren_comp M, irs14Oren_comp N]
  | .fix _ _, _, _ => rfl
  | .eqc _, _, _ => rfl

theorem irs14Oren_id (M : IrcTm) : M.oren id = M := by
  induction M with
  | mv i => rfl
  | v i => rfl
  | lam A M ih =>
    have he : ircLift id = id := by funext i; cases i <;> rfl
    simpa only [IrcTm.oren, he] using congrArg (IrcTm.lam A) ih
  | app M N ih ih' => simp only [IrcTm.oren, ih, ih']
  | pair M N ih ih' => simp only [IrcTm.oren, ih, ih']
  | fst M ih => simp only [IrcTm.oren, ih]
  | snd M ih => simp only [IrcTm.oren, ih]
  | tru => rfl
  | fls => rfl
  | ite M N P ih ih' ih'' => simp only [IrcTm.oren, ih, ih', ih'']
  | box M ih => rfl
  | letbox M N ih ih' => simp only [IrcTm.oren, ih, ih']
  | fix A M ih => rfl
  | eqc A => rfl

theorem irs14Oren_shift_succ (M : IrcTm) (l : Nat) :
    (M.oren Nat.succ).oren (fun i => i + l) = M.oren (fun i => i + (l + 1)) := by
  rw [irs14Oren_comp]
  congr 1
  funext i
  omega

/-- Modal and ordinary renaming commute literally. -/
theorem irs14Mren_oren : ∀ (M : IrcTm) (μ ξ : Nat → Nat),
    (M.mren μ).oren ξ = (M.oren ξ).mren μ
  | .mv _, _, _ => rfl
  | .v _, _, _ => rfl
  | .lam A M, μ, ξ => by simp only [IrcTm.mren, IrcTm.oren, irs14Mren_oren M]
  | .app M N, μ, ξ => by simp only [IrcTm.mren, IrcTm.oren, irs14Mren_oren M, irs14Mren_oren N]
  | .pair M N, μ, ξ => by simp only [IrcTm.mren, IrcTm.oren, irs14Mren_oren M, irs14Mren_oren N]
  | .fst M, μ, ξ => by simp only [IrcTm.mren, IrcTm.oren, irs14Mren_oren M]
  | .snd M, μ, ξ => by simp only [IrcTm.mren, IrcTm.oren, irs14Mren_oren M]
  | .tru, _, _ => rfl
  | .fls, _, _ => rfl
  | .ite M N P, μ, ξ => by
    simp only [IrcTm.mren, IrcTm.oren, irs14Mren_oren M, irs14Mren_oren N, irs14Mren_oren P]
  | .box _, _, _ => rfl
  | .letbox M N, μ, ξ => by simp only [IrcTm.mren, IrcTm.oren, irs14Mren_oren M, irs14Mren_oren N]
  | .fix _ _, _, _ => rfl
  | .eqc _, _, _ => rfl

/-- A finite related prefix above fixed base environments. -/
inductive irs14CbnPrefix (n : Nat) (γ γ' : Tree) : List IrcTy → Tree → Tree → Prop where
  | nil : irs14CbnPrefix n γ γ' [] γ γ'
  | cons {A Θ g g' a a'} : irs14CbnPrefix n γ γ' Θ g g' →
      irs14Lazy (irs14CbnRel A) n a a' → irs14CbnPrefix n γ γ' (A :: Θ) (.fork g a) (.fork g' a')

theorem irs14CbnPrefix_left {n : Nat} {γ γ' g g' : Tree} {Θ : List IrcTy}
    (p : irs14CbnPrefix n γ γ' Θ g g') {i : Nat} {a : Tree} (h : Eval (ircProj i) γ a) :
    Eval (ircProj (i + Θ.length)) g a := by
  induction p with
  | nil => simpa using h
  | cons hp ha ih => simpa only [List.length_cons, Nat.add_succ] using ircProj_eval_succ ih

theorem irs14CbnPrefix_right {n : Nat} {γ γ' g g' : Tree} {Θ : List IrcTy}
    (p : irs14CbnPrefix n γ γ' Θ g g') {i : Nat} {a : Tree} (h : Eval (ircProj i) γ' a) :
    Eval (ircProj (i + Θ.length)) g' a := by
  induction p with
  | nil => simpa using h
  | cons hp ha ih => simpa only [List.length_cons, Nat.add_succ] using ircProj_eval_succ ih

theorem irs14CbnPrefix_append {n : Nat} {γ γ' g g' h h' : Tree} {Θ Ξ : List IrcTy}
    (p : irs14CbnPrefix n g g' Θ h h') (q : irs14CbnPrefix n γ γ' Ξ g g') :
    irs14CbnPrefix n γ γ' (Θ ++ Ξ) h h' := by
  induction p with
  | nil => exact q
  | cons hp ha ih => exact .cons ih ha

/-- Direct simulation of two variables from directly related projected thunks. -/
theorem irs14CbnVars {A : IrcTy} {n i i' : Nat} {δ : Nat → Tree} {γ γ' a a' : Tree}
    (ha : Eval (ircProj i) γ a) (ha' : Eval (ircProj i') γ' a')
    (haa : irs14Lazy (irs14CbnRel A) n a a') :
    irbRun (irs14CbnRel A) n (irs14CbnC δ (.v i)) γ (irs14CbnC δ (.v i')) γ' := by
  intro r m hev hm
  simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at hev ⊢
  cases hev with
  | s e1 e2 e3 =>
    cases e1
    cases e2.eval.det ha
    obtain ⟨s, hs, hrs⟩ := haa n (Nat.le_refl n) r _ e3 (by omega)
    exact ⟨s, Eval.s (Eval.k _ _) ha' hs, irs14CbnRel_mono _ (by omega) hrs⟩

/-- Substitutions are related under all finite future ordinary binder prefixes. -/
def irs14CbnSubView (Γ : List IrcTy) (σ τ : Nat → IrcTm) (n : Nat)
    (δ : Nat → Tree) (γ γ' : Tree) : Prop :=
  ∀ j, j ≤ n → ∀ Θ g g', irs14CbnPrefix j γ γ' Θ g g' → ∀ i A, Γ[i]? = some A →
    irbRun (irs14CbnRel A) j
      (irs14CbnC δ ((σ i).oren (fun k => k + Θ.length))) g
      (irs14CbnC δ ((τ i).oren (fun k => k + Θ.length))) g'

theorem irs14CbnSubView_mono {Γ : List IrcTy} {σ τ : Nat → IrcTm} {m n : Nat}
    {δ : Nat → Tree} {γ γ' : Tree} (hmn : m ≤ n) (h : irs14CbnSubView Γ σ τ n δ γ γ') :
    irs14CbnSubView Γ σ τ m δ γ γ' :=
  fun j hj => h j (Nat.le_trans hj hmn)

/-- Ordinary binder stability uses a larger explicit prefix, not relation composition. -/
theorem irs14CbnSubView_up {Γ : List IrcTy} {A : IrcTy} {σ τ : Nat → IrcTm} {m n : Nat}
    {δ : Nat → Tree} {γ γ' a a' : Tree} (hmn : m ≤ n)
    (h : irs14CbnSubView Γ σ τ n δ γ γ') (ha : irs14Lazy (irs14CbnRel A) m a a') :
    irs14CbnSubView (A :: Γ) (ircOUp σ) (ircOUp τ) m δ (.fork γ a) (.fork γ' a') := by
  intro j hj Θ g g' hp i B hi
  cases i with
  | zero =>
    simp at hi; subst hi
    exact irs14CbnVars (irs14CbnPrefix_left hp (ircProj_eval_zero γ a))
      (irs14CbnPrefix_right hp (ircProj_eval_zero γ' a')) (irs14Lazy_mono hj ha)
  | succ i =>
    have hbase : irs14CbnPrefix j γ γ' [A] (.fork γ a) (.fork γ' a') :=
      .cons .nil (irs14Lazy_mono hj ha)
    have hrun := h j (Nat.le_trans hj hmn) (Θ ++ [A]) g g'
      (irs14CbnPrefix_append hp hbase) i B (by simpa using hi)
    simpa only [ircOUp, irs14Oren_shift_succ, List.length_append, List.length_singleton] using hrun

/-- Modal weakening preserves executable code exactly. -/
theorem irs14CbnC_modal (δ : Nat → Tree) (c : Tree) (M : IrcTm) :
    irs14CbnC (ircCons c δ) (M.mren Nat.succ) = irs14CbnC δ M := by
  simp only [irs14CbnC, irs14CbnTmpl_mren, IrcT.plug_subst]
  rfl

/-- Modal binder stability is a literal template equation. -/
theorem irs14CbnSubView_modal {Γ : List IrcTy} {σ τ : Nat → IrcTm} {n : Nat}
    {δ : Nat → Tree} {γ γ' c : Tree} (h : irs14CbnSubView Γ σ τ n δ γ γ') :
    irs14CbnSubView Γ (fun i => (σ i).mren Nat.succ) (fun i => (τ i).mren Nat.succ)
      n (ircCons c δ) γ γ' := by
  intro j hj Θ g g' hp i A hi
  simp only [irs14Mren_oren, irs14CbnC_modal]
  exact h j hj Θ g g' hp i A hi

end TreeCalculus

/-
# Weights of symmetry and transitivity in the existing translator

Count the dispatcher and handler together. A symmetry reverses the judgement
of the recursive call. A transitivity shares the middle term and calls both
children, plus one term translation in the derivation translator.
-/
import TreeCalculus.GatDescentPushSwapCost
import TreeCalculus.GatArenaProg

set_option autoImplicit false
namespace TreeCalculus.Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem n3pFrame_check_symm (P : Pres)
    (Γ : Ctx) (l r : Tm) (A : Srt) (d : Deriv)
    {kd wd : Nat}
    (hd : Tree.gcRunC guProg [gtArg P (.tmEq Γ r l A) (gtDeriv d)] gtChkF
      (gtBool true) kd wd) :
    ∃ k, Tree.gcRunC guProg [gtArg P (.tmEq Γ l r A) (gtDeriv (.symm d))] gtChkF
      (gtBool true) k (wd + 7161) := by
  have hb : Tree.gcRunC guProg [gtArg P (.tmEq Γ l r A) (gtDeriv d)]
      gtSymmF (gtBool true) _ _ :=
    garCVF rfl
      (garCVF rfl (garCVF rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVL rfl
      (garCVF rfl (garCVF rfl (garCVF rfl
      (.call (.fork (.var rfl) (.fork (.fork (.stem (.stem (.stem .leaf))) (.fork (.var rfl) (.fork (.var rfl)
          (.fork (.var rfl) (.var rfl))))) (.var rfl))) rfl hd))))))))))
  have h : Tree.gcRunC guProg [gtArg P (.tmEq Γ l r A) (gtDeriv (.symm d))] gtChkF
      (gtBool true) _ _ :=
    garCVF rfl (garCVF rfl
      (garCVF rfl (garCVS rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVL rfl
      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl hb)))))))))))
  exact garMk h (by omega)

theorem n3pFrame_check_trans (P : Pres)
    (Γ : Ctx) (l u r : Tm) (A : Srt) (d₁ d₂ : Deriv)
    {kl wl kr wr : Nat}
    (hl : Tree.gcRunC guProg [gtArg P (.tmEq Γ l u A) (gtDeriv d₁)] gtChkF
      (gtBool true) kl wl)
    (hr : Tree.gcRunC guProg [gtArg P (.tmEq Γ u r A) (gtDeriv d₂)] gtChkF
      (gtBool true) kr wr) :
    ∃ k, Tree.gcRunC guProg [gtArg P (.tmEq Γ l r A) (gtDeriv (.trans u d₁ d₂))] gtChkF
      (gtBool true) k (wl + wr + 9661) := by
  have hb : Tree.gcRunC guProg [gtArg P (.tmEq Γ l r A) (.fork (gtTm u) (.fork (gtDeriv d₁) (gtDeriv d₂)))]
      gtTransF (gtBool true) _ _ :=
    garCVF rfl (garCVF rfl (garCVF rfl
      (garCVS rfl (garCVS rfl (garCVS rfl
      (garCVL rfl (garCVF rfl (garCVF rfl
      (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS hl rfl (.fork (.var rfl) (.fork (.fork (.stem (.stem (.stem .leaf))) (.fork (.var rfl) (.fork
          (.var rfl) (.fork (.var rfl) (.var rfl))))) (.var rfl)))
        (.call (.fork (.var rfl) (.fork (.fork (.stem (.stem (.stem .leaf))) (.fork (.var rfl) (.fork (.var
          rfl) (.fork (.var rfl) (.var rfl))))) (.var rfl))) rfl hr)))))))))))))
  have h : Tree.gcRunC guProg [gtArg P (.tmEq Γ l r A) (gtDeriv (.trans u d₁ d₂))] gtChkF
      (gtBool true) _ _ :=
    garCVF rfl (garCVF rfl (garCVF rfl
      (garCVS rfl (garCVS rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVL rfl
      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl hb))))))))))))
  exact garMk h (by omega)

theorem n3pFrame_translate_symm (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (Γ : Ctx) (l r : Tm) (A : Srt) (d : Deriv)
    {kd wd : Nat}
    (hd : Tree.gcRunC guProg [guArgD P Q F ds (.tmEq Γ r l A) (gtDeriv d)] guDF
      (gtDeriv (gmD P Q F ds (.tmEq Γ r l A) d)) kd wd) :
    ∃ k, Tree.gcRunC guProg [guArgD P Q F ds (.tmEq Γ l r A) (gtDeriv (.symm d))] guDF
      (gtDeriv (gmD P Q F ds (.tmEq Γ l r A) (.symm d))) k (wd + 9001) := by
  have hb : Tree.gcRunC guProg [guArgD P Q F ds (.tmEq Γ l r A) (gtDeriv d)]
      guDSymmF (gtDeriv (gmD P Q F ds (.tmEq Γ l r A) (.symm d))) _ _ :=
    garCVF rfl
      (garCVF rfl (garCVF rfl (garCVF rfl
      (garCVF rfl (garCVF rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVL rfl
      (garCVF rfl (garCVF rfl (garCVF rfl
      (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) (.call (.fork (.var rfl) (.fork
          (.fork (.stem (.stem (.stem .leaf))) (.fork (.var rfl) (.fork (.var rfl) (.fork (.var rfl) (.var
          rfl))))) (.var rfl))) rfl hd))))))))))))))
  have h : Tree.gcRunC guProg [guArgD P Q F ds (.tmEq Γ l r A) (gtDeriv (.symm d))] guDF
      (gtDeriv (gmD P Q F ds (.tmEq Γ l r A) (.symm d))) _ _ :=
    garCVF rfl (garCVF rfl
      (garCVF rfl (garCVS rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVL rfl
      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl hb)))))))))))
  exact garMk h (by omega)

theorem n3pFrame_translate_trans (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (Γ : Ctx) (l u r : Tm) (A : Srt) (d₁ d₂ : Deriv)
    {kl wl kr wr km wm : Nat}
    (hl : Tree.gcRunC guProg [guArgD P Q F ds (.tmEq Γ l u A) (gtDeriv d₁)] guDF
      (gtDeriv (gmD P Q F ds (.tmEq Γ l u A) d₁)) kl wl)
    (hr : Tree.gcRunC guProg [guArgD P Q F ds (.tmEq Γ u r A) (gtDeriv d₂)] guDF
      (gtDeriv (gmD P Q F ds (.tmEq Γ u r A) d₂)) kr wr)
    (hm : Tree.gcRunC guProg [.fork (guMorph F) (gtTm u)] guTmF (gtTm (gmTm F u)) km wm) :
    ∃ k, Tree.gcRunC guProg [guArgD P Q F ds (.tmEq Γ l r A) (gtDeriv (.trans u d₁ d₂))] guDF
      (gtDeriv (gmD P Q F ds (.tmEq Γ l r A) (.trans u d₁ d₂))) k (wl + wr + wm + 11997) := by
  have hb : Tree.gcRunC guProg [guArgD P Q F ds (.tmEq Γ l r A) (.fork (gtTm u) (.fork (gtDeriv d₁) (gtDeriv d₂)))]
      guDTransF (gtDeriv (gmD P Q F ds (.tmEq Γ l r A) (.trans u d₁ d₂))) _ _ :=
    garCVF rfl (garCVF rfl (garCVF rfl
      (garCVF rfl (garCVF rfl (garCVF rfl
      (garCVS rfl (garCVS rfl (garCVS rfl
      (garCVL rfl (garCVF rfl (garCVF rfl
      (garCVF rfl (garCVF rfl (garCVF rfl
      (.fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) (.fork (.call (.fork (.var
          rfl) (.var rfl)) rfl hm) (.fork (.call (.fork (.var rfl) (.fork (.fork (.stem (.stem (.stem .leaf)))
          (.fork (.var rfl) (.fork (.var rfl) (.fork (.var rfl) (.var rfl))))) (.var rfl))) rfl hl) (.call
          (.fork (.var rfl) (.fork (.fork (.stem (.stem (.stem .leaf))) (.fork (.var rfl) (.fork (.var rfl)
          (.fork (.var rfl) (.var rfl))))) (.var rfl))) rfl hr))))))))))))))))))
  have h : Tree.gcRunC guProg [guArgD P Q F ds (.tmEq Γ l r A) (gtDeriv (.trans u d₁ d₂))] guDF
      (gtDeriv (gmD P Q F ds (.tmEq Γ l r A) (.trans u d₁ d₂))) _ _ :=
    garCVF rfl (garCVF rfl (garCVF rfl
      (garCVS rfl (garCVS rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVS rfl
      (garCVS rfl (garCVS rfl (garCVL rfl
      (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl hb))))))))))))
  exact garMk h (by omega)

end TreeCalculus.Gat

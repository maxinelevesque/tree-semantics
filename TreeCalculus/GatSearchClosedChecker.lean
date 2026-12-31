/-
# An unconditional size-only checker cost envelope

The arithmetic majorant `gsc14K S N` iterates a fixed numerical growth map.
`S` bounds axiom, context and certificate sizes together; `N` bounds the
certificate size. Stored seal contexts therefore fit the same size pool.
The compiler output estimate is used only on strictly smaller certificates.

* **`gsc14Checker_bound`** bounds the original checker cost by
  `gsc14K S N` on every input shape, including malformed certificates.

Not proved here. No elementary simplification of this iterated majorant or
compiled exact-size enumeration is asserted.
-/
import TreeCalculus.GatSearchClosedMajorant

namespace TreeCalculus
namespace Gat

theorem gsc14Result_bound {Ax ctx t : Tree} {S C : Nat}
    (hs : Ax.size+ctx.size+t.size ≤ S) (hc : gsuChkCost Ax ctx t ≤ C) :
    (gpwChkT Ax ctx t).size ≤ (gsc14CheckerCode+S+2)*2^(437*C+18) := by
  exact Nat.le_trans (gsc14Check_output_cost Ax ctx t) (Nat.mul_le_mul
    (by omega) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)))

theorem gsc14Checker_bound (Ax : Tree) : ∀ (ctx t : Tree) (S N : Nat),
    Ax.size+ctx.size+t.size ≤ S → t.size ≤ N → gsuChkCost Ax ctx t ≤ gsc14K S N
  | _, .leaf, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .stem _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | ctx, .fork .leaf pl, S, N, hs, hn => by
    rcases pl with _ | _ | ⟨φ, ψ⟩
    · simp only [gsuChkCost]; exact gsc14K_ge S N
    · simp only [gsuChkCost]; exact gsc14K_ge S N
    · cases N with
      | zero => simp only [Tree.size] at hn; omega
      | succ n =>
        let R := (gsc14CheckerCode+S+2)*2^(437*gsc14K S n+18)
        have hw := gsc14Wide_ge S R
        have hl := gsc14Local_linear S R
        have hsz := gsc14Local_size S R (t := gpwPK φ ψ) (by simp only [gpwPK, Tree.size] at hs ⊢; omega)
        simp only [gsuChkCost, gsc14K]
        change gsuSizeBCost (gpwPK φ ψ)+10000 ≤ 2*gsc14K S n+10*gsc14Local S R+10000
        omega
  | ctx, .fork (.stem .leaf) pl, S, N, hs, hn => by
    rcases pl with _ | _ | ⟨φ, _ | _ | ⟨ψ,χ⟩⟩
    all_goals first
      | (simp only [gsuChkCost]; exact gsc14K_ge S N)
      | (cases N with
         | zero => simp only [Tree.size] at hn; omega
         | succ n =>
           let R := (gsc14CheckerCode+S+2)*2^(437*gsc14K S n+18)
           have hw := gsc14Wide_ge S R
           have hsz := gsc14Local_size S R (t := gpwPS φ ψ χ) (by simp only [gpwPS, Tree.size] at hs ⊢; omega)
           simp only [gsuChkCost, gsc14K]
           change gsuSizeBCost (gpwPS φ ψ χ)+10000 ≤ 2*gsc14K S n+10*gsc14Local S R+10000
           omega)
  | ctx, .fork (.stem (.stem .leaf)) (.fork p q), S, N, hs, hn => by
    cases N with
    | zero => simp only [Tree.size] at hn; omega
    | succ n =>
      have hp : Ax.size+ctx.size+p.size ≤ S ∧ p.size ≤ n := by simp only [Tree.size] at hs hn; omega
      have hq : Ax.size+ctx.size+q.size ≤ S ∧ q.size ≤ n := by simp only [Tree.size] at hs hn; omega
      have ip := gsc14Checker_bound Ax ctx p S n hp.1 hp.2
      have iq := gsc14Checker_bound Ax ctx q S n hq.1 hq.2
      have op := gsc14Result_bound hp.1 ip
      have oq := gsc14Result_bound hq.1 iq
      have he := gsc14MP_local S ((gsc14CheckerCode+S+2)*2^(437*gsc14K S n+18)) op oq
      simp only [gsuChkCost, gsc14K]
      omega
  | _, .fork (.stem (.stem .leaf)) .leaf, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem .leaf)) (.stem _), S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | ctx, .fork (.stem (.stem (.stem .leaf))) pl, S, N, hs, hn => by
    rcases pl with _ | _ | ⟨n, _ | _ | ⟨f,x⟩⟩
    all_goals first
      | (simp only [gsuChkCost]; exact gsc14K_ge S N)
      | (cases N with
         | zero => simp only [Tree.size] at hn; omega
         | succ j =>
           let R := (gsc14CheckerCode+S+2)*2^(437*gsc14K S j+18)
           have hw := gsc14Wide_ge S R
           have hl := gsc14Local_linear S R
           have ha := gsc14Eval_bound (S := S) (n := n) (by simp only [Tree.size] at hs; omega)
           have hsz := gsc14Local_size S R (t := gpwPRun n f x) (by simp only [gpwPRun, Tree.size] at hs ⊢; omega)
           simp only [gsuChkCost, gsc14K]
           change gsuApCost (gpwFuel n)+gsuSizeBCost (gpwPRun n f x)+10000 ≤
             2*gsc14K S j+10*gsc14Local S R+10000
           omega)
  | ctx, .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN p), S, N, hs, hn => by
    cases N with
    | zero => simp only [Tree.size] at hn; omega
    | succ n =>
      have hp : Ax.size+ctx.size+p.size ≤ S ∧ p.size ≤ n := by simp only [Tree.size] at hs hn; omega
      have ip := gsc14Checker_bound Ax ctx p S n hp.1 hp.2
      have op := gsc14Result_bound hp.1 ip
      have he := gsc14Nec_local S ((gsc14CheckerCode+S+2)*2^(437*gsc14K S n+18))
        (kN := kN) (by simp only [Tree.size] at hs; omega) op
      simp only [gsuChkCost, gsc14K]
      omega
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) .leaf, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) (.stem _), S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem .leaf))))) pl, S, N, hs, hn => by
    rcases pl with _ | _ | ⟨kN, _ | _ | ⟨_ | _ | ⟨n, _ | _ | ⟨f,x⟩⟩, _ | _ | ⟨m, _ | _ | ⟨g,y⟩⟩⟩⟩
    all_goals first
      | (simp only [gsuChkCost]; exact gsc14K_ge S N)
      | (cases N with
         | zero => simp only [Tree.size] at hn; omega
         | succ j =>
           let R := (gsc14CheckerCode+S+2)*2^(437*gsc14K S j+18)
           have hw := gsc14Wide_ge S R
           have hl := gsc14Local_linear S R
           have ha := gsc14Eval_bound (S := S) (n := n) (by simp only [Tree.size] at hs; omega)
           have hb := gsc14Eval_bound (S := S) (n := m) (by simp only [Tree.size] at hs; omega)
           have he := gsc14Bc_local S R (n := n) (f := f) (x := x) (m := m) (g := g) (y := y)
             (by simp only [Tree.size] at hs; omega)
           have hsz := gsc14Local_size S R (t := gpwPBc kN n f x m g y)
             (by simp only [gpwPBc, Tree.size] at hs ⊢; omega)
           simp only [gsuChkCost, gsc14K]
           change gsuApCost (gpwFuel n)+gsuApCost (gpwFuel m)+gsuBcExtra n f x m g y+
             gsuSizeBCost (gpwPBc kN n f x m g y)+10000 ≤ 2*gsc14K S j+10*gsc14Local S R+10000
           omega)
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs' (.fork kN T)), S, N, hs, hn => by
    cases N with
    | zero => simp only [Tree.size] at hn; omega
    | succ n =>
      have hp : Ax.size+hs'.size+T.size ≤ S ∧ T.size ≤ n := by simp only [Tree.size] at hs hn; omega
      have ip := gsc14Checker_bound Ax hs' T S n hp.1 hp.2
      have op := gsc14Result_bound hp.1 ip
      have he := gsc14Seal_local S ((gsc14CheckerCode+S+2)*2^(437*gsc14K S n+18))
        (hs := hs') (kN := kN) (T := T)
        (by simp only [gpwPSeal, Tree.size] at hs ⊢; omega) op
      simp only [gsuChkCost, gsc14K]
      omega
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) .leaf, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.stem _), S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ .leaf), S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ (.stem _)), S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) i, S, N, hs, hn => by
    cases N with
    | zero => simp only [Tree.size] at hn; omega
    | succ n =>
      let R := (gsc14CheckerCode+S+2)*2^(437*gsc14K S n+18)
      have hw := gsc14Wide_ge S R
      have hl := gsc14Local_linear S R
      simp only [gsuChkCost, gsc14Sz, gsc14K]
      change 1000*(ctx.size+1)+10000 ≤ 2*gsc14K S n+10*gsc14Local S R+10000
      simp only [Tree.size] at hs
      omega
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) pl, S, N, hs, hn => by
    rcases pl with _ | _ | ⟨n,Y⟩
    all_goals first
      | (simp only [gsuChkCost]; exact gsc14K_ge S N)
      | (cases N with
         | zero => simp only [Tree.size] at hn; omega
         | succ j =>
           let R := (gsc14CheckerCode+S+2)*2^(437*gsc14K S j+18)
           have hw := gsc14Wide_ge S R
           have hl := gsc14Local_linear S R
           have ha := gsc14Eval_bound (S := S) (n := n) (by simp only [Tree.size] at hs; omega)
           have hsz := gsc14Local_size S R (t := gpwPAx n Y) (by simp only [gpwPAx, Tree.size] at hs ⊢; omega)
           simp only [gsuChkCost, gsc14K]
           change gsuApCost (gpwFuel n)+gsuSizeBCost (gpwPAx n Y)+10000 ≤ 2*gsc14K S j+10*gsc14Local S R+10000
           omega)
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem _))))))))) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.fork _ _) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.fork _ _)) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.fork _ _))) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.fork _ _)))) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.stem (.fork _ _))))) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))))) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))))) _, S, N, _, _ => by simp only [gsuChkCost]; exact gsc14K_ge S N

end Gat
end TreeCalculus

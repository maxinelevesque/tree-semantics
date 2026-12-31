/-
# Malformed-input totality and safety on every raw agent input

**`r14TilingCheck_all_spec`** gives the unique Boolean result of the compiled
checker on every raw input, including malformed query framing.
**`r14TilingAg_eval_all`** gives exact search/call/default behavior on every
raw tree. **`r14TilingAg_safe_all`** proves every returned action safe, with
no pair-input restriction and a proved-safe default.

Not proved here. Totality of the search does not make arbitrary child calls
terminate; termination after successful search follows from certificate
soundness. Practical search efficiency is a separate cost theorem.
-/
import TreeCalculus.GatRuntimeTilingRuntime

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def r14TilingCheckOut : Tree → Tree
  | .fork S (.fork d (.fork kN (.fork target t))) => gtBool (r14TilingAccB S d kN target t)
  | _ => Tree.ff

theorem r14TilingCheck_all (q : Tree) : Tree.Eval r14TilingCheckT q (r14TilingCheckOut q) := by
  rcases q with _ | _ | ⟨S,_ | _ | ⟨d,_ | _ | ⟨kN,_ | _ | ⟨target,t⟩⟩⟩⟩
  all_goals first
    | exact r14TilingCheck_eval _ _ _ _ _
    | (apply ((Tree.fxCompile_exact r14TilingProg r14TilingProg_wf
         (f := 31) (body := r14TilingAccF) rfl).2 _ _).1
       unfold r14TilingAccF r14TilingCheckOut
       repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav)

theorem r14TilingCheck_all_spec (q r : Tree) :
    Tree.Eval r14TilingCheckT q r ↔ r=r14TilingCheckOut q := by
  constructor
  · exact fun h => Tree.Eval.det h (r14TilingCheck_all q)
  · rintro rfl; exact r14TilingCheck_all q

/-- No certificate's exact endpoint can be a malformed proposed call. -/
theorem r14TilingSearch_malformed (G d kN z : Tree)
    (hz : ∀ B x, z≠Tree.fork B x) :
    r14TilingSearchB r14TilingSearchT G d kN z=false := by
  cases hb : r14TilingSearchB r14TilingSearchT G d kN z
  · rfl
  · obtain ⟨t,ht,ha⟩ := List.any_eq_true.1 hb
    rcases r14TilingChk_shape r14TilingSearchT d t with hc | ⟨jN,H,B,x,hc⟩
    · simp [r14TilingAccB,hc] at ha
    · simp only [r14TilingAccB,hc,r14TilingState,Bool.and_eq_true,decide_eq_true_eq] at ha
      have he := (Tree.fork.inj ha.1).2
      exact False.elim (hz B x he.symm)

/-- Exact behavior on every raw input, including malformed calls. -/
theorem r14TilingAg_eval_all (G d kN z r : Tree) :
    Tree.Eval (r14TilingAg G d kN) z r ↔
      (r14TilingSearchB r14TilingSearchT G d kN z=true ∧
        Tree.Eval (gfbFst z) (gfbSnd z) r) ∨
      (r14TilingSearchB r14TilingSearchT G d kN z=false ∧ r=d) := by
  constructor
  · intro h
    obtain ⟨b,T,sel,hs,ht,hb,hr⟩ := r14TilingAgOf_inv h
    have hsearch := r14TilingSearch_eval G d kN z
    cases heq : r14TilingSearchB r14TilingSearchT G d kN z
    · rw [heq] at hsearch
      have he := Tree.Eval.det hs hsearch
      subst he
      have he := Tree.Eval.det ht (gtiSel_ff d).eval
      subst he
      have he := Tree.Eval.det hb (Tree.Eval.k (.fork .leaf d) (gfbFst z))
      subst he
      exact Or.inr ⟨rfl,Tree.Eval.det hr (Tree.Eval.k d (gfbSnd z))⟩
    · rw [heq] at hsearch
      have he := Tree.Eval.det hs hsearch
      subst he
      have he := Tree.Eval.det ht (gtiSel_tt d).eval
      subst he
      have he := Tree.Eval.det hb (gtiI_run (gfbFst z)).eval
      subst he
      exact Or.inl ⟨rfl,hr⟩
  · rintro (⟨hb,hr⟩ | ⟨hb,he⟩)
    · have hs := r14TilingSearch_eval G d kN z
      rw [hb] at hs
      exact r14TilingAgOf_of hs (gtiSel_tt d).eval (gtiI_run _).eval hr
    · subst r
      have hs := r14TilingSearch_eval G d kN z
      rw [hb] at hs
      exact r14TilingAgOf_of hs (gtiSel_ff d).eval (Tree.Eval.k _ _) (Tree.Eval.k _ _)

/-- Every actual answer is safe on every raw input tree. -/
theorem r14TilingAg_safe_all {G d kN z r : Tree} (hd : Tree.Eval G d Tree.tt)
    (h : Tree.Eval (r14TilingAg G d kN) z r) : Tree.Eval G r Tree.tt := by
  cases z with
  | fork B x => exact r14TilingAg_safe hd h
  | leaf =>
    have hb := r14TilingSearch_malformed G d kN .leaf (by intro B x he; cases he)
    rcases (r14TilingAg_eval_all _ _ _ _ _).1 h with ⟨ha,_⟩ | ⟨_,rfl⟩
    · rw [hb] at ha; cases ha
    · exact hd
  | stem u =>
    have hb := r14TilingSearch_malformed G d kN (.stem u) (by intro B x he; cases he)
    rcases (r14TilingAg_eval_all _ _ _ _ _).1 h with ⟨ha,_⟩ | ⟨_,rfl⟩
    · rw [hb] at ha; cases ha
    · exact hd

end Gat
end TreeCalculus

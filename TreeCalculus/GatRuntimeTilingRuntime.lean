/-
# A literal self-code fixed point and operational shared-certificate safety

**`r14TilingFixed`** identifies the exact search code passed to the checker
with the final closed search. **`r14TilingSearchT_spec`** and
**`r14TilingSearchT_ff`** characterize actual bounded search answers.
**`r14TilingStep_sound`** proves accepted states terminate safely by grammar
induction: each predecessor certificate and its budget are constructed in
the proof. **`r14TilingAg_eval_iff`** and **`r14TilingAg_safe`** describe the
actual closed search-running agent on its proposed child call.

Not proved here. Runtime efficiency does not follow from linear certificate
storage. This is a new checker/search system, with no claim to reduce old
`gpwPrv` grades or change the existing `gtiAg` search.
-/
import TreeCalculus.GatRuntimeTilingProg

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The finite template reconstructs the final search from its own code. -/
def r14TilingBody : Tree.Expr (Option (Option Empty)) :=
  .app (.const r14TilingCoreT) (gpvMkF (gfbSelfE (.var none)) (.var (some none)))

def r14TilingW : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs r14TilingBody)

def r14TilingSearchT : Tree := gfbSelf r14TilingW

/-- The checker receives literally the same search tree used by every agent. -/
theorem r14TilingFixed (q r : Tree) :
    Tree.Eval r14TilingSearchT q r ↔
      Tree.Eval r14TilingCoreT (.fork r14TilingSearchT q) r := by
  have h1 : Tree.Eval r14TilingW q (Tree.Expr.lam (Tree.Expr.ext gfbE0 q) r14TilingBody) :=
    Tree.Expr.lam_spec (Tree.Expr.lam_ev _ _)
  have harg : Tree.Expr.Ev (Tree.Expr.ext (Tree.Expr.ext gfbE0 q) r14TilingW)
      (gpvMkF (gfbSelfE (.var none)) (.var (some none))) (.fork r14TilingSearchT q) :=
    (gpvMkF_ev (gfbSelfE_ev (Tree.Expr.EvC.var none))
      (Tree.Expr.EvC.var (some none))).ev
  constructor
  · intro h
    unfold r14TilingSearchT gfbSelf at h
    cases h with
    | s hw hk hb =>
      cases hk
      have he := Tree.Eval.det hw h1
      subst he
      have ev := Tree.Expr.lam_spec_conv hb
      cases ev with
      | app hf ha hr =>
        cases hf
        have he := Tree.Expr.Ev.det ha harg
        subst he
        exact hr
  · intro h
    have h2 : Tree.Eval (Tree.Expr.lam (Tree.Expr.ext gfbE0 q) r14TilingBody) r14TilingW r :=
      Tree.Expr.lam_spec (Tree.Expr.Ev.app (Tree.Expr.Ev.const r14TilingCoreT) harg h)
    exact Tree.Eval.s h1 (Tree.Eval.k r14TilingW q) h2

theorem r14TilingSearch_eval (G d kN z : Tree) :
    Tree.Eval r14TilingSearchT (r14TilingQuery G d kN z)
      (gtBool (r14TilingSearchB r14TilingSearchT G d kN z)) :=
  (r14TilingFixed _ _).2 (r14TilingCore_eval r14TilingSearchT G d kN z)

/-- Exact answers from actual compiled size-based bounded enumeration. -/
theorem r14TilingSearchT_spec (G d kN B x : Tree) :
    Tree.Eval r14TilingSearchT (r14TilingQuery G d kN (.fork B x)) Tree.tt ↔
      r14TilingPrv r14TilingSearchT G d (gpwVal kN) B x := by
  constructor
  · intro h
    have he := Tree.Eval.det h (r14TilingSearch_eval G d kN (.fork B x))
    apply (r14TilingSearchB_iff _ _ _ _ _ _).1
    cases hb : r14TilingSearchB r14TilingSearchT G d kN (.fork B x)
    · rw [hb] at he; cases he
    · rfl
  · intro h
    have he := r14TilingSearch_eval G d kN (.fork B x)
    rw [(r14TilingSearchB_iff _ _ _ _ _ _).2 h] at he
    exact he

theorem r14TilingSearchT_ff (G d kN B x : Tree) :
    Tree.Eval r14TilingSearchT (r14TilingQuery G d kN (.fork B x)) Tree.ff ↔
      ¬ r14TilingPrv r14TilingSearchT G d (gpwVal kN) B x := by
  constructor
  · intro hf hp
    have he := Tree.Eval.det hf ((r14TilingSearchT_spec _ _ _ _ _).2 hp)
    cases he
  · intro hn
    have he := r14TilingSearch_eval G d kN (.fork B x)
    cases hb : r14TilingSearchB r14TilingSearchT G d kN (.fork B x)
    · simpa only [hb,gtBool,Tree.ff] using he
    · exact False.elim (hn ((r14TilingSearchB_iff _ _ _ _ _ _).1 hb))

/-- All-input totality of the new search, including malformed outer framing. -/
def r14TilingSearchOut : Tree → Tree
  | .fork G (.fork d (.fork kN z)) =>
    gtBool (r14TilingSearchB r14TilingSearchT G d kN z)
  | _ => Tree.ff

theorem r14TilingSearch_all (q : Tree) :
    Tree.Eval r14TilingSearchT q (r14TilingSearchOut q) := by
  rcases q with _ | _ | ⟨G,_ | _ | ⟨d,_ | _ | ⟨kN,z⟩⟩⟩
  all_goals first
    | exact r14TilingSearch_eval _ _ _ _
    | (apply (r14TilingFixed _ _).2
       apply ((Tree.fxCompile_exact r14TilingProg r14TilingProg_wf
         (f := 33) (body := r14TilingSearchF) rfl).2 _ _).1
       unfold r14TilingSearchF r14TilingSearchOut
       repeat gpw_nav)

theorem r14TilingSearch_total (q : Tree) :
    Tree.Eval r14TilingSearchT q Tree.tt ∨ Tree.Eval r14TilingSearchT q Tree.ff := by
  have h := r14TilingSearch_all q
  rcases q with _ | _ | ⟨G,_ | _ | ⟨d,_ | _ | ⟨kN,z⟩⟩⟩
  all_goals first
    | exact Or.inr h
    | (cases hb : r14TilingSearchB r14TilingSearchT G d kN z
       · exact Or.inr (by simpa only [r14TilingSearchOut,hb,gtBool,Tree.ff] using h)
       · exact Or.inl (by simpa only [r14TilingSearchOut,hb,gtBool,Tree.tt] using h))

/-- The final closed agent actually invokes the new search. -/
def r14TilingAg (G d kN : Tree) : Tree := r14TilingAgOf r14TilingSearchT G d kN

theorem r14TilingAg_acc {G d kN B x r : Tree}
    (hp : r14TilingPrv r14TilingSearchT G d (gpwVal kN) B x)
    (hr : Tree.Eval B x r) : Tree.Eval (r14TilingAg G d kN) (.fork B x) r :=
  r14TilingAgOf_of ((r14TilingSearchT_spec _ _ _ _ _).2 hp)
    (gtiSel_tt d).eval (gtiI_run B).eval hr

theorem r14TilingAg_ref {G d kN B x : Tree}
    (hp : ¬ r14TilingPrv r14TilingSearchT G d (gpwVal kN) B x) :
    Tree.Eval (r14TilingAg G d kN) (.fork B x) d :=
  r14TilingAgOf_of ((r14TilingSearchT_ff _ _ _ _ _).2 hp)
    (gtiSel_ff d).eval (Tree.Eval.k _ _) (Tree.Eval.k _ _)

/-- Exact operational behavior on the proposed successor/input pair. -/
theorem r14TilingAg_eval_iff (G d kN B x r : Tree) :
    Tree.Eval (r14TilingAg G d kN) (.fork B x) r ↔
      (r14TilingPrv r14TilingSearchT G d (gpwVal kN) B x ∧ Tree.Eval B x r) ∨
      (¬ r14TilingPrv r14TilingSearchT G d (gpwVal kN) B x ∧ r=d) := by
  classical
  constructor
  · intro h
    obtain ⟨b,T,sel,hs,ht,hb,hr⟩ := r14TilingAgOf_inv h
    by_cases hp : r14TilingPrv r14TilingSearchT G d (gpwVal kN) B x
    · have he := Tree.Eval.det hs ((r14TilingSearchT_spec _ _ _ _ _).2 hp)
      subst he
      have he := Tree.Eval.det ht (gtiSel_tt d).eval
      subst he
      have he := Tree.Eval.det hb (gtiI_run B).eval
      subst he
      exact Or.inl ⟨hp,hr⟩
    · have he := Tree.Eval.det hs ((r14TilingSearchT_ff _ _ _ _ _).2 hp)
      subst he
      have he := Tree.Eval.det ht (gtiSel_ff d).eval
      subst he
      have he := Tree.Eval.det hb (Tree.Eval.k (.fork .leaf d) B)
      subst he
      exact Or.inr ⟨hp,Tree.Eval.det hr (Tree.Eval.k d x)⟩
  · rintro (⟨hp,hr⟩ | ⟨hp,rfl⟩)
    · exact r14TilingAg_acc hp hr
    · exact r14TilingAg_ref hp

/-- Acceptance/safety induction constructs the actual predecessor search at
its own derived budget. Neither licensing nor safe intermediate states are
hypotheses of this theorem. -/
theorem r14TilingStep_sound (d t : Tree) : ∀ jN G B x,
    r14TilingChk r14TilingSearchT d t = r14TilingState jN G B x →
      ∃ r, Tree.Eval B x r ∧ Tree.Eval G r Tree.tt := by
  induction t with
  | leaf => intro jN G B x h; cases h
  | stem t ih =>
    intro jN G B x h
    rcases r14TilingChk_shape r14TilingSearchT d t with he | ⟨iN,H,A,y,he⟩
    · simp [r14TilingChk,he,r14TilingNext,r14TilingState] at h
    · obtain ⟨r,hr,hg⟩ := ih _ _ _ _ he
      have hgrade := r14TilingChk_grade r14TilingSearchT d t _ _ _ _ he
      have hp : r14TilingPrv r14TilingSearchT H d (gpwVal iN) A y :=
        ⟨t,iN,he,by omega⟩
      have ha := r14TilingAg_acc hp hr
      simp only [r14TilingChk,he,r14TilingNext,r14TilingState,Tree.stem.injEq,
        Tree.fork.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact ⟨r,ha,hg⟩
  | fork a b ia ib =>
    intro jN G B x h
    rcases b with _ | _ | ⟨A,_ | _ | ⟨y,p⟩⟩
    all_goals first
      | cases h
      | (by_cases hs : r14TilingSeedB a A y p = true
         · simp only [r14TilingChk,r14TilingSeedOut,hs,ite_true,r14TilingState,
             Tree.stem.injEq,Tree.fork.injEq] at h
           obtain ⟨rfl,rfl,rfl,rfl⟩ := h
           exact r14TilingSeed_sound hs
         · simp [r14TilingChk,r14TilingSeedOut,hs,r14TilingState] at h)

theorem r14TilingPrv_sound {G d B x : Tree} {K : Nat}
    (h : r14TilingPrv r14TilingSearchT G d K B x) :
    ∃ r, Tree.Eval B x r ∧ Tree.Eval G r Tree.tt := by
  obtain ⟨t,jN,ht,hk⟩ := h
  exact r14TilingStep_sound d t _ _ _ _ ht

/-- Every actual answer on a child call is safe, with a proved safe default. -/
theorem r14TilingAg_safe {G d kN B x r : Tree} (hd : Tree.Eval G d Tree.tt)
    (h : Tree.Eval (r14TilingAg G d kN) (.fork B x) r) : Tree.Eval G r Tree.tt := by
  rcases (r14TilingAg_eval_iff _ _ _ _ _ _).1 h with ⟨hp,hr⟩ | ⟨_,rfl⟩
  · obtain ⟨v,hv,hg⟩ := r14TilingPrv_sound hp
    have he := Tree.Eval.det hr hv
    subst he
    exact hg
  · exact hd

end Gat
end TreeCalculus

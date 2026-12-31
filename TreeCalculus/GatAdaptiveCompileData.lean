/-
# Exact compilation of observation-only data operations

**`gac14Data_run`** compiles every typed pure data expression into first-order
code, preserving its result with exact explicit weight `gac14DataW`. The
contract holds for every private environment suffix, demonstrating that data
operations cannot read the opponent/self fields stored there.

Not proved here. Effectful probes and the final self-reference wrapper are
handled separately. This module has no evaluator for raw executable trees.
-/
import TreeCalculus.GatAdaptiveCompilePrim

namespace TreeCalculus
namespace Gat

@[simp] theorem gac14OfFn_push {n : Nat} (a : Tree) (s : Fin n → Tree) :
    List.ofFn (gac14Push a s) = a :: List.ofFn s := by
  rw [List.ofFn_succ]
  rfl

def gac14DataFO : {n : Nat} → gac14Data n → Tree.FO
  | _, .lit t => gac14Lit t
  | _, .var i => .var i.val
  | _, .stem d => .stem (gac14DataFO d)
  | _, .fork d e => .fork (gac14DataFO d) (gac14DataFO e)
  | _, .split d z u f => .case (gac14DataFO d) (gac14DataFO z) (gac14DataFO u) (gac14DataFO f)

def gac14DataW : {n : Nat} → gac14Data n → (Fin n → Tree) → Nat
  | _, .lit t, _ => gac14LitW t
  | _, .var i, _ => 14*i.val+17
  | _, .stem d, s => gac14DataW d s + 9
  | _, .fork d e, s => gac14DataW d s + gac14DataW e s + 17
  | _, .split d z u f, s =>
    match gac14DataEval d s with
    | .leaf => gac14DataW d s + gac14DataW z s + 26
    | .stem a => gac14DataW d s + gac14DataW u (gac14Push a s) + 130
    | .fork a b => gac14DataW d s + gac14DataW f (gac14Push b (gac14Push a s)) + 425

/-- Only the first n store fields are accessible, independently of private data. -/
theorem gac14Data_run (P : List Tree.FO) (tail : List Tree) :
    ∀ {n : Nat} (d : gac14Data n) (s : Fin n → Tree),
      ∃ k, Tree.gcRunC P (List.ofFn s ++ tail) (gac14DataFO d) (gac14DataEval d s)
        k (gac14DataW d s) := by
  intro n d
  induction d with
  | lit t => intro s; exact gac14Lit_run P _ t
  | var i =>
    intro s
    refine ⟨_, .var ?_⟩
    rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
    simp [i.isLt,gac14DataEval]
  | stem d ih => intro s; obtain ⟨k,h⟩ := ih s; exact ⟨_,.stem h⟩
  | fork d e ihd ihe =>
    intro s
    obtain ⟨kd,hd⟩ := ihd s
    obtain ⟨ke,he⟩ := ihe s
    exact ⟨_,.fork hd he⟩
  | split d z u f ihd ihz ihu ihf =>
    intro s
    obtain ⟨kd,hr⟩ := ihd s
    cases hd : gac14DataEval d s with
    | leaf =>
      obtain ⟨kz,hz⟩ := ihz s
      rw [hd] at hr
      simpa only [gac14DataFO, gac14DataEval, gac14DataW, hd] using
        (show ∃ k, Tree.gcRunC P (List.ofFn s ++ tail)
          (.case (gac14DataFO d) (gac14DataFO z) (gac14DataFO u) (gac14DataFO f))
          (gac14DataEval z s) k (gac14DataW d s + gac14DataW z s + 26) from ⟨_,.caseLeaf hr hz⟩)
    | stem a =>
      obtain ⟨ku,hu⟩ := ihu (gac14Push a s)
      rw [hd] at hr
      simp only [gac14OfFn_push, List.cons_append] at hu
      simpa only [gac14DataFO, gac14DataEval, gac14DataW, hd] using
        (show ∃ k, Tree.gcRunC P (List.ofFn s ++ tail)
          (.case (gac14DataFO d) (gac14DataFO z) (gac14DataFO u) (gac14DataFO f))
          (gac14DataEval u (gac14Push a s)) k
          (gac14DataW d s + gac14DataW u (gac14Push a s) + 130) from ⟨_,.caseStem hr hu⟩)
    | fork a b =>
      obtain ⟨kf,hf⟩ := ihf (gac14Push b (gac14Push a s))
      rw [hd] at hr
      simp only [gac14OfFn_push, List.cons_append] at hf
      simpa only [gac14DataFO, gac14DataEval, gac14DataW, hd] using
        (show ∃ k, Tree.gcRunC P (List.ofFn s ++ tail)
          (.case (gac14DataFO d) (gac14DataFO z) (gac14DataFO u) (gac14DataFO f))
          (gac14DataEval f (gac14Push b (gac14Push a s))) k
          (gac14DataW d s + gac14DataW f (gac14Push b (gac14Push a s)) + 425)
          from ⟨_,.caseFork hr hf⟩)

end Gat
end TreeCalculus

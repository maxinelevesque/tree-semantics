/-
# Complete accepted-production decomposition for the runtime grammar

**`r14RuntimeGrammar_decomposition`** proves every accepted certificate is
exactly one checked old seed followed by its number of previous-slot nodes.
**`r14RuntimeGrammar_full_upper`** charges that full seed and all nodes in
every accepted stream. Combined with `r14RuntimeChain_capacity`, the bound
is both attained canonically and necessary throughout this grammar.

Not proved here. This grammar has no general backward-index or compressed
iteration production; different graph grammars can have different capacity.
-/
import TreeCalculus.GatRuntimeTilingChain

namespace TreeCalculus
namespace Gat

/-- Every accepted stream has exactly one genuinely old-checked seed. -/
theorem r14RuntimeGrammar_seed (d t : Tree) : ∀ jN G B x,
    r14TilingChk r14TilingSearchT d t = r14TilingState jN G B x →
      ∃ B0 x0 p, r14RuntimeOrigin t = r14TilingSeed G B0 x0 p ∧
        r14TilingSeedB G B0 x0 p = true := by
  induction t with
  | leaf => intro jN G B x h; cases h
  | stem t ih =>
    intro jN G B x h
    rcases r14TilingChk_shape r14TilingSearchT d t with he | ⟨iN,H,A,y,he⟩
    · simp [r14TilingChk,he,r14TilingNext,r14TilingState] at h
    · have ho := ih _ _ _ _ he
      simp only [r14TilingChk,he,r14TilingNext,r14TilingState,
        Tree.stem.injEq,Tree.fork.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact ho
  | fork a b ia ib =>
    intro jN G B x h
    rcases b with _ | _ | ⟨A,_ | _ | ⟨y,p⟩⟩
    all_goals first
      | cases h
      | (by_cases hs : r14TilingSeedB a A y p = true
         · simp only [r14TilingChk,r14TilingSeedOut,hs,ite_true,r14TilingState,
             Tree.stem.injEq,Tree.fork.injEq] at h
           obtain ⟨rfl,rfl,rfl,rfl⟩ := h
           exact ⟨A,y,p,rfl,hs⟩
         · simp [r14TilingChk,r14TilingSeedOut,hs,r14TilingState] at h)

/-- No accepted alternative encoding bypasses a previous-slot node or its full seed. -/
theorem r14RuntimeGrammar_decomposition {d t jN G B x : Tree}
    (hc : r14TilingChk r14TilingSearchT d t = r14TilingState jN G B x) :
    ∃ B0 x0 p, r14TilingSeedB G B0 x0 p = true ∧
      t = r14TilingCert (r14TilingSeed G B0 x0 p) (r14RuntimeDepth t) := by
  obtain ⟨B0,x0,p,ho,hs⟩ := r14RuntimeGrammar_seed d t _ _ _ _ hc
  exact ⟨B0,x0,p,hs,by simpa only [ho] using r14RuntimeDecompose t⟩

/-- Matching full-seed lower bound for every accepted production of this grammar. -/
theorem r14RuntimeGrammar_full_upper {d t jN G B x : Tree} {K : Nat}
    (hc : r14TilingChk r14TilingSearchT d t = r14TilingState jN G B x)
    (hk : t.size≤K) :
    ∃ B0 x0 p, r14TilingSeedB G B0 x0 p = true ∧
      t = r14TilingCert (r14TilingSeed G B0 x0 p) (r14RuntimeDepth t) ∧
      G.size+B0.size+x0.size+p.size+3+r14RuntimeDepth t≤K := by
  obtain ⟨B0,x0,p,hs,he⟩ := r14RuntimeGrammar_decomposition hc
  refine ⟨B0,x0,p,hs,he,?_⟩
  rw [he,r14TilingCert_size,r14TilingSeed_size] at hk
  exact hk

end Gat
end TreeCalculus

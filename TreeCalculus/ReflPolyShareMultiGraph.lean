/-
# Combined-language graph potential and inhabited composed examples

**`rps14MultiTier_MaxPoly`** separates inherited normal/safe subterms from a
program-polynomial family of new constructor roots. **`rps14MultiTier_graph`**
packages those roots into an actual finite acyclic constructor graph.
**`rps14MultiGroupComposed_memo`** instantiates actual execution at a checked
arity-two, multi-component hierarchy with earlier-tier projection composition.

Not proved here. Root identities are mathematical Tree identities. This is
an existence/count theorem for a shared graph, not an efficient implementation
of hashing, equality, allocation, graph construction or serialization. Expanded
Tree.size is not charged as if it were shared graph size.
-/
import TreeCalculus.ReflPolyShareMultiGroupRun

namespace TreeCalculus
namespace Tree

def rps14MultiTierRootPoly (A : rps14MultiGroupModule) (f : Nat) : RptPoly :=
  .add (rps14MultiTierRuntimePoly A) (.c ((rps14MultiGroupCompile A f).size+1))

theorem rps14MultiTier_MaxPoly (A : rps14MultiGroupModule) (hA : rps14MultiGroupCheck A=true)
    (f : Nat) (hf : f<rps14MultiGroupCount A) (ns : List Tree)
    (hlen : ns.length=rps14MultiGroupArity A f) (s : Tree) :
    ∃ F : List Tree, rps14RootCover (rps14MultiGroupValue A f ns s)
      (rps14Subterms (encEnv ns) ++ rps14Subterms s ++ F) ∧
      F.length ≤ (rps14MultiTierRootPoly A f).coef*(rps14MultiMeasure ns+1)^(rps14MultiTierRootPoly A f).deg := by
  obtain ⟨body,hbody,hseg⟩ := rps14MultiTier_segment A hA (rps14MultiGroupProgram A) (fun _ _ => rfl)
    (rps14MultiMeasure ns) f hf ns hlen (fun t ht => rps14MultiMember_size ht) s
  obtain ⟨T,C,hT,hc,hw⟩ := rps14Segment_entry hseg
  have hT' : rps14Trace (rps14MultiGroupCompile A f) (.fork (encEnv ns) s)
      (rps14MultiGroupValue A f ns s) T := by
    simpa only [rps14MultiGroupCompile,fxEntry_eq hbody] using hT
  have hc' : ∀ q ∈ T, q ∈ C := by simpa only [List.nil_append] using hc
  obtain ⟨hr,hroots⟩ := rps14Trace_root_cover hT' hc'
  refine ⟨rps14Subterms (rps14MultiGroupCompile A f) ++ [.fork (encEnv ns) s] ++ rps14ProducedRoots C,?_,?_⟩
  · apply rps14RootCover_mono hr
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hq))
      · rcases List.mem_cons.1 hq with hq | hq
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (by simp only [List.mem_singleton]; exact hq)))
        · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (List.mem_append_right _ hq)
  · have he := RptPoly.ev_le (rps14MultiTierRootPoly A f) (rps14MultiMeasure ns)
    have hleft : (rps14MultiTierRootPoly A f).ev (rps14MultiMeasure ns)=
        rps14MultiTierBudget A (rps14MultiMeasure ns)+18+((rps14MultiGroupCompile A f).size+1) := by
      simp only [rps14MultiTierRootPoly,rps14MultiTierRuntimePoly,RptPoly.ev,rps14MultiTierPoly_ev]
    rw [hleft] at he
    simp only [List.length_append,List.length_singleton,rps14Subterms_length,hroots]
    omega

theorem rps14MultiTier_graph (A : rps14MultiGroupModule) (hA : rps14MultiGroupCheck A=true)
    (f : Nat) (hf : f<rps14MultiGroupCount A) (ns : List Tree)
    (hlen : ns.length=rps14MultiGroupArity A f) (s : Tree) :
    ∃ G : rps14FiniteRootGraph (encEnv ns) s (rps14MultiGroupValue A f ns s),
      G.nodes.length ≤ (rps14MultiTierRootPoly A f).coef*(rps14MultiMeasure ns+1)^(rps14MultiTierRootPoly A f).deg := by
  obtain ⟨F,hcover,hF⟩ := rps14MultiTier_MaxPoly A hA f hf ns hlen s
  exact ⟨rps14OutputGraph _ _ _,Nat.le_trans (rps14OutputGraph_bound hcover) hF⟩

/-- Both coordinate changes occur in the independent equation of component0;
component1 is demanded at the second, different complete normal tuple. -/
theorem rps14MultiGroupPair_step (L : Nat → List Tree → Tree → Tree) (x y s : Tree) :
    rps14MultiGroupResult rps14MultiGroupPair L [.stem x,.stem y] s
      (.fork (.coordinate 0 0 .safe) (.coordinate 1 1 .safe))=
      .fork ((rps14MultiGroupValues rps14MultiGroupPair L [x,.stem y] s)[0]?.getD .leaf)
        ((rps14MultiGroupValues rps14MultiGroupPair L [.stem x,y] s)[1]?.getD .leaf) := rfl

/-- The exact final combined compiler emits two independent normal inspections
and both literal component calls, rather than renaming a packed old root. -/
theorem rps14MultiGroupPair_code :
    rps14MultiGroupExprFO 0 1 0 (.fork (.coordinate 0 0 .safe) (.coordinate 1 1 .safe))=
    .fork
      (.case (rps14MultiNthFO 0 (.var 1)) (.var 0)
        (rps14MultiGroupCallFO 0 0 2 1 0)
        (.fork (rps14MultiGroupCallFO 0 0 3 2 1) (rps14MultiGroupCallFO 0 0 3 2 0)))
      (.case (rps14MultiNthFO 1 (.var 1)) (.var 0)
        (rps14MultiGroupCallFO 1 1 2 1 0)
        (.fork (rps14MultiGroupCallFO 1 1 3 2 1) (rps14MultiGroupCallFO 1 1 3 2 0))) := rfl

/-- Actual accepted earlier-tier composition on arbitrary normal and safe data.
The earlier normal projection [1,0] is checked against the callee arity2. -/
theorem rps14MultiGroupComposed_memo (x y s : Tree) {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M (rps14MultiGroupCompile rps14MultiGroupComposed 2) (.fork (encEnv [x,y]) s)
      (rps14MultiGroupValue rps14MultiGroupComposed 2 [x,y] s) k M') ∧
    ∀ r k M', EvalMS .app M (rps14MultiGroupCompile rps14MultiGroupComposed 2) (.fork (encEnv [x,y]) s) r k M' →
      r=rps14MultiGroupValue rps14MultiGroupComposed 2 [x,y] s ∧
      k ≤ (rps14MultiTierRuntimePoly rps14MultiGroupComposed).coef*(x.size+y.size+1)^
        (rps14MultiTierRuntimePoly rps14MultiGroupComposed).deg := by
  simpa only [rps14MultiMeasure,Nat.add_zero] using rps14MultiTier_memo_poly
    rps14MultiGroupComposed rps14MultiGroupComposed_checked 2 (by decide +kernel) [x,y] rfl s hM

end Tree
end TreeCalculus

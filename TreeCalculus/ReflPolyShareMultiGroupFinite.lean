/-
# Weighted finite families for simultaneous multi-coordinate activations

**`rps14MultiGroupFinite_cover`** generalizes the checked C1 residual-union
argument to varying component heads and syntax-dependent residual weights.
**`rps14MultiGroupTuple_bound`** bounds coordinate tuples by `(N+1)^a` when
each original coordinate has size at most N. **`rps14MultiGroupProject_bound`**
retains this same N even when checked projection vectors duplicate roots.

Not proved here. The weighted local trace premise is infrastructure here;
it must be derived by the compiler and discharged by the group/module proof.
These finite families do not imply efficient concrete key lookup or allocation.
-/
import TreeCalculus.ReflPolyShareMultiGroupSyntax

namespace TreeCalculus
namespace Tree

def rps14MultiGroupNormalBound (ns : List Tree) (N : Nat) : Prop := ∀ t ∈ ns, t.size ≤ N

theorem rps14MultiGroupSubterm_size {t root : Tree} (h : t ∈ rps14Subterms root) : t.size ≤ root.size := by
  induction root with
  | leaf => have he : t=.leaf := List.mem_singleton.1 h; subst t; exact Nat.le_refl _
  | stem u ih =>
    rcases List.mem_cons.1 h with h | h
    · subst t; exact Nat.le_refl _
    · have ht := ih h; simp only [Tree.size]; omega
  | fork u v ihu ihv =>
    rcases List.mem_cons.1 h with h | h
    · subst t; exact Nat.le_refl _
    · rcases List.mem_append.1 h with h | h
      · have ht := ihu h; simp only [Tree.size]; omega
      · have ht := ihv h; simp only [Tree.size]; omega

theorem rps14MultiGroupSubtuple_bound {ns roots : List Tree} {N : Nat}
    (h : rps14MultiSubtuple ns roots) (hN : rps14MultiGroupNormalBound roots N) :
    rps14MultiGroupNormalBound ns N := by
  induction h with
  | nil => intro t ht; cases ht
  | @cons t root ts roots ht hs ih =>
    intro u hu
    rcases List.mem_cons.1 hu with hu | hu
    · subst u
      exact Nat.le_trans (rps14MultiGroupSubterm_size ht) (hN root (by simp))
    · exact ih (fun q hq => hN q (List.mem_cons.2 (Or.inr hq))) u hu

theorem rps14MultiGroupReplace_bound {ns : List Tree} {N i : Nat} {t u : Tree}
    (hN : rps14MultiGroupNormalBound ns N) (hi : ns[i]?=some t) (hu : u ∈ rps14MultiChildren t) :
    rps14MultiGroupNormalBound (rps14MultiReplace ns i u) N :=
  rps14MultiGroupSubtuple_bound (rps14MultiSubtuple_replace (rps14MultiSubtuple_self ns) hi hu) hN

theorem rps14MultiGroupProject_bound {ns : List Tree} {π : List Nat} {N : Nat}
    (hN : rps14MultiGroupNormalBound ns N) (hπ : ∀ i ∈ π, i<ns.length) :
    rps14MultiGroupNormalBound (rps14MultiGroupProject ns π) N := by
  intro t ht
  obtain ⟨i,hi,he⟩ := List.mem_map.1 ht
  let u := ns[i]'(hπ i hi)
  have hget : ns[i]?=some u := List.getElem?_eq_getElem (hπ i hi)
  have he' : u=t := by simpa only [hget,Option.getD_some] using he
  rw [← he']
  exact hN u (List.mem_of_getElem? hget)

theorem rps14MultiGroupTuple_bound (ns : List Tree) (N : Nat)
    (hN : rps14MultiGroupNormalBound ns N) :
    (rps14MultiTupleFamily ns).length ≤ (N+1)^ns.length := by
  apply Nat.le_trans (rps14MultiProduct_bound (ns.map rps14Subterms) (N+1) ?_)
    (by simp only [List.length_map]; exact Nat.le_refl _)
  intro roots hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.1 hr
  rw [rps14Subterms_length]
  have hh := hN t ht
  omega

/-- Weighted residual concatenation; no local source-cost annotation exists. -/
theorem rps14MultiGroupFlatMap_weight {α β : Type} (ds : List α) (R : α → List β) (w : α → Nat)
    (h : ∀ q ∈ ds, (R q).length ≤ w q) : (ds.flatMap R).length ≤ (ds.map w).sum := by
  induction ds with
  | nil => simp
  | cons q ds ih =>
    have hq := h q (by simp)
    have hs := ih (fun r hr => h r (List.mem_cons.2 (Or.inr hr)))
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    omega

/-- Varying component bodies are covered in the same full enclosing table.
A tuple contributes each component's local residual weight only once. -/
theorem rps14MultiGroupFinite_cover {α : Type} [DecidableEq α] (ds : List α) (μ : α → Nat)
    (a arg val : α → Tree) (T : α → List (Tree × Tree)) (w : α → Nat)
    (ht : ∀ q ∈ ds, rps14Trace (a q) (arg q) (val q) (T q))
    (hlocal : ∀ q ∈ ds, rps14Segment (a q) (arg q) (val q)
      ((ds.filter (fun r => decide (μ r<μ q))).flatMap T) (w q)) :
    ∃ C : List (Tree × Tree), C.length ≤ (ds.map w).sum ∧ ∀ q ∈ ds, ∀ k ∈ T q, k ∈ C := by
  classical
  have hR : ∀ q ∈ ds, ∃ R : List (Tree × Tree),
      (∀ k ∈ T q, k ∈ ((ds.filter (fun r => decide (μ r<μ q))).flatMap T)++R) ∧ R.length ≤ w q := by
    intro q hq
    obtain ⟨L,R,hL,hcov,hw⟩ := hlocal q hq
    have he : L=T q := (rps14MultiTrace_unique hL (ht q hq)).2
    subst L
    exact ⟨R,hcov,hw⟩
  let R : α → List (Tree × Tree) := fun q => if h : q ∈ ds then Classical.choose (hR q h) else []
  have hRs (q : α) (hq : q ∈ ds) :
      (∀ k ∈ T q, k ∈ ((ds.filter (fun r => decide (μ r<μ q))).flatMap T)++R q) ∧ (R q).length ≤ w q := by
    simpa only [R,dite_eq_left hq] using Classical.choose_spec (hR q hq)
  let C := ds.flatMap R
  refine ⟨C,rps14MultiGroupFlatMap_weight ds R w (fun q hq => (hRs q hq).2),?_⟩
  have hcover : ∀ m q, μ q=m → q ∈ ds → ∀ k ∈ T q, k ∈ C := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro q he hq k hk
      rcases List.mem_append.1 ((hRs q hq).1 k hk) with hk | hk
      · obtain ⟨r,hr,hkr⟩ := List.mem_flatMap.1 hk
        have hmem : r ∈ ds := (List.mem_filter.1 hr).1
        have hlt : μ r<m := by have hh : μ r<μ q := of_decide_eq_true (List.mem_filter.1 hr).2; omega
        exact ih (μ r) hlt r rfl hmem k hkr
      · exact List.mem_flatMap.2 ⟨q,hq,hk⟩
  exact fun q hq => hcover (μ q) q rfl hq

def rps14MultiGroupStates (es : List rps14MultiGroupExpr) (roots : List Tree) :
    List (rps14MultiGroupExpr × List Tree) :=
  es.flatMap (fun e => (rps14MultiTupleFamily roots).map (fun ns => (e,ns)))

theorem rps14MultiGroupStates_mem {es : List rps14MultiGroupExpr} {roots ns : List Tree}
    {e : rps14MultiGroupExpr} :
    (e,ns) ∈ rps14MultiGroupStates es roots ↔ e ∈ es ∧ ns ∈ rps14MultiTupleFamily roots := by
  constructor
  · intro h
    obtain ⟨e',he',hns⟩ := List.mem_flatMap.1 h
    obtain ⟨qs,hqs,heq⟩ := List.mem_map.1 hns
    cases heq
    exact ⟨he',hqs⟩
  · intro h
    exact List.mem_flatMap.2 ⟨e,h.1,List.mem_map.2 ⟨ns,h.2,rfl⟩⟩

theorem rps14MultiGroupConst_sum {α : Type} (ds : List α) (b : Nat) :
    (ds.map (fun _ => b)).sum=b*ds.length := by
  induction ds <;> simp_all [Nat.mul_add,Nat.mul_one,Nat.add_comm]

theorem rps14MultiGroupStates_weight (es : List rps14MultiGroupExpr) (roots : List Tree)
    (w : rps14MultiGroupExpr → Nat) :
    ((rps14MultiGroupStates es roots).map (fun q => w q.1)).sum=
      (es.map w).sum*(rps14MultiTupleFamily roots).length := by
  induction es with
  | nil => simp only [rps14MultiGroupStates,List.flatMap_nil,List.map_nil,List.sum_nil,Nat.zero_mul]
  | cons e es ih =>
    simp only [rps14MultiGroupStates,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    change (((rps14MultiTupleFamily roots).map (fun ns => (e,ns))).map (fun q => w q.1)).sum+
      ((rps14MultiGroupStates es roots).map (fun q => w q.1)).sum=
      (w e+(es.map w).sum)*(rps14MultiTupleFamily roots).length
    rw [List.map_map]
    change ((rps14MultiTupleFamily roots).map (fun _ : List Tree => w e)).sum+
      ((rps14MultiGroupStates es roots).map (fun q => w q.1)).sum=
      (w e+(es.map w).sum)*(rps14MultiTupleFamily roots).length
    rw [rps14MultiGroupConst_sum,ih,Nat.add_mul]

end Tree
end TreeCalculus

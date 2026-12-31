/-
# Exact-size strata without height enumeration

The generator recurses on the requested node count. Forks are generated
only from positive splits of `n-1`; stems come from size `n-1`. No height
list is generated or filtered. List order is fixed by descending first-child
size. The numeric cardinality recurrences count the generated entries.

* **`gsc14Sized_mem`**: `t ∈ gsc14Sized n ↔ t.size=n`.
* **`gsc14SizedAll_mem`**: the cumulative list contains exactly size≤k.
* **`gsc14Sized_answer`**: the direct enumeration gives the original search
  answer at the same proof budget.

Not proved here. These Lean-list facts alone are not compilation or running
time theorems; the corresponding first-order generator is separate.
-/
import TreeCalculus.GatSearchClosedBase

namespace TreeCalculus
namespace Gat

mutual
def gsc14Sized : Nat → List Tree
  | 0 => []
  | 1 => [.leaf]
  | n+2 => (gsc14Sized (n+1)).map Tree.stem ++ gsc14Split n 0
termination_by n => (n,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by omega)

def gsc14Split : Nat → Nat → List Tree
  | 0, _ => []
  | i+1, j =>
    (gsc14Sized (i+1)).flatMap (fun a => (gsc14Sized (j+1)).map (fun b => Tree.fork a b)) ++
      gsc14Split i (j+1)
termination_by i j => (i+j+1,i+1)
decreasing_by
  all_goals simp only [Nat.succ_eq_add_one,Nat.add_left_comm,Nat.add_comm]
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)
end

mutual
theorem gsc14Sized_mem : ∀ (n : Nat) (t : Tree), t ∈ gsc14Sized n ↔ t.size=n
  | 0, t => by
    have hp := gsc14Size_pos t
    simp only [gsc14Sized, List.not_mem_nil, false_iff]
    omega
  | 1, t => by
    simp only [gsc14Sized, List.mem_singleton]
    constructor
    · intro h; subst t; rfl
    · intro h
      cases t with
      | leaf => rfl
      | stem u => have hp := gsc14Size_pos u; simp only [Tree.size] at h; omega
      | fork a b => have hp := gsc14Size_pos a; have hq := gsc14Size_pos b; simp only [Tree.size] at h; omega
  | n+2, t => by
    simp only [gsc14Sized, List.mem_append, List.mem_map, gsc14Split_mem n 0 t]
    constructor
    · rintro (⟨a,ha,rfl⟩ | ⟨a,b,rfl,ha,hab⟩)
      · have h := (gsc14Sized_mem (n+1) a).1 ha
        simp only [Tree.size]
        omega
      · simp only [Tree.size]
        omega
    · intro ht
      cases t with
      | leaf => simp only [Tree.size] at ht; omega
      | stem a =>
        left
        refine ⟨a, (gsc14Sized_mem (n+1) a).2 ?_, rfl⟩
        simp only [Tree.size] at ht
        omega
      | fork a b =>
        right
        have hp := gsc14Size_pos b
        simp only [Tree.size] at ht
        exact ⟨a,b,rfl,by omega,by omega⟩
termination_by n t => (n,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by omega)

theorem gsc14Split_mem : ∀ (i j : Nat) (t : Tree),
    t ∈ gsc14Split i j ↔ ∃ a b, t=Tree.fork a b ∧ a.size≤i ∧ a.size+b.size=i+j+1
  | 0, j, t => by
    simp only [gsc14Split, List.not_mem_nil, false_iff]
    rintro ⟨a,b,_,ha,_⟩
    have hp := gsc14Size_pos a
    omega
  | i+1, j, t => by
    simp only [gsc14Split, List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (⟨a,ha,b,hb,rfl⟩ | h)
      · have h1 := (gsc14Sized_mem (i+1) a).1 ha
        have h2 := (gsc14Sized_mem (j+1) b).1 hb
        exact ⟨a,b,rfl,by omega,by omega⟩
      · obtain ⟨a,b,ht,ha,hab⟩ := (gsc14Split_mem i (j+1) t).1 h
        exact ⟨a,b,ht,by omega,by omega⟩
    · rintro ⟨a,b,rfl,ha,hab⟩
      by_cases he : a.size=i+1
      · left
        exact ⟨a,(gsc14Sized_mem (i+1) a).2 he,b,
          (gsc14Sized_mem (j+1) b).2 (by omega),rfl⟩
      · right
        exact (gsc14Split_mem i (j+1) (Tree.fork a b)).2 ⟨a,b,rfl,by omega,by omega⟩
termination_by i j t => (i+j+1,i+1)
decreasing_by
  all_goals simp only [Nat.succ_eq_add_one,Nat.add_left_comm,Nat.add_comm]
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)
end

def gsc14SizedAll : Nat → List Tree
  | 0 => []
  | k+1 => gsc14Sized (k+1) ++ gsc14SizedAll k

theorem gsc14SizedAll_mem : ∀ (k : Nat) (t : Tree), t ∈ gsc14SizedAll k ↔ t.size≤k
  | 0, t => by
    have hp := gsc14Size_pos t
    simp only [gsc14SizedAll, List.not_mem_nil, false_iff]
    omega
  | k+1, t => by
    simp only [gsc14SizedAll, List.mem_append, gsc14Sized_mem, gsc14SizedAll_mem]
    omega

theorem gsc14Sized_answer (Ax : Tree) (k : Nat) (s : Tree) :
    (gsc14SizedAll k).any (gpwAccept Ax k s) = gpwSearch Ax k s := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨t,ht,ha⟩ := List.any_eq_true.1 h
    exact List.any_eq_true.2 ⟨t,gpwAll_complete k t ((gsc14SizedAll_mem k t).1 ht),ha⟩
  · intro h
    obtain ⟨t,c,ht,hc⟩ := gpwSearch_iff.1 h
    refine List.any_eq_true.2 ⟨t,(gsc14SizedAll_mem k t).2 ?_,?_⟩
    · have hs := gpwR_size ht rfl
      omega
    · simp [gpwAccept,gpwChk_of_R ht,hc]

mutual
def gsc14SizedCount : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => gsc14SizedCount (n+1)+gsc14SplitCount n 0
termination_by n => (n,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by omega)

def gsc14SplitCount : Nat → Nat → Nat
  | 0, _ => 0
  | i+1,j => gsc14SizedCount (i+1)*gsc14SizedCount (j+1)+gsc14SplitCount i (j+1)
termination_by i j => (i+j+1,i+1)
decreasing_by
  all_goals simp only [Nat.succ_eq_add_one,Nat.add_left_comm,Nat.add_comm]
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)
end

mutual
theorem gsc14Sized_length : ∀ n, (gsc14Sized n).length=gsc14SizedCount n
  | 0 => by simp only [gsc14Sized,gsc14SizedCount,List.length_nil]
  | 1 => by simp only [gsc14Sized,gsc14SizedCount,List.length_singleton]
  | n+2 => by simp only [gsc14Sized,gsc14SizedCount,List.length_append,List.length_map,
      gsc14Sized_length (n+1),gsc14Split_length n 0]
termination_by n => (n,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by omega)

theorem gsc14Split_length : ∀ i j, (gsc14Split i j).length=gsc14SplitCount i j
  | 0,_ => by simp only [gsc14Split,gsc14SplitCount,List.length_nil]
  | i+1,j => by simp only [gsc14Split,gsc14SplitCount,List.length_append,gsuPairs_length,
      gsc14Sized_length (i+1),gsc14Sized_length (j+1),gsc14Split_length i (j+1)]
termination_by i j => (i+j+1,i+1)
decreasing_by
  all_goals simp only [Nat.succ_eq_add_one,Nat.add_left_comm,Nat.add_comm]
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)
end

def gsc14AllCount : Nat → Nat
  | 0 => 0
  | k+1 => gsc14SizedCount (k+1)+gsc14AllCount k

theorem gsc14All_length (k : Nat) : (gsc14SizedAll k).length=gsc14AllCount k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gsc14SizedAll,gsc14AllCount,List.length_append,gsc14Sized_length,ih]

end Gat
end TreeCalculus

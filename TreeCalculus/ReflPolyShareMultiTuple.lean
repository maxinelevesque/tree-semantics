/-
# Arbitrary-arity immutable coordinate families

**`rps14MultiTupleFamily_bound`**: original coordinates ns generate at most
`(rps14MultiMeasure ns+1)^ns.length` complete normal tuples. Every coordinate
is drawn from its corresponding original subtree family, not from subtrees
of one packed tuple. **`rps14MultiSubtuple_replace`**: replacing one certified
coordinate by a direct child stays inside this family and decreases the sum
measure strictly, while every other coordinate remains unchanged.

Not proved here. This is the arbitrary-arity activation-family foundation.
Compiled local trace coverage and whole-program memo execution are separate
obligations in MultiCompiler, MultiTrace and MultiExecution. This family
theorem alone is not a compiled runtime theorem or an efficient heap model.
-/
import TreeCalculus.ReflPolyShareMultiFinite

namespace TreeCalculus
namespace Tree

def rps14MultiMeasure : List Tree → Nat
  | [] => 0
  | t::ts => t.size+rps14MultiMeasure ts

/-- Fixed-coordinate replacement preserves the remainder literally. -/
def rps14MultiReplace : List Tree → Nat → Tree → List Tree
  | [],_,_ => []
  | _::ts,0,u => u::ts
  | t::ts,i+1,u => t::rps14MultiReplace ts i u

theorem rps14MultiReplace_length (ns : List Tree) (i : Nat) (u : Tree) :
    (rps14MultiReplace ns i u).length=ns.length := by
  induction ns generalizing i with
  | nil => rfl
  | cons t ts ih => cases i <;> simp only [rps14MultiReplace,List.length_cons,ih]

theorem rps14MultiReplace_measure {ns : List Tree} {i : Nat} {t u : Tree}
    (h : ns[i]?=some t) :
    rps14MultiMeasure (rps14MultiReplace ns i u)+t.size=rps14MultiMeasure ns+u.size := by
  induction ns generalizing i with
  | nil => cases h
  | cons v vs ih =>
    cases i with
    | zero =>
      have he : v=t := by simpa using h
      subst v
      simp only [rps14MultiReplace,rps14MultiMeasure]
      omega
    | succ i =>
      have ht : vs[i]?=some t := by simpa using h
      have hm := ih ht
      simp only [rps14MultiReplace,rps14MultiMeasure]
      omega

theorem rps14MultiReplace_decreases {ns : List Tree} {i : Nat} {t u : Tree}
    (h : ns[i]?=some t) (hc : u ∈ rps14MultiChildren t) :
    rps14MultiMeasure (rps14MultiReplace ns i u)<rps14MultiMeasure ns := by
  have hm := rps14MultiReplace_measure (u := u) h
  have hs := rps14MultiChild_size hc
  omega

/-- Coordinate-wise membership in the original independent root families. -/
inductive rps14MultiSubtuple : List Tree → List Tree → Prop where
  | nil : rps14MultiSubtuple [] []
  | cons {t root ts roots} : t ∈ rps14Subterms root → rps14MultiSubtuple ts roots →
      rps14MultiSubtuple (t::ts) (root::roots)

theorem rps14MultiSubtuple_self (ns : List Tree) : rps14MultiSubtuple ns ns := by
  induction ns with
  | nil => exact .nil
  | cons t ts ih => exact .cons (rps14Subterms_self t) ih

theorem rps14MultiSubtuple_length {ns roots : List Tree} (h : rps14MultiSubtuple ns roots) :
    ns.length=roots.length := by induction h <;> simp_all

/-- Coordinate replacement stays in the corresponding original subtree
family, even though the rebuilt whole tuple need not be an original subterm. -/
theorem rps14MultiSubtuple_replace {ns roots : List Tree} (h : rps14MultiSubtuple ns roots)
    {i : Nat} {t u : Tree} (hi : ns[i]?=some t) (hc : u ∈ rps14MultiChildren t) :
    rps14MultiSubtuple (rps14MultiReplace ns i u) roots := by
  induction h generalizing i with
  | nil => cases hi
  | @cons v root vs roots hv hs ih =>
    cases i with
    | zero =>
      have he : v=t := by simpa using hi
      subst v
      exact .cons (rps14Subterms_closed hv (rps14MultiChild_edge hc)) hs
    | succ i =>
      exact .cons hv (ih (by simpa using hi))

/-- Cartesian product of independent coordinate families. -/
def rps14MultiProduct : List (List Tree) → List (List Tree)
  | [] => [[]]
  | roots::rest => roots.flatMap (fun t => (rps14MultiProduct rest).map (fun ts => t::ts))

def rps14MultiTupleFamily (ns : List Tree) : List (List Tree) :=
  rps14MultiProduct (ns.map rps14Subterms)

theorem rps14MultiTupleFamily_mem {ns roots : List Tree} :
    ns ∈ rps14MultiTupleFamily roots ↔ rps14MultiSubtuple ns roots := by
  induction roots generalizing ns with
  | nil =>
    constructor
    · intro h
      have he : ns=[] := List.mem_singleton.1 h
      subst ns
      exact .nil
    · intro h
      cases h
      exact List.mem_singleton.2 rfl
  | cons root roots ih =>
    constructor
    · intro h
      obtain ⟨t,ht,hts⟩ := List.mem_flatMap.1 h
      obtain ⟨ts,hTail,he⟩ := List.mem_map.1 hts
      subst ns
      exact .cons ht (ih.1 hTail)
    · intro h
      cases h with
      | cons ht hts => exact List.mem_flatMap.2 ⟨_,ht,List.mem_map.2 ⟨_,ih.2 hts,rfl⟩⟩

theorem rps14MultiProduct_length (roots : List Tree) (rest : List (List Tree)) :
    (rps14MultiProduct (roots::rest)).length=roots.length*(rps14MultiProduct rest).length := by
  induction roots with
  | nil => simp only [rps14MultiProduct,List.flatMap_nil,List.length_nil,Nat.zero_mul]
  | cons t ts ih =>
    simp only [rps14MultiProduct,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem rps14MultiProduct_bound (families : List (List Tree)) (H : Nat)
    (h : ∀ roots ∈ families, roots.length ≤ H) :
    (rps14MultiProduct families).length ≤ H^families.length := by
  induction families with
  | nil => simp only [rps14MultiProduct,List.length_singleton,List.length_nil,Nat.pow_zero]; exact Nat.le_refl _
  | cons roots rest ih =>
    have hr := h roots (by simp)
    have ht := ih (fun rs hrs => h rs (List.mem_cons.2 (Or.inr hrs)))
    rw [rps14MultiProduct_length,List.length_cons,Nat.pow_succ,Nat.mul_comm (H^rest.length) H]
    exact Nat.mul_le_mul hr ht

theorem rps14MultiMember_size {t : Tree} {ns : List Tree} (h : t ∈ ns) : t.size ≤ rps14MultiMeasure ns := by
  induction ns with
  | nil => cases h
  | cons u us ih =>
    rcases List.mem_cons.1 h with h | h
    · subst t
      simp only [rps14MultiMeasure]
      omega
    · have ht := ih h
      simp only [rps14MultiMeasure]
      omega

/-- **The fixed-arity H^a activation-family bound.** No safe parameters are
removed from eventual cache keys; this bounds only the normal-tuple choices. -/
theorem rps14MultiTupleFamily_bound (ns : List Tree) :
    (rps14MultiTupleFamily ns).length ≤ (rps14MultiMeasure ns+1)^ns.length := by
  apply Nat.le_trans (rps14MultiProduct_bound (ns.map rps14Subterms) (rps14MultiMeasure ns+1) ?_)
    (by simp only [List.length_map]; exact Nat.le_refl _)
  intro roots hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.1 hr
  rw [rps14Subterms_length]
  have hh := rps14MultiMember_size ht
  omega

end Tree
end TreeCalculus

/-
# Exponential cardinality of direct size strata

A constructor-prefix encoding uses the three tags leaf, stem and fork.
Parsing recovers a tree and the unused suffix, so equal encodings imply
literal tree equality. Exact-size generation has no duplicate trees.

* **`gsc14Sized_card`**: `(gsc14Sized n).length ≤ 3^n`.
* **`gsc14All_card`**: the cumulative direct list has length at most
  `3^(k+1)`.

Not proved here. The bound does not assert optimal constants or tight
asymptotics for the Motzkin numbers.
-/
import TreeCalculus.GatSearchClosedSized

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gsc14Tags : Tree → List Nat
  | .leaf => [0]
  | .stem t => 1::gsc14Tags t
  | .fork a b => 2::(gsc14Tags a++gsc14Tags b)

def gsc14Parse : Nat → List Nat → Option (Tree × List Nat)
  | 0,_ => none
  | _+1,[] => none
  | _+1,0::r => some (.leaf,r)
  | n+1,1::r => do
      let (t,s) ← gsc14Parse n r
      pure (.stem t,s)
  | n+1,2::r => do
      let (a,s) ← gsc14Parse n r
      let (b,u) ← gsc14Parse n s
      pure (.fork a b,u)
  | _+1,(_+3)::_ => none

theorem gsc14Tags_length (t : Tree) : (gsc14Tags t).length=t.size := by
  induction t with
  | leaf => rfl
  | stem t ih => simp only [gsc14Tags,List.length_cons,Tree.size,ih]
  | fork a b ia ib => simp only [gsc14Tags,List.length_cons,List.length_append,Tree.size,ia,ib]

theorem gsc14Parse_tags (t : Tree) : ∀ n r, t.size ≤ n →
    gsc14Parse n (gsc14Tags t++r)=some (t,r) := by
  induction t with
  | leaf =>
    intro n r hn
    cases n with
    | zero => simp only [Tree.size] at hn; omega
    | succ n => rfl
  | stem t ih =>
    intro n r hn
    cases n with
    | zero => simp only [Tree.size] at hn; omega
    | succ n =>
      have h := ih n r (by simp only [Tree.size] at hn; omega)
      simp only [gsc14Tags,List.cons_append,gsc14Parse,h]
      rfl
  | fork a b ia ib =>
    intro n r hn
    cases n with
    | zero => simp only [Tree.size] at hn; omega
    | succ n =>
      have ha := ia n (gsc14Tags b++r) (by simp only [Tree.size] at hn; omega)
      have hb := ib n r (by simp only [Tree.size] at hn; omega)
      simp [gsc14Tags,List.append_assoc,gsc14Parse,ha,hb]

theorem gsc14Tags_injective {a b : Tree} (h : gsc14Tags a=gsc14Tags b) : a=b := by
  have hs : a.size=b.size := by
    have hh := congrArg List.length h
    simpa only [gsc14Tags_length] using hh
  have ha := gsc14Parse_tags a a.size [] (Nat.le_refl _)
  have hb := gsc14Parse_tags b a.size [] (by omega)
  rw [h] at ha
  have he := ha.symm.trans hb
  exact (Prod.mk.inj (Option.some.inj he)).1

theorem gsc14Tags_digits (t : Tree) : ∀ d ∈ gsc14Tags t, d≤2 := by
  induction t with
  | leaf => simp [gsc14Tags]
  | stem t ih =>
    intro d hd
    simp only [gsc14Tags,List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact ih d hd
  | fork a b ia ib =>
    intro d hd
    simp only [gsc14Tags,List.mem_cons,List.mem_append] at hd
    rcases hd with rfl | hd | hd
    · omega
    · exact ia d hd
    · exact ib d hd

def gsc14Words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (gsc14Words n).map (List.cons 0) ++
    (gsc14Words n).map (List.cons 1) ++ (gsc14Words n).map (List.cons 2)

theorem gsc14Words_mem : ∀ n l, l ∈ gsc14Words n ↔ l.length=n ∧ ∀ d∈l,d≤2
  | 0,l => by
    simp only [gsc14Words,List.mem_singleton]
    constructor
    · intro h; subst l; simp
    · rintro ⟨h,_⟩; exact List.length_eq_zero_iff.1 h
  | n+1,l => by
    cases l with
    | nil => simp [gsc14Words]
    | cons d r =>
      simp only [gsc14Words,List.mem_append,List.mem_map,List.cons.injEq]
      constructor
      · intro h
        rcases h with (⟨r',hr',hd,hr⟩ | ⟨r',hr',hd,hr⟩) | ⟨r',hr',hd,hr⟩
        all_goals
          subst r' d
          obtain ⟨hl,hs⟩ := (gsc14Words_mem n r).1 hr'
          exact ⟨by simp only [List.length_cons]; omega,by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · exact hs x hx⟩
      · rintro ⟨hl,hs⟩
        have hr : r ∈ gsc14Words n := (gsc14Words_mem n r).2
          ⟨by simp only [List.length_cons] at hl; omega,by intro x hx; exact hs x (by simp [hx])⟩
        have hd : d≤2 := hs d (by simp)
        have hd' : d=0 ∨ d=1 ∨ d=2 := by omega
        rcases hd' with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨r,hr,rfl,rfl⟩)
        · exact Or.inl (Or.inr ⟨r,hr,rfl,rfl⟩)
        · exact Or.inr ⟨r,hr,rfl,rfl⟩

theorem gsc14Words_length (n : Nat) : (gsc14Words n).length=3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gsc14Words,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem gsc14Map_nodup {α β : Type} (f : α→β) (hf : ∀a b,f a=f b→a=b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun a b hab he => hab (hf a b he)) h

theorem gsc14Cross_nodup (xs ys : List Tree) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun a => ys.map (fun b => Tree.fork a b))).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hn,hx'⟩ := List.nodup_cons.1 hx
    simp only [List.flatMap_cons]
    apply List.nodup_append.2
    refine ⟨gsc14Map_nodup (Tree.fork a) (by intro b c h; exact (Tree.fork.inj h).2) hy, ih hx',?_⟩
    intro u hu v hv huv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.1 hu
    obtain ⟨a',ha',hvv⟩ := List.mem_flatMap.1 hv
    obtain ⟨b',hb',rfl⟩ := List.mem_map.1 hvv
    have he := (Tree.fork.inj huv).1
    rw [←he] at ha'
    exact hn ha'

mutual
theorem gsc14Sized_nodup : ∀ n, (gsc14Sized n).Nodup
  | 0 => by simp only [gsc14Sized,List.nodup_nil]
  | 1 => by simp [gsc14Sized]
  | n+2 => by
    rw [gsc14Sized]
    apply List.nodup_append.2
    refine ⟨gsc14Map_nodup Tree.stem (by intro a b h; exact Tree.stem.inj h) (gsc14Sized_nodup (n+1)),
      gsc14Split_nodup n 0,?_⟩
    intro u hu v hv he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hu
    obtain ⟨b,c,rfl,_,_⟩ := (gsc14Split_mem n 0 v).1 hv
    cases he
termination_by n => (n,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by omega)

theorem gsc14Split_nodup : ∀ i j, (gsc14Split i j).Nodup
  | 0,j => by simp only [gsc14Split,List.nodup_nil]
  | i+1,j => by
    rw [gsc14Split]
    apply List.nodup_append.2
    refine ⟨gsc14Cross_nodup _ _ (gsc14Sized_nodup (i+1)) (gsc14Sized_nodup (j+1)),
      gsc14Split_nodup i (j+1),?_⟩
    intro u hu v hv he
    obtain ⟨a,ha,huu⟩ := List.mem_flatMap.1 hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.1 huu
    obtain ⟨a',b',rfl,ha',_⟩ := (gsc14Split_mem i (j+1) v).1 hv
    have hs := (gsc14Sized_mem (i+1) a).1 ha
    have he' := (Tree.fork.inj he).1
    rw [←he'] at ha'
    omega
termination_by i j => (i+j+1,i+1)
decreasing_by
  all_goals simp only [Nat.succ_eq_add_one,Nat.add_left_comm,Nat.add_comm]
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)
end

theorem gsc14Sized_card (n : Nat) : (gsc14Sized n).length ≤ 3^n := by
  have hn := gsc14Map_nodup gsc14Tags (by intro a b h; exact gsc14Tags_injective h) (gsc14Sized_nodup n)
  have hs : (gsc14Sized n).map gsc14Tags ⊆ gsc14Words n := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := List.mem_map.1 hl
    exact (gsc14Words_mem n (gsc14Tags t)).2
      ⟨by rw [gsc14Tags_length]; exact (gsc14Sized_mem n t).1 ht,gsc14Tags_digits t⟩
  have h := hn.length_le_of_subset hs
  simpa only [List.length_map,gsc14Words_length] using h

theorem gsc14All_card (k : Nat) : (gsc14SizedAll k).length ≤ 3^(k+1) := by
  induction k with
  | zero => simp [gsc14SizedAll]
  | succ k ih =>
    have hs := gsc14Sized_card (k+1)
    simp only [gsc14SizedAll,List.length_append]
    rw [Nat.pow_succ]
    omega

end Gat
end TreeCalculus

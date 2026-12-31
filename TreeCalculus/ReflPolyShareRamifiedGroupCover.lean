/-
# A complete shared cover for a simultaneous group activation

All component traces at a child use one common family. The family is shared
across repeated component slots; each normal occurrence contributes only
the sum of the syntax-derived residuals of its finitely many components.

**`rps14Group_cover`** derives one complete application-pair family covering
all component traces, of length at most GroupBudget*normal.size, assuming
the explicit uniform earlier-tier bound. **`rps14Segments_collect`** unions
the finitely many component residuals without duplicating their shared cover.

Not proved here. The uniform lower-tier activation bound remains an explicit
premise. Its derivation from accepted earlier groups is in RamifiedTiers.
This module does not establish a bound in normal height or normal DAG size,
or a concrete efficient implementation of memo lookup.
-/
import TreeCalculus.ReflPolyShareRamifiedGroupTrace

namespace TreeCalculus
namespace Tree

def rps14Shape : Tree → rps14Phase
  | .leaf => .zero
  | .stem _ => .unary
  | .fork _ _ => .binary

def rps14NormalLeft : Tree → Tree
  | .leaf => .leaf
  | .stem u => u
  | .fork u _ => u

def rps14NormalRight : Tree → Tree
  | .leaf => .leaf
  | .stem u => u
  | .fork _ v => v

def rps14GroupClause : Tree → rps14GroupDef → rps14GroupExpr
  | .leaf, d => d.zero
  | .stem _, d => d.unary
  | .fork _ _, d => d.binary

def rps14GroupChild (ds : List rps14GroupDef) (L : Nat → Tree → Tree → Tree) :
    Tree → Bool → Nat → Tree → Tree
  | .leaf, _, _, _ => .leaf
  | .stem u, side, i, z => if side then .leaf else (rps14GroupValues ds L u z)[i]?.getD .leaf
  | .fork u v, side, i, z => if side then (rps14GroupValues ds L v z)[i]?.getD .leaf
      else (rps14GroupValues ds L u z)[i]?.getD .leaf

def rps14GroupResult (ds : List rps14GroupDef) (L : Nat → Tree → Tree → Tree)
    (n s : Tree) (d : rps14GroupDef) : Tree :=
  rps14GroupExprValue n s (rps14NormalLeft n) (rps14NormalRight n)
    (rps14GroupChild ds L n) L (rps14GroupClause n d)

theorem rps14GroupValues_map (ds : List rps14GroupDef) (L : Nat → Tree → Tree → Tree) (n s : Tree) :
    rps14GroupValues ds L n s = ds.map (rps14GroupResult ds L n s) := by cases n <;> rfl

theorem rps14GroupValue_get {ds : List rps14GroupDef} {L : Nat → Tree → Tree → Tree}
    {n s : Tree} {i : Nat} {d : rps14GroupDef} (hd : ds[i]?=some d) :
    (rps14GroupValues ds L n s)[i]?.getD .leaf = rps14GroupResult ds L n s d := by
  simp only [rps14GroupValues_map,List.getElem?_map,hd,Option.map_some,Option.getD_some]

theorem rps14GroupClause_checked {m base : Nat} {d : rps14GroupDef}
    (h : rps14GroupCheckD m base d=true) (n : Tree) :
    rps14GroupCheckE m base (rps14Shape n) (rps14GroupClause n d)=true := by
  cases n <;> simp only [rps14Shape,rps14GroupClause] <;>
    simp only [rps14GroupCheckD,Bool.and_eq_true] at h <;> simp_all

/-- The actual outer argument and normal-case wrappers are included. -/
theorem rps14GroupBody_segment {P : List FO} {ds : List rps14GroupDef} {L : Nat → Tree → Tree → Tree}
    {base B : Nat} {d : rps14GroupDef} (hd : rps14GroupCheckD ds.length base d=true)
    (n s : Tree) (C : List (Tree × Tree))
    (hR : ∀ side i, rps14Allowed (rps14Shape n) side=true → i<ds.length → ∃ body,
      P[base+i]?=some body ∧
      rps14Segment (comp body) (.fork (fxCompile P)
        (encEnv [.fork (if side then rps14NormalRight n else rps14NormalLeft n) s]))
        (rps14GroupChild ds L n side i s) C 0)
    (hL : ∀ f, f<base → ∀ slot, rps14NormalAllowed (rps14Shape n) slot=true → ∀ z, ∃ body,
      P[f]?=some body ∧
      rps14Segment (comp body) (.fork (fxCompile P)
        (encEnv [.fork (rps14NormalValue n (rps14NormalLeft n) (rps14NormalRight n) slot) z]))
        (L f (rps14NormalValue n (rps14NormalLeft n) (rps14NormalRight n) slot) z) C B) :
    rps14Segment (comp (rps14GroupBody base d)) (.fork (fxCompile P) (encEnv [.fork n s]))
      (rps14GroupResult ds L n s d) C (rps14GroupBodyBudget (base+ds.length) B d) := by
  have hc := rps14GroupClause_checked hd n
  cases n with
  | leaf =>
    have he := rps14GroupExpr_segment hc hR hL
      (env := [s,.leaf,.fork .leaf s]) (ni := 1) (si := 0) (li := 1) (ri := 1) (K := 1)
      rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    have hi := rps14Segment_caseLeaf
      (e1 := rps14GroupExprFO base 2 1 0 0 d.unary) (e2 := rps14GroupExprFO base 3 2 1 0 d.binary)
      (rps14Segment_var P (env := [s,.leaf,.fork .leaf s]) (i := 1) (t := .leaf) rfl C) he
    have ho := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
      (rps14Segment_var P (env := [.fork .leaf s]) (i := 0) (t := .fork .leaf s) rfl C) hi
    exact rps14Segment_mono (by simp only [rps14GroupBodyBudget,rps14GroupClause]; omega) ho
  | stem u =>
    have he := rps14GroupExpr_segment hc hR hL
      (env := [u,s,.stem u,.fork (.stem u) s]) (ni := 2) (si := 1) (li := 0) (ri := 0) (K := 2)
      rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    have hi := rps14Segment_caseStem
      (e0 := rps14GroupExprFO base 1 0 1 1 d.zero) (e2 := rps14GroupExprFO base 3 2 1 0 d.binary)
      (rps14Segment_var P (env := [s,.stem u,.fork (.stem u) s]) (i := 1) (t := .stem u) rfl C) he
    have ho := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
      (rps14Segment_var P (env := [.fork (.stem u) s]) (i := 0) (t := .fork (.stem u) s) rfl C) hi
    exact rps14Segment_mono (by simp only [rps14GroupBodyBudget,rps14GroupClause]; omega) ho
  | fork u v =>
    have he := rps14GroupExpr_segment hc hR hL
      (env := [v,u,s,.fork u v,.fork (.fork u v) s]) (ni := 3) (si := 2) (li := 1) (ri := 0) (K := 3)
      rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    have hi := rps14Segment_caseFork
      (e0 := rps14GroupExprFO base 1 0 1 1 d.zero) (e1 := rps14GroupExprFO base 2 1 0 0 d.unary)
      (rps14Segment_var P (env := [s,.fork u v,.fork (.fork u v) s]) (i := 1) (t := .fork u v) rfl C) he
    have ho := rps14Segment_caseFork (e0 := .leaf) (e1 := .leaf)
      (rps14Segment_var P (env := [.fork (.fork u v) s]) (i := 0) (t := .fork (.fork u v) s) rfl C) hi
    exact rps14Segment_mono (by simp only [rps14GroupBodyBudget,rps14GroupClause]; omega) ho

/-- Union residuals of finitely many actual component executions. -/
theorem rps14Segments_collect {α : Type} (ds : List α) (a r : α → Tree) (b : Tree)
    (C : List (Tree × Tree)) (w : α → Nat)
    (h : ∀ d ∈ ds, rps14Segment (a d) b (r d) C (w d)) :
    ∃ D : List (Tree × Tree), D.length ≤ (ds.map w).sum ∧
      ∀ d ∈ ds, ∃ T, rps14Trace (a d) b (r d) T ∧ ∀ q ∈ T, q ∈ C++D := by
  induction ds with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons d ds ih =>
    obtain ⟨T,R,ht,hc,hw⟩ := h d (by simp)
    obtain ⟨D,hD,hds⟩ := ih (fun e he => h e (List.mem_cons.2 (Or.inr he)))
    refine ⟨R++D,by simpa only [List.map_cons,List.sum_cons,List.length_append] using Nat.add_le_add hw hD,?_⟩
    intro e he
    rcases List.mem_cons.1 he with he | he
    · subst e
      refine ⟨T,ht,?_⟩
      intro q hq
      rcases List.mem_append.1 (hc q hq) with hq | hq
      · exact List.mem_append_left _ hq
      · exact List.mem_append_right _ (List.mem_append_left _ hq)
    · obtain ⟨T,ht,hc⟩ := hds e he
      refine ⟨T,ht,?_⟩
      intro q hq
      rcases List.mem_append.1 (hc q hq) with hq | hq
      · exact List.mem_append_left _ hq
      · exact List.mem_append_right _ (List.mem_append_right _ hq)

/-- The total residual coefficient of all components at one normal node. -/
def rps14GroupBudget (base B : Nat) (ds : List rps14GroupDef) : Nat :=
  (ds.map (rps14GroupBodyBudget (base+ds.length) B)).sum

/-- All components share a complete cover; no target key bound is assumed. -/
theorem rps14Group_cover {P : List FO} (ds : List rps14GroupDef) (base B N : Nat)
    (L : Nat → Tree → Tree → Tree)
    (hd : ∀ d ∈ ds, rps14GroupCheckD ds.length base d=true)
    (hP : ∀ i d, ds[i]?=some d → P[base+i]?=some (rps14GroupBody base d))
    (hL : ∀ f, f<base → ∀ u, u.size ≤ N → ∀ z, ∃ body,
      P[f]?=some body ∧ rps14Segment (comp body)
        (.fork (fxCompile P) (encEnv [.fork u z])) (L f u z) [] B)
    (n s : Tree) (hn : n.size ≤ N) :
    ∃ C : List (Tree × Tree), C.length ≤ rps14GroupBudget base B ds*n.size ∧
      ∀ d ∈ ds, ∃ T, rps14Trace (comp (rps14GroupBody base d))
        (.fork (fxCompile P) (encEnv [.fork n s])) (rps14GroupResult ds L n s d) T ∧
        ∀ q ∈ T, q ∈ C := by
  induction n with
  | leaf =>
    have hR : ∀ side i, rps14Allowed (rps14Shape .leaf) side=true → i<ds.length → ∃ body,
        P[base+i]?=some body ∧ rps14Segment (comp body)
          (.fork (fxCompile P) (encEnv [.fork (if side then rps14NormalRight .leaf else rps14NormalLeft .leaf) s]))
          (rps14GroupChild ds L .leaf side i s) [] 0 := by
      intro side i h
      cases side <;> cases h
    have hL' : ∀ f, f<base → ∀ slot, rps14NormalAllowed (rps14Shape .leaf) slot=true → ∀ z, ∃ body,
        P[f]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
          (encEnv [.fork (rps14NormalValue .leaf (rps14NormalLeft .leaf) (rps14NormalRight .leaf) slot) z]))
          (L f (rps14NormalValue .leaf (rps14NormalLeft .leaf) (rps14NormalRight .leaf) slot) z) [] B := by
      intro f hf slot hslot z
      cases slot with
      | root => exact hL f hf .leaf hn z
      | left => cases hslot
      | right => cases hslot
    obtain ⟨D,hD,hds⟩ := rps14Segments_collect ds (fun d => comp (rps14GroupBody base d))
      (rps14GroupResult ds L .leaf s) (.fork (fxCompile P) (encEnv [.fork .leaf s])) []
      (rps14GroupBodyBudget (base+ds.length) B)
      (fun d he => rps14GroupBody_segment (hd d he) .leaf s [] hR hL')
    exact ⟨D,by simpa only [rps14GroupBudget,Tree.size,Nat.mul_one] using hD,
      by simpa only [List.nil_append] using hds⟩
  | stem u ih =>
    obtain ⟨C,hC,hCs⟩ := ih (by simp only [Tree.size] at hn; omega)
    have hR : ∀ side i, rps14Allowed (rps14Shape (.stem u)) side=true → i<ds.length → ∃ body,
        P[base+i]?=some body ∧ rps14Segment (comp body)
          (.fork (fxCompile P) (encEnv [.fork (if side then u else u) s]))
          (rps14GroupChild ds L (.stem u) side i s) C 0 := by
      intro side i ha hi
      cases side with
      | true => cases ha
      | false =>
        obtain ⟨d,hdi⟩ : ∃ d, ds[i]?=some d := ⟨ds[i],List.getElem?_eq_getElem hi⟩
        have hdm : d ∈ ds := List.mem_of_getElem? hdi
        obtain ⟨T,ht,hcov⟩ := hCs d hdm
        refine ⟨_,hP i d hdi,?_⟩
        simp only [rps14GroupChild,Bool.false_eq_true,ite_false,rps14GroupValue_get hdi]
        exact rps14Segment_cover (rps14Segment_child ht) hcov
    have hL' : ∀ f, f<base → ∀ slot, rps14NormalAllowed (rps14Shape (.stem u)) slot=true → ∀ z, ∃ body,
        P[f]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
          (encEnv [.fork (rps14NormalValue (.stem u) u u slot) z]))
          (L f (rps14NormalValue (.stem u) u u slot) z) C B := by
      intro f hf slot hslot z
      have hsize : (rps14NormalValue (.stem u) u u slot).size ≤ N := by
        cases slot <;> simp only [rps14NormalValue,Tree.size] at hn ⊢ <;> omega
      obtain ⟨body,hbody,ht⟩ := hL f hf _ hsize z
      exact ⟨body,hbody,rps14Segment_cover ht (by simp)⟩
    obtain ⟨D,hD,hds⟩ := rps14Segments_collect ds (fun d => comp (rps14GroupBody base d))
      (rps14GroupResult ds L (.stem u) s) (.fork (fxCompile P) (encEnv [.fork (.stem u) s])) C
      (rps14GroupBodyBudget (base+ds.length) B)
      (fun d he => rps14GroupBody_segment (hd d he) (.stem u) s C hR hL')
    change D.length ≤ rps14GroupBudget base B ds at hD
    exact ⟨C++D,by simp only [List.length_append,Tree.size,Nat.mul_add,Nat.mul_one]; omega,hds⟩
  | fork u v ihu ihv =>
    obtain ⟨Cu,hCu,hus⟩ := ihu (by simp only [Tree.size] at hn; omega)
    obtain ⟨Cv,hCv,hvs⟩ := ihv (by simp only [Tree.size] at hn; omega)
    let C := Cu++Cv
    have hR : ∀ side i, rps14Allowed (rps14Shape (.fork u v)) side=true → i<ds.length → ∃ body,
        P[base+i]?=some body ∧ rps14Segment (comp body)
          (.fork (fxCompile P) (encEnv [.fork (if side then v else u) s]))
          (rps14GroupChild ds L (.fork u v) side i s) C 0 := by
      intro side i ha hi
      obtain ⟨d,hdi⟩ : ∃ d, ds[i]?=some d := ⟨ds[i],List.getElem?_eq_getElem hi⟩
      have hdm : d ∈ ds := List.mem_of_getElem? hdi
      refine ⟨_,hP i d hdi,?_⟩
      cases side with
      | false =>
        obtain ⟨T,ht,hcov⟩ := hus d hdm
        simp only [rps14GroupChild,Bool.false_eq_true,ite_false,rps14GroupValue_get hdi]
        exact rps14Segment_cover (rps14Segment_child ht) (fun q hq => List.mem_append_left _ (hcov q hq))
      | true =>
        obtain ⟨T,ht,hcov⟩ := hvs d hdm
        simp only [rps14GroupChild,ite_true,rps14GroupValue_get hdi]
        exact rps14Segment_cover (rps14Segment_child ht) (fun q hq => List.mem_append_right _ (hcov q hq))
    have hL' : ∀ f, f<base → ∀ slot, rps14NormalAllowed (rps14Shape (.fork u v)) slot=true → ∀ z, ∃ body,
        P[f]?=some body ∧ rps14Segment (comp body) (.fork (fxCompile P)
          (encEnv [.fork (rps14NormalValue (.fork u v) u v slot) z]))
          (L f (rps14NormalValue (.fork u v) u v slot) z) C B := by
      intro f hf slot hslot z
      have hsize : (rps14NormalValue (.fork u v) u v slot).size ≤ N := by
        cases slot <;> simp only [rps14NormalValue,Tree.size] at hn ⊢ <;> omega
      obtain ⟨body,hbody,ht⟩ := hL f hf _ hsize z
      exact ⟨body,hbody,rps14Segment_cover ht (by simp)⟩
    obtain ⟨D,hD,hds⟩ := rps14Segments_collect ds (fun d => comp (rps14GroupBody base d))
      (rps14GroupResult ds L (.fork u v) s) (.fork (fxCompile P) (encEnv [.fork (.fork u v) s])) C
      (rps14GroupBodyBudget (base+ds.length) B)
      (fun d he => rps14GroupBody_segment (hd d he) (.fork u v) s C hR hL')
    change D.length ≤ rps14GroupBudget base B ds at hD
    exact ⟨C++D,by simp only [C,List.length_append,Tree.size,Nat.mul_add,Nat.mul_one]; omega,hds⟩

end Tree
end TreeCalculus

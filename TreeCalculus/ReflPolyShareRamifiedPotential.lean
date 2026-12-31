/-
# New constructor roots, separately from expanded tree size

This potential counts the constructor sites evaluated by a checked fold,
with each structural child activation represented once even when its result
is demanded repeatedly. Safe roots are inherited. The theorem bounds new
reachable subterms; it does not charge traversal of the entire safe input,
output expansion, hashing, or a heap implementation.

**`rps14NewNodes_bound`** bounds the fold's new-root family by its fixed
constructor-site budget times normal size. **`rps14MaxPoly`** covers every
reachable result subterm by inherited normal/safe roots and that bounded
new-root family for each accepted single-component definition.

Not proved here. This module counts new subterm roots for the single-component
two-tier instance. It does not implement a heap, efficient root identities,
lookup, allocation, or output serialization; simultaneous groups and tiers
are treated in separate modules.
-/
import TreeCalculus.ReflPolyShareRamified

namespace TreeCalculus
namespace Tree

/-- Occurrences of subterm roots in an expanded mathematical tree. -/
def rps14Subterms : Tree → List Tree
  | .leaf => [.leaf]
  | .stem u => .stem u :: rps14Subterms u
  | .fork u v => .fork u v :: (rps14Subterms u ++ rps14Subterms v)

def rps14RootCover (t : Tree) (C : List Tree) : Prop :=
  ∀ q ∈ rps14Subterms t, q ∈ C

theorem rps14RootCover_mono {t : Tree} {C D : List Tree}
    (h : rps14RootCover t C) (hCD : ∀ q ∈ C, q ∈ D) : rps14RootCover t D :=
  fun q hq => hCD q (h q hq)

/-- Constructor sites are counted in syntax, not in expanded result size. -/
def rps14ConstructorSites : rps14Expr → Nat
  | .normal | .safe | .recur _ _ => 0
  | .leaf => 1
  | .stem e => rps14ConstructorSites e+1
  | .fork a b => rps14ConstructorSites a+rps14ConstructorSites b+1
  | .peek e a b c => rps14ConstructorSites e+rps14ConstructorSites a+
      rps14ConstructorSites b+rps14ConstructorSites c

/-- All local constructor roots. Including unselected case arms is a finite
syntax-sized overapproximation. Recursive references allocate no new root. -/
def rps14ExprNodes (n s : Tree) (R : Bool → Tree → Tree) : rps14Expr → List Tree
  | .normal | .safe | .recur _ _ => []
  | .leaf => [.leaf]
  | .stem e => .stem (rps14ExprValue n s R e) :: rps14ExprNodes n s R e
  | .fork a b => .fork (rps14ExprValue n s R a) (rps14ExprValue n s R b) ::
      (rps14ExprNodes n s R a ++ rps14ExprNodes n s R b)
  | .peek e a b c => rps14ExprNodes n s R e ++ rps14ExprNodes n s R a ++
      rps14ExprNodes n s R b ++ rps14ExprNodes n s R c

theorem rps14ExprNodes_length (n s : Tree) (R : Bool → Tree → Tree) (e : rps14Expr) :
    (rps14ExprNodes n s R e).length = rps14ConstructorSites e := by
  induction e <;> simp_all [rps14ExprNodes,rps14ConstructorSites,List.length_append,Nat.add_assoc]

/-- Local inspection cannot expose an unaccounted safe subterm. Its result
is one of the checked branches, and recursive arguments are the same root. -/
theorem rps14Expr_roots {p : rps14Phase} {e : rps14Expr}
    (h : rps14CheckE p e=true) (n s : Tree) (R : Bool → Tree → Tree)
    (B : List Tree) (hn : rps14RootCover n B) (hs : rps14RootCover s B)
    (hR : ∀ side, rps14Allowed p side=true → rps14RootCover (R side s) B) :
    rps14RootCover (rps14ExprValue n s R e) (B ++ rps14ExprNodes n s R e) := by
  cases e with
  | normal => simpa only [rps14ExprValue,rps14ExprNodes,List.append_nil] using hn
  | safe => simpa only [rps14ExprValue,rps14ExprNodes,List.append_nil] using hs
  | leaf =>
    intro q hq
    simp only [rps14ExprValue,rps14Subterms,List.mem_singleton] at hq
    subst q
    exact List.mem_append_right _ (by simp only [rps14ExprNodes,List.mem_singleton])
  | recur side arg =>
    have hh : rps14Allowed p side=true ∧ decide (arg=rps14Expr.safe)=true := by
      simpa only [rps14CheckE,Bool.and_eq_true] using h
    have he : arg=rps14Expr.safe := of_decide_eq_true hh.2
    subst arg
    simpa only [rps14ExprValue,rps14ExprNodes,List.append_nil] using hR side hh.1
  | stem e =>
    have hi := rps14Expr_roots (e := e) h n s R B hn hs hR
    intro q hq
    rcases List.mem_cons.1 hq with hq | hq
    · exact List.mem_append_right _ (List.mem_cons.2 (Or.inl hq))
    · rcases List.mem_append.1 (hi q hq) with hq | hq
      · exact List.mem_append_left _ hq
      · exact List.mem_append_right _ (List.mem_cons.2 (Or.inr hq))
  | fork a b =>
    have hh : rps14CheckE p a=true ∧ rps14CheckE p b=true := by
      simpa only [rps14CheckE,Bool.and_eq_true] using h
    have ha := rps14Expr_roots hh.1 n s R B hn hs hR
    have hb := rps14Expr_roots hh.2 n s R B hn hs hR
    intro q hq
    rcases List.mem_cons.1 hq with hq | hq
    · exact List.mem_append_right _ (List.mem_cons.2 (Or.inl hq))
    · rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_append.1 (ha q hq) with hq | hq
        · exact List.mem_append_left _ hq
        · exact List.mem_append_right _ (List.mem_cons.2 (Or.inr (List.mem_append_left _ hq)))
      · rcases List.mem_append.1 (hb q hq) with hq | hq
        · exact List.mem_append_left _ hq
        · exact List.mem_append_right _ (List.mem_cons.2 (Or.inr (List.mem_append_right _ hq)))
  | peek e a b c =>
    have ha : rps14CheckE p a=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have hb : rps14CheckE p b=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    have hc : rps14CheckE p c=true := by simp only [rps14CheckE,Bool.and_eq_true] at h; simp_all
    cases hv : rps14ExprValue n s R e with
    | leaf =>
      simp only [rps14ExprValue,hv]
      apply rps14RootCover_mono (rps14Expr_roots ha n s R B hn hs hR)
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_left _ hq
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)))
    | stem u =>
      simp only [rps14ExprValue,hv]
      apply rps14RootCover_mono (rps14Expr_roots hb n s R B hn hs hR)
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_left _ hq
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hq))
    | fork u v =>
      simp only [rps14ExprValue,hv]
      apply rps14RootCover_mono (rps14Expr_roots hc n s R B hn hs hR)
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact List.mem_append_left _ hq
      · exact List.mem_append_right _ (List.mem_append_right _ hq)
termination_by e

/-- Program-derived count of local allocation sites in any clause. -/
def rps14NodeBudget (d : rps14Def) : Nat :=
  rps14ConstructorSites d.zero+rps14ConstructorSites d.unary+rps14ConstructorSites d.binary

/-- Recursive child node families are listed once per normal occurrence. -/
def rps14NewNodes (d : rps14Def) : Tree → Tree → List Tree
  | .leaf, s => rps14ExprNodes .leaf s (fun _ _ => .leaf) d.zero
  | .stem u, s => rps14NewNodes d u s ++ rps14ExprNodes (.stem u) s
      (fun side z => if side then .leaf else rps14Value d u z) d.unary
  | .fork u v, s => rps14NewNodes d u s ++ rps14NewNodes d v s ++
      rps14ExprNodes (.fork u v) s
        (fun side z => if side then rps14Value d v z else rps14Value d u z) d.binary

theorem rps14NewNodes_bound (d : rps14Def) (n s : Tree) :
    (rps14NewNodes d n s).length ≤ rps14NodeBudget d*n.size := by
  induction n with
  | leaf => simp only [rps14NewNodes,rps14ExprNodes_length,Tree.size,Nat.mul_one,rps14NodeBudget]; omega
  | stem u ih =>
    simp only [rps14NewNodes,List.length_append,rps14ExprNodes_length,Tree.size,Nat.mul_add,Nat.mul_one]
    have h : rps14ConstructorSites d.unary ≤ rps14NodeBudget d := by unfold rps14NodeBudget; omega
    omega
  | fork u v ihu ihv =>
    simp only [rps14NewNodes,List.length_append,rps14ExprNodes_length,Tree.size,Nat.mul_add,Nat.mul_one]
    have h : rps14ConstructorSites d.binary ≤ rps14NodeBudget d := by unfold rps14NodeBudget; omega
    omega

/-- A root inherited from a child is inherited from its parent normal root. -/
theorem rps14Subterms_stem {u q : Tree} (h : q ∈ rps14Subterms u) :
    q ∈ rps14Subterms (.stem u) := List.mem_cons.2 (Or.inr h)

theorem rps14Subterms_fork_left {u v q : Tree} (h : q ∈ rps14Subterms u) :
    q ∈ rps14Subterms (.fork u v) := List.mem_cons.2 (Or.inr (List.mem_append_left _ h))

theorem rps14Subterms_fork_right {u v q : Tree} (h : q ∈ rps14Subterms v) :
    q ∈ rps14Subterms (.fork u v) := List.mem_cons.2 (Or.inr (List.mem_append_right _ h))

/-- Newly reachable output roots have a program-derived linear potential.
Inherited safe subterms are shown explicitly and never used in the running-
time coefficient. This is a subterm/graph-size statement, not Tree.size. -/
theorem rps14MaxPoly (d : rps14Def) (hd : rps14Check d=true) (n s : Tree) :
    rps14RootCover (rps14Value d n s)
      (rps14Subterms n ++ rps14Subterms s ++ rps14NewNodes d n s) ∧
    (rps14NewNodes d n s).length ≤ rps14NodeBudget d*n.size := by
  refine ⟨?_,rps14NewNodes_bound d n s⟩
  induction n with
  | leaf =>
    have h0 : rps14CheckE .zero d.zero=true := by simp only [rps14Check,Bool.and_eq_true] at hd; simp_all
    have hr : ∀ side, rps14Allowed .zero side=true → rps14RootCover (.leaf : Tree)
        (rps14Subterms .leaf ++ rps14Subterms s) := by intro side h; cases side <;> cases h
    exact rps14Expr_roots h0 .leaf s (fun _ _ => .leaf) _
      (fun q hq => List.mem_append_left _ hq) (fun q hq => List.mem_append_right _ hq) hr
  | stem u ih =>
    have h1 : rps14CheckE .unary d.unary=true := by simp only [rps14Check,Bool.and_eq_true] at hd; simp_all
    let B := rps14Subterms (.stem u) ++ rps14Subterms s ++ rps14NewNodes d u s
    have hr : ∀ side, rps14Allowed .unary side=true →
        rps14RootCover ((fun side z => if side then .leaf else rps14Value d u z) side s) B := by
      intro side h
      cases side with
      | true => cases h
      | false =>
        apply rps14RootCover_mono ih
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · rcases List.mem_append.1 hq with hq | hq
          · exact List.mem_append_left _ (List.mem_append_left _ (rps14Subterms_stem hq))
          · exact List.mem_append_left _ (List.mem_append_right _ hq)
        · exact List.mem_append_right _ hq
    have ht := rps14Expr_roots h1 (.stem u) s
      (fun side z => if side then .leaf else rps14Value d u z) B
      (fun q hq => List.mem_append_left _ (List.mem_append_left _ hq))
      (fun q hq => List.mem_append_left _ (List.mem_append_right _ hq)) hr
    simpa only [B,rps14Value,rps14NewNodes,List.append_assoc] using ht
  | fork u v ihu ihv =>
    have h2 : rps14CheckE .binary d.binary=true := by simp only [rps14Check,Bool.and_eq_true] at hd; simp_all
    let B := rps14Subterms (.fork u v) ++ rps14Subterms s ++ (rps14NewNodes d u s ++ rps14NewNodes d v s)
    have hu : rps14RootCover (rps14Value d u s) B := by
      apply rps14RootCover_mono ihu
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_append_left _ (rps14Subterms_fork_left hq))
        · exact List.mem_append_left _ (List.mem_append_right _ hq)
      · exact List.mem_append_right _ (List.mem_append_left _ hq)
    have hv : rps14RootCover (rps14Value d v s) B := by
      apply rps14RootCover_mono ihv
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_append.1 hq with hq | hq
        · exact List.mem_append_left _ (List.mem_append_left _ (rps14Subterms_fork_right hq))
        · exact List.mem_append_left _ (List.mem_append_right _ hq)
      · exact List.mem_append_right _ (List.mem_append_right _ hq)
    have hr : ∀ side, rps14Allowed .binary side=true →
        rps14RootCover ((fun side z => if side then rps14Value d v z else rps14Value d u z) side s) B := by
      intro side _
      cases side with
      | false => exact hu
      | true => exact hv
    have ht := rps14Expr_roots h2 (.fork u v) s
      (fun side z => if side then rps14Value d v z else rps14Value d u z) B
      (fun q hq => List.mem_append_left _ (List.mem_append_left _ hq))
      (fun q hq => List.mem_append_left _ (List.mem_append_right _ hq)) hr
    simpa only [B,rps14Value,rps14NewNodes,List.append_assoc] using ht

end Tree
end TreeCalculus

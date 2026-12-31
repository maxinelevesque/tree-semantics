/-
# Reached checker calls and exact paid first-witness scans

The list `gspChecked` follows the controller's actual early-stop branches.
Its elements are the root acceptance calls, not recursive checker invocations,
candidate generation, or allocated nodes. The weighted first-scan theorem
constructs the counted execution from the native checker's actual counted
runs; no checker-cost endpoint is supplied by a caller.

Not proved here: a universal or asymptotic speedup, physical sharing, cache
validity under a different query/theory, or suspended mid-check resumption.
Remote validation pending.
-/
import TreeCalculus.GatSearchPushController

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gspVisited (p : Tree → Bool) : List Tree → List Tree
  | [] => []
  | t::ts => t :: (if p t then [] else gspVisited p ts)

theorem gspVisited_mem (p : Tree → Bool) (ts : List Tree) (t : Tree)
    (h : t ∈ gspVisited p ts) : t ∈ ts := by
  revert h
  induction ts with
  | nil => intro h; cases h
  | cons a ts ih =>
    intro h
    cases hp : p a <;> simp only [gspVisited,hp,↓reduceIte,List.mem_cons] at h
    · rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)
    · rcases h with rfl | h
      · simp
      · cases h

theorem gspVisited_nodup (p : Tree → Bool) (ts : List Tree) (h : ts.Nodup) :
    (gspVisited p ts).Nodup := by
  revert h
  induction ts with
  | nil => intro _; simp [gspVisited]
  | cons t ts ih =>
    intro h
    obtain ⟨ht,hs⟩ := List.nodup_cons.1 h
    cases hp : p t with
    | false =>
      simp only [gspVisited,hp,Bool.false_eq_true,↓reduceIte]
      exact List.nodup_cons.2 ⟨by intro hu; exact ht (gspVisited_mem p ts t hu),ih hs⟩
    | true => simp only [gspVisited,hp,↓reduceIte]; simp

theorem gspVisited_none (p : Tree → Bool) (ts : List Tree)
    (h : r15SearchFirst p ts = none) : gspVisited p ts = ts := by
  revert h
  induction ts with
  | nil => intro _; rfl
  | cons t ts ih =>
    intro h
    cases hp : p t with
    | false =>
      simp only [r15SearchFirst,hp,Bool.false_eq_true,↓reduceIte] at h
      simp only [gspVisited,hp,Bool.false_eq_true,↓reduceIte,ih h]
    | true => simp [r15SearchFirst,hp] at h

def gspChecked (Ax s : Tree) (n : Nat) : Nat → List Tree
  | 0 => gspVisited (gpwAccept Ax n s) (gsc14Sized n)
  | d+1 => gspVisited (gpwAccept Ax n s) (gsc14Sized n) ++
      match gspWitness Ax s n with
      | none => gspChecked Ax s (n+1) d
      | some _ => []

theorem gspChecked_sizes (Ax s : Tree) (d n : Nat) (t : Tree)
    (h : t ∈ gspChecked Ax s n d) : n ≤ t.size ∧ t.size ≤ n+d := by
  induction d generalizing n with
  | zero =>
    have ht := (gsc14Sized_mem n t).1 (gspVisited_mem _ _ _ h)
    omega
  | succ d ih =>
    simp only [gspChecked,List.mem_append] at h
    rcases h with h | h
    · have ht := (gsc14Sized_mem n t).1 (gspVisited_mem _ _ _ h); omega
    · cases hw : gspWitness Ax s n with
      | none =>
        rw [hw] at h
        have ht := ih (n+1) h
        omega
      | some u => rw [hw] at h; cases h

/-- Each reached root candidate is checked at most once, including early success. -/
theorem gspChecked_nodup (Ax s : Tree) (d n : Nat) : (gspChecked Ax s n d).Nodup := by
  induction d generalizing n with
  | zero => exact gspVisited_nodup _ _ (gsc14Sized_nodup n)
  | succ d ih =>
    cases hw : gspWitness Ax s n with
    | some t =>
      simpa only [gspChecked,hw,List.append_nil] using
        gspVisited_nodup (gpwAccept Ax n s) (gsc14Sized n) (gsc14Sized_nodup n)
    | none =>
      simp only [gspChecked,hw]
      refine List.nodup_append.2 ⟨gspVisited_nodup _ _ (gsc14Sized_nodup n),ih (n+1),?_⟩
      intro a ha b hb he
      have h1 := (gsc14Sized_mem n a).1 (gspVisited_mem _ _ _ ha)
      have h2 := (gspChecked_sizes Ax s d (n+1) b hb).1
      subst b
      omega

def gspInterval (n : Nat) : Nat → List Tree
  | 0 => gsc14Sized n
  | d+1 => gsc14Sized n ++ gspInterval (n+1) d

theorem gspInterval_prefix (d n : Nat) :
    r15SearchCandidates (r15SearchRows n) ++ gspInterval (n+1) d =
      r15SearchCandidates (r15SearchRows (n+1+d)) := by
  induction d generalizing n with
  | zero => simpa only [gspInterval,Nat.add_zero] using (r15SearchCandidates_rows_succ n).symm
  | succ d ih =>
    simp only [gspInterval,← List.append_assoc,← r15SearchCandidates_rows_succ]
    have he := ih (n+1)
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he

theorem gspInterval_zero (d : Nat) :
    gspInterval 0 d = r15SearchCandidates (r15SearchRows d) := by
  cases d with
  | zero => simp [gspInterval,r15SearchCandidates,r15SearchRows,gsc14Sized]
  | succ d =>
    have he := gspInterval_prefix d 0
    simpa only [gspInterval,gsc14Sized,r15SearchCandidates,r15SearchRows,
      List.flatten_cons,List.flatten_nil,List.nil_append,Nat.zero_add,
      Nat.add_comm] using he

theorem gspChecked_exhausted (Ax s : Tree) (d n : Nat)
    (h : (gspSpec Ax s n d).2=none) : gspChecked Ax s n d = gspInterval n d := by
  induction d generalizing n with
  | zero => exact gspVisited_none _ _ h
  | succ d ih =>
    cases hw : gspWitness Ax s n with
    | some t => simp [gspSpec,hw] at h
    | none =>
      simp only [gspSpec,hw] at h
      simp only [gspChecked,gspInterval,hw,
        gspVisited_none (gpwAccept Ax n s) (gsc14Sized n) hw,ih (n+1) h]

/-- On complete exhaustion the number of actual root checker calls is exactly
the final candidate count; it is not a total execution-time claim. -/
theorem gspChecked_count_exhausted (Ax s : Tree) (d : Nat)
    (h : (gspSpec Ax s 0 d).2=none) :
    (gspChecked Ax s 0 d).length = gsc14AllCount d := by
  rw [gspChecked_exhausted Ax s d 0 h,gspInterval_zero,r15SearchCandidates_length]

/-- Extract the actual, unique weighted count from a constructed execution.
This choice supplies no new semantic or cost hypothesis. -/
private theorem gspCounts_exists {P : List Tree.FO} {env : List Tree}
    {e : Tree.FO} {r : Tree} {b : Nat} (h : Tree.gcRunLe P env e r b) :
    ∃ kw : Nat × Nat, Tree.gcRunC P env e r kw.1 kw.2 := by
  obtain ⟨k,w,hr,_⟩ := h.toRunC
  exact ⟨(k,w),hr⟩

noncomputable def gspCounts {P : List Tree.FO} {env : List Tree}
    {e : Tree.FO} {r : Tree} {b : Nat} (h : Tree.gcRunLe P env e r b) : Nat × Nat :=
  Classical.choose (gspCounts_exists h)

theorem gspCounts_run {P : List Tree.FO} {env : List Tree}
    {e : Tree.FO} {r : Tree} {b : Nat} (h : Tree.gcRunLe P env e r b) :
    Tree.gcRunC P env e r (gspCounts h).1 (gspCounts h).2 :=
  Classical.choose_spec (gspCounts_exists h)

noncomputable def gspAcceptCounts (Ax kN t s : Tree) : Nat × Nat :=
  gspCounts (gspLift (r15SearchLift (gsuAcc_cost Ax kN t s)))

theorem gspAcceptCounts_run (Ax kN t s : Tree) :
    Tree.gcRunC gspProgram [.fork Ax (.fork kN (.fork t s))] gpwAccF
      (gtBool (gpwAccB Ax kN t s)) (gspAcceptCounts Ax kN t s).1 (gspAcceptCounts Ax kN t s).2 :=
  gspCounts_run _

noncomputable def gspFirstWeight (Ax kN s : Tree) : List Tree → Nat
  | [] => 1370
  | t::ts => if gpwAccB Ax kN t s then (gspAcceptCounts Ax kN t s).2+2469
      else (gspAcceptCounts Ax kN t s).2+gspFirstWeight Ax kN s ts+2831

theorem gspCallC {P : List Tree.FO} {env : List Tree} {f : Nat} {e body : Tree.FO}
    {a r : Tree} {k j w v : Nat} (hp : P[f]?=some body)
    (hb : Tree.gcRunC P [a] body r j v) (he : Tree.gcRunC P env e a k w) :
    Tree.gcRunC P env (.call f e) r (k+j+1) (w+v+f+163) := .call he hp hb

theorem gspWeightCast {P : List Tree.FO} {env : List Tree} {e : Tree.FO}
    {r : Tree} {k w v : Nat} (h : Tree.gcRunC P env e r k w) (he : w=v) :
    Tree.gcRunC P env e r k v := he ▸ h

syntax "gsp_cstep" : tactic
macro_rules
  | `(tactic| gsp_cstep) => `(tactic| first
    | exact Tree.gcRunC.var rfl
    | exact Tree.gcRunC.leaf
    | (apply Tree.gcRunC.caseLeaf; exact Tree.gcRunC.var rfl)
    | (apply Tree.gcRunC.caseStem; exact Tree.gcRunC.var rfl)
    | (apply Tree.gcRunC.caseFork; exact Tree.gcRunC.var rfl)
    | apply Tree.gcRunC.stem
    | apply Tree.gcRunC.fork
    | (apply Tree.gcRunC.caseLeaf; apply gspCallC; exact rfl; assumption)
    | (apply Tree.gcRunC.caseStem; apply gspCallC; exact rfl; assumption)
    | (apply Tree.gcRunC.caseFork; apply gspCallC; exact rfl; assumption)
    | (apply gspCallC; exact rfl; assumption))

/-- An exact sum of actual checker weights and source-level routing constants. -/
theorem gspFirst_paid (Ax kN s : Tree) : ∀ ts : List Tree, ∃ k,
    Tree.gcRunC gspProgram [.fork Ax (.fork kN (.fork s (Tree.encEnv ts)))] r15SearchFirstF
      (gtOpt id (r15SearchFirst (fun t => gpwAccB Ax kN t s) ts)) k
      (gspFirstWeight Ax kN s ts)
  | [] => by
    refine ⟨_,gspWeightCast (by repeat gsp_cstep) ?_⟩
    rfl
  | t::ts => by
    have ia := gspAcceptCounts_run Ax kN t s
    obtain ⟨j,ir⟩ := gspFirst_paid Ax kN s ts
    cases hb : gpwAccB Ax kN t s with
    | false =>
      rw [hb] at ia
      simp only [gspFirstWeight,r15SearchFirst,hb,Bool.false_eq_true,↓reduceIte]
      refine ⟨_,gspWeightCast (by repeat gsp_cstep) ?_⟩
      omega
    | true =>
      rw [hb] at ia
      simp only [gspFirstWeight,r15SearchFirst,hb,↓reduceIte,gtOpt,id]
      refine ⟨_,gspWeightCast (by repeat gsp_cstep) ?_⟩
      omega

theorem gspFirstWeight_sum (Ax kN s : Tree) (ts : List Tree) :
    gspFirstWeight Ax kN s ts +
      (if (r15SearchFirst (fun t => gpwAccB Ax kN t s) ts).isSome then 1732 else 0) =
    (gspVisited (fun t => gpwAccB Ax kN t s) ts).foldr
      (fun t total => (gspAcceptCounts Ax kN t s).2+2831+total) 1370 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases hb : gpwAccB Ax kN t s <;>
      simp only [gspFirstWeight,gspVisited,r15SearchFirst,hb,↓reduceIte,
        Bool.false_eq_true,List.foldr_cons,List.foldr_nil,Option.isSome_some] at * <;> omega

end Gat
end TreeCalculus

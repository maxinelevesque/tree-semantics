/-
# Retained exact-size certificate strata

The table contains actual lists, including the empty size-zero row. `Next`
only reads this table: it never calls the recursive round-14 generator.
`Rows` is a specification, not an input supplied free to the machine. The
runtime module constructs its encoding from the initial one-row store.

Not proved here: a heap implementation, constant-time lookup, a strict
speedup for every query, or a larger funded-bot region. All new source is
uncompiled until the separately scheduled remote check is recorded.
-/
import TreeCalculus.GatSearchClosedCardinality
import TreeCalculus.GatSearchClosedSizedSearch

namespace TreeCalculus
namespace Gat

def r15SearchLookup : List (List Tree) → Nat → List Tree
  | [], _ => []
  | row :: _, 0 => row
  | _ :: rows, i+1 => r15SearchLookup rows i

theorem r15SearchLookup_append_left : ∀ (rows more : List (List Tree)) (i : Nat),
    i < rows.length → r15SearchLookup (rows ++ more) i = r15SearchLookup rows i
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: rows, more, i+1, h => by
    exact r15SearchLookup_append_left rows more i (by simpa using h)

theorem r15SearchLookup_append_last (rows : List (List Tree)) (row : List Tree) :
    r15SearchLookup (rows ++ [row]) rows.length = row := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simpa only [List.cons_append, List.length_cons, r15SearchLookup] using ih

def r15SearchRows : Nat → List (List Tree)
  | 0 => [[]]
  | n+1 => r15SearchRows n ++ [gsc14Sized (n+1)]

theorem r15SearchRows_length (n : Nat) : (r15SearchRows n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [r15SearchRows, List.length_append, List.length_singleton, ih]

theorem r15SearchRows_lookup (n i : Nat) (hi : i ≤ n) :
    r15SearchLookup (r15SearchRows n) i = gsc14Sized i := by
  induction n with
  | zero =>
    have he : i=0 := by omega
    subst i
    simp only [r15SearchRows,r15SearchLookup,gsc14Sized]
  | succ n ih =>
    by_cases h : i ≤ n
    · rw [r15SearchRows, r15SearchLookup_append_left _ _ _ (by rw [r15SearchRows_length]; omega)]
      exact ih h
    · have he : i=n+1 := by omega
      subst i
      rw [r15SearchRows]
      simpa only [r15SearchRows_length] using
        r15SearchLookup_append_last (r15SearchRows n) (gsc14Sized (n+1))

def r15SearchSplit (rows : List (List Tree)) : Nat → Nat → List Tree
  | 0, _ => []
  | i+1, j =>
    (r15SearchLookup rows (i+1)).flatMap (fun a =>
      (r15SearchLookup rows (j+1)).map (fun b => Tree.fork a b)) ++
    r15SearchSplit rows i (j+1)

theorem r15SearchSplit_correct (n i j : Nat) (h : i+j+1 ≤ n) :
    r15SearchSplit (r15SearchRows n) i j = gsc14Split i j := by
  induction i generalizing j with
  | zero => simp only [r15SearchSplit,gsc14Split]
  | succ i ih =>
    simp only [r15SearchSplit, gsc14Split,
      r15SearchRows_lookup n (i+1) (by omega),
      r15SearchRows_lookup n (j+1) (by omega), ih (j+1) (by omega)]

def r15SearchNext (rows : List (List Tree)) : Nat → List Tree
  | 0 => [.leaf]
  | n+1 => (r15SearchLookup rows (n+1)).map Tree.stem ++ r15SearchSplit rows n 0

theorem r15SearchNext_correct (n : Nat) :
    r15SearchNext (r15SearchRows n) n = gsc14Sized (n+1) := by
  cases n with
  | zero => simp only [r15SearchNext,Nat.zero_add,gsc14Sized]
  | succ n =>
    simp only [r15SearchNext, gsc14Sized, r15SearchRows_lookup (n+1) (n+1) (by omega),
      r15SearchSplit_correct (n+1) n 0 (by omega)]

def r15SearchStep (n : Nat) (rows : List (List Tree)) : List (List Tree) :=
  rows ++ [r15SearchNext rows n]

theorem r15SearchStep_correct (n : Nat) :
    r15SearchStep n (r15SearchRows n) = r15SearchRows (n+1) := by
  simp only [r15SearchStep, r15SearchNext_correct, r15SearchRows]

def r15SearchExtendRows (n : Nat) (rows : List (List Tree)) : Nat → List (List Tree)
  | 0 => rows
  | d+1 => r15SearchExtendRows (n+1) (r15SearchStep n rows) d

theorem r15SearchExtend_correct (d n : Nat) :
    r15SearchExtendRows n (r15SearchRows n) d = r15SearchRows (n+d) := by
  induction d generalizing n with
  | zero => simp only [r15SearchExtendRows, Nat.add_zero]
  | succ d ih =>
    simp only [r15SearchExtendRows, r15SearchStep_correct, ih]
    congr 1 <;> omega

/-- Resuming arbitrary stored data has exactly the same state as uninterrupted iteration. -/
theorem r15SearchExtend_resume (d e n : Nat) (rows : List (List Tree)) :
    r15SearchExtendRows n rows (d+e) =
      r15SearchExtendRows (n+d) (r15SearchExtendRows n rows d) e := by
  induction d generalizing n rows with
  | zero => simp only [Nat.zero_add,Nat.add_zero,r15SearchExtendRows]
  | succ d ih =>
    simpa only [Nat.succ_add, r15SearchExtendRows, Nat.add_succ, Nat.succ_add] using
      ih (n+1) (r15SearchStep n rows)

/-- Existing row addresses and their complete ordered contents survive extension. -/
theorem r15SearchStep_retains (n i : Nat) (rows : List (List Tree)) (hi : i < rows.length) :
    r15SearchLookup (r15SearchStep n rows) i = r15SearchLookup rows i :=
  r15SearchLookup_append_left _ _ _ hi

def r15SearchCandidates (rows : List (List Tree)) : List Tree := rows.flatten

theorem r15SearchCandidates_step (n : Nat) (rows : List (List Tree)) :
    r15SearchCandidates (r15SearchStep n rows) =
      r15SearchCandidates rows ++ r15SearchNext rows n := by
  simp [r15SearchCandidates, r15SearchStep]

theorem r15SearchCandidates_rows_succ (n : Nat) :
    r15SearchCandidates (r15SearchRows (n+1)) =
      r15SearchCandidates (r15SearchRows n) ++ gsc14Sized (n+1) := by
  simp [r15SearchCandidates, r15SearchRows]

theorem r15SearchCandidates_mem (n : Nat) (t : Tree) :
    t ∈ r15SearchCandidates (r15SearchRows n) ↔ t.size ≤ n := by
  induction n with
  | zero =>
    have hp := gsc14Size_pos t
    simp only [r15SearchCandidates, r15SearchRows, List.flatten_cons, List.flatten_nil,
      List.nil_append, List.not_mem_nil, false_iff]
    omega
  | succ n ih =>
    rw [r15SearchCandidates_rows_succ, List.mem_append, ih, gsc14Sized_mem]
    omega

theorem r15SearchCandidates_nodup (n : Nat) :
    (r15SearchCandidates (r15SearchRows n)).Nodup := by
  induction n with
  | zero => simp [r15SearchCandidates, r15SearchRows]
  | succ n ih =>
    rw [r15SearchCandidates_rows_succ]
    refine List.nodup_append.2 ⟨ih, gsc14Sized_nodup (n+1), ?_⟩
    intro a ha b hb he
    have h1 := (r15SearchCandidates_mem n a).1 ha
    have h2 := (gsc14Sized_mem (n+1) b).1 hb
    subst b
    omega

/-- Every newly generated candidate is new, rather than a filtered old occurrence. -/
theorem r15SearchNext_fresh (n : Nat) (t : Tree)
    (ht : t ∈ r15SearchNext (r15SearchRows n) n) :
    t ∉ r15SearchCandidates (r15SearchRows n) := by
  rw [r15SearchNext_correct, gsc14Sized_mem] at ht
  intro ho
  have := (r15SearchCandidates_mem n t).1 ho
  omega

/-- Order is ascending size, then the established descending-left-split order. -/
def r15SearchFirst (p : Tree → Bool) : List Tree → Option Tree
  | [] => none
  | t :: ts => if p t then some t else r15SearchFirst p ts

theorem r15SearchFirst_none (p : Tree → Bool) (ts : List Tree) :
    r15SearchFirst p ts = none ↔ ∀ t ∈ ts, p t = false := by
  induction ts with
  | nil => simp [r15SearchFirst]
  | cons t ts ih => cases h : p t <;> simp [r15SearchFirst, h, ih]

theorem r15SearchFirst_some (p : Tree → Bool) (ts : List Tree) (t : Tree) :
    r15SearchFirst p ts = some t ↔
      ∃ pre post, ts = pre ++ t :: post ∧ (∀ u ∈ pre, p u = false) ∧ p t = true := by
  induction ts with
  | nil => simp [r15SearchFirst]
  | cons a ts ih =>
    cases h : p a with
    | false =>
      simp only [r15SearchFirst, h, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨pre,post,he,hpre,ht⟩
        refine ⟨a::pre,post,by simp [he],?_,ht⟩
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact h
        · exact hpre u hu
      · rintro ⟨pre,post,he,hpre,ht⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at he; obtain ⟨rfl,_⟩ := he; simp [h] at ht
        | cons b pre =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl,he⟩ := he
          exact ⟨pre,post,he,by intro u hu; exact hpre u (by simp [hu]),ht⟩
    | true =>
      simp only [r15SearchFirst, h, ↓reduceIte, Option.some.injEq]
      constructor
      · intro he; subst t; exact ⟨[],ts,rfl,by simp,h⟩
      · rintro ⟨pre,post,he,hpre,ht⟩
        cases pre with
        | nil => exact (List.cons.inj he).1
        | cons b pre =>
          have hab := (List.cons.inj he).1
          subst b
          have hf := hpre a (by simp)
          rw [h] at hf
          cases hf

theorem r15SearchFirst_any (p : Tree → Bool) (ts : List Tree) :
    (r15SearchFirst p ts).isSome = ts.any p := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases h : p t <;> simp [r15SearchFirst, h, ih]

theorem r15Search_answer (Ax s : Tree) (n : Nat) :
    (r15SearchCandidates (r15SearchRows n)).any (gpwAccept Ax n s) = gpwSearch Ax n s := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨t,ht,ha⟩ := List.any_eq_true.1 h
    exact List.any_eq_true.2 ⟨t,gpwAll_complete n t ((r15SearchCandidates_mem n t).1 ht),ha⟩
  · intro h
    obtain ⟨t,c,ht,hc⟩ := gpwSearch_iff.1 h
    refine List.any_eq_true.2 ⟨t,(r15SearchCandidates_mem n t).2 ?_,?_⟩
    · have hs := gpwR_size ht rfl; omega
    · simp [gpwAccept,gpwChk_of_R ht,hc]

theorem r15Search_exhaustion (Ax s : Tree) (n : Nat) :
    r15SearchFirst (gpwAccept Ax n s) (r15SearchCandidates (r15SearchRows n)) = none ↔
      ¬ gpwPrv Ax n s := by
  rw [r15SearchFirst_none]
  constructor
  · intro h hp
    have ha' : (r15SearchCandidates (r15SearchRows n)).any (gpwAccept Ax n s)=true := by
      rw [r15Search_answer]; exact gpwSearch_iff.2 hp
    obtain ⟨u,hu,he⟩ := List.any_eq_true.1 ha'
    rw [h u hu] at he
    cases he
  · intro h t ht
    cases ha : gpwAccept Ax n s t with
    | false => rfl
    | true =>
      exact False.elim (h (gpwSearch_iff.1 (by
        rw [←r15Search_answer]
        exact List.any_eq_true.2 ⟨t,ht,ha⟩)))

/-- Expanded serialized bytes are not included in the evaluation-step metric. -/
def r15SearchEncode (rows : List (List Tree)) : Tree := Tree.encEnv (rows.map Tree.encEnv)

def r15SearchStateTree (n : Nat) (rows : List (List Tree)) : Tree :=
  .fork (Tree.num n) (r15SearchEncode rows)

theorem r15SearchEncode_size : ∀ rows : List (List Tree),
    (r15SearchEncode rows).size =
      rows.foldr (fun row total => (Tree.encEnv row).size + total + 1) 1
  | [] => rfl
  | row::rows => by simp only [r15SearchEncode, List.map_cons, Tree.encEnv, Tree.size,
      List.foldr_cons, ←r15SearchEncode_size rows]

theorem r15Search_order_control :
    (r15SearchCandidates (r15SearchRows 3)).take 1 = [.leaf] ∧
    (gsc14SizedAll 3).take 1 = [.stem (.stem .leaf)] := by
  simp [r15SearchCandidates,r15SearchRows,gsc14Sized,gsc14Split,gsc14SizedAll]

end Gat
end TreeCalculus

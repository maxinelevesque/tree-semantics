/-
# Native finite indices and measured finite message programs

`r15NetDecode` accepts exactly canonical in-range indices. `r15NetTable_evalC`
compiles ordered finite message tables to actual tree programs, charging every
probe, quotation and dispatch. The default answer is a leaf, including for
malformed messages not present among the keys. The compiler does not assume an
encoder is a functor into a discrete category.

Not proved here. This is a finite table compiler, not an efficient unbounded
search, a heap-space analysis, a modal fixed point or an external communication adapter.
-/
import TreeCalculus.GatArenaProg

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def r15NetIndex {n : Nat} (i : Fin n) : Tree := Tree.num i.val

def r15NetDecodeNat : Tree → Option Nat
  | .leaf => some 0
  | .stem t => (r15NetDecodeNat t).map Nat.succ
  | .fork _ _ => none

def r15NetDecode (n : Nat) (t : Tree) : Option (Fin n) := do
  let k ← r15NetDecodeNat t
  if h : k < n then some ⟨k,h⟩ else none

@[simp] theorem r15NetDecodeNat_num (k : Nat) :
    r15NetDecodeNat (Tree.num k) = some k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Tree.num,r15NetDecodeNat,ih]

theorem r15NetDecodeNat_code {t : Tree} {k : Nat}
    (h : r15NetDecodeNat t = some k) : t = Tree.num k := by
  induction t generalizing k with
  | leaf => cases h; rfl
  | fork a b => cases h
  | stem t ih =>
    cases ht : r15NetDecodeNat t with
    | none => simp [r15NetDecodeNat,ht] at h
    | some j =>
      simp only [r15NetDecodeNat,ht,Option.map_some,Option.some.injEq] at h
      subst k
      rw [ih ht]
      rfl

@[simp] theorem r15NetDecode_index {n : Nat} (i : Fin n) :
    r15NetDecode n (r15NetIndex i) = some i := by
  simp [r15NetDecode,r15NetIndex,i.isLt]

theorem r15NetDecode_code {n : Nat} {t : Tree} {i : Fin n}
    (h : r15NetDecode n t = some i) : t = r15NetIndex i := by
  cases ht : r15NetDecodeNat t with
  | none => simp [r15NetDecode,ht] at h
  | some k =>
    by_cases hk : k < n
    · simp [r15NetDecode,ht,hk] at h
      subst i
      exact r15NetDecodeNat_code ht
    · simp [r15NetDecode,ht,hk] at h

@[simp] theorem r15NetDecode_fork (n : Nat) (a b : Tree) :
    r15NetDecode n (.fork a b) = none := rfl

@[simp] theorem r15NetDecode_out (n : Nat) :
    r15NetDecode n (Tree.num n) = none := by simp [r15NetDecode]

/-- Ordered finite observations. Histories can be retained outside this projection. -/
def r15NetLookup : List (Tree × Tree) → Tree → Tree
  | [], _ => .leaf
  | (key,value)::rest, q => if q = key then value else r15NetLookup rest q

/-- Only equality is called; function zero retains its literal index. -/
def r15NetTableF : List (Tree × Tree) → Tree.FO
  | [] => .leaf
  | (key,value)::rest =>
    .case (.call 0 (.fork (.var 0) (Tree.quoteFO key)))
      (r15NetTableF rest) (Tree.quoteFO value) .leaf

def r15NetTableProg (rows : List (Tree × Tree)) : List Tree.FO :=
  garProg ++ [r15NetTableF rows]

def r15NetTableCode (rows : List (Tree × Tree)) : Tree :=
  Tree.fxEntry (r15NetTableProg rows) 4

/-- Cost of constructing a literal in the first-order compiler. -/
def r15NetQuoteW : Tree → Nat
  | .leaf => 1
  | .stem t => r15NetQuoteW t + 9
  | .fork a b => r15NetQuoteW a + r15NetQuoteW b + 17

/-- Exact tree cost before the fixed 18-step entry overhead. -/
def r15NetTableW : List (Tree × Tree) → Tree → Nat
  | [], _ => 1
  | (key,value)::rest, q =>
    let probe := 17 + r15NetQuoteW key + 17 + garEqW q key + 163
    if q = key then probe + r15NetQuoteW value + 130
    else probe + r15NetTableW rest q + 26

theorem r15NetQuote_run (P : List Tree.FO) (env : List Tree) (t : Tree) :
    ∃ k, Tree.gcRunC P env (Tree.quoteFO t) t k (r15NetQuoteW t) := by
  induction t with
  | leaf => exact ⟨_,.leaf⟩
  | stem t ih => obtain ⟨k,h⟩ := ih; exact ⟨_,.stem h⟩
  | fork a b ia ib =>
    obtain ⟨ka,ha⟩ := ia
    obtain ⟨kb,hb⟩ := ib
    exact ⟨_,.fork ha hb⟩

/-- Preserve exact weights when adjoining the finite selector to the old table. -/
theorem r15NetTable_lift (rows : List (Tree × Tree))
    {env : List Tree} {e : Tree.FO} {r : Tree} {k w : Nat}
    (h : Tree.gcRunC garProg env e r k w) :
    Tree.gcRunC (r15NetTableProg rows) env e r k w := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.gcRunC.call ia _ ib
    unfold r15NetTableProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem r15NetTable_run (rows : List (Tree × Tree)) (q : Tree) :
    ∀ rest, ∃ k, Tree.gcRunC (r15NetTableProg rows) [q]
      (r15NetTableF rest) (r15NetLookup rest q) k (r15NetTableW rest q) := by
  intro rest
  induction rest with
  | nil => exact ⟨_,.leaf⟩
  | cons row rest ih =>
    obtain ⟨key,value⟩ := row
    obtain ⟨ke,he⟩ := garEq_run q key
    have he' := r15NetTable_lift rows he
    obtain ⟨kq,hq⟩ := r15NetQuote_run (r15NetTableProg rows) [q] key
    have hp := Tree.gcRunC.call (Tree.gcRunC.fork (Tree.gcRunC.var (i := 0) (by rfl)) hq)
      (show (r15NetTableProg rows)[0]? = some garEqF from rfl) he'
    by_cases h : q = key
    · rw [decide_eq_true h] at hp
      obtain ⟨kv,hv⟩ := r15NetQuote_run (r15NetTableProg rows) [.leaf,q] value
      refine ⟨(1+kq+1+ke+1)+kv+1,?_⟩
      simpa only [r15NetTableF,r15NetLookup,r15NetTableW,h,ite_true,gtBool,
        Nat.mul_zero,Nat.zero_add,Nat.add_assoc] using
        Tree.gcRunC.caseStem (e0 := r15NetTableF rest) (e2 := .leaf) hp hv
    · rw [decide_eq_false h] at hp
      obtain ⟨kr,hr⟩ := ih
      refine ⟨(1+kq+1+ke+1)+kr+1,?_⟩
      simpa only [r15NetTableF,r15NetLookup,r15NetTableW,h,ite_false,gtBool,
        Nat.mul_zero,Nat.zero_add,Nat.add_assoc] using
        Tree.gcRunC.caseLeaf (e1 := Tree.quoteFO value) (e2 := .leaf) hp hr

/-- Every table is total on *all* raw input trees, with an exact operational cost. -/
theorem r15NetTable_evalC (rows : List (Tree × Tree)) (q : Tree) :
    Tree.EvalC (r15NetTableCode rows) q (r15NetLookup rows q)
      (r15NetTableW rows q + 18) := by
  obtain ⟨k,h⟩ := r15NetTable_run rows q rows
  exact gcEntry_sim (show (r15NetTableProg rows)[4]? = some (r15NetTableF rows) from rfl) h

theorem r15NetTable_exact (rows : List (Tree × Tree)) (q r : Tree) :
    Tree.Eval (r15NetTableCode rows) q r ↔ r = r15NetLookup rows q :=
  ⟨fun h => Tree.Eval.det h (r15NetTable_evalC rows q).eval,
    fun h => h ▸ (r15NetTable_evalC rows q).eval⟩

/-- A positive allowance can be enlarged without changing an existing witness. -/
def r15NetPaid (code input output : Tree) (budget : Nat) : Prop :=
  ∃ steps, Tree.EvalC code input output steps ∧ steps ≤ budget

theorem r15NetPaid_mono {code input output : Tree} {k l : Nat}
    (h : k ≤ l) : r15NetPaid code input output k → r15NetPaid code input output l := by
  rintro ⟨steps,hr,hk⟩
  exact ⟨steps,hr,by omega⟩

theorem r15NetTable_paid_iff (rows : List (Tree × Tree)) (q r : Tree) (budget : Nat) :
    r15NetPaid (r15NetTableCode rows) q r budget ↔
      r = r15NetLookup rows q ∧ r15NetTableW rows q + 18 ≤ budget := by
  constructor
  · rintro ⟨steps,hr,hk⟩
    obtain ⟨he,hs⟩ := Tree.EvalC.det hr (r15NetTable_evalC rows q)
    exact ⟨he,by omega⟩
  · rintro ⟨rfl,hk⟩
    exact ⟨_,r15NetTable_evalC rows q,hk⟩

end Gat
end TreeCalculus

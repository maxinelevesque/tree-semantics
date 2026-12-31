/-
# Finite families of native logical checking agents

The index selects an actual GAT presentation, not a Boolean tag on a common
assumed theory. `r15NetChecker_spec` and `r15NetChecker_bad_index` give a total
compiled dispatch on raw indices and typed judgements/certificates. The search
runs each supplied candidate through this same checker. Soundness is inherited
from the actual GAT derivation induction, with semantic validity stated only
for models of the selected presentation.

Not proved here. This does not extend every round-14 modal production to Fin n,
construct distinct classifying topoi, or compile a complete GAT certificate
enumerator. The finite-list search is complete for its supplied candidate list.
The native core has no external communication dependency.
-/
import TreeCalculus.GatNetwork15Codec
import TreeCalculus.GatUpd
import TreeCalculus.GatMorphComp
import TreeCalculus.GatMigHom

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem r15NetIndex_inj {n : Nat} {i j : Fin n} (h : r15NetIndex i = r15NetIndex j) : i = j := by
  have hd := congrArg (r15NetDecode n) h
  simpa only [r15NetDecode_index,Option.some.injEq] using hd

def r15NetSchemeRows {n : Nat} (P : Fin n → Pres) : List (Tree × Tree) :=
  List.ofFn fun i => (r15NetIndex i,.stem (gtPres (P i)))

theorem r15NetLookup_hit (rows : List (Tree × Tree)) (q v : Tree)
    (hm : (q,v) ∈ rows) (hall : ∀ row ∈ rows, q = row.1 → row.2 = v) :
    r15NetLookup rows q = v := by
  revert hm hall
  induction rows with
  | nil => intro hm hall; simp at hm
  | cons row rest ih =>
    intro hm hall
    by_cases h : q = row.1
    · simp only [r15NetLookup,h,ite_true]
      exact hall row (by simp) h
    · simp only [r15NetLookup,h,ite_false]
      apply ih
      · exact (List.mem_cons.1 hm).resolve_left (fun he => h (congrArg Prod.fst he))
      · intro r hr he
        exact hall r (List.mem_cons_of_mem row hr) he

theorem r15NetLookup_miss (rows : List (Tree × Tree)) (q : Tree)
    (h : ∀ row ∈ rows, q ≠ row.1) : r15NetLookup rows q = .leaf := by
  revert h
  induction rows with
  | nil => intro h; rfl
  | cons row rest ih =>
    intro h
    rw [r15NetLookup,ite_eq_right (h row (by simp))]
    exact ih (fun r hr => h r (List.mem_cons_of_mem row hr))

theorem r15NetScheme_lookup {n : Nat} (P : Fin n → Pres) (q : Tree) :
    r15NetLookup (r15NetSchemeRows P) q =
      match r15NetDecode n q with
      | none => .leaf
      | some i => .stem (gtPres (P i)) := by
  cases hd : r15NetDecode n q with
  | none =>
    apply r15NetLookup_miss
    intro row hr he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hr
    change q = r15NetIndex i at he
    have hh := r15NetDecode_index i
    rw [← he,hd] at hh
    cases hh
  | some i =>
    have hq := r15NetDecode_code hd
    subst q
    apply r15NetLookup_hit
    · exact List.mem_ofFn.2 ⟨i,rfl⟩
    · intro row hr he
      obtain ⟨j,rfl⟩ := List.mem_ofFn.1 hr
      have hij := r15NetIndex_inj he
      subst j
      rfl

/-- Query format: index, judgement, certificate. Invalid outer query/dispatch
shapes fail closed. The specification uses typed judgement/certificate encodings;
canonical validation of arbitrary raw proof payloads is not asserted. -/
def r15NetCheckerF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 31 (.var 1)) .leaf
      (.case (.var 1) .leaf .leaf
        (.call 5 (.fork (.var 2) (.fork (.var 1) (.var 0))))) .leaf)

/-- Runtime finite-list search; the supplied candidates are not prechecked. -/
def r15NetAnyF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case
          (.call 32 (.fork (.var 5) (.fork (.var 3) (.var 1))))
          (.call 33 (.fork (.var 5) (.fork (.var 3) (.var 0))))
          (.stem .leaf) .leaf)))

def r15NetAgentProg {n : Nat} (P : Fin n → Pres) : List Tree.FO :=
  gtProg ++ [r15NetTableF (r15NetSchemeRows P),r15NetCheckerF,r15NetAnyF]

def r15NetChecker {n : Nat} (P : Fin n → Pres) : Tree := Tree.fxEntry (r15NetAgentProg P) 32

def r15NetSearch {n : Nat} (P : Fin n → Pres) : Tree := Tree.fxEntry (r15NetAgentProg P) 33

def r15NetQuery (index : Tree) (J : Judgement) (d : Deriv) : Tree :=
  .fork index (.fork (gtJ J) (gtDeriv d))

theorem r15NetAgent_lift {n : Nat} (P : Fin n → Pres)
    {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run gtProg env e r) :
    Tree.Run (r15NetAgentProg P) env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.Run.call ia _ ib
    unfold r15NetAgentProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem r15NetAgent_table_run {n : Nat} (P : Fin n → Pres) (q : Tree) :
    ∀ rows, Tree.Run (r15NetAgentProg P) [q] (r15NetTableF rows) (r15NetLookup rows q) := by
  intro rows
  induction rows with
  | nil => exact .leaf
  | cons row rest ih =>
    obtain ⟨key,value⟩ := row
    have he := r15NetAgent_lift P (gtEq_run q key)
    have hp : Tree.Run (r15NetAgentProg P) [q]
        (.call 0 (.fork (.var 0) (Tree.quoteFO key))) (gtBool (decide (q = key))) :=
      Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
        (Tree.quoteFO_run (r15NetAgentProg P) [q] key)) rfl he
    by_cases h : q = key
    · rw [decide_eq_true h] at hp
      simpa only [r15NetTableF,r15NetLookup,h,ite_true,gtBool] using
        Tree.Run.caseStem (e0 := r15NetTableF rest) (e2 := .leaf) hp
          (Tree.quoteFO_run (r15NetAgentProg P) [.leaf,q] value)
    · rw [decide_eq_false h] at hp
      simpa only [r15NetTableF,r15NetLookup,h,ite_false,gtBool] using
        Tree.Run.caseLeaf (e1 := Tree.quoteFO value) (e2 := .leaf) hp ih

/-- Explicit compiled-code result for arbitrary raw indices. -/
def r15NetCheckB {n : Nat} (P : Fin n → Pres) (index : Tree) (J : Judgement) (d : Deriv) : Bool :=
  match r15NetDecode n index with
  | none => false
  | some i => check (P i) J d

theorem r15NetChecker_run {n : Nat} (P : Fin n → Pres) (index : Tree) (J : Judgement) (d : Deriv) :
    Tree.Run (r15NetAgentProg P) [r15NetQuery index J d] r15NetCheckerF
      (gtBool (r15NetCheckB P index J d)) := by
  have ht := r15NetAgent_table_run P index (r15NetSchemeRows P)
  rw [r15NetScheme_lookup] at ht
  cases hd : r15NetDecode n index with
  | none =>
    rw [hd] at ht
    simp only [r15NetCheckB,hd]
    unfold r15NetCheckerF r15NetQuery
    apply Tree.Run.caseFork (Tree.Run.var rfl)
    exact Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.var rfl) rfl ht) Tree.Run.leaf
  | some i =>
    rw [hd] at ht
    have hc := r15NetAgent_lift P (gtChk_run (P i) d J)
    simp only [r15NetCheckB,hd]
    unfold r15NetCheckerF r15NetQuery
    apply Tree.Run.caseFork (Tree.Run.var rfl)
    apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.var rfl) rfl ht)
    apply Tree.Run.caseFork (Tree.Run.var rfl)
    exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hc

/-- Compilation is derived from the run; no endpoint specification is a record field. -/
theorem r15NetChecker_eval {n : Nat} (P : Fin n → Pres) (index : Tree) (J : Judgement) (d : Deriv) :
    Tree.Eval (r15NetChecker P) (r15NetQuery index J d) (gtBool (r15NetCheckB P index J d)) := by
  obtain ⟨k,w,h⟩ := Tree.gcRunC_of_run (r15NetChecker_run P index J d)
  exact (gcEntry_sim (show (r15NetAgentProg P)[32]? = some r15NetCheckerF from rfl) h).eval

theorem r15NetIndexed_eval {n : Nat} (P : Fin n → Pres) (i : Fin n) (J : Judgement) (d : Deriv) :
    Tree.Eval (r15NetChecker P) (r15NetQuery (r15NetIndex i) J d) (gtBool (check (P i) J d)) := by
  simpa only [r15NetCheckB,r15NetDecode_index] using r15NetChecker_eval P (r15NetIndex i) J d

theorem r15NetChecker_spec {n : Nat} (P : Fin n → Pres) (index : Tree) (J : Judgement) (d : Deriv) :
    Tree.Eval (r15NetChecker P) (r15NetQuery index J d) Tree.tt ↔
      ∃ i : Fin n, index = r15NetIndex i ∧ check (P i) J d = true := by
  have he := r15NetChecker_eval P index J d
  constructor
  · intro h
    have hv := Tree.Eval.det h he
    cases hd : r15NetDecode n index with
    | none => simp [r15NetCheckB,hd,gtBool,Tree.tt] at hv
    | some i =>
      refine ⟨i,r15NetDecode_code hd,?_⟩
      cases hc : check (P i) J d with
      | false => simp [r15NetCheckB,hd,hc,gtBool,Tree.tt] at hv
      | true => rfl
  · rintro ⟨i,rfl,hc⟩
    simpa only [r15NetCheckB,r15NetDecode_index,hc,gtBool,Tree.tt] using he

theorem r15NetChecker_bad_index {n : Nat} (P : Fin n → Pres) (index : Tree)
    (h : r15NetDecode n index = none) (J : Judgement) (d : Deriv) :
    Tree.Eval (r15NetChecker P) (r15NetQuery index J d) Tree.ff := by
  simpa only [r15NetCheckB,h,gtBool,Tree.ff] using r15NetChecker_eval P index J d

theorem r15NetChecker_sound {n : Nat} {P : Fin n → Pres} {index : Tree} {J : Judgement} {d : Deriv}
    (h : Tree.Eval (r15NetChecker P) (r15NetQuery index J d) Tree.tt) :
    ∃ i : Fin n, index = r15NetIndex i ∧ Derivable (P i) J := by
  obtain ⟨i,hi,hd⟩ := (r15NetChecker_spec P index J d).1 h
  exact ⟨i,hi,check_sound d hd⟩

theorem r15NetChecker_semantic {n : Nat} {P : Fin n → Pres} (i : Fin n)
    {V : Type} [Inhabited V] (M : Model V) (hP : (P i).scoped = true) (hM : M.IsModel (P i))
    {J : Judgement} {d : Deriv}
    (h : Tree.Eval (r15NetChecker P) (r15NetQuery (r15NetIndex i) J d) Tree.tt) : M.Holds J := by
  obtain ⟨j,hij,hd⟩ := r15NetChecker_sound h
  have he : i = j := r15NetIndex_inj hij
  subst j
  exact Model.sound hP hM hd

def r15NetSearchInput (index : Tree) (J : Judgement) (ds : List Deriv) : Tree :=
  .fork index (.fork (gtJ J) (Tree.encEnv (ds.map gtDeriv)))

theorem r15NetAny_run {n : Nat} (P : Fin n → Pres) (index : Tree) (J : Judgement) :
    ∀ ds : List Deriv, Tree.Run (r15NetAgentProg P) [r15NetSearchInput index J ds] r15NetAnyF
      (gtBool (ds.any (r15NetCheckB P index J))) := by
  intro ds
  induction ds with
  | nil =>
    unfold r15NetAnyF r15NetSearchInput Tree.encEnv
    simp only [List.map_nil,List.any_nil]
    repeat gt_step
  | cons d ds ih =>
    have hc := r15NetChecker_run P index J d
    cases hb : r15NetCheckB P index J d
    · rw [hb] at hc
      simp only [List.any_cons,hb,Bool.false_or]
      unfold r15NetAnyF r15NetSearchInput
      simp only [List.map_cons,Tree.encEnv]
      apply Tree.Run.caseFork (Tree.Run.var rfl)
      apply Tree.Run.caseFork (Tree.Run.var rfl)
      apply Tree.Run.caseFork (Tree.Run.var rfl)
      apply Tree.Run.caseLeaf
      · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hc
      · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ih
    · rw [hb] at hc
      simp only [List.any_cons,hb,Bool.true_or]
      unfold r15NetAnyF r15NetSearchInput
      simp only [List.map_cons,Tree.encEnv]
      apply Tree.Run.caseFork (Tree.Run.var rfl)
      apply Tree.Run.caseFork (Tree.Run.var rfl)
      apply Tree.Run.caseFork (Tree.Run.var rfl)
      apply Tree.Run.caseStem
      · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hc
      · exact Tree.Run.stem Tree.Run.leaf

theorem r15NetSearch_eval {n : Nat} (P : Fin n → Pres) (index : Tree) (J : Judgement) (ds : List Deriv) :
    Tree.Eval (r15NetSearch P) (r15NetSearchInput index J ds)
      (gtBool (ds.any (r15NetCheckB P index J))) := by
  obtain ⟨k,w,h⟩ := Tree.gcRunC_of_run (r15NetAny_run P index J ds)
  exact (gcEntry_sim (show (r15NetAgentProg P)[33]? = some r15NetAnyF from rfl) h).eval

theorem r15NetSearch_spec {n : Nat} (P : Fin n → Pres) (i : Fin n) (J : Judgement) (ds : List Deriv) :
    Tree.Eval (r15NetSearch P) (r15NetSearchInput (r15NetIndex i) J ds) Tree.tt ↔
      ∃ d ∈ ds, check (P i) J d = true := by
  have he := r15NetSearch_eval P (r15NetIndex i) J ds
  have hb : r15NetCheckB P (r15NetIndex i) J = check (P i) J := by
    funext d
    simp only [r15NetCheckB,r15NetDecode_index]
  rw [hb] at he
  constructor
  · intro h
    have hd := Tree.Eval.det h he
    cases ha : ds.any (check (P i) J)
    · simp [ha,gtBool,Tree.tt] at hd
    · exact List.any_eq_true.1 ha
  · intro h
    rw [List.any_eq_true.2 h] at he
    exact he

/-- Logical concepts retain their origin, proof and private history before messaging. -/
structure r15NetConcept (n : Nat) where
  origin : Fin n
  judgement : Judgement
  derivation : Deriv
  privateHistory : Bool

/-- Effective concept presentation; private history is retained here, not necessarily sent. -/
def r15NetPresent {n : Nat} (c : r15NetConcept n) : Tree :=
  .fork (r15NetQuery (r15NetIndex c.origin) c.judgement c.derivation) (gtBool c.privateHistory)

end Gat
end TreeCalculus

import TreeCalculus.GatAffinePushControllerReport

namespace TreeCalculus.Gat

/-- Keep the unprocessed suffix, including the first unaffordable or false
test. Affordability takes precedence when both causes apply. -/
structure r15APStop where
  paid : List (Bool × Nat)
  rest : List (Bool × Nat)
  credit : Nat

def r15APStop.answer (s : r15APStop) : Option Nat :=
  if s.rest.isEmpty then some s.credit else none

def r15APDiagnose : List (Bool × Nat) → Nat → r15APStop
  | [], F => ⟨[], [], F⟩
  | (ok, c) :: l, F =>
    if c ≤ F ∧ ok = true then
      let s := r15APDiagnose l (F-c)
      { s with paid := (ok, c) :: s.paid }
    else ⟨[], (ok, c) :: l, F⟩

def r15APStop.Valid (s : r15APStop) (l : List (Bool × Nat)) (F : Nat) :=
  l = s.paid ++ s.rest ∧ (∀ p ∈ s.paid, p.1 = true) ∧
  (s.paid.map Prod.snd).sum + s.credit = F ∧
  (∀ ok c t, s.rest = (ok,c) :: t → s.credit < c ∨ (c ≤ s.credit ∧ ok = false))

theorem r15APDiagnose_exact (l : List (Bool × Nat)) (F : Nat) :
    (r15APDiagnose l F).Valid l F ∧ (r15APDiagnose l F).answer = r15APDebit l F := by
  induction l generalizing F with
  | nil => simp [r15APDiagnose, r15APStop.Valid, r15APStop.answer, r15APDebit]
  | cons p l ih =>
    rcases p with ⟨ok,c⟩
    obtain ⟨⟨hs,hp,ht,hf⟩, ha⟩ := ih (F-c)
    by_cases hc : c ≤ F
    · cases ok with
      | true =>
        simp only [r15APDiagnose, hc, and_self, ite_true, r15APDebit, r15APStop.Valid,
          List.cons_append, List.map_cons, List.sum_cons]
        refine ⟨⟨congrArg (List.cons (true,c)) hs, ?_, by omega, hf⟩, ha⟩
        intro p h
        rcases List.mem_cons.mp h with rfl | h
        · rfl
        exact hp _ h
      | false => simp [r15APDiagnose, r15APStop.Valid, r15APStop.answer, r15APDebit, hc]
    · simp [r15APDiagnose, r15APStop.Valid, r15APStop.answer, r15APDebit, hc, Nat.lt_of_not_ge hc]

/-- Every raw-table run has a diagnosis. The host reconstructs it from
the instance, test order and credit. The old tree returns its erasure. -/
theorem r15APDiagnose_run {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (F : Nat) (t : Tree) :
    ∃ ans d, Tree.EvalC r15APRealizer (.fork (Tree.num F) (.fork (r15APInstance G b) t)) ans d ∧
      d ≤ (m + 1) * r15APTestStep n + 3000 * r15APSize t + 3018 ∧
      ((r15APLenOkT t (Tree.num n) = false ∧ ans = .leaf) ∨
       ∃ a : r15AffineAssignment n, t = r15APTableCode (Array.ofFn a) ∧
         let l := (List.ofFn (r15APTriple G b)).map (r15APTripleOutcome a)
         (r15APDiagnose l F).Valid l F ∧ ans = r15APOptNum (r15APDiagnose l F).answer) := by
  obtain ⟨ans,d,h,hc,hd⟩ := r15APCT_tests_run G b F t
  refine ⟨ans,d,h,hd,?_⟩
  rcases hc with hbad | ⟨a,ha,he⟩
  · exact Or.inl hbad
  · exact Or.inr ⟨a,ha,(r15APDiagnose_exact _ F).1,
      he.trans (congrArg r15APOptNum (r15APDiagnose_exact _ F).2.symm)⟩

/-- The witness conditions determine the whole diagnostic, including the
order of the paid tests and the credit available at the stopping point. -/
theorem r15APDiagnose_unique (s : r15APStop) (l : List (Bool × Nat)) (F : Nat)
    (h : s.Valid l F) : r15APDiagnose l F = s := by
  obtain ⟨paid,rest,credit⟩ := s
  obtain ⟨rfl,hp,hs,hf⟩ := h
  change ∀ p ∈ paid, p.1 = true at hp
  change (paid.map Prod.snd).sum + credit = F at hs
  change ∀ ok c t, rest = (ok,c) :: t → credit < c ∨ (c ≤ credit ∧ ok = false) at hf
  change r15APDiagnose (paid ++ rest) F = _
  induction paid generalizing F with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.zero_add] at hs
    subst F
    cases rest with
    | nil => rfl
    | cons p t =>
      rcases p with ⟨ok,c⟩
      have hn : ¬ (c ≤ credit ∧ ok = true) := by
        intro ha
        rcases hf ok c t rfl with h | h
        · exact Nat.not_le.mpr h ha.1
        · simp [h.2] at ha
      simp [r15APDiagnose,hn]
  | cons p ps ih =>
    rcases p with ⟨ok,c⟩
    have ho : ok = true := hp _ List.mem_cons_self
    subst ok
    simp only [List.map_cons,List.sum_cons] at hs
    have step := ih (F-c) (fun p h => hp p (List.mem_cons_of_mem _ h)) (by omega)
    simp [r15APDiagnose,show c ≤ F by omega,step]

end TreeCalculus.Gat

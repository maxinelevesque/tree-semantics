/-
Additive cell counts on the indirection quotient. The multiplicity
calculation follows IxRevSalSubst. A resolved wire has exactly one use
outside its defining equation, even when that use is in the interface.
-/
import TreeCalculus.IxRevSalNetSquare

namespace TreeCalculus.Ix.Rev.Sal.Net.Cells

private theorem sum_affine (ts : List A) (a b c : A → Nat) (k : Nat)
    (h : ∀ t ∈ ts, a t = b t + c t * k) :
    (ts.map a).sum = (ts.map b).sum + (ts.map c).sum * k := by
  induction ts with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_mul, Nat.add_zero]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h t List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), Nat.add_mul]
    omega

private theorem names_count_sum (ts : List (Term K)) (n : Nat) :
    (ts.flatMap Term.names).count n = (ts.map (fun t => t.names.count n)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.flatMap_cons, List.count_append,
      List.map_cons, List.sum_cons, ih]


def term (w : K → Nat) : Term K → Nat
  | .name _ => 0
  | .agent k ts => w k + (ts.map (term w)).sum

def eqn (w : K → Nat) : Equation K → Nat :=
  Quotient.lift (fun p => term w p.1 + term w p.2) (by
    intro p q h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, h₂]
    · simp only [h₁, h₂, Nat.add_comm])

theorem eqn_mk (w : K → Nat) (a b : Term K) :
    eqn w (Equation.mk a b) = term w a + term w b := rfl

def total (w : S.Kind → Nat) (c : Configuration S) :=
  (c.interface.map (term w)).sum + (c.equations.map (eqn w)).sum

private theorem renameT (w : K → Nat) (f : Nat → Nat) (t : Term K) :
    term w (t.rename f) = term w t := by
  cases t with
  | name n => simp [Term.rename, term]
  | agent k ts =>
    rw [Term.rename, term, term, List.map_map]
    exact congrArg (fun l : List Nat => w k + l.sum)
      (List.map_congr_left (fun t _ => renameT w f t))
termination_by t

private theorem renameE (w : K → Nat) (f : Nat → Nat) (e : Equation K) :
    eqn w (e.rename f) = eqn w e := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change term w (p.1.rename f) + term w (p.2.rename f) = term w p.1 + term w p.2
    rw [renameT, renameT]

private theorem substT (w : K → Nat) (x : Nat) (u t : Term K) :
    term w (Term.subst x u t) = term w t + t.names.count x * term w u := by
  cases t with
  | name n =>
    by_cases h : n = x
    · subst n
      simp [Term.subst, term, Term.names]
    · simp [Term.subst, term, Term.names, h]
  | agent k ts =>
    rw [Term.subst, term, term, Term.names_agent, names_count_sum, List.map_map]
    simp only [Function.comp_def]
    rw [sum_affine ts _ (term w) (fun a => a.names.count x) (term w u)
      (fun a _ => substT w x u a), Nat.add_assoc]
termination_by t

private theorem substE (w : K → Nat) (x : Nat) (u : Term K) (e : Equation K) :
    eqn w (e.subst x u) = eqn w e + e.count x * term w u := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change term w (Term.subst x u p.1) + term w (Term.subst x u p.2) =
      term w p.1 + term w p.2 + (p.1.names.count x + p.2.names.count x) * term w u
    rw [substT, substT, Nat.add_mul]
    omega

private theorem substC (w : S.Kind → Nat) (x : Nat) (u : Term S.Kind) (c : Configuration S) :
    total w (c.subst x u) = total w c + c.count x * term w u := by
  unfold total Configuration.subst Configuration.count
  rw [names_count_sum]
  simp only [List.map_map, Function.comp_def]
  rw [sum_affine c.interface _ _ _ _ (fun t _ => substT w x u t),
    sum_affine c.equations _ _ _ _ (fun e _ => substE w x u e), Nat.add_mul]
  omega

private theorem perm (w : S.Kind → Nat) {c d : Configuration S} (h : c.Equiv d) :
    total w c = total w d := by
  unfold total
  rw [h.1, (h.2.map (eqn w)).sum_nat]

private theorem le_sum_of_mem (ns : List Nat) (n : Nat) (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => cases h
  | cons a ns ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have hh := ih h
      omega


private theorem wire (w : S.Kind → Nat) {c d : Configuration S} (h : Indirection c d) :
    total w c = total w d := by
  obtain ⟨x, u, rest, hxu, hx, hc, _, he, hi, ho⟩ := h
  let a : Configuration S := ⟨c.interface, rest⟩
  have hs : ∀ n, c.count n = a.count n + (Term.name (K := S.Kind) x).names.count n + u.names.count n := by
    intro n
    unfold Configuration.count
    rw [(he.map (Equation.count n)).sum_nat]
    change (c.interface.flatMap Term.names).count n +
      ((Term.name (K := S.Kind) x).names.count n + u.names.count n +
      (rest.map (Equation.count n)).sum) = _
    change _ = (c.interface.flatMap Term.names).count n +
      (rest.map (Equation.count n)).sum + _ + _
    omega
  have hd : d.Equiv (a.subst x u) := ⟨hi, ho⟩
  have hu : u.names.count x = 0 := List.count_eq_zero.mpr hxu
  have hxpos : 0 < a.count x := by
    rcases hx with hx | ⟨e, he, hx⟩
    · have hh := List.count_pos_iff.mpr hx
      change 0 < (c.interface.flatMap Term.names).count x + (rest.map (Equation.count x)).sum
      omega
    · have hh := (Equation.occurs_iff_count_pos e x).mp hx
      have hl := le_sum_of_mem (rest.map (Equation.count x)) (e.count x)
        (List.mem_map.mpr ⟨e, he, rfl⟩)
      change 0 < (c.interface.flatMap Term.names).count x + (rest.map (Equation.count x)).sum
      omega
  have hcx := hs x
  have hnx : (Term.name (K := S.Kind) x).names.count x = 1 := by simp [Term.names]
  have hbound : c.count x ≤ 2 := hc.2.2 x
  have hax : a.count x = 1 := by omega
  rw [perm w hd, substC, hax, Nat.one_mul]
  unfold total
  rw [(he.map (eqn w)).sum_nat]
  change _ + (term w (.name x) + term w u + (rest.map (eqn w)).sum) =
    (c.interface.map (term w)).sum + (rest.map (eqn w)).sum + term w u
  rw [term]
  omega

theorem invariant (w : S.Kind → Nat) {c d : Configuration S} (h : Equivalent c d) :
    total w c = total w d := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij
  | indirection h => exact wire w h
  | alpha h =>
    obtain ⟨π, _, he⟩ := h
    rw [← perm w he]
    unfold total Configuration.rename
    simp only [List.map_map, Function.comp_def, renameT, renameE]

end TreeCalculus.Ix.Rev.Sal.Net.Cells

namespace TreeCalculus.Ix.Rev.Sal.Net.Overlap

def fCells (c : Configuration signature) :=
  Cells.total (fun sym => if (sym : Kind) = .f then 1 else 0) c

/-- Each arm adds one f. Only the singleton arms already contain one.
The counts apply to every presentation of the indicated classes. -/
theorem peak_inventory (b : Bool) {r s t p a d : Configuration signature}
    (hr : Equivalent r sourceR) (hs : Equivalent s sourceS) (ht : Equivalent t target)
    (hp : Equivalent p Square.top) (ha : Equivalent a (Square.arm b))
    (hd : Equivalent d Square.bottom) :
    fCells r = 0 ∧ fCells s = 0 ∧ fCells t = 1 ∧
    fCells p = 0 ∧ fCells a = 1 ∧ fCells d = 2 := by
  unfold fCells
  rw [Cells.invariant _ hr, Cells.invariant _ hs, Cells.invariant _ ht,
    Cells.invariant _ hp, Cells.invariant _ ha, Cells.invariant _ hd]
  have ct (w : Kind → Nat) (sym : Kind) (ts : List (Term Kind)) :
      Cells.term w (.agent sym ts) = w sym + (ts.map (Cells.term w)).sum :=
    Cells.term.eq_2 w sym ts
  have er : pairR.equation = Equation.mk (K := signature.Kind) (.agent .a [.name 10]) (.agent .b []) := rfl
  have es : pairS.equation = Equation.mk (K := signature.Kind) (.agent .k [.name 10]) (.agent .l [ground]) := rfl
  cases b <;> simp only [Cells.total, Cells.term.eq_1, Cells.eqn_mk, sourceR, sourceS, target,
    er, es, Square.top, Square.arm, Square.bottom, Square.cfg, Square.active, Square.arg, ground, sprout,
    Bool.not_true, Bool.not_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Bool.false_eq_true, ↓reduceIte]
  all_goals
    repeat' first | erw [ct] | erw [List.map_cons] | erw [List.map_nil] | erw [List.sum_cons] | erw [List.sum_nil] | erw [Cells.term.eq_1]
    decide +kernel

end TreeCalculus.Ix.Rev.Sal.Net.Overlap

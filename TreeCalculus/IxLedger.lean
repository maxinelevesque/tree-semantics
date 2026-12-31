/-
# Enumeration-independent weighted agent counts

`Support` is a duplicate-free enumeration of precisely the present agents.
**`support_exists`** extracts such an enumeration from `WF.finite`.
**`total_independent`** proves independence of its order, and **`count_eq`**
computes the integer-valued `count` using any support witness. Negative weights
are allowed. `agentCount`, `portCount`, and `footprint` specialize the weights
to one, arity plus one, and arity minus one respectively. The last is the
[disp] footprint identity of `docs/interaction-nets/disp-ic.md` §3.6.

Not proved here. The firing and run laws are in `IxLedgerFire` and
`IxLedgerRun`. No connected-component footprint law, finiteness of arbitrary
function stores, or comparison with an evaluator is asserted. On stores of
infinite support `count` is assigned zero; every ledger theorem requires a
finite support witness or `WF`.
-/
import TreeCalculus.IxFiring

namespace TreeCalculus.Ix.Ledger

/-- A duplicate-free list containing exactly the present names. -/
def Support {S : Signature} (N : Net S) (ns : List Name) : Prop :=
  ns.Nodup ∧ ∀ a, (N.agents a).isSome ↔ a ∈ ns

private def uniqueNames : List Name → List Name
  | [] => []
  | a :: ns => if a ∈ uniqueNames ns then uniqueNames ns else a :: uniqueNames ns

private theorem uniqueNames_mem (a : Name) (ns : List Name) :
    a ∈ uniqueNames ns ↔ a ∈ ns := by
  induction ns generalizing a with
  | nil => simp [uniqueNames]
  | cons b ns ih =>
    simp only [uniqueNames]
    split
    · rename_i hb
      rw [ih a]
      have hb' := (ih b).mp hb
      simp only [List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hb') id⟩
    · simp only [List.mem_cons, ih a]

private theorem uniqueNames_nodup (ns : List Name) : (uniqueNames ns).Nodup := by
  induction ns with
  | nil => exact List.nodup_nil
  | cons a ns ih =>
    simp only [uniqueNames]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption, ih⟩

/-- `WF.finite` suffices; its original list may contain duplicates. -/
theorem support_exists {S : Signature} {N : Net S} (h : WF N) :
    ∃ ns, Support N ns := by
  obtain ⟨ns, hn⟩ := h.finite
  exact ⟨uniqueNames ns, uniqueNames_nodup ns,
    fun a => (hn a).trans (uniqueNames_mem a ns).symm⟩

/-- Absent cells contribute zero. -/
def cellWeight {K : Type} (w : K → Int) : Option K → Int
  | none => 0
  | some k => w k

/-- Sum over a specified enumeration; correctness requires `Support`. -/
def total {S : Signature} (w : S.Kind → Int) (N : Net S) (ns : List Name) : Int :=
  (ns.map fun a => cellWeight w (N.agents a)).sum

private theorem sum_perm {A : Type} (f : A → Int) {xs ys : List A}
    (h : xs.Perm ys) : (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; rw [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Changing the duplicate-free support enumeration does not change the sum. -/
theorem total_independent {S : Signature} (w : S.Kind → Int) {N : Net S}
    {xs ys : List Name} (hx : Support N xs) (hy : Support N ys) :
    total w N xs = total w N ys := by
  apply sum_perm
  exact (List.perm_ext_iff_of_nodup hx.1 hy.1).mpr
    (fun a => (hx.2 a).symm.trans (hy.2 a))

/-- Weighted count of a finite store, extended by zero to infinite stores. -/
noncomputable def count {S : Signature} (w : S.Kind → Int) (N : Net S) : Int := by
  classical
  exact if h : ∃ ns, Support N ns then total w N (Classical.choose h) else 0

/-- Calculate `count` from any duplicate-free support witness. -/
theorem count_eq {S : Signature} (w : S.Kind → Int) {N : Net S}
    {ns : List Name} (h : Support N ns) : count w N = total w N ns := by
  classical
  unfold count
  rw [dite_eq_left ⟨ns, h⟩]
  exact total_independent w (Classical.choose_spec _) h

/-- Number of agents, interpreted as an integer. -/
noncomputable def agentCount {S : Signature} (N : Net S) : Int := count (fun _ => 1) N

/-- Number of cell ports (principal plus auxiliaries), excluding free ports. -/
noncomputable def portCount {S : Signature} (N : Net S) : Int :=
  count (fun k => (S.arity k : Int) + 1) N

/-- [disp] Sum of auxiliary arity minus one, without a component law. -/
noncomputable def footprint {S : Signature} (N : Net S) : Int :=
  count (fun k => (S.arity k : Int) - 1) N

private theorem weight_identity {S : Signature} (N : Net S) (ns : List Name) :
    total (fun k => (S.arity k : Int) - 1) N ns =
      total (fun k => (S.arity k : Int) + 1) N ns - 2 * total (fun _ => 1) N ns := by
  induction ns with
  | nil => simp [total]
  | cons a ns ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    cases N.agents a <;> simp only [cellWeight] at ih ⊢ <;> omega

private theorem sum_ones (ns : List Name) :
    (ns.map (fun _ => (1 : Int))).sum = (ns.length : Int) := by
  induction ns with
  | nil => rfl
  | cons a ns ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, ih]; omega

/-- The unit-weight specialization really counts every present agent once. -/
theorem agentCount_eq {S : Signature} {N : Net S} {ns : List Name} (h : Support N ns) :
    agentCount N = (ns.length : Int) := by
  rw [agentCount, count_eq _ h]
  unfold total
  have hm : ns.map (fun n => cellWeight (fun _ => (1 : Int)) (N.agents n)) =
      ns.map (fun _ => (1 : Int)) := by
    apply List.map_congr_left
    intro n hn
    have hp := (h.2 n).mpr hn
    cases he : N.agents n with
    | none => simp [he] at hp
    | some k => rfl
  rw [hm]
  exact sum_ones ns

/-- The footprint is the cell-port count minus twice the agent count. -/
theorem footprint_identity {S : Signature} {N : Net S} (h : WF N) :
    footprint N = portCount N - 2 * agentCount N := by
  obtain ⟨ns, hn⟩ := support_exists h
  simp only [footprint, portCount, agentCount, count_eq _ hn]
  exact weight_identity N ns

end TreeCalculus.Ix.Ledger

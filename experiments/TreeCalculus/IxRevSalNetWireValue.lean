/-
An invariant for the singleton stem square. The constant-agent model
cannot see where a child is attached. Let l transmit its first argument
and k require true. A solution need only exist, with no interface pins.
This invariant concerns alpha and indirection, not interaction.
-/
import TreeCalculus.IxRevSalNetAncestry

namespace TreeCalculus.Ix.Rev.Sal.Net.Overlap.Wire

def value (ρ : Nat → Bool) : Term Kind → Bool
  | .name n => ρ n
  | .agent .k _ => true
  | .agent .l (t :: _) => value ρ t
  | _ => false

def Holds (ρ : Nat → Bool) : Equation Kind → Prop :=
  Quotient.lift (fun p => value ρ p.1 = value ρ p.2) (by
    intro p q h
    apply propext
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> simp only [a,b,eq_comm])

def Soluble (c : Configuration signature) := ∃ ρ, ∀ e ∈ c.equations, Holds ρ e

private theorem renamed (ρ : Nat → Bool) (f : Nat → Nat) (t : Term Kind) :
    value ρ (t.rename f) = value (fun n => ρ (f n)) t := by
  cases t with
  | name n => simp [Term.rename,value]
  | agent sym ts =>
    cases ts with
    | nil => cases sym <;> simp [Term.rename,value]
    | cons a as =>
      cases sym <;> simp [Term.rename,value]
      exact renamed ρ f a
termination_by t

private theorem substituted (ρ : Nat → Bool) (x : Nat) (u t : Term Kind) :
    value ρ (Term.subst x u t) = value (fun n => if n = x then value ρ u else ρ n) t := by
  cases t with
  | name n => by_cases h : n = x <;> simp [Term.subst,h,value]
  | agent sym ts =>
    cases ts with
    | nil => cases sym <;> simp [value]
    | cons a as =>
      cases sym <;> simp [value]
      exact substituted ρ x u a
termination_by t

private theorem absent (x : Nat) (u t : Term Kind) (h : x ∉ t.names) :
    Term.subst x u t = t := by
  cases t with
  | name n =>
    simp [Term.names] at h
    simp [Term.subst,Ne.symm h]
  | agent sym ts =>
    rw [Term.names_agent] at h
    rw [Term.subst]
    have aux : ts.map (Term.subst x u) = ts.map id := by
      apply List.map_congr_left
      intro a ha
      exact absent x u a (fun hm => h (List.mem_flatMap.mpr ⟨a,ha,hm⟩))
    rw [aux,List.map_id]
termination_by t

private theorem holds_subst (ρ : Nat → Bool) (x : Nat) (u : Term Kind) (e : Equation Kind) :
    Holds ρ (e.subst x u) ↔ Holds (fun n => if n = x then value ρ u else ρ n) e := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change (value ρ (Term.subst x u p.1) = value ρ (Term.subst x u p.2)) ↔ _
    rw [substituted,substituted]
    rfl

private theorem alpha {c d : Configuration signature} (h : c.Alpha d) :
    Soluble c → Soluble d := by
  rintro ⟨ρ,hρ⟩
  obtain ⟨π,_,he⟩ := h
  let σ := fun n => ρ (π.invFun n)
  refine ⟨σ,?_⟩
  intro e hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (he.2.mem_iff.mpr hm)
  have eq (q : Equation Kind) : Holds σ (q.rename π.toFun) ↔ Holds ρ q := by
    induction q using Quotient.inductionOn with
    | _ p =>
      change (value σ (p.1.rename π.toFun) = value σ (p.2.rename π.toFun)) ↔ _
      have hi : (fun n => σ (π.toFun n)) = ρ := funext fun n => congrArg ρ (π.left_inv n)
      rw [renamed,renamed,hi]
      rfl
  exact (eq a).mpr (hρ a ha)

private theorem indirection {c d : Configuration signature} (h : Indirection c d) :
    Soluble c ↔ Soluble d := by
  obtain ⟨x,u,rest,hx,_,_,_,he,_,ho⟩ := h
  constructor
  · rintro ⟨ρ,hρ⟩
    have hb : ρ x = value ρ u := hρ _ (he.mem_iff.mpr List.mem_cons_self)
    have hi : (fun n => if n = x then value ρ u else ρ n) = ρ := by
      funext n
      by_cases hn : n = x <;> simp [hn,hb]
    refine ⟨ρ,?_⟩
    intro e hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (ho.mem_iff.mp hm)
    apply (holds_subst ρ x u a).mpr
    rw [hi]
    exact hρ a (he.mem_iff.mpr (List.mem_cons_of_mem _ ha))
  · rintro ⟨ρ,hρ⟩
    let σ := fun n => if n = x then value ρ u else ρ n
    have hu : value σ u = value ρ u :=
      (substituted ρ x u u).symm.trans (congrArg (value ρ) (absent x u u hx))
    refine ⟨σ,?_⟩
    intro e hm
    rcases List.mem_cons.mp (he.mem_iff.mp hm) with rfl | hm
    · change σ x = value σ u
      rw [hu]
      simp [σ]
    · exact (holds_subst ρ x u e).mp (hρ _ (ho.mem_iff.mpr (List.mem_map.mpr ⟨e,hm,rfl⟩)))

theorem soluble_iff {c d : Configuration signature} (h : Equivalent c d) :
    Soluble c ↔ Soluble d := by
  induction h with
  | refl => exact Iff.rfl
  | alpha h => exact ⟨alpha h,alpha h.symm⟩
  | indirection h => exact indirection h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

end TreeCalculus.Ix.Rev.Sal.Net.Overlap.Wire

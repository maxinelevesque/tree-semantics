/-
# Renaming the textual interaction calculus

**`NamePermutation`** is a bijection of wire names. Renaming preserves name
multiplicities, arity correctness, rule well-formedness and freshness.
**`Term.rename_subst`** is the substitution/renaming interchange needed for
indirection in [Sal18, section 2]. Rule variants compose with permutations;
**`Instance.rename_contribution`** uses compatible representatives for the
division notation of section 2 and Definition 3.

Not proved here. Upward diamonds (Propositions 1–2 and 4–6), or the main
reversibility theorem, are not established by these syntactic lemmas.
-/
import TreeCalculus.IxRevSalSyntax

namespace TreeCalculus.Ix.Rev.Sal

/-- A total bijection, including names outside the finite configuration. -/
structure NamePermutation where
  toFun : Nat → Nat
  invFun : Nat → Nat
  left_inv : ∀ n, invFun (toFun n) = n
  right_inv : ∀ n, toFun (invFun n) = n

namespace NamePermutation

def refl : NamePermutation := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
def symm (π : NamePermutation) : NamePermutation :=
  ⟨π.invFun, π.toFun, π.right_inv, π.left_inv⟩
def trans (π σ : NamePermutation) : NamePermutation :=
  ⟨fun n => σ.toFun (π.toFun n), fun n => π.invFun (σ.invFun n),
    fun n => by rw [σ.left_inv, π.left_inv],
    fun n => by rw [π.right_inv, σ.right_inv]⟩

theorem injective (π : NamePermutation) {x y : Nat} (h : π.toFun x = π.toFun y) :
    x = y := (π.left_inv x).symm.trans ((congrArg π.invFun h).trans (π.left_inv y))

/-- Multiplicities are unchanged by a bijection. -/
theorem count_map (π : NamePermutation) (ns : List Nat) (n : Nat) :
    (ns.map π.toFun).count (π.toFun n) = ns.count n := by
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    have he : π.toFun a = π.toFun n ↔ a = n := ⟨π.injective, congrArg π.toFun⟩
    simp only [List.map_cons, List.count_cons, beq_iff_eq, he, ih]

end NamePermutation

namespace Term

/-- Constructor equation for substitution under an agent. -/
@[simp] theorem subst_agent (x : Nat) (u : Term K) (k : K) (ts : List (Term K)) :
    subst x u (.agent k ts) = .agent k (ts.map (subst x u)) := by
  rw [subst]

@[simp] theorem rename_id (t : Term K) : t.rename id = t := by
  cases t with
  | name n => simp only [rename, id_eq]
  | agent k ts =>
    simp only [rename]
    congr 1
    have h := List.map_congr_left (l := ts) (g := id) (fun t _ => rename_id t)
    exact h.trans (List.map_id ts)
termination_by t

/-- Renamings compose in the same order as functions. -/
theorem rename_comp (f g : Nat → Nat) (t : Term K) :
    (t.rename f).rename g = t.rename (fun n => g (f n)) := by
  cases t with
  | name n => simp only [rename]
  | agent k ts =>
    simp only [rename, List.map_map]
    congr 1
    exact List.map_congr_left (fun t _ => rename_comp f g t)
termination_by t

/-- Renaming acts pointwise on the list of occurrences. -/
theorem names_rename (f : Nat → Nat) (t : Term K) :
    (t.rename f).names = t.names.map f := by
  cases t with
  | name n => simp only [rename, names, List.map_cons, List.map_nil]
  | agent k ts =>
    simp only [rename, names_agent, List.flatMap_map, List.map_flatMap]
    exact congrArg List.flatten (List.map_congr_left (fun t _ => names_rename f t))
termination_by t

/-- Renaming cannot change any agent's auxiliary arity. -/
theorem wf_rename (f : Nat → Nat) (t : Term S.Kind) (h : t.WF S) :
    (t.rename f).WF S := by
  cases t with
  | name n =>
    rw [rename]
    exact wf_name _ _
  | agent k ts =>
    obtain ⟨hl, ht⟩ := (wf_agent ..).mp h
    rw [rename]
    apply (wf_agent ..).mpr
    refine ⟨(List.length_map ..).trans hl, ?_⟩
    intro u hu
    obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hu
    exact wf_rename f t (ht t hm)
termination_by t

/-- A bijection commutes with eliminating a wire name [Sal18, section 2]. -/
theorem rename_subst (π : NamePermutation) (x : Nat) (u t : Term K) :
    (subst x u t).rename π.toFun =
      subst (π.toFun x) (u.rename π.toFun) (t.rename π.toFun) := by
  cases t with
  | name n =>
    have he : π.toFun n = π.toFun x ↔ n = x := ⟨π.injective, congrArg π.toFun⟩
    simp only [subst, rename, he]
    split <;> simp only [rename]
  | agent k ts =>
    simp only [subst, rename, List.map_map]
    congr 1
    exact List.map_congr_left (fun t _ => rename_subst π x u t)
termination_by t

end Term

namespace Equation

/-- Equation substitution acts on both sides of the equation. -/
@[simp] theorem subst_mk (x : Nat) (u t v : Term K) :
    subst x u (mk t v) = mk (Term.subst x u t) (Term.subst x u v) := rfl

/-- Renaming is independent of the orientation of an equation. -/
def rename (f : Nat → Nat) : Equation K → Equation K :=
  Quotient.lift (fun p => mk (p.1.rename f) (p.2.rename f)) (by
    intro p q h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, h₂]
    · simp only [h₁, h₂]; exact mk_comm ..)

@[simp] theorem rename_mk (f : Nat → Nat) (t u : Term K) :
    (mk t u).rename f = mk (t.rename f) (u.rename f) := rfl

@[simp] theorem rename_id (e : Equation K) : e.rename id = e := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change mk (p.1.rename id) (p.2.rename id) = mk p.1 p.2
    rw [Term.rename_id, Term.rename_id]

theorem rename_comp (f g : Nat → Nat) (e : Equation K) :
    (e.rename f).rename g = e.rename (fun n => g (f n)) := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change mk ((p.1.rename f).rename g) ((p.2.rename f).rename g) = _
    rw [Term.rename_comp, Term.rename_comp]
    rfl

theorem count_rename (π : NamePermutation) (e : Equation K) (n : Nat) :
    (e.rename π.toFun).count (π.toFun n) = e.count n := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change (p.1.rename π.toFun).names.count (π.toFun n) +
      (p.2.rename π.toFun).names.count (π.toFun n) = _
    rw [Term.names_rename, Term.names_rename, π.count_map, π.count_map]
    rfl

theorem occurs_rename (π : NamePermutation) (e : Equation K) (n : Nat) :
    (e.rename π.toFun).Occurs (π.toFun n) ↔ e.Occurs n := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change π.toFun n ∈ (p.1.rename π.toFun).names ∨
      π.toFun n ∈ (p.2.rename π.toFun).names ↔ _
    simp only [Term.names_rename, List.mem_map]
    constructor
    · rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
      · exact .inl (π.injective he ▸ ha)
      · exact .inr (π.injective he ▸ ha)
    · rintro (h | h)
      · exact .inl ⟨n, h, rfl⟩
      · exact .inr ⟨n, h, rfl⟩

theorem wf_rename (f : Nat → Nat) (e : Equation S.Kind) (h : e.WF S) :
    (e.rename f).WF S := by
  induction e using Quotient.inductionOn with
  | _ p => exact ⟨Term.wf_rename f p.1 h.1, Term.wf_rename f p.2 h.2⟩

theorem rename_subst (π : NamePermutation) (x : Nat) (u : Term K) (e : Equation K) :
    (subst x u e).rename π.toFun =
      subst (π.toFun x) (u.rename π.toFun) (e.rename π.toFun) := by
  induction e using Quotient.inductionOn with
  | _ p =>
    change mk ((Term.subst x u p.1).rename π.toFun)
      ((Term.subst x u p.2).rename π.toFun) = _
    rw [Term.rename_subst, Term.rename_subst]
    rfl

end Equation

namespace Rule

def rename (f : Nat → Nat) (r : Rule S) : Rule S :=
  ⟨r.left, r.right, r.patterns.map (Term.rename f)⟩

theorem names_rename (f : Nat → Nat) (r : Rule S) :
    (r.rename f).names = r.names.map f := by
  simp only [names, rename, List.flatMap_map, List.map_flatMap]
  exact congrArg List.flatten (List.map_congr_left (fun t _ => Term.names_rename f t))

theorem wf_rename (π : NamePermutation) {r : Rule S} (h : r.WF) :
    (r.rename π.toFun).WF := by
  refine ⟨(List.length_map ..).trans h.1, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact Term.wf_rename _ _ (h.2.1 u hu)
  · intro n
    rw [names_rename, ← π.right_inv n, π.count_map]
    exact h.2.2 _

/-- A fresh rule variant can be renamed without changing the table. -/
theorem Renaming.rename {r s : Rule S} (h : r.Renaming s) (π : NamePermutation) :
    r.Renaming (s.rename π.toFun) := by
  obtain ⟨f, hf, hl, hr, hp⟩ := h
  refine ⟨fun n => π.toFun (f n), fun x y he => hf x y (π.injective he), hl, hr, ?_⟩
  simp only [Rule.rename, hp, List.map_map]
  exact List.map_congr_left (fun t _ => Term.rename_comp f π.toFun t)

end Rule

namespace Instance

/-- Use the same renaming on the rule variant and its actual arguments. -/
def rename {r : Rule S} (p : Instance r) (f : Nat → Nat) : Instance (r.rename f) :=
  ⟨p.args.map (Term.rename f), (List.length_map ..).trans p.length_eq⟩

theorem rename_equation {r : Rule S} (p : Instance r) (f : Nat → Nat) :
    (p.rename f).equation = p.equation.rename f := by
  simp only [equation, rename, Rule.rename, Equation.rename_mk, Term.rename,
    List.map_take, List.map_drop]

theorem rename_contribution {r : Rule S} (p : Instance r) (f : Nat → Nat) :
    (p.rename f).contribution = p.contribution.map (Equation.rename f) := by
  simp only [contribution, rename, Rule.rename, List.zipWith_map, List.map_zipWith,
    Equation.rename_mk]

theorem fresh_rename (π : NamePermutation) {r : Rule S} {p : Instance r} (h : p.Fresh) :
    (p.rename π.toFun).Fresh := by
  intro n hn ha
  rw [Rule.names_rename] at hn
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
  have he : ((p.rename π.toFun).args.flatMap Term.names) =
      (p.args.flatMap Term.names).map π.toFun := by
    simp only [rename, List.flatMap_map, List.map_flatMap]
    exact congrArg List.flatten (List.map_congr_left (fun t _ => Term.names_rename _ t))
  rw [he] at ha
  obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
  exact h m hm (π.injective he ▸ ha)

end Instance

end TreeCalculus.Ix.Rev.Sal

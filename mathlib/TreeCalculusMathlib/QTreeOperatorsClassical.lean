/-
# Exact partial routing for the classical signed syntax

**`qto14DispatchPartial`** retains both the entry and exit class tests of
tri, with an actual partial inverse. **`qto14ClassicalPartial`** is a finite
structural interpreter for signed classical syntax, including reverse rot.
**`qto14Classical_run`** identifies its successful outputs with `RtcRun` of
the actual program tree. The interpreter's arbitrary root/phase failure
cases are used only outside the explicitly required classical predicate.

Not proved here. This module alone does not identify the partial interpreter
with quantum denotation or construct the labelled quantum dilation.
-/
import TreeCalculusMathlib.QTreeOperatorsDenote
import Mathlib.Tactic.FinCases

namespace TreeCalculus
namespace Gat

open Tree RevTC

def qto14EmptyPartial (α β : Type) : qto14Partial α β where
  forward := fun _ => none
  backward := fun _ => none
  inverse := by intros; simp

/-- Dispatch keeps the input and output class equal; its inverse does the same. -/
def qto14DispatchPartial {α β ι : Type} [DecidableEq ι]
    (s : α → Option ι) (t : β → Option ι) (f : ι → qto14Partial α β) :
    qto14Partial α β where
  forward := fun x => (s x).bind fun i => (f i).forward x |>.bind fun y =>
    if t y = some i then some y else none
  backward := fun y => (t y).bind fun i => (f i).backward y |>.bind fun x =>
    if s x = some i then some x else none
  inverse := by
    intro x y
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨i, hix, z, hf, hz⟩
      by_cases ht : t z = some i
      · rw [if_pos ht] at hz
        cases hz
        exact ⟨i, ht, x, (f i).inverse x y |>.mp hf, by simp [hix]⟩
      · rw [if_neg ht] at hz
        cases hz
    · rintro ⟨i, hiy, z, hf, hz⟩
      by_cases hs : s z = some i
      · rw [if_pos hs] at hz
        cases hz
        exact ⟨i, hs, y, (f i).inverse x y |>.mpr hf, by simp [hiy]⟩
      · rw [if_neg hs] at hz
        cases hz

theorem qto14Dispatch_forward_iff {α β ι : Type} [DecidableEq ι]
    (s : α → Option ι) (t : β → Option ι) (f : ι → qto14Partial α β) (x : α) (y : β) :
    (qto14DispatchPartial s t f).forward x = some y ↔
      ∃ i, s x = some i ∧ t y = some i ∧ (f i).forward x = some y := by
  simp only [qto14DispatchPartial, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨i, hi, z, hf, hz⟩
    by_cases ht : t z = some i
    · rw [if_pos ht] at hz
      cases hz
      exact ⟨i, hi, ht, hf⟩
    · simp [ht] at hz
  · rintro ⟨i, hi, ht, hf⟩
    exact ⟨i, hi, y, hf, by simp [ht]⟩

def qto14SecondPartial (f : qto14Partial Tree Tree) : qto14Partial Tree Tree where
  forward := fun x => match x with
    | .fork r z => (f.forward z).map (.fork r)
    | _ => none
  backward := fun y => match y with
    | .fork r z => (f.backward z).map (.fork r)
    | _ => none
  inverse := by
    intro x y
    cases x with
    | leaf => cases y <;> simp
    | stem x => cases y <;> simp
    | fork r z =>
      cases y with
      | leaf => simp
      | stem y => simp
      | fork s w =>
        simp only [Option.map_eq_some_iff, Tree.fork.injEq]
        constructor
        · rintro ⟨w', hf, hrs, hw⟩
          subst s
          subst w'
          exact ⟨z, (f.inverse z w).mp hf, rfl, rfl⟩
        · rintro ⟨z', hf, hsr, hz⟩
          subst s
          subst z'
          exact ⟨w, (f.inverse z w).mpr hf, rfl, rfl⟩

theorem qto14SecondPartial_forward_iff (f : qto14Partial Tree Tree) (x y : Tree) :
    (qto14SecondPartial f).forward x = some y ↔
      ∃ r z w, x = .fork r z ∧ f.forward z = some w ∧ y = .fork r w := by
  cases x with
  | leaf => simp [qto14SecondPartial]
  | stem x => simp [qto14SecondPartial]
  | fork r z => simp [qto14SecondPartial, Option.map_eq_some_iff, eq_comm]

theorem qto14RotPartial_forward_iff (x y : Tree) :
    qto14RotPartial.forward x = some y ↔
      ∃ u v w, x = .fork u (.fork v w) ∧ y = .fork w (.fork u v) := by
  cases x with
  | leaf => simp [qto14RotPartial, qto14Partial_comp, qto14Partial_reverse,
      qto14TriplePartial, qto14Untriple]
  | stem x => simp [qto14RotPartial, qto14Partial_comp, qto14Partial_reverse,
      qto14TriplePartial, qto14Untriple]
  | fork u z =>
    cases z <;> simp [qto14RotPartial, qto14Partial_comp, qto14Partial_reverse,
      qto14TriplePartial, qto14Untriple, qto14Partial_equiv, qto14Cycle, qto14Triple, eq_comm]

def qto14Three {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

mutual
/-- Structural classical routing. Quantum primitives deliberately have no classical run. -/
def qto14ClassicalPartial : qto14Prog → qto14Partial Tree Tree
  | .mk b body => if b then qto14Partial_reverse (qto14ClassicalBodyPartial body)
      else qto14ClassicalBodyPartial body
def qto14ClassicalBodyPartial : qto14Body → qto14Partial Tree Tree
  | .stem => qto14StemPartial
  | .push u => qto14PushPartial u
  | .seq a b => qto14Partial_comp (qto14ClassicalPartial b) (qto14ClassicalPartial a)
  | .tri a b c => qto14DispatchPartial qto14Shape qto14Shape
      (qto14Three (qto14ClassicalPartial a) (qto14ClassicalPartial b) (qto14ClassicalPartial c))
  | .rot a => qto14Partial_comp (qto14SecondPartial (qto14ClassicalPartial a)) qto14RotPartial
  | .root | .phase => qto14EmptyPartial Tree Tree
end

/-- Exact entry/exit shape form of the existing classical tri relation. -/
theorem qto14TriRel_shape (a b c x y : Tree) :
    rtcTriRel RtcRun a b c x y ↔
      ∃ i : Fin 3, qto14Shape x = some i ∧ qto14Shape y = some i ∧
        qto14Three (RtcRun a x y) (RtcRun b x y) (RtcRun c x y) i := by
  constructor
  · rintro (⟨r, r', rfl, rfl, h⟩ | ⟨t, r, t', r', rfl, rfl, h⟩ |
      ⟨t₁, t₂, r, s₁, s₂, r', rfl, rfl, h⟩)
    · exact ⟨0, rfl, rfl, h⟩
    · exact ⟨1, rfl, rfl, h⟩
    · exact ⟨2, rfl, rfl, h⟩
  · rintro ⟨i, hx, hy, h⟩
    fin_cases i
    · cases x with
      | leaf => cases hx
      | stem _ => cases hx
      | fork a r =>
        cases a with
        | leaf =>
          cases y with
          | leaf => cases hy
          | stem _ => cases hy
          | fork a' r' =>
            cases a' with
            | leaf => exact .inl ⟨r, r', rfl, rfl, h⟩
            | stem _ => cases hy
            | fork _ _ => cases hy
        | stem _ => cases hx
        | fork _ _ => cases hx
    · cases x with
      | leaf => cases hx
      | stem _ => cases hx
      | fork a r =>
        cases a with
        | leaf => cases hx
        | stem t =>
          cases y with
          | leaf => cases hy
          | stem _ => cases hy
          | fork a' r' =>
            cases a' with
            | leaf => cases hy
            | stem t' => exact .inr (.inl ⟨t, r, t', r', rfl, rfl, h⟩)
            | fork _ _ => cases hy
        | fork _ _ => cases hx
    · cases x with
      | leaf => cases hx
      | stem _ => cases hx
      | fork a r =>
        cases a with
        | leaf => cases hx
        | stem _ => cases hx
        | fork t₁ t₂ =>
          cases y with
          | leaf => cases hy
          | stem _ => cases hy
          | fork a' r' =>
            cases a' with
            | leaf => cases hy
            | stem _ => cases hy
            | fork s₁ s₂ => exact .inr (.inr ⟨t₁, t₂, r, s₁, s₂, r', rfl, rfl, h⟩)

mutual
/-- **Successful classical routing is exactly a run of the actual signed tree code.** -/
theorem qto14Classical_run (p : qto14Prog) (h : qto14Classical p) (x y : Tree) :
    RtcRun (qto14Code p) x y ↔ (qto14ClassicalPartial p).forward x = some y := by
  cases p with
  | mk b body =>
    have hq : qto14IsQuantumBody body = false := by
      cases body <;> simp_all [qto14Classical, qto14ClassicalBody, qto14IsQuantumBody]
    cases b
    · simpa [qto14Code, qto14Marker, hq, qto14ClassicalPartial, rtcRun_fwd_iff]
        using qto14ClassicalBody_run body h x y
    · rw [show qto14Code (.mk true body) = rtcRev (qto14Code (.mk false body)) by
        simp [qto14Code, qto14Marker, hq, rtcRev]]
      rw [rtcRun_rev_iff]
      change RtcRun (qto14Code (.mk false body)) y x ↔
        (qto14ClassicalBodyPartial body).backward x = some y
      rw [show RtcRun (qto14Code (.mk false body)) y x ↔
          (qto14ClassicalBodyPartial body).forward y = some x by
        simpa [qto14Code, qto14Marker, hq, rtcRun_fwd_iff] using
          qto14ClassicalBody_run body h y x]
      exact (qto14ClassicalBodyPartial body).inverse y x
theorem qto14ClassicalBody_run (body : qto14Body) (h : qto14ClassicalBody body) (x y : Tree) :
    rtcBody RtcRun (qto14BodyCode body) x y ↔
      (qto14ClassicalBodyPartial body).forward x = some y := by
  cases body with
  | stem => simp [qto14BodyCode, rtcBody, qto14ClassicalBodyPartial, qto14StemPartial, eq_comm]
  | push u => simp [qto14BodyCode, rtcBody, qto14ClassicalBodyPartial, qto14PushPartial, eq_comm]
  | seq a b =>
    simpa [qto14BodyCode, rtcBody, qto14ClassicalBodyPartial, qto14Partial_comp,
      Option.bind_eq_some_iff, ← qto14Classical_run a h.1, ← qto14Classical_run b h.2]
  | tri a b c =>
    rw [qto14BodyCode, rtcBody, qto14TriRel_shape]
    rw [qto14ClassicalBodyPartial, qto14Dispatch_forward_iff]
    apply exists_congr
    intro i
    fin_cases i <;> simp [qto14Three, ← qto14Classical_run a h.1,
      ← qto14Classical_run b h.2.1, ← qto14Classical_run c h.2.2]
  | rot a =>
    simp only [qto14BodyCode, rtcBody, qto14ClassicalBodyPartial, qto14Partial_comp,
      Option.bind_eq_some_iff, qto14RotPartial_forward_iff, qto14SecondPartial_forward_iff]
    constructor
    · rintro ⟨u, v, w, z, rfl, ha, rfl⟩
      exact ⟨.fork w (.fork u v), ⟨u, v, w, rfl, rfl⟩,
        w, .fork u v, z, rfl, (qto14Classical_run a h _ _).mp ha, rfl⟩
    · rintro ⟨mid, ⟨u, v, w, rfl, rfl⟩, r, z, out, he, ha, rfl⟩
      cases he
      exact ⟨u, v, w, out, rfl, (qto14Classical_run a h _ _).mpr ha, rfl⟩
  | root => exact False.elim h
  | phase => exact False.elim h
end

end Gat
end TreeCalculus

/-
# Execution of partial injections by finite feedback paths

**`Path`** records the actual finite list of feedback states. **`trace`**
hides that list; its graph is functional and injective, by determinism and
path reversal. **`trace_dagger`** says execution commutes with reversal.
**`path_bound`** bounds a successful path on a listed finite feedback type
by the list length plus one applications. **`iterate_iff`** and
**`bounded_trace_iff`** give an executable, bounded Option evaluator when
a forward Option implementation of the supplied graph is available.

**`trace_naturality`**, **`trace_vanishing_empty`**, and **`trace_yanking`**
prove the external naturality, empty-feedback vanishing and symmetry yanking
laws for the disjoint-sum trace. This is the path form of the partial-injection
execution formula used by Abramsky, Haghverdi and Scott (2002), as discussed
in `docs/interaction-nets/lit-categorical.md` sections 2.5 and 5.
`rtdProgram` embeds fixed six-rule reversible programs into these maps.

Not proved here. Sliding, nested-feedback vanishing and superposing are
proved in `PinjSliding`, `PinjVanishing` and `PinjSuperposing`, respectively;
`PinjTrace` imports them together. No abstract traced-category interface or
monoidal coherence diagrams are provided. No claim is made about Int,
GoI exponentials or LCAs. The later interaction-net comparison must identify
paths through a net's hidden interface with `Path`, and prove that net wire
composition induces `trace`; Lafont's combinator semantics needs F7 as well.
-/
import TreeCalculus.PinjCore
import TreeCalculus.RevTCDesignCore

namespace TreeCalculus.Pinj

universe u v w z t

variable {A : Type u} {B : Type v} {U : Type w}

/-- A finite feedback path with a fixed output. Keeping the output as a
parameter permits induction for both external and internal endpoints. -/
inductive PathTo (f : Map (A ⊕ U) (B ⊕ U)) (y : B ⊕ U) :
    (A ⊕ U) → List U → Prop where
  | direct {x} : f.rel x y → PathTo f y x []
  | step {x u us} : f.rel x (.inr u) → PathTo f y (.inr u) us →
      PathTo f y x (u :: us)

/-- Endpoint-order interface to the inductive path relation: source, target,
then the precise list of feedback visits. Trace uses external endpoints. -/
abbrev Path (f : Map (A ⊕ U) (B ⊕ U)) (x : A ⊕ U) (y : B ⊕ U)
    (us : List U) : Prop := PathTo f y x us

/-- Extend a path by one application at its internal output. -/
theorem Path.snoc {f : Map (A ⊕ U) (B ⊕ U)} {x u y us}
    (h : Path f x (.inr u) us) (k : f.rel (.inr u) y) :
    Path f x y (us ++ [u]) := by
  induction h with
  | direct h => exact .step h (.direct k)
  | step h _ ih => exact .step h ih

/-- Reverse the entire path and its feedback list. -/
theorem Path.reverse {f : Map (A ⊕ U) (B ⊕ U)} {x y us}
    (h : Path f x y us) : Path (dagger f) y x us.reverse := by
  induction h with
  | direct h => exact .direct h
  | step h _ ih =>
    simpa only [List.reverse_cons] using Path.snoc ih h

/-- Determinism includes the complete feedback list for an external exit. -/
theorem Path.unique {f : Map (A ⊕ U) (B ⊕ U)} {x b us}
    (h : Path f x (.inl b) us) :
    ∀ {c vs}, Path f x (.inl c) vs → b = c ∧ us = vs := by
  induction h with
  | direct h =>
    intro c vs k
    cases k with
    | direct k => exact ⟨Sum.inl.inj (f.functional h k), rfl⟩
    | step k _ => cases f.functional h k
  | step h _ ih =>
    intro c vs k
    cases k with
    | direct k => cases f.functional h k
    | step k hk =>
      have e := Sum.inr.inj (f.functional h k)
      subst e
      obtain ⟨rfl, rfl⟩ := ih hk
      exact ⟨rfl, rfl⟩

/-- Every listed visit has a strictly shorter successful suffix. -/
theorem Path.suffix {f : Map (A ⊕ U) (B ⊕ U)} {x b us}
    (h : Path f x (.inl b) us) {u} (hu : u ∈ us) :
    ∃ vs, Path f (.inr u) (.inl b) vs ∧ vs.length < us.length := by
  revert hu
  induction h with
  | direct _ => intro hu; cases hu
  | @step x v vs h hv ih =>
    intro hu
    rcases List.mem_cons.mp hu with e | hu
    · subst u
      exact ⟨vs, hv, by simp⟩
    · obtain ⟨ws, hw, hl⟩ := ih hu
      exact ⟨ws, hw, by simpa using Nat.lt_trans hl (Nat.lt_succ_self vs.length)⟩

/-- A successful path cannot return to its own internal starting point. -/
theorem Path.no_return {f : Map (A ⊕ U) (B ⊕ U)} {u b us}
    (h : Path f (.inr u) (.inl b) us) : u ∉ us := by
  intro hu
  obtain ⟨vs, hv, hl⟩ := Path.suffix h hu
  have e := (Path.unique h hv).2
  rw [e] at hl
  exact Nat.lt_irrefl _ hl

/-- No successful execution repeats a feedback state. -/
theorem Path.nodup {f : Map (A ⊕ U) (B ⊕ U)} {x b us}
    (h : Path f x (.inl b) us) : us.Nodup := by
  induction h with
  | direct _ => exact List.nodup_nil
  | step _ h ih => exact List.nodup_cons.mpr ⟨Path.no_return h, ih⟩

/-- The execution formula: hide the finite feedback path. -/
def trace (f : Map (A ⊕ U) (B ⊕ U)) : Map A B where
  rel a b := ∃ us, Path f (.inl a) (.inl b) us
  functional := by
    rintro a b c ⟨us, h⟩ ⟨vs, k⟩
    exact (Path.unique h k).1
  injective := by
    rintro a c b ⟨us, h⟩ ⟨vs, k⟩
    exact (Path.unique (Path.reverse h) (Path.reverse k)).1

@[simp] theorem trace_rel (f : Map (A ⊕ U) (B ⊕ U)) (a b) :
    (trace f).rel a b ↔ ∃ us, Path f (.inl a) (.inl b) us := Iff.rfl

/-- Reversing the execution formula is execution of the reversed map. -/
theorem trace_dagger (f : Map (A ⊕ U) (B ⊕ U)) :
    dagger (trace f) = trace (dagger f) := by
  apply ext
  intro b a
  constructor
  · rintro ⟨us, h⟩
    exact ⟨us.reverse, Path.reverse h⟩
  · rintro ⟨us, h⟩
    exact ⟨us.reverse, Path.reverse h⟩

/-- Any finite support containing the visited states bounds application count.
The support list need not itself have distinct elements. -/
theorem path_bound {f : Map (A ⊕ U) (B ⊕ U)} {x b us}
    (h : Path f x (.inl b) us) (support : List U)
    (covers : ∀ u, u ∈ us → u ∈ support) : us.length + 1 ≤ support.length + 1 := by
  have hl := List.Nodup.length_le_of_subset (Path.nodup h) (fun {u} hu => covers u hu)
  exact Nat.add_le_add_right hl 1

/-- Fuel counts applications of the supplied Option implementation, including
its final application returning an external result. -/
def iterate (next : (A ⊕ U) → Option (B ⊕ U)) : Nat → (A ⊕ U) → Option B
  | 0, _ => none
  | n + 1, x => match next x with
    | none => none
    | some (.inl b) => some b
    | some (.inr u) => iterate next n (.inr u)

/-- Bounded iteration agrees exactly with successful paths fitting the fuel. -/
theorem iterate_iff (f : Map (A ⊕ U) (B ⊕ U))
    (next : (A ⊕ U) → Option (B ⊕ U))
    (implements : ∀ x y, next x = some y ↔ f.rel x y) (n : Nat) (x b) :
    iterate next n x = some b ↔ ∃ us, Path f x (.inl b) us ∧ us.length + 1 ≤ n := by
  induction n generalizing x with
  | zero => simp [iterate]
  | succ n ih =>
    constructor
    · intro h
      cases e : next x with
      | none => simp [iterate, e] at h
      | some y =>
        cases y with
        | inl c =>
          have ec : c = b := Option.some.inj (by simpa [iterate, e] using h)
          subst c
          exact ⟨[], .direct ((implements _ _).mp e), by simp⟩
        | inr u =>
          have hi : iterate next n (.inr u) = some b := by simpa [iterate, e] using h
          obtain ⟨us, hu, hl⟩ := (ih (.inr u)).mp hi
          exact ⟨u :: us, .step ((implements _ _).mp e) hu, by simpa using Nat.succ_le_succ hl⟩
    · rintro ⟨us, h, hl⟩
      cases h with
      | direct h =>
        have e := (implements _ _).mpr h
        simp [iterate, e]
      | @step x u us h hu =>
        have e := (implements _ _).mpr h
        have hn : us.length + 1 ≤ n := Nat.le_of_succ_le_succ hl
        have hi := (ih (.inr u)).mpr ⟨us, hu, hn⟩
        simpa [iterate, e] using hi

/-- On a listed finite feedback type, length plus one fuel decides the trace.
Unbounded looping and undefined execution both return `none`. -/
theorem bounded_trace_iff (f : Map (A ⊕ U) (B ⊕ U))
    (next : (A ⊕ U) → Option (B ⊕ U))
    (implements : ∀ x y, next x = some y ↔ f.rel x y)
    (support : List U) (covers : ∀ u, u ∈ support) (a b) :
    iterate next (support.length + 1) (.inl a) = some b ↔ (trace f).rel a b := by
  rw [iterate_iff f next implements]
  constructor
  · rintro ⟨us, h, _⟩
    exact ⟨us, h⟩
  · rintro ⟨us, h⟩
    exact ⟨us, h, path_bound h support (fun u _ => covers u)⟩

/-- Change the external source and target, leaving feedback wires fixed. -/
def whisker {C : Type z} {D : Type t}
    (l : Map C A) (f : Map (A ⊕ U) (B ⊕ U)) (r : Map B D) :
    Map (C ⊕ U) (D ⊕ U) := comp (comp (sum l (id U)) f) (sum r (id U))

/-- Relational form of external whiskering at any sum endpoints. -/
theorem whisker_rel {C : Type z} {D : Type t}
    (l : Map C A) (f : Map (A ⊕ U) (B ⊕ U)) (r : Map B D) (x y) :
    (TreeCalculus.Pinj.whisker l f r).rel x y ↔
      ∃ s t, (sum l (id U)).rel x s ∧ f.rel s t ∧ (sum r (id U)).rel t y := by
  constructor
  · rintro ⟨t, ⟨s, h, k⟩, j⟩
    exact ⟨s, t, h, k, j⟩
  · rintro ⟨s, t, h, k, j⟩
    exact ⟨t, ⟨s, h, k⟩, j⟩

/-- Lift a path through external whiskering. -/
theorem Path.whisker {C : Type z} {D : Type t}
    {l : Map C A} {f : Map (A ⊕ U) (B ⊕ U)} {r : Map B D} {x b us}
    (h : Path f x (.inl b) us) {x' d}
    (hx : (sum l (id U)).rel x' x) (hb : r.rel b d) :
    Path (TreeCalculus.Pinj.whisker l f r) x' (.inl d) us := by
  revert hx
  induction h generalizing x' with
  | direct h =>
    intro hx
    exact .direct ((whisker_rel _ _ _ _ _).mpr ⟨_, _, hx, h, hb⟩)
  | @step x u us h hu ih =>
    intro hx
    exact .step ((whisker_rel _ _ _ _ _).mpr ⟨_, _, hx, h, rfl⟩) (ih rfl)

/-- Remove external whiskering from a path. -/
theorem Path.unwhisker {C : Type z} {D : Type t}
    {l : Map C A} {f : Map (A ⊕ U) (B ⊕ U)} {r : Map B D} {x d us}
    (h : Path (TreeCalculus.Pinj.whisker l f r) x (.inl d) us) :
    ∃ s b, (sum l (id U)).rel x s ∧ Path f s (.inl b) us ∧ r.rel b d := by
  induction h with
  | direct h =>
    obtain ⟨s, t, hs, hf, ht⟩ := (whisker_rel _ _ _ _ _).mp h
    cases t with
    | inl b => exact ⟨s, b, hs, .direct hf, ht⟩
    | inr u => exact False.elim ht
  | @step x u us h hu ih =>
    obtain ⟨s, t, hs, hf, ht⟩ := (whisker_rel _ _ _ _ _).mp h
    cases t with
    | inl b => exact False.elim ht
    | inr v =>
      have e : v = u := ht
      subst v
      obtain ⟨s', b, hs', hp, hb⟩ := ih
      cases s' with
      | inl a => exact False.elim hs'
      | inr v =>
        have e : u = v := hs'
        subst v
        exact ⟨s, b, hs, .step hf hp, hb⟩

/-- Naturality in both external variables, for arbitrary partial injections. -/
theorem trace_naturality {C : Type z} {D : Type t}
    (l : Map C A) (f : Map (A ⊕ U) (B ⊕ U)) (r : Map B D) :
    trace (comp (comp (sum l (id U)) f) (sum r (id U))) =
      comp (comp l (trace f)) r := by
  apply ext
  intro c d
  constructor
  · rintro ⟨us, h⟩
    obtain ⟨s, b, hs, hp, hb⟩ := Path.unwhisker h
    cases s with
    | inl a => exact ⟨b, ⟨a, hs, us, hp⟩, hb⟩
    | inr u => exact False.elim hs
  · rintro ⟨b, ⟨a, ha, us, hp⟩, hb⟩
    exact ⟨us, Path.whisker hp ha hb⟩

/-- The right sum unitor, oriented into `A ⊕ Empty`. -/
def emptyIn (A : Type u) : Map A (A ⊕ Empty) :=
  ofBijection Sum.inl (fun x => match x with | .inl a => a | .inr e => nomatch e)
    (fun _ => rfl) (by intro x; cases x with | inl a => rfl | inr e => cases e)

/-- Vanishing with an empty feedback object, including the unit transport. -/
theorem trace_vanishing_empty (f : Map (A ⊕ Empty) (B ⊕ Empty)) :
    trace f = comp (comp (emptyIn A) f) (dagger (emptyIn B)) := by
  apply ext
  intro a b
  constructor
  · rintro ⟨us, h⟩
    cases h with
    | direct h => exact ⟨.inl b, ⟨.inl a, rfl, h⟩, rfl⟩
    | @step _ u _ _ _ => cases u
  · rintro ⟨y, ⟨x, hx, h⟩, hy⟩
    have ex : Sum.inl a = x := hx
    have ey : Sum.inl b = y := hy
    subst x
    subst y
    exact ⟨[], .direct h⟩

/-- An identity wire entering symmetry exits after exactly one feedback visit. -/
theorem trace_yanking : trace (sumSwap A A) = id A := by
  apply ext
  intro a b
  constructor
  · rintro ⟨us, h⟩
    cases h with
    | direct h => cases h
    | @step _ u us h hu =>
      have e : a = u := Sum.inr.inj h
      subst u
      cases hu with
      | direct h => exact Sum.inl.inj h
      | step h _ => cases h
  · intro h
    subst b
    exact ⟨[a], .step rfl (.direct rfl)⟩

/-- A fixed six-rule reversible tree program, as a partial injection. -/
def rtdProgram (p : Tree) : Map Tree Tree where
  rel x y := RevTC.RtdRun p x y
  functional h k := RevTC.rtdRun_det k h
  injective h k := RevTC.rtdRun_inj k h

/-- Marker reversal is exactly the dagger of the program graph. -/
theorem rtdProgram_dagger (p : Tree) :
    dagger (rtdProgram p) = rtdProgram (RevTC.rtcRev p) := by
  apply ext
  intro y x
  exact RevTC.rtdRun_rev_iff.symm

end TreeCalculus.Pinj

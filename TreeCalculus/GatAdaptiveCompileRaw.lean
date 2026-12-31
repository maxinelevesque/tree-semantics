/-
# A decidable raw-syntax checker for the adaptive compiler

Raw data/controller syntax uses natural-number indices. The computable parsers
check every index against the current public-store size, including all branch
and observation binders, and return the intrinsically scoped syntax.

**`gac14ParseData_erase`** and **`gac14ParseCtl_erase`** give erase/parse round
trips. **`gac14ParseData_sound`** and **`gac14ParseCtl_sound`** show that
successful parsing preserves the entire raw syntax. **`gac14RawRealizes`**
connects every successfully checked raw controller to the existing actual
compiler and its unconditional realization theorem. Out-of-scope variables
are rejected, rather than mapped to a default store value.

Not proved here. This is a finite syntax/scoping checker, not an object-logic
proof checker or a parser for a separate byte/tree serialization format. It
adds no access to raw self/opponent code and no unbounded control flow.
-/
import TreeCalculus.GatAdaptiveCompile

namespace TreeCalculus
namespace Gat

inductive gac14RawData where
  | lit : Tree → gac14RawData
  | var : Nat → gac14RawData
  | stem : gac14RawData → gac14RawData
  | fork : gac14RawData → gac14RawData → gac14RawData
  | split : gac14RawData → gac14RawData → gac14RawData → gac14RawData → gac14RawData
  deriving DecidableEq

inductive gac14RawCtl where
  | ret : gac14RawData → gac14RawCtl
  | save : gac14RawData → gac14RawCtl → gac14RawCtl
  | split : gac14RawData → gac14RawCtl → gac14RawCtl → gac14RawCtl → gac14RawCtl
  | probe : Nat → gac14RawCtl → gac14RawCtl
  deriving DecidableEq

def gac14EraseData : {n : Nat} → gac14Data n → gac14RawData
  | _, .lit t => .lit t
  | _, .var i => .var i.val
  | _, .stem d => .stem (gac14EraseData d)
  | _, .fork d e => .fork (gac14EraseData d) (gac14EraseData e)
  | _, .split d z s f =>
    .split (gac14EraseData d) (gac14EraseData z) (gac14EraseData s) (gac14EraseData f)

def gac14EraseCtl : {n : Nat} → gac14Ctl n → gac14RawCtl
  | _, .ret d => .ret (gac14EraseData d)
  | _, .save d p => .save (gac14EraseData d) (gac14EraseCtl p)
  | _, .split d z s f =>
    .split (gac14EraseData d) (gac14EraseCtl z) (gac14EraseCtl s) (gac14EraseCtl f)
  | _, .probe b p => .probe b (gac14EraseCtl p)

def gac14ParseData : (d : gac14RawData) → (n : Nat) → Option (gac14Data n)
  | .lit t, _ => some (.lit t)
  | .var i, n => if h : i < n then some (.var ⟨i, h⟩) else none
  | .stem d, n => (gac14ParseData d n).bind fun a => some (.stem a)
  | .fork d e, n => (gac14ParseData d n).bind fun a =>
    (gac14ParseData e n).bind fun b => some (.fork a b)
  | .split d z s f, n => (gac14ParseData d n).bind fun a =>
    (gac14ParseData z n).bind fun b => (gac14ParseData s (n+1)).bind fun c =>
      (gac14ParseData f (n+2)).bind fun v => some (.split a b c v)

def gac14ParseCtl : (p : gac14RawCtl) → (n : Nat) → Option (gac14Ctl n)
  | .ret d, n => (gac14ParseData d n).bind fun a => some (.ret a)
  | .save d p, n => (gac14ParseData d n).bind fun a =>
    (gac14ParseCtl p (n+1)).bind fun b => some (.save a b)
  | .split d z s f, n => (gac14ParseData d n).bind fun a =>
    (gac14ParseCtl z n).bind fun b => (gac14ParseCtl s (n+1)).bind fun c =>
      (gac14ParseCtl f (n+2)).bind fun v => some (.split a b c v)
  | .probe b p, n => (gac14ParseCtl p (n+1)).bind fun a => some (.probe b a)

def gac14CheckData (d : gac14RawData) (n : Nat) : Bool := (gac14ParseData d n).isSome
def gac14CheckCtl (p : gac14RawCtl) (n : Nat) : Bool := (gac14ParseCtl p n).isSome

def gac14RawCompile (p : gac14RawCtl) : Option Tree :=
  (gac14ParseCtl p 0).map gac14Compile

@[simp] theorem gac14ParseData_erase {n : Nat} (d : gac14Data n) :
    gac14ParseData (gac14EraseData d) n = some d := by
  induction d with
  | lit t => rfl
  | var i => simp [gac14EraseData, gac14ParseData, i.isLt]
  | stem d ih => simp [gac14EraseData, gac14ParseData, ih]
  | fork d e ihd ihe => simp [gac14EraseData, gac14ParseData, ihd, ihe]
  | split d z s f ihd ihz ihs ihf =>
    simp [gac14EraseData, gac14ParseData, ihd, ihz, ihs, ihf]

@[simp] theorem gac14ParseCtl_erase {n : Nat} (p : gac14Ctl n) :
    gac14ParseCtl (gac14EraseCtl p) n = some p := by
  induction p with
  | ret d => simp [gac14EraseCtl, gac14ParseCtl]
  | save d p ih => simp [gac14EraseCtl, gac14ParseCtl, ih]
  | split d z s f ihz ihs ihf => simp [gac14EraseCtl, gac14ParseCtl, ihz, ihs, ihf]
  | probe b p ih => simp [gac14EraseCtl, gac14ParseCtl, ih]

theorem gac14ParseData_sound (d : gac14RawData) : ∀ n (e : gac14Data n),
    gac14ParseData d n = some e → gac14EraseData e = d := by
  induction d with
  | lit t => intro n e h; cases h; rfl
  | var i =>
    intro n e h
    by_cases hi : i < n
    · simp [gac14ParseData, hi] at h
      subst e
      rfl
    · simp [gac14ParseData, hi] at h
  | stem d ih =>
    intro n e h
    simp only [gac14ParseData, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [gac14EraseData, ih n a ha]
  | fork d f ihd ihf =>
    intro n e h
    simp only [gac14ParseData, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [gac14EraseData, ihd n a ha, ihf n b hb]
  | split d z s f ihd ihz ihs ihf =>
    intro n e h
    simp only [gac14ParseData, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, c, hc, v, hv, rfl⟩ := h
    simp [gac14EraseData, ihd n a ha, ihz n b hb, ihs (n+1) c hc, ihf (n+2) v hv]

theorem gac14ParseCtl_sound (p : gac14RawCtl) : ∀ n (q : gac14Ctl n),
    gac14ParseCtl p n = some q → gac14EraseCtl q = p := by
  induction p with
  | ret d =>
    intro n q h
    simp only [gac14ParseCtl, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [gac14EraseCtl, gac14ParseData_sound d n a ha]
  | save d p ih =>
    intro n q h
    simp only [gac14ParseCtl, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [gac14EraseCtl, gac14ParseData_sound d n a ha, ih (n+1) b hb]
  | split d z s f ihz ihs ihf =>
    intro n q h
    simp only [gac14ParseCtl, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, c, hc, v, hv, rfl⟩ := h
    simp [gac14EraseCtl, gac14ParseData_sound d n a ha,
      ihz n b hb, ihs (n+1) c hc, ihf (n+2) v hv]
  | probe b p ih =>
    intro n q h
    simp only [gac14ParseCtl, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [gac14EraseCtl, ih (n+1) a ha]

theorem gac14CheckData_iff (d : gac14RawData) (n : Nat) :
    gac14CheckData d n = true ↔ ∃ e : gac14Data n, gac14EraseData e = d := by
  constructor
  · intro h
    cases hp : gac14ParseData d n with
    | none => simp [gac14CheckData, hp] at h
    | some e => exact ⟨e, gac14ParseData_sound d n e hp⟩
  · rintro ⟨e, rfl⟩
    simp [gac14CheckData]

theorem gac14CheckCtl_iff (p : gac14RawCtl) (n : Nat) :
    gac14CheckCtl p n = true ↔ ∃ q : gac14Ctl n, gac14EraseCtl q = p := by
  constructor
  · intro h
    cases hp : gac14ParseCtl p n with
    | none => simp [gac14CheckCtl, hp] at h
    | some q => exact ⟨q, gac14ParseCtl_sound p n q hp⟩
  · rintro ⟨q, rfl⟩
    simp [gac14CheckCtl]

theorem gac14ParseData_badVar (n i : Nat) (h : n ≤ i) :
    gac14ParseData (.var i) n = none := by
  simp [gac14ParseData, Nat.not_lt_of_ge h]

@[simp] theorem gac14RawCompile_erase (p : gac14Ctl 0) :
    gac14RawCompile (gac14EraseCtl p) = some (gac14Compile p) := by
  simp [gac14RawCompile]

theorem gac14RawCompile_checked (p : gac14RawCtl) :
    (gac14RawCompile p).isSome = gac14CheckCtl p 0 := by
  cases h : gac14ParseCtl p 0 <;> simp [gac14RawCompile, gac14CheckCtl, h]

theorem gac14RawRealizes {p : gac14RawCtl} {A : Tree}
    (h : gac14RawCompile p = some A) :
    ∃ q : gac14Ctl 0, gac14ParseCtl p 0 = some q ∧ gac14EraseCtl q = p ∧
      A = gac14Compile q ∧ gadRealizes A (gac14Policy q gac14Empty) := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨q, hq, gac14ParseCtl_sound p 0 q hq, rfl, gac14Realizes q⟩

theorem gac14RawNotBoth {p : gac14RawCtl} {A : Tree}
    (h : gac14RawCompile p = some A) :
    ¬ (Tree.Eval A A Tree.tt ∧ ∀ Y, Tree.Eval A Y Tree.tt → Tree.Eval Y A Tree.tt) := by
  obtain ⟨q, _, _, _, hq⟩ := gac14RawRealizes h
  exact gad_not_both hq

theorem gac14RawForward {p : gac14RawCtl} {q : gac14Ctl 0} {Y r : Tree} {c : Nat}
    {os : List (Option (Tree × Nat))} (hp : gac14ParseCtl p 0 = some q)
    (h : gac14Exec (gac14Compile q) Y q gac14Empty os r c) :
    gac14RawCompile p = some (gac14Compile q) ∧
      ∃ n, Tree.EvalC (gac14Compile q) Y r n ∧ c+725 ≤ n ∧
        n ≤ gac14Upper q gac14Empty os + 725 := by
  exact ⟨by simp [gac14RawCompile, hp], gac14Forward h⟩

example : gac14CheckCtl (.ret (.var 0)) 0 = false := rfl
example : gac14CheckCtl (.probe 1 (.ret (.var 0))) 0 = true := rfl
example : gac14CheckCtl (.probe 1 (.ret (.var 1))) 0 = false := rfl
example : gac14CheckData (.split (.lit .leaf) (.lit .leaf) (.var 0) (.var 1)) 0 = true := rfl
example : gac14CheckData (.split (.lit .leaf) (.var 0) (.var 0) (.var 1)) 0 = false := rfl

end Gat
end TreeCalculus

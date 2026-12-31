/-
# Priced runtime emission of a fixed descriptor prefix

The generated source emits every node of its literal fields, then appends
the normal runtime input as the last field. `rppEmit_cost` gives its exact
actual fxEntry cost, and `rppEmit_price` bounds that cost in the expanded
literal mass. `rppEmit_source_size` also charges the serialized producer.
The original source and independent retained-environment peak analyses are
both computed; the full grade is at most one, irrespective of literal mass.

Not proved here. Emitting a fixed certificate is distinct from generating
certificates from a changing source descriptor. This is not a uniform
source-taking compiler, a bound on host certificate assembly, or a live-heap
bound. Constants are explicitly charged and are not bounded by degree one.
-/
import TreeCalculus.ReflGrade15SharpRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem rppRunC_cast {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k w k' w' : Nat}
    (h : gcRunC P env e r k w) (hk : k = k') (hw : w = w') : gcRunC P env e r k' w' :=
  hk ▸ hw ▸ h

def rppLiteralPoly : Tree → RptPoly
  | leaf => .c 1
  | stem t => .add (rppLiteralPoly t) (.c 1)
  | fork u v => .add (.add (rppLiteralPoly u) (rppLiteralPoly v)) (.c 1)

def rppLiteralWeight : Tree → Nat
  | leaf => 1
  | stem t => rppLiteralWeight t + 9
  | fork u v => rppLiteralWeight u + rppLiteralWeight v + 17

theorem rppLiteral_an (ss : List RptSig) (Γ : List RptK) (t : Tree) :
    rptAn ss Γ (rpu14LiteralFO t) = some (rppLiteralPoly t, rppLiteralPoly t, []) := by
  induction t with
  | leaf => rfl
  | stem t ih => simp [rpu14LiteralFO, rppLiteralPoly, rptAn, ih]
  | fork u v iu iv => simp [rpu14LiteralFO, rppLiteralPoly, rptAn, iu, iv, rptVAdd]

theorem rppLiteral_poly (t : Tree) :
    (rppLiteralPoly t).deg = 0 ∧ ∀ N, (rppLiteralPoly t).ev N = t.size := by
  induction t with
  | leaf => exact ⟨rfl, fun _ => rfl⟩
  | stem t ih => simp [rppLiteralPoly, RptPoly.deg, RptPoly.ev, size, ih.1, ih.2]
  | fork u v iu iv => simp [rppLiteralPoly, RptPoly.deg, RptPoly.ev, size, iu.1, iv.1, iu.2, iv.2]

theorem rppLiteral_trace (P : List FO) (env : List Tree) (t : Tree) :
    gcRunC P env (rpu14LiteralFO t) t t.size (rppLiteralWeight t) := by
  induction t with
  | leaf => exact .leaf
  | stem t ih => exact .stem ih
  | fork u v iu iv => exact .fork iu iv

theorem rppLiteral_price (t : Tree) :
    t.size ≤ rppLiteralWeight t ∧ rppLiteralWeight t ≤ 17 * t.size := by
  induction t with
  | leaf => simp [rppLiteralWeight, size]
  | stem t ih => simp only [rppLiteralWeight, size, Nat.mul_add, Nat.mul_one]; omega
  | fork u v iu iv => simp only [rppLiteralWeight, size, Nat.mul_add, Nat.mul_one]; omega

/-- Constants are all emitted; the runtime input is used once as the last field. -/
def rppEmitFO : List Tree → FO
  | [] => .fork (.fork .leaf (.var 1)) .leaf
  | t :: ts => .fork (.fork .leaf (rpu14LiteralFO t)) (rppEmitFO ts)

def rppEmitValue (ts : List Tree) (x : Tree) : Tree := rpu14FrameList (ts ++ [x])

def rppEmitMass : List Tree → Nat
  | [] => 4
  | t :: ts => t.size + rppEmitMass ts + 3

def rppEmitWeight : List Tree → Nat
  | [] => 67
  | t :: ts => rppLiteralWeight t + rppEmitWeight ts + 35

def rppEmitTime : List Tree → RptPoly
  | [] => .add (.add (.add (.add (.c 1) (.c 1)) (.c 1)) (.c 1)) (.c 1)
  | t :: ts => .add (.add (.add (.add (.c 1) (rppLiteralPoly t)) (.c 1)) (rppEmitTime ts)) (.c 1)

def rppEmitSize : List Tree → RptPoly
  | [] => .add (.add (.add (.add (.c 1) .x) (.c 1)) (.c 1)) (.c 1)
  | t :: ts => .add (.add (.add (.add (.c 1) (rppLiteralPoly t)) (.c 1)) (rppEmitSize ts)) (.c 1)

def rppEmitSig (ts : List Tree) : RptSig :=
  ⟨.add (rppEmitTime ts) (.c 2), .add (rppEmitSize ts) (.c 0), 0⟩

theorem rppEmit_an (ss : List RptSig) (ts : List Tree) :
    rptAn ss [.sf, .nrm, .no] (rppEmitFO ts) = some (rppEmitTime ts, rppEmitSize ts, []) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [rppEmitFO, rppEmitTime, rppEmitSize, rptAn, rppLiteral_an, ih, rptVAdd]

theorem rppEmit_defSig (ss : List RptSig) (ts : List Tree) :
    rptDefSig ss (.plain (rppEmitFO ts)) = some (rppEmitSig ts) := by
  simp [rptDefSig, rppEmit_an, rptSplit, rptMulC, rppEmitSig]

theorem rppEmit_polynomials (ts : List Tree) :
    (rppEmitTime ts).deg = 0 ∧ (rppEmitSize ts).deg = 1 ∧
      ∀ N, (rppEmitTime ts).ev N = rppEmitMass ts + 1 ∧
        (rppEmitSize ts).ev N = rppEmitMass ts + N := by
  induction ts with
  | nil =>
    refine ⟨rfl, rfl, ?_⟩
    intro N
    constructor
    · rfl
    · change 1 + N + 1 + 1 + 1 = 4 + N
      omega
  | cons t ts ih =>
    simp only [rppEmitTime, rppEmitSize, RptPoly.deg, (rppLiteral_poly t).1, ih.1, ih.2.1]
    refine ⟨rfl, rfl, ?_⟩
    intro N
    have ht := (rppLiteral_poly t).2 N
    have hi := ih.2.2 N
    simp only [RptPoly.ev, ht, hi.1, hi.2, rppEmitMass]
    constructor <;> omega

theorem rppEmit_value_size (ts : List Tree) (x : Tree) :
    (rppEmitValue ts x).size = rppEmitMass ts + x.size := by
  induction ts with
  | nil => simp only [rppEmitValue, List.nil_append, rpu14FrameList, rppEmitMass, size]; omega
  | cons t ts ih =>
    change (fork (fork leaf t) (rppEmitValue ts x)).size = _
    simp only [size, ih, rppEmitMass]
    omega

theorem rppEmit_trace (P : List FO) (env : List Tree) (ts : List Tree) (x : Tree)
    (hx : env[1]? = some x) :
    gcRunC P env (rppEmitFO ts) (rppEmitValue ts x) (rppEmitMass ts + 1) (rppEmitWeight ts) := by
  induction ts with
  | nil => exact .fork (.fork .leaf (.var hx)) .leaf
  | cons t ts ih =>
    have h := gcRunC.fork (gcRunC.fork gcRunC.leaf (rppLiteral_trace P env t)) ih
    exact rppRunC_cast h (by simp only [rppEmitMass]; omega)
      (by simp only [rppEmitWeight]; omega)

theorem rppEmit_body_trace (P : List FO) (ts : List Tree) (f : Nat) (x s : Tree) :
    gcRunC P [fork x s] ((RptDef.plain (rppEmitFO ts)).body f) (rppEmitValue ts x)
      (rppEmitMass ts + 3) (rppEmitWeight ts + 442) := by
  have h := gcRunC.caseFork (e0 := FO.leaf) (e1 := FO.leaf)
    (gcRunC.var (show [fork x s][0]? = some (fork x s) from rfl))
    (rppEmit_trace P [s, x, fork x s] ts x rfl)
  exact rppRunC_cast h (by omega) (by omega)

def rppEmitDefs (ts : List Tree) : List RptDef := [.plain (rppEmitFO ts)]

theorem rppEmit_check (ts : List Tree) : rptCheck (rppEmitDefs ts) = some [rppEmitSig ts] := by
  simp [rppEmitDefs, rptCheck, rptCheckAux, rppEmit_defSig]

/-- Exact tree-rule cost of constructing the entire expanded literal prefix. -/
theorem rppEmit_cost (ts : List Tree) (x s : Tree) :
    EvalC (fxEntry (rptProg (rppEmitDefs ts)) 0) (fork x s) (rppEmitValue ts x)
      (rppEmitWeight ts + 460) := by
  have hb : (rptProg (rppEmitDefs ts))[0]? = some ((RptDef.plain (rppEmitFO ts)).body 0) := rfl
  rw [fxEntry_eq hb]
  have h := gcEntry (gcSim (rppEmit_body_trace (rptProg (rppEmitDefs ts)) ts 0 x s))
  simpa only [Nat.add_assoc] using h

theorem rppEmit_price (ts : List Tree) :
    rppEmitMass ts ≤ rppEmitWeight ts + 460 ∧
      rppEmitWeight ts + 460 ≤ 17 * rppEmitMass ts + 475 := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    have ht := rppLiteral_price t
    simp only [rppEmitMass, rppEmitWeight, Nat.mul_add]
    omega

theorem rppLiteral_source_size (t : Tree) :
    (rpu14FoCode (rpu14LiteralFO t)).size ≤ 6 * t.size := by
  induction t with
  | leaf => decide
  | stem t ih => simp only [rpu14LiteralFO, rpu14FoCode, rpu14Num_size, size, Nat.mul_add, Nat.mul_one]; omega
  | fork u v iu iv => simp only [rpu14LiteralFO, rpu14FoCode, rpu14Num_size, size, Nat.mul_add, Nat.mul_one]; omega

theorem rppEmit_source_size (ts : List Tree) :
    (rpu14DefCode (.plain (rppEmitFO ts))).size ≤ 6 * rppEmitMass ts + 4 := by
  have h : (rpu14FoCode (rppEmitFO ts)).size ≤ 6 * rppEmitMass ts + 2 := by
    induction ts with
    | nil => decide
    | cons t ts ih =>
      have ht := rppLiteral_source_size t
      simp only [rppEmitFO, rpu14FoCode, rpu14Num_size, size, rppEmitMass, Nat.mul_add]
      omega
  simp only [rpu14DefCode, size]
  omega

/-- Both computed analyses, retaining the input and every source environment. -/
theorem rppEmit_analysis (ts : List Tree) (ss : List RptSig) (ps : List Rpu14PeakSig) :
    ∃ p, rpu14PeakDef ss ps (.plain (rppEmitFO ts)) = some p ∧
      rpu14SourceGrade (rppEmitSig ts) p ≤ 1 := by
  have hn : r15GradeSharpN ss ps [.sf, .nrm, .no] (rppEmitFO ts) 0 1 0 := by
    induction ts with
    | nil =>
      exact r15GradeSharp_n_fork
        (r15GradeSharp_n_fork (r15GradeSharp_n_leaf ss ps [.sf, .nrm, .no])
          (r15GradeSharp_n_var (i := 1) rfl))
        (r15GradeSharp_n_leaf ss ps [.sf, .nrm, .no])
    | cons t ts ih =>
      exact r15GradeSharp_n_fork
        (r15GradeSharp_n_fork (r15GradeSharp_n_leaf ss ps [.sf, .nrm, .no])
          (r15GradeSharp_n_literal ss ps [.sf, .nrm, .no] t)) ih
  obtain ⟨σ, p, hσ, hp, _, ht, hz, hpk⟩ := r15GradeSharp_plain hn
  have he := Option.some.inj ((rppEmit_defSig ss ts).symm.trans hσ)
  subst σ
  exact ⟨p, hp, by simp only [rpu14SourceGrade]; omega⟩

end Tree
end TreeCalculus

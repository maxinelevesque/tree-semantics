/-
# Exact independent peak analysis of the generated descriptor producer

The peak checker is evaluated symbolically on the generated producer, rather
than merely invoking its totality theorem. `rppEmit_peak_check` identifies the
entire computed peak table. `rppEmit_peak_budget` bounds its actual signature
value by (expanded literal mass + 1) * (2*normal + 2*safe + 5), retaining the
normal/safe input environments as well as intermediate emitted fields.

Not proved here. This source-value/environment bound is not live heap or total
allocation. It prices runtime emission of fixed literal fields, not host
certificate synthesis or a changing-source compiler.
-/
import TreeCalculus.ReflPolyPushEmit

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def rppPeakLeaf : Rpu14PeakSig := ⟨.c 0, 1⟩

def rppPeakFork (p q : Rpu14PeakSig) : Rpu14PeakSig :=
  ⟨.add (.add p.normal q.normal) (.c 1), p.safe + q.safe⟩

def rppLiteralPeak : Tree → Rpu14PeakSig
  | leaf => rppPeakLeaf
  | stem t => ⟨.add (rppLiteralPeak t).normal (.c 1), (rppLiteralPeak t).safe⟩
  | fork u v => rppPeakFork (rppLiteralPeak u) (rppLiteralPeak v)

def rppEmitExprPeak : List Tree → Rpu14PeakSig
  | [] => rppPeakFork (rppPeakFork rppPeakLeaf rppPeakLeaf) rppPeakLeaf
  | t :: ts => rppPeakFork (rppPeakFork rppPeakLeaf (rppLiteralPeak t)) (rppEmitExprPeak ts)

def rppEmitPeak (ts : List Tree) : Rpu14PeakSig :=
  ⟨.add (rppEmitExprPeak ts).normal
    (rptMulC (rppEmitExprPeak ts).safe (.add (.mul (.c 2) .x) (.c 5))),
    2 * (rppEmitExprPeak ts).safe⟩

theorem rppLiteral_peak_an (ss : List RptSig) (ps : List Rpu14PeakSig) (Γ : List RptK) (t : Tree) :
    rpu14PeakAn ss ps Γ (rpu14LiteralFO t) = some (rppLiteralPeak t) := by
  induction t with
  | leaf => rfl
  | stem t ih => simp [rpu14LiteralFO, rpu14PeakAn, ih, rppLiteralPeak]
  | fork u v iu iv => simp [rpu14LiteralFO, rpu14PeakAn, iu, iv, rppLiteralPeak, rppPeakFork]

theorem rppEmit_peak_an (ss : List RptSig) (ps : List Rpu14PeakSig) (ts : List Tree) :
    rpu14PeakAn ss ps [.sf, .nrm, .no] (rppEmitFO ts) = some (rppEmitExprPeak ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [rppEmitFO, rpu14PeakAn, rppLiteral_peak_an, ih, rppEmitExprPeak, rppPeakFork, rppPeakLeaf]

theorem rppEmit_peak_def (ss : List RptSig) (ps : List Rpu14PeakSig) (ts : List Tree) :
    rpu14PeakDef ss ps (.plain (rppEmitFO ts)) = some (rppEmitPeak ts) := by
  simp [rpu14PeakDef, rppEmit_peak_an, rppEmitPeak]

theorem rppEmit_peak_check (ts : List Tree) :
    rpu14PeakCheck (rppEmitDefs ts) = some [rppEmitPeak ts] := by
  simp [rppEmitDefs, rpu14PeakCheck, rpu14PeakCheckAux, rppEmit_defSig, rppEmit_peak_def]

theorem rppLiteral_peak_mass (t : Tree) (N : Nat) :
    (rppLiteralPeak t).normal.ev N + (rppLiteralPeak t).safe = t.size := by
  induction t with
  | leaf => rfl
  | stem t ih => simp only [rppLiteralPeak, RptPoly.ev, size]; omega
  | fork u v iu iv => simp only [rppLiteralPeak, rppPeakFork, RptPoly.ev, size]; omega

theorem rppEmit_peak_mass (ts : List Tree) (N : Nat) :
    (rppEmitExprPeak ts).normal.ev N + (rppEmitExprPeak ts).safe = rppEmitMass ts + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := rppLiteral_peak_mass t N
    simp only [rppEmitExprPeak, rppPeakFork, rppPeakLeaf, RptPoly.ev, rppEmitMass]
    omega

/-- Full computed value bound: retained inputs are included in both terms. -/
theorem rppEmit_peak_budget (ts : List Tree) (N S : Nat) :
    (rppEmitPeak ts).normal.ev N + (rppEmitPeak ts).safe * S ≤
      (rppEmitMass ts + 1) * (2*N + 2*S + 5) := by
  let A := (rppEmitExprPeak ts).normal.ev N
  let B := (rppEmitExprPeak ts).safe
  let E := 2*N + 2*S + 5
  have hm : A + B = rppEmitMass ts + 1 := rppEmit_peak_mass ts N
  have hE : 1 ≤ E := by dsimp [E]; omega
  have hA : A ≤ A*E := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left A hE
  have he : (rppEmitPeak ts).normal.ev N + (rppEmitPeak ts).safe * S = A + B*E := by
    simp only [rppEmitPeak, RptPoly.ev, rptMulC_ev, A, B, E,
      Nat.add_mul, Nat.mul_assoc, Nat.mul_comm]
    omega
  change (rppEmitPeak ts).normal.ev N + (rppEmitPeak ts).safe * S ≤ (rppEmitMass ts + 1) * E
  rw [he, ←hm, Nat.add_mul]
  exact Nat.add_le_add_right hA (B*E)

theorem rppEmit_peak_sound (ts : List Tree) :
    rpu14PeakSem (rptProg (rppEmitDefs ts)) 0 (rppEmitPeak ts) :=
  rpu14PeakCheck_sound (rppEmit_check ts) (rppEmit_peak_check ts) 0 (rppEmitPeak ts) rfl

end Tree
end TreeCalculus

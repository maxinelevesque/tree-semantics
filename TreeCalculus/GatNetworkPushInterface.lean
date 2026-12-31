/-
# A protected two-value interface with genuinely different private syntax

The sender has two constants. The receiver has one constant and a unary
operation; the second protected value is represented by applying that
operation. A later private extension adds a binary operation. Certificates,
models and morphism obligations below are concrete native GAT data.

Not proved here: modal cooperation, classifying topoi, arbitrary interface
migration, or imported external communication correspondence. The Boolean model witnesses a
protected semantic distinction; it does not classify all models.
-/
import TreeCalculus.GatNetwork15Messages
import TreeCalculus.GatNetwork15Relay

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gnpSort : Srt := ⟨0, []⟩

def gnpSourcePres : Pres := r15NetBoolPres

def gnpSourceTerm (bit : Bool) : Tm := r15NetConceptTerm bit

def gnpSourceJ (bit : Bool) : Judgement := .tm [] (gnpSourceTerm bit) gnpSort

def gnpSourceD : Deriv := .op (.argsNil .teleNil)

def gnpReceiverPres : Pres :=
  [.sort [], .op [] gnpSort, .op [gnpSort] gnpSort]

def gnpZero : Tm := .op 1 []

def gnpNeg (t : Tm) : Tm := .op 2 [t]

def gnpReceiverTerm (bit : Bool) : Tm := if bit then gnpNeg gnpZero else gnpZero

/-- The additional binary operation is private to the changed receiver. -/
def gnpChangedPres : Pres := gnpReceiverPres ++ [.op [gnpSort, gnpSort] gnpSort]

def gnpPrivateTerm : Tm := .op 3 [gnpZero, gnpZero]

def gnpTargetPres (changed : Bool) : Pres :=
  if changed then gnpChangedPres else gnpReceiverPres

def gnpForeignMorph : GmMorph :=
  [.sort gnpSort, .op gnpZero, .op (gnpNeg gnpZero)]

def gnpForeignDs (changed : Bool) : List Deriv :=
  [sortD (gnpTargetPres changed) [] gnpSort,
   tmD (gnpTargetPres changed) [] gnpZero,
   tmD (gnpTargetPres changed) [] (gnpNeg gnpZero)]

def gnpReceivedJ (bit : Bool) : Judgement := gmJ gnpForeignMorph (gnpSourceJ bit)

def gnpReceivedD (changed bit : Bool) : Deriv :=
  gmD gnpSourcePres (gnpTargetPres changed) gnpForeignMorph
    (gnpForeignDs changed) (gnpSourceJ bit) gnpSourceD

theorem gnpSource_scoped : gnpSourcePres.scoped = true := by decide +kernel

theorem gnpTarget_scoped (changed : Bool) : (gnpTargetPres changed).scoped = true := by
  cases changed <;> decide +kernel

theorem gnpSource_checked (bit : Bool) : check gnpSourcePres (gnpSourceJ bit) gnpSourceD = true :=
  r15NetConcept_checked bit

theorem gnpForeign_checked (changed : Bool) :
    gmCheck gnpSourcePres (gnpTargetPres changed) gnpForeignMorph (gnpForeignDs changed) = true := by
  cases changed <;> decide +kernel

theorem gnpForeign_regular (changed : Bool) :
    gmRegular gnpSourcePres (gnpForeignDs changed) = true := by
  cases changed <;> decide +kernel

theorem gnpReceivedJ_eq (bit : Bool) :
    gnpReceivedJ bit = .tm [] (gnpReceiverTerm bit) gnpSort := by
  cases bit <;> rfl

theorem gnpReceived_checked (changed bit : Bool) :
    check (gnpTargetPres changed) (gnpReceivedJ bit) (gnpReceivedD changed bit) = true :=
  gmD_ok gnpSource_scoped (gnpTarget_scoped changed) (gnpForeign_checked changed)
    (gnpForeign_regular changed) gnpSourceD (gnpSource_checked bit) trivial

/-- The public values are interpreted alike, but the checkers have different
operation arities and the extension admits an additional private judgement. -/
theorem gnpHeterogeneous :
    check gnpSourcePres (gnpSourceJ true) gnpSourceD = true ∧
    check gnpReceiverPres (gnpSourceJ true) gnpSourceD = false ∧
    check gnpSourcePres (.tm [] (gnpNeg gnpZero) gnpSort)
      (tmD gnpReceiverPres [] (gnpNeg gnpZero)) = false ∧
    check gnpReceiverPres (.tm [] (gnpNeg gnpZero) gnpSort)
      (tmD gnpReceiverPres [] (gnpNeg gnpZero)) = true ∧
    check gnpReceiverPres (.tm [] gnpPrivateTerm gnpSort)
      (tmD gnpChangedPres [] gnpPrivateTerm) = false ∧
    check gnpChangedPres (.tm [] gnpPrivateTerm gnpSort)
      (tmD gnpChangedPres [] gnpPrivateTerm) = true := by
  decide +kernel

def gnpReceiverModel : SetModel Bool where
  mem _ _ _ := True
  op f args := match f, args with
    | 2, [a] => !a
    | 3, [a, b] => Bool.xor a b
    | _, _ => false

theorem gnpReceiverModel_valid (changed : Bool) :
    gnpReceiverModel.IsModel (gnpTargetPres changed) := by
  intro k D hk
  have hm := List.mem_of_getElem? hk
  cases changed
  · simp only [gnpTargetPres, Bool.false_eq_true, ite_false, gnpReceiverPres,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · trivial
    all_goals intro ρ hρ; trivial
  · simp only [gnpTargetPres, ite_true, gnpChangedPres, gnpReceiverPres,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · trivial
    all_goals intro ρ hρ; trivial

theorem gnpProtected_semantics (bit : Bool) :
    r15NetBoolModel.ev [] (gnpSourceTerm bit) = bit ∧
    gnpReceiverModel.ev [] (gnpReceiverTerm bit) = bit := by
  cases bit <;> exact ⟨rfl, rfl⟩

/-- Distinct even modulo derivable equality in either target presentation. -/
theorem gnpProtected_not_equal (changed : Bool) :
    ¬ Derivable (gnpTargetPres changed)
      (.tmEq [] (gnpReceiverTerm false) (gnpReceiverTerm true) gnpSort) := by
  intro h
  have hs := SetModel.gat_sound (gnpTarget_scoped changed) (gnpReceiverModel_valid changed) h
  have he := (hs [] (by trivial)).2
  rw [(gnpProtected_semantics false).2, (gnpProtected_semantics true).2] at he
  cases he

/-- The admitted presentation change uses the actual GAT inclusion checker. -/
def gnpChangeMorph : GmMorph := gmIdM gnpReceiverPres

def gnpChangeDs : List Deriv := gmInclD gnpChangedPres gnpReceiverPres

theorem gnpChange_checked :
    gmCheck gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs = true := by
  decide +kernel

theorem gnpChange_regular : gmRegular gnpReceiverPres gnpChangeDs = true := by
  decide +kernel

theorem gnpChange_protected (bit : Bool) :
    gmJ gnpChangeMorph (gnpReceivedJ bit) = gnpReceivedJ bit := by
  cases bit <;> rfl

/-- All old checked certificates transport; correctness is derived, not an
assumed field in an update record. -/
theorem gnpChange_transport (J : Judgement) (d : Deriv)
    (hc : check gnpReceiverPres J d = true) (hJ : gmArgsOK J) :
    check gnpChangedPres (gmJ gnpChangeMorph J)
      (gmD gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs J d) = true :=
  gmD_ok (gnpTarget_scoped false) (gnpTarget_scoped true)
    gnpChange_checked gnpChange_regular d hc hJ

end Gat
end TreeCalculus

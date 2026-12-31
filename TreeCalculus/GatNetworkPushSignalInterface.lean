/-
# Two permitted private capability extensions selected by a protected request

The initial presentation has no operation at slot 4. One installation may
fill that slot with either a nullary or a unary operation. The private task
asks for a checked use of that particular new operation, not its Boolean
label. The two signatures cannot both inhabit the single permitted slot.
The old protected zero/negation interface remains semantically distinct.

Not proved here: arbitrary private-fact transfer, overloaded operations,
unrestricted checker replacement, physical linear resources, authentication,
modal cooperation or external communication correspondence. This new source is UNCOMPILED.
-/
import TreeCalculus.GatNetworkPushMutual

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gnpSignalArity (choice : Bool) : List Srt := if choice then [gnpSort] else []

def gnpSignalPres (choice : Bool) : Pres :=
  gnpChangedPres ++ [.op (gnpSignalArity choice) gnpSort]

/-- This is the whole primitive installation grammar: one of two signatures
at the one vacant operation slot. No union/overload primitive is admitted. -/
inductive gnpSignalPrimitive : Pres → Prop where
  | nullary : gnpSignalPrimitive (gnpSignalPres false)
  | unary : gnpSignalPrimitive (gnpSignalPres true)

theorem gnpSignal_primitive_cases {P : Pres} (h : gnpSignalPrimitive P) :
    ∃ choice, P = gnpSignalPres choice := by
  cases h with
  | nullary => exact ⟨false, rfl⟩
  | unary => exact ⟨true, rfl⟩

def gnpSignalMorph : GmMorph := gmIdM gnpChangedPres

def gnpSignalDs (choice : Bool) : List Deriv := gmInclD (gnpSignalPres choice) gnpChangedPres

theorem gnpSignal_scoped (choice : Bool) : (gnpSignalPres choice).scoped = true := by
  cases choice <;> decide +kernel

theorem gnpSignal_morphism_checked (choice : Bool) :
    gmCheck gnpChangedPres (gnpSignalPres choice) gnpSignalMorph (gnpSignalDs choice) = true := by
  cases choice <;> decide +kernel

theorem gnpSignal_regular (choice : Bool) : gmRegular gnpChangedPres (gnpSignalDs choice) = true := by
  cases choice <;> decide +kernel

theorem gnpSignal_protected (bit : Bool) :
    gmJ gnpSignalMorph (gnpReceivedJ bit) = gnpReceivedJ bit := by
  cases bit <;> rfl

def gnpSignalD (choice bit : Bool) (d : Deriv) : Deriv :=
  gmD gnpChangedPres (gnpSignalPres choice) gnpSignalMorph (gnpSignalDs choice) (gnpReceivedJ bit) d

theorem gnpSignalD_checked (choice bit : Bool) (d : Deriv)
    (hc : check gnpChangedPres (gnpReceivedJ bit) d = true) :
    check (gnpSignalPres choice) (gnpReceivedJ bit) (gnpSignalD choice bit d) = true := by
  have h := gmD_ok (gnpRepeat_scoped false) (gnpSignal_scoped choice)
    (gnpSignal_morphism_checked choice) (gnpSignal_regular choice) d hc
    (show gmArgsOK (gnpReceivedJ bit) from by cases bit <;> trivial)
  rwa [gnpSignal_protected bit] at h

/-- The remote task requires a use of the newly provisioned operation. The
unary case actually supplies the existing public anchor as its argument. -/
def gnpSignalPrivateTerm (world : Bool) : Tm :=
  .op 4 (if world then [gnpZero] else [])

def gnpSignalPrivateJ (world : Bool) : Judgement := .tm [] (gnpSignalPrivateTerm world) gnpSort

def gnpSignalPrivateD (world : Bool) : Deriv := tmD (gnpSignalPres world) [] (gnpSignalPrivateTerm world)

def gnpSignalPrivatePair (world : Bool) : Tree :=
  r15NetProofPair (gnpSignalPrivateJ world) (gnpSignalPrivateD world)

theorem gnpSignal_private_missing (world : Bool) :
    check gnpChangedPres (gnpSignalPrivateJ world) (gnpSignalPrivateD world) = false := by
  cases world <;> decide +kernel

theorem gnpSignal_private_check (choice world : Bool) :
    check (gnpSignalPres choice) (gnpSignalPrivateJ world) (gnpSignalPrivateD world) = decide (choice = world) := by
  cases choice <;> cases world <;> decide +kernel

theorem gnpSignal_private_self (choice : Bool) :
    check (gnpSignalPres choice) (gnpSignalPrivateJ choice) (gnpSignalPrivateD choice) = true := by
  rw [gnpSignal_private_check]
  exact decide_eq_true rfl

theorem gnpSignal_private_iff (choice world : Bool) :
    check (gnpSignalPres choice) (gnpSignalPrivateJ world) (gnpSignalPrivateD world) = true ↔ choice = world := by
  rw [gnpSignal_private_check]
  simp only [decide_eq_true_eq]

/-- Incompatibility is computed from the two actual checker signatures,
not declared as a correctness field of the installation grammar. -/
theorem gnpSignal_private_incompatible (choice : Bool) :
    ¬ (check (gnpSignalPres choice) (gnpSignalPrivateJ false) (gnpSignalPrivateD false) = true ∧
      check (gnpSignalPres choice) (gnpSignalPrivateJ true) (gnpSignalPrivateD true) = true) := by
  rintro ⟨h0, h1⟩
  have e0 := (gnpSignal_private_iff choice false).1 h0
  have e1 := (gnpSignal_private_iff choice true).1 h1
  have he : false = true := e0.symm.trans e1
  cases he

/-- A separate structural route: the obstruction is not specific to the
canonical task certificate. Conversion cannot change an operation's arity. -/
def gnpSignalArityInvariant (P : Pres) : Judgement → Prop
  | .tm _ (.op f args) _ => ∃ Δ B, P[f]? = some (.op Δ B) ∧ args.length = Δ.length
  | .args _ _ args Δ => args.length = Δ.length
  | _ => True

theorem gnpSignal_derivable_arity {P : Pres} {J : Judgement} (h : Derivable P J) :
    gnpSignalArityInvariant P J := by
  induction h with
  | teleNil => trivial
  | teleCons _ _ _ _ => trivial
  | sortSym _ _ _ => trivial
  | var _ _ _ => trivial
  | op hf _ ih => exact ⟨_, _, hf, ih⟩
  | @conv Γ t A B _ _ ih _ => cases t <;> exact ih
  | refl _ _ => trivial
  | symm _ _ => trivial
  | trans _ _ _ _ => trivial
  | convEq _ _ _ _ => trivial
  | opCong _ _ _ => trivial
  | ax _ _ _ => trivial
  | sortRefl _ _ => trivial
  | sortSymm _ _ => trivial
  | sortTrans _ _ _ _ => trivial
  | sortCong _ _ _ => trivial
  | sortAx _ _ _ => trivial
  | argsNil _ _ => rfl
  | argsCons _ _ _ ih => exact congrArg (· + 1) ih
  | argsEqNil _ _ => trivial
  | argsEqCons _ _ _ _ => trivial

theorem gnpSignal_private_initial_impossible (world : Bool) :
    ¬ Derivable gnpChangedPres (gnpSignalPrivateJ world) := by
  intro h
  obtain ⟨Δ, B, hslot, _⟩ := gnpSignal_derivable_arity h
  change none = some (Decl.op Δ B) at hslot
  cases hslot

theorem gnpSignal_private_derivable_iff (choice world : Bool) :
    Derivable (gnpSignalPres choice) (gnpSignalPrivateJ world) ↔ choice = world := by
  constructor
  · intro h
    obtain ⟨Δ, B, hslot, hlen⟩ := gnpSignal_derivable_arity h
    have hs : (gnpSignalPres choice)[4]? = some (.op (gnpSignalArity choice) gnpSort) := by
      cases choice <;> rfl
    rw [hs] at hslot
    injection hslot with hdecl
    injection hdecl with harity hsort
    subst Δ
    subst B
    cases choice <;> cases world <;> simp [gnpSignalArity] at hlen ⊢
  · intro h
    subst world
    exact check_sound (gnpSignalPrivateD choice) (gnpSignal_private_self choice)

theorem gnpSignal_private_any_certificate_rejected (choice world : Bool) (hne : choice ≠ world) (d : Deriv) :
    check (gnpSignalPres choice) (gnpSignalPrivateJ world) d = false := by
  cases hc : check (gnpSignalPres choice) (gnpSignalPrivateJ world) d with
  | false => rfl
  | true => exact False.elim (hne ((gnpSignal_private_derivable_iff choice world).1 (check_sound d hc)))

theorem gnpSignal_model (choice : Bool) : gnpReceiverModel.IsModel (gnpSignalPres choice) := by
  intro k D hk
  have hm := List.mem_of_getElem? hk
  simp only [gnpSignalPres, gnpChangedPres, gnpReceiverPres,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · trivial
  all_goals intro ρ hρ; trivial

theorem gnpSignal_semantic_distinction (choice : Bool) :
    ¬ Derivable (gnpSignalPres choice)
      (.tmEq [] (gnpReceiverTerm false) (gnpReceiverTerm true) gnpSort) := by
  intro h
  have hs := SetModel.gat_sound (gnpSignal_scoped choice) (gnpSignal_model choice) h
  have he := (hs [] (by trivial)).2
  rw [(gnpProtected_semantics false).2, (gnpProtected_semantics true).2] at he
  cases he

end Gat
end TreeCalculus

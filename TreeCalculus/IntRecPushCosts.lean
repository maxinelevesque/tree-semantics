/-
# Component sums and the expanded size of captured generated code

UNCOMPILED draft. Admission has three actual weighted components: environment
validation V, raw validation/traversal/code generation T, and capture/closing C.
The exact wrapper adds1773 tree rules. Query invokes the stored executable
with its own count E and adds22. Literal output-size identities charge the
captured numbers in BOTH AST and executable. Ordinary binding is retained in
the output; beta-expanded substitution is not treated as free.

Not proved here. No universal linear bound in open-input size, least-fuel
claim, physical copying/allocation/peak bound, or amortized speedup is asserted.
In particular, two upper bounds cannot be subtracted to prove a benefit.
-/
import TreeCalculus.IntRecPushReceiver

namespace TreeCalculus
open Tree Expr

theorem irpGCCast {P env e r k n m} (h : gcRunC P env e r k n) (he : n = m) :
    gcRunC P env e r k m := he ▸ h

/-- Each summand is the weight of an actual FO derivation, including all
recursive calls, scope checks, generated projections, and output construction. -/
theorem irpAdmission_component_sum (ns : List Nat) (e : irpNat)
    (hd : irpNatNeed e ≤ ns.length) :
    ∃ kV V kT T kC C,
      gcRunC irpReceiverProgram [irpEnvBytes ns] irpEnvBody (.stem (num ns.length)) kV V ∧
      gcRunC irpReceiverProgram [.fork (num ns.length) (irs14TmCode (irpNatSource e))]
        irpCompileBody (irpPacket e) kT T ∧
      gcRunC irpReceiverProgram [.fork (irpEnvBytes ns) (irpPacket e)] irpCloseBody
        (irpAdmissionResult (irpEnvBytes ns) (irs14TmCode (irpNatSource e))) kC C ∧
      EvalC irpAdmission (.fork (irpEnvBytes ns) (irs14TmCode (irpNatSource e)))
        (irpAdmissionResult (irpEnvBytes ns) (irs14TmCode (irpNatSource e))) (V+T+C+1773) := by
  have hv : Run irpReceiverProgram [irpEnvBytes ns] irpEnvBody (.stem (num ns.length)) := by
    simpa only [irpEnvRead_complete, irpDepthResult] using irpEnv_run (irpEnvBytes ns)
  have ht : Run irpReceiverProgram [.fork (num ns.length) (irs14TmCode (irpNatSource e))]
      irpCompileBody (irpPacket e) := by
    simpa only [irpRead_complete e ns.length hd, irpResult, irpReceiverProgram] using
      irpRun_append (irpRead_run (irs14TmCode (irpNatSource e)) ns.length)
        [irpEnvBody, irpCloseBody, irpAdmitBody, irpReceiveBody]
  have hc : Run irpReceiverProgram [.fork (irpEnvBytes ns) (irpPacket e)] irpCloseBody
      (irpAdmissionResult (irpEnvBytes ns) (irs14TmCode (irpNatSource e))) := by
    simpa only [irpPacket, irpAdmissionResult, irpEnvRead_complete, irpRead_complete e ns.length hd] using
      irpClose_run ns (irs14TmCode (irpNatSource (irpNatFold e))) (irpNatCompile (irpNatFold e))
  obtain ⟨kV, V, hV⟩ := gcRunC_of_run hv
  obtain ⟨kT, T, hT⟩ := gcRunC_of_run ht
  obtain ⟨kC, C, hC⟩ := gcRunC_of_run hc
  refine ⟨kV, V, kT, T, kC, C, hV, hT, hC, ?_⟩
  have h : gcRunC irpReceiverProgram
      [.fork (irpEnvBytes ns) (irs14TmCode (irpNatSource e))] irpAdmitBody
      (irpAdmissionResult (irpEnvBytes ns) (irs14TmCode (irpNatSource e))) _ _ :=
    .caseFork (.var rfl)
      (.caseStem (.call (.var rfl) rfl hV)
        (.caseFork (.call (.fork (.var rfl) (.var rfl)) rfl hT)
          (.call (.fork (.var rfl) (.fork (.var rfl) (.var rfl))) rfl hC)))
  rw [irpAdmission, fxEntry_eq (show irpReceiverProgram[9]? = some irpAdmitBody from rfl)]
  exact (gcEntry (gcSim h)).cast (by omega)

theorem irpQuery_counted {guard ast exe r : Tree} {E : Nat}
    (h : EvalC exe .leaf r E) :
    EvalC irpQuery (.fork guard (.fork ast exe)) r (E+22) := by
  have hbody : EvC (ext ρ0 (.fork guard (.fork ast exe))) irpQueryBody r
      ((0+(0+0+6)+6)+0+E) :=
    .app (.app (.const _) (.app (.const _) (.var none) (gcSnd _ _)) (gcSnd _ _)) (.const _) h
  exact (lam_cost hbody).cast (by simp only [irpQueryBody, overhead]; omega)

/-- Installation count includes the actual admission program as a component;
state inspection and construction are charged by the receiver's FO run. -/
theorem irpReceiver_counted (state env t : Tree) :
    ∃ k R, gcRunC irpReceiverProgram [.fork state (.fork env t)] irpReceiveBody
      (irpReceiveResult state (.fork env t)) k R ∧
      EvalC irpReceiver (.fork state (.fork env t)) (irpReceiveResult state (.fork env t)) (R+18) := by
  obtain ⟨k, R, hR⟩ := gcRunC_of_run (irpReceive_run state env t)
  refine ⟨k, R, hR, ?_⟩
  rw [irpReceiver, fxEntry_eq (show irpReceiverProgram[10]? = some irpReceiveBody from rfl)]
  exact gcEntry (gcSim hR)

theorem irpWrapAst_size (n ast : Tree) :
    (irpWrapAst n ast).size = ast.size + n.size + 31 := by
  simp [irpWrapAst, irs14TyCode, num, Tree.size]
  omega

theorem irpWrapCode_size (n c : Tree) :
    (irpApply (irpLam c) (irpK n)).size = c.size + n.size + idT.size + 18 := by
  simp only [irpApply, irpLam, irpThunk, irpK, irpS, Tree.size]
  omega

def irpEnvPayloadSize : List Nat → Nat
  | [] => 0
  | n :: ns => (num n).size + irpEnvPayloadSize ns

/-- Expanded output charges two copies of each captured numeral payload.
It also charges the complete original AST and executable baselines. -/
theorem irpCaptured_size (ns : List Nat) (ast exe : Tree) :
    (Tree.fork (irpCloseAst ns ast) (irpCloseCode ns exe)).size =
      (Tree.fork ast exe).size + 2 * irpEnvPayloadSize ns + ns.length * (idT.size + 49) := by
  induction ns generalizing ast exe with
  | nil => simp [irpCloseAst, irpCloseCode, irpEnvPayloadSize]
  | cons n ns ih =>
      rw [irpCloseAst, irpCloseCode, ih]
      simp only [Tree.size, irpWrapAst_size, irpWrapCode_size, irpEnvPayloadSize,
        List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega

/-- Retaining ordinary binders gives a concrete linear ENVIRONMENT capture
overhead. This is not a bound for arbitrary expanded substitution. -/
theorem irpEnvPayloadSize_eq (ns : List Nat) :
    irpEnvPayloadSize ns = ns.sum + ns.length := by
  induction ns <;> simp_all [irpEnvPayloadSize, r15CodeNumSize, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem irpCaptured_quoted_changes :
    irpCloseAst [2] (irs14TmCode (irpNatSource (irpNatFamily 4))) ≠
      irpCloseAst [2] (irs14TmCode (irpNatSource (irpNatFold (irpNatFamily 4)))) := by decide

end TreeCalculus

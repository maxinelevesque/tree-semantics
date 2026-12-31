/-
# Fresh-event payment of elementary recursive paths

Bounded preparation and return paths for arbitrary function descriptors.
These are proved from actual primitive/control executions, for use in the
full recursive cost induction. Literal-priority paths skip memo scanning.

Not proved here: full recursive polynomial work, paid wire I/O or external
layout construction. This additional c1 source is unchecked and excluded
from the four-module Space build cycle.
-/
import TreeCalculus.ReflHeapPushCost

namespace TreeCalculus
namespace Tree

def rhpPrepareEnterBudget (S : r15HeapMachine) (a b : Nat) : Nat :=
  (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 + rhpKWork S.store a + 5

theorem rhpInspect_runs (S : r15HeapMachine) (f : rhpCall) (a : Nat)
    (c d : r15HeapCell) (lit : Option Nat)
    (ha : r15HeapLookup S.store a = some c)
    (hk : r15HeapKRoot S.store a = some lit) :
    rhpERuns
      ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf c))) [])
        (.inspect f (rhpCellOf c) (rhpCellOf d))⟩
      (rhpInspectTarget (rhpRuntimeOf S) f c lit) (rhpKExtra S.store a + 2) := by
  let D := rhpRuntimeOf S
  cases c with
  | leaf =>
    have he : lit = none := by simpa [r15HeapKRoot, ha] using hk.symm
    subst lit
    have hc : rhpEControl
        ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf .leaf))) [])
          (.inspect f (rhpCellOf .leaf) (rhpCellOf d))⟩ =
        some (0, rhpInspectTarget (rhpRuntimeOf S) f .leaf none) := by
      cases hpos : f.position <;> simp only [rhpEControl, rhpInspectTarget, hpos, rhpCellOf]
    exact rhpERuns_mono (rhpERuns_control hc) (by simp only [rhpKExtra, ha]; omega)
  | stem u =>
    have he : lit = none := by simpa [r15HeapKRoot, ha] using hk.symm
    subst lit
    have hc : rhpEControl
        ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.stem u)))) [])
          (.inspect f (rhpCellOf (.stem u)) (rhpCellOf d))⟩ =
        some (0, rhpInspectTarget (rhpRuntimeOf S) f (.stem u) none) := by
      cases hpos : f.position <;> simp only [rhpEControl, rhpInspectTarget, hpos, rhpCellOf]
    exact rhpERuns_mono (rhpERuns_control hc) (by simp only [rhpKExtra, ha]; omega)
  | fork u v =>
    let resume := rhpResume.inspectLeft f (rhpCellOf (.fork u v)) (rhpCellOf d) (rhpUnaryOf v)
    have h0 : rhpEControl
        ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork u v)))) [])
          (.inspect f (rhpCellOf (.fork u v)) (rhpCellOf d))⟩ =
        some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf u) []) resume⟩) := rfl
    cases hu : r15HeapLookup S.store u with
    | none => simp [r15HeapKRoot, ha, hu] at hk
    | some head =>
      have hread : (r15HeapRead S.store u).1 = some head := hu
      have hU := (rhpERuns_primitive
        (by simpa only [hread, Option.map_some] using rhpRead_runs S.store u []) D resume)
      have hp := rhpERuns_trans (rhpERuns_control h0) hU
      cases head with
      | leaf =>
        have he : lit = some v := by simpa [r15HeapKRoot, ha, hu] using hk.symm
        subst lit
        have hc : rhpEControl
            ⟨D, .primitive (.ret (.read (some .leaf)) []) resume⟩ =
            some (0, rhpInspectTarget D f (.fork u v) (some v)) := by
          cases hpos : f.position <;> simp only [rhpEControl, resume, rhpInspectTarget, hpos, rhpCellOf]
        exact rhpERuns_mono (rhpERuns_trans hp (rhpERuns_control hc))
          (by simp only [rhpKExtra, ha]; omega)
      | stem w =>
        have he : lit = none := by simpa [r15HeapKRoot, ha, hu] using hk.symm
        subst lit
        have hc : rhpEControl
            ⟨D, .primitive (.ret (.read (some (rhpCellOf (.stem w)))) []) resume⟩ =
            some (0, rhpInspectTarget D f (.fork u v) none) := by
          cases hpos : f.position <;> simp only [rhpEControl, resume, rhpInspectTarget, hpos, rhpCellOf]
        exact rhpERuns_mono (rhpERuns_trans hp (rhpERuns_control hc))
          (by simp only [rhpKExtra, ha]; omega)
      | fork w x =>
        have he : lit = none := by simpa [r15HeapKRoot, ha, hu] using hk.symm
        subst lit
        have hc : rhpEControl
            ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork w x)))) []) resume⟩ =
            some (0, rhpInspectTarget D f (.fork u v) none) := by
          cases hpos : f.position <;> simp only [rhpEControl, resume, rhpInspectTarget, hpos, rhpCellOf]
        exact rhpERuns_mono (rhpERuns_trans hp (rhpERuns_control hc))
          (by simp only [rhpKExtra, ha]; omega)

theorem rhpPrepare_enter_runs (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b : Nat)
    (c d : r15HeapCell) (lit : Option Nat)
    (ha : r15HeapLookup S.store a = some c) (hb : r15HeapLookup S.store b = some d)
    (hk : r15HeapKRoot S.store a = some lit) :
    rhpERuns ⟨rhpRuntimeOf S, .call (rhpCallOf (fuel + 1) p a b)⟩
      (rhpInspectTarget (rhpRuntimeOf S) (rhpCallOf fuel p a b) c lit)
      (rhpPrepareEnterBudget S a b) := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf fuel p a b
  have h0 : rhpEControl ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩ =
      some (8, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf a) []) (.readFunction f)⟩) := rfl
  have hreadA : (r15HeapRead S.store a).1 = some c := ha
  have hreadB : (r15HeapRead S.store b).1 = some d := hb
  have hA := (rhpERuns_primitive
    (by simpa only [hreadA, Option.map_some] using rhpRead_runs S.store a []) D (.readFunction f))
  have h1 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf c))) []) (.readFunction f)⟩ =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf b) [])
        (.readArgument f (rhpCellOf c))⟩) := rfl
  have hB := (rhpERuns_primitive
    (by simpa only [hreadB, Option.map_some] using rhpRead_runs S.store b [])
      D (.readArgument f (rhpCellOf c)))
  have h2 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf d))) []) (.readArgument f (rhpCellOf c))⟩ =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf a) [])
        (.inspect f (rhpCellOf c) (rhpCellOf d))⟩) := rfl
  have hK := (rhpERuns_primitive
    (by simpa only [hreadA, Option.map_some] using rhpRead_runs S.store a [])
      D (.inspect f (rhpCellOf c) (rhpCellOf d)))
  have h := rhpERuns_trans (rhpERuns_control h0) hA
  have h := rhpERuns_trans h (rhpERuns_control h1)
  have h := rhpERuns_trans h hB
  have h := rhpERuns_trans h (rhpERuns_control h2)
  have h := rhpERuns_trans h hK
  exact rhpERuns_mono (rhpERuns_trans h (rhpInspect_runs S f a c d lit ha hk))
    (by dsimp only [rhpPrepareEnterBudget, rhpKWork]; omega)


/-- Literal answers and arbitrary memo hits, with no hypothetical memo cost
charged to literal-priority paths. The output is an actual machine path paid
by the fresh source events of precisely these prepare/return equations. -/
theorem rhpAnswer_rated {S U T : r15HeapMachine} {fuel : Nat} {p : Pos}
    {a b r v : Nat} (hp : r15HeapPrepareM p a b S = some (.answer r, U))
    (hr : r15HeapReturnM a b r U = some (v, T)) (k : rhpRStack) :
    rhpRated S T ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩
      ⟨rhpRuntimeOf T, .returning (rhpUnaryOf v), k⟩ := by
  obtain ⟨ev, hreturn⟩ := r15HeapReturn_spec hr
  subst v
  obtain ⟨c, d, lit, hstable, ha, hb, hk, hq⟩ := rhpPrepare_raw hp
  obtain ⟨lit', hk', wP⟩ := rhpPrepare_work hp
  have elit : lit' = lit := Option.some.inj (hk'.symm.trans hk)
  subst lit'
  have wR := rhpReturn_work hr
  let D := rhpRuntimeOf S
  let f := rhpCallOf fuel p a b
  have he := rhpPrepare_enter_runs S fuel p a b c d lit ha hb hk
  have hrep : rhpRuntimeOf T = D :=
    rhpRuntimeOf_stable (r15HeapStable_trans hstable hreturn)
  have hfinish {budget : Nat} (h : rhpERuns
      ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩ (rhpReturn D (rhpUnaryOf r)) budget)
      (hw : budget + r + 4 + 32 * rhpSourceWork S ≤ 32 * rhpSourceWork T) :
      rhpRated S T ⟨D, .start (rhpCallOf (fuel + 1) p a b), k⟩
        ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩ := by
    have hd := rhpERuns_trans h (rhpReturn_runs D r)
    have ht := rhpRCall_terminal hd k
    apply rhpRated_ofRuns (by simpa only [hrep] using ht)
    omega
  have hconsult
      (hentry : rhpInspectTarget D f c lit = rhpConsult D f (rhpCellOf c))
      (hanswer : r15HeapRequest.answer r =
        (match (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
         | some w => .answer w
         | none => .dispatch c d))
      (wConsult : rhpConsultCharge S p lit a b = (r15HeapMemoRead S.memo ⟨a, b⟩).2) :
      rhpRated S T ⟨D, .start (rhpCallOf (fuel + 1) p a b), k⟩
        ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩ := by
    have hentryRuns : rhpERuns ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩
        (rhpConsult D f (rhpCellOf c)) (rhpPrepareEnterBudget S a b) := by
      have he' : rhpERuns ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩
          (rhpInspectTarget D f c lit) (rhpPrepareEnterBudget S a b) := he
      simpa only [hentry] using he'
    cases hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
    | none => simp only [hm] at hanswer; cases hanswer
    | some w =>
      have er : r = w := by simpa only [hm, r15HeapRequest.answer.injEq] using hanswer
      subst w
      have hM := rhpERuns_primitive
        (by simpa only [hm, Option.map_some] using rhpMemo_runs S.memo ⟨a, b⟩ [])
          D (.consulted f (rhpCellOf c))
      have hc : rhpEControl
          ⟨D, .primitive (.ret (.address (some (rhpUnaryOf r))) [])
            (.consulted f (rhpCellOf c))⟩ = some (0, rhpReturn D (rhpUnaryOf r)) := rfl
      apply hfinish (rhpERuns_trans (rhpERuns_trans hentryRuns hM) (rhpERuns_control hc))
      simp only [wConsult, r15HeapFrame_words] at wP
      simp only [r15HeapFrame_words] at wR
      dsimp only [rhpPrepareEnterBudget]
      omega
  cases p with
  | app => cases lit <;> exact hconsult rfl hq rfl
  | branch =>
    cases lit with
    | none => exact hconsult rfl hq rfl
    | some w =>
      have er : r = w := by simpa only [r15HeapRequest.answer.injEq] using hq
      subst w
      apply hfinish he
      simp only [rhpConsultCharge, r15HeapFrame_words] at wP
      simp only [r15HeapFrame_words] at wR
      dsimp only [rhpPrepareEnterBudget]
      omega

/-- Bounded exact-state record/return composition. -/
theorem rhpRecord_return_runs {S U T : r15HeapMachine} {fuel : Nat} {p : Pos}
    {a b r v : Nat} {unit : Unit}
    (hc : r15HeapRecordM ⟨a, b⟩ r 1 S = some (unit, U))
    (hr : r15HeapReturnM a b r U = some (v, T)) (k : rhpRStack) :
    rhpRRuns ⟨rhpRuntimeOf S, .record (rhpCallOf fuel p a b) (rhpUnaryOf r), k⟩
      ⟨rhpRuntimeOf T, .returning (rhpUnaryOf v), k⟩ (a + b + 2 * r + 10) := by
  obtain ⟨ev, hs⟩ := r15HeapReturn_spec hr
  subst v
  have hfields : U.store = S.store ∧ U.memo = (⟨a, b⟩, r) :: S.memo ∧
      U.dispatches = S.dispatches + 1 := by cases hc; exact ⟨rfl, rfl, rfl⟩
  have hrep : rhpRuntimeOf T = rhpRuntimeOf (rhpKPost S a b r) := by
    simp only [rhpRuntimeOf, rhpKPost, hs.1, hs.2.1, hs.2.2,
      hfields.1, hfields.2.1, hfields.2.2]
  have hpath := rhpRRecord_runs (rhpRuntimeOf S) fuel p a b r k
  rw [hrep]
  simpa only [rhpRuntimeOf, rhpKPost, rhpMemoOf, List.map_cons, rhpUnaryOf] using hpath

/-- Includes a possible real continuation-pop step before reassembly. -/
theorem rhpFinish_rated {S U T : r15HeapMachine} {fuel : Nat} {p : Pos}
    {a b r v : Nat} {unit : Unit} {c : rhpRCfg}
    (hc : r15HeapRecordM ⟨a, b⟩ r 1 S = some (unit, U))
    (hr : r15HeapReturnM a b r U = some (v, T)) (k : rhpRStack)
    (hprefix : rhpRRuns c
      ⟨rhpRuntimeOf S, .record (rhpCallOf fuel p a b) (rhpUnaryOf r), k⟩ 1) :
    rhpRated S T c ⟨rhpRuntimeOf T, .returning (rhpUnaryOf v), k⟩ := by
  have hpath := rhpRRuns_trans hprefix (rhpRecord_return_runs hc hr k)
  have wC := rhpRecord_work hc
  have wR := rhpReturn_work hr
  apply rhpRated_ofRuns hpath
  simp only [r15HeapKey_words, r15HeapFrame_words] at wC wR
  omega

/-- One actual frame-enter step is paid by the real source root-retention
operation, rather than by an assumed cost annotation. -/
theorem rhpHold_step_rated {S T : r15HeapMachine} {a : Nat} {unit : Unit}
    {c d : rhpRCfg} {allocation : Nat}
    (h : r15HeapHoldM a S = some (unit, T)) (hs : rhpRStep c allocation d) :
    rhpRated S T c d := by
  have hw : rhpSourceWork T = rhpSourceWork S + a + 2 := by
    have hw := rhpPay_work h
    simpa only [Nat.add_assoc] using hw
  exact ⟨1, allocation, rhpRExec_one hs, by omega⟩

theorem rhpDrop_work {S T : r15HeapMachine} {a : Nat} {unit : Unit}
    (h : r15HeapDropM a S = some (unit, T)) :
    rhpSourceWork S ≤ rhpSourceWork T := by
  have hw : rhpSourceWork T = rhpSourceWork S + a + 2 := by
    have hw := rhpPay_work h
    simpa only [Nat.add_assoc] using hw
  omega

/-- After the first S child, the held root and every computed K-inspection
read are paid by the exact Hold/KRoot source operations. -/
theorem rhpSInspect_rated {B C K : r15HeapMachine} {xz y : Nat} {answer : Option Nat}
    {unit : Unit} (hhold : r15HeapHoldM xz B = some (unit, C))
    (hK : r15HeapKRootM xz C = some (answer, K)) (f : rhpCall) (k : rhpRStack) :
    rhpRated B K
      ⟨rhpRuntimeOf B, .returning (rhpUnaryOf xz), .sLeft f (rhpUnaryOf y) :: k⟩
      (rhpSAfterInspect (rhpRuntimeOf B) f y xz answer k) := by
  have hBC := r15HeapHold_spec hhold
  obtain ⟨hk, hCK⟩ := r15HeapKRootM_spec hK
  have hkB : r15HeapKRoot B.store xz = some answer := by simpa only [hBC.1] using hk
  have wh : rhpSourceWork C = rhpSourceWork B + xz + 2 := by
    have hw := rhpPay_work hhold
    simpa only [Nat.add_assoc] using hw
  have wk := rhpKRoot_work hK
  simp only [hBC.1] at wk
  have hb : rhpSInspectBudget B.store xz ≤ rhpKWork B.store xz + 3 := by
    unfold rhpSInspectBudget rhpKWork rhpKExtra
    cases hlookup : r15HeapLookup B.store xz with
    | none => simp only []; omega
    | some cell => cases cell <;> simp only [] <;> omega
  apply rhpRated_ofRuns (rhpRSInspect_runs B f y xz answer hkB k)
  omega

/-- The wrapper's redundant reads and T argument re-read are paid explicitly.
The small suffix premise is an actual elementary path, instantiated below
for each head/argument constructor; it is not a source-evaluator callback. -/
theorem rhpFork_enter_rated {S U A : r15HeapMachine} {fuel : Nat} {p : Pos}
    {a b u v : Nat} {head arg : r15HeapCell} {next : rhpRCfg}
    (hprepare : r15HeapPrepareM p a b S = some (.dispatch (.fork u v) arg, U))
    (hhead : r15HeapReadM u U = some (head, A)) (k : rhpRStack)
    (hafter : rhpRRuns
      ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf head))) [])
        (.head (rhpCallOf (fuel + 1) p a b) (rhpUnaryOf v)), k⟩ next
      ((r15HeapRead S.store b).2 + 2)) :
    rhpRated S A
      ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩ next := by
  obtain ⟨hsU, ha, hb, hm, lit, hk, hguard⟩ := rhpPrepare_dispatch_raw hprepare
  obtain ⟨hu, hUA⟩ := r15HeapReadM_spec hhead
  have huS : r15HeapLookup S.store u = some head := by simpa only [hsU.1] using hu
  have hguard' : p = .app ∨ head ≠ .leaf := by
    rcases hguard with hpos | hn
    · exact Or.inl hpos
    · right
      intro he
      subst head
      subst lit
      simp [r15HeapKRoot, ha, huS] at hk
  have hp := rhpRFork_prefix_runs S fuel p a b u v head arg ha hb huS hm hguard' k
  have wp := rhpPrepare_dispatch_work hprepare
  have wh := rhpRead_work hhead
  simp only [hsU.1] at wh
  simp only [rhpKWork, rhpKExtra, ha, r15HeapFrame_words] at wp
  apply rhpRated_ofRuns (rhpRRuns_trans hp hafter)
  dsimp only [rhpForkPrefixBudget, rhpForkPrepareBudget]
  omega


theorem rhpRRuns_refl_one (c : rhpRCfg) : rhpRRuns c c 1 :=
  ⟨0, 0, rhpRExec.refl c, Nat.zero_le _⟩

theorem rhpTerminal_runs {S T : r15HeapMachine} {fuel : Nat} {p : Pos}
    {a b r : Nat} {c d : r15HeapCell} (q : r15HeapInternResult)
    (h : r15HeapEval (fuel + 1) p a b S = some (r, T))
    (ht : rhpTerminal c) (ha : r15HeapLookup S.store a = some c)
    (hb : r15HeapLookup S.store b = some d)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none)
    (hi : r15HeapIntern S.store (rhpResultCell c b) = some q) (k : rhpRStack) :
    rhpRRuns ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩
      ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩
      (rhpConstructorBudget S a b c q + 2) := by
  obtain ⟨U, hu, hH, hM, hD⟩ := rhpOld_constructor_miss S fuel p a b c d q ht ha hb hm hi
  have he := Option.some.inj (hu.symm.trans h)
  have er : q.root = r := congrArg Prod.fst he
  have et : U = T := congrArg Prod.snd he
  have hrep : rhpRuntimeOf U = rhpRuntimeOf (rhpConstructorPost S a b q) := by
    simp only [rhpRuntimeOf, rhpConstructorPost, hH, hM, hD]
  have hp := rhpRCall_terminal
    (rhpConstructor_miss_runs S fuel p a b c d q ht ha hb hm hi) k
  simpa only [← hrep, er, et] using hp

/-- Constructor misses are paid by the actual prepare/intern/record/return
source equations. The primitive interner's bound is itself derived from its
microsteps; no cost field is assumed for this composition. -/
theorem rhpTerminal_rated {S U V W T : r15HeapMachine} {fuel : Nat} {p : Pos}
    {a b r v : Nat} {c d : r15HeapCell} {unit : Unit}
    (hwhole : r15HeapEval (fuel + 1) p a b S = some (v, T))
    (hp : r15HeapPrepareM p a b S = some (.dispatch c d, U))
    (hi : r15HeapInternM (rhpResultCell c b) U = some (r, V))
    (hc : r15HeapRecordM ⟨a, b⟩ r 0 V = some (unit, W))
    (hr : r15HeapReturnM a b r W = some (v, T)) (ht : rhpTerminal c) (k : rhpRStack) :
    rhpRated S T ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩
      ⟨rhpRuntimeOf T, .returning (rhpUnaryOf v), k⟩ := by
  obtain ⟨hsU, ha, hb, hm, lit, hk, hguard⟩ := rhpPrepare_dispatch_raw hp
  obtain ⟨q, hq, er, wI⟩ := rhpIntern_work hi
  have hqS : r15HeapIntern S.store (rhpResultCell c b) = some q := by
    simpa only [hsU.1] using hq
  have wp := rhpPrepare_dispatch_work hp
  have wc := rhpRecord_work hc
  have wr := rhpReturn_work hr
  have hbInt := rhpInternBudget_paid hqS
  apply rhpRated_ofRuns (rhpTerminal_runs q hwhole ht ha hb hm hqS k)
  dsimp only [rhpConstructorBudget, rhpPrepareBudget]
  have hExtra : rhpKExtra S.store a = 0 := by
    rcases ht with rfl | ⟨u, rfl⟩ <;> simp only [rhpKExtra, ha]
  simp only [rhpKWork, hExtra, Nat.add_zero, r15HeapFrame_words] at wp
  simp only [r15HeapKey_words, r15HeapFrame_words] at wc wr
  omega

end Tree
end TreeCalculus

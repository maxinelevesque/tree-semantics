/-
# Successful recursive evaluation on the explicit continuation machine

The four queued primitive/terminal/space modules are unchanged. This module
uses the executable S/T continuation frames in `ReflHeapPushRecursive` and
connects actual source runs to elementary machine paths. No source callback
is installed as a machine operation. Ghost-only source steps are erased by
proved runtime equalities; lookup, interning, copies and memo rows execute.

Not proved here: a polynomial transition bound for the full recursive run,
paid external parsing/emission, physical host runtime, or the complete
operational fixed-program separation. All new source awaits remote checking.
-/
import TreeCalculus.ReflHeapPushComposition
import TreeCalculus.ReflHeapPushRun
import TreeCalculus.ReflHeap15Complete

namespace TreeCalculus
namespace Tree

/-- An actual finite elementary path, retaining both resource totals. -/
def rhpRPath (c d : rhpRCfg) : Prop :=
  ∃ steps allocated, rhpRExec c steps allocated d

def rhpEPath (c d : rhpECfg) : Prop :=
  ∃ steps allocated, rhpEExec c steps allocated d

theorem rhpRPath_ofRuns {c d : rhpRCfg} {b : Nat} (h : rhpRRuns c d b) :
    rhpRPath c d := by
  obtain ⟨s, a, he, _⟩ := h
  exact ⟨s, a, he⟩

theorem rhpEPath_ofRuns {c d : rhpECfg} {b : Nat} (h : rhpERuns c d b) :
    rhpEPath c d := by
  obtain ⟨s, a, he, _⟩ := h
  exact ⟨s, a, he⟩

theorem rhpRPath_trans {c d e : rhpRCfg} (h : rhpRPath c d) (g : rhpRPath d e) :
    rhpRPath c e := by
  obtain ⟨s, a, hs⟩ := h
  obtain ⟨t, b, ht⟩ := g
  exact ⟨s + t, a + b, rhpRExec_trans hs ht⟩

theorem rhpEPath_trans {c d e : rhpECfg} (h : rhpEPath c d) (g : rhpEPath d e) :
    rhpEPath c e := by
  obtain ⟨s, a, hs⟩ := h
  obtain ⟨t, b, ht⟩ := g
  exact ⟨s + t, a + b, rhpEExec_trans hs ht⟩

theorem rhpRPath_control {c d : rhpRCfg} {a : Nat}
    (h : (rhpRControl c).map (fun q => (q.1.val, q.2)) = some (a, d)) :
    rhpRPath c d := rhpRPath_ofRuns (rhpRRuns_control h)

theorem rhpEPath_control {c d : rhpECfg} {a : Fin 9}
    (h : rhpEControl c = some (a, d)) : rhpEPath c d :=
  rhpEPath_ofRuns (rhpERuns_control h)

theorem rhpRPath_terminal {D E : rhpRuntime} {f : rhpCall} {r : rhpUnary}
    (h : rhpEPath ⟨D, .call f⟩ ⟨E, .done r⟩) (k : rhpRStack) :
    rhpRPath ⟨D, .start f, k⟩ ⟨E, .returning r, k⟩ := by
  obtain ⟨s, a, hs⟩ := h
  exact rhpRPath_ofRuns (rhpRCall_terminal ⟨s, a, hs, Nat.le_refl s⟩ k)

theorem rhpRuntimeOf_stable {S T : r15HeapMachine} (h : r15HeapStable S T) :
    rhpRuntimeOf T = rhpRuntimeOf S := by
  simp only [rhpRuntimeOf, h.1, h.2.1, h.2.2]

/-- Raw preparation projection. This is proved from the actual StateT
program; authenticity/canonicality are not needed for algorithm simulation. -/
theorem rhpConsult_raw {S T : r15HeapMachine} {a b : Nat}
    {ca cb : r15HeapCell} {q : r15HeapRequest}
    (h : r15HeapConsultM a b ca cb S = some (q, T)) :
    r15HeapStable S T ∧ q =
      (match (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
       | some r => .answer r
       | none => .dispatch ca cb) := by
  simp only [r15HeapConsultM, r15HeapBind_iff] at h
  obtain ⟨hit, U, hm, h⟩ := h
  obtain ⟨hread, hs⟩ := r15HeapMemoM_spec hm
  cases hit with
  | none =>
    obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    exact ⟨hs, by simp only [hread]⟩
  | some r =>
    obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    exact ⟨hs, by simp only [hread]⟩

theorem rhpPrepare_raw {S T : r15HeapMachine} {p : Pos} {a b : Nat}
    {q : r15HeapRequest} (h : r15HeapPrepareM p a b S = some (q, T)) :
    ∃ ca cb lit, r15HeapStable S T ∧
      r15HeapLookup S.store a = some ca ∧ r15HeapLookup S.store b = some cb ∧
      r15HeapKRoot S.store a = some lit ∧
      q = (match p, lit with
        | .branch, some v => .answer v
        | _, _ => match (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
          | some r => .answer r
          | none => .dispatch ca cb) := by
  simp only [r15HeapPrepareM, r15HeapBind_iff] at h
  obtain ⟨pu, S0, hpush, ca, S1, hA, cb, S2, hB, lit, S3, hK, h⟩ := h
  have hs0 := r15HeapPush_spec hpush
  obtain ⟨ha, hs1⟩ := r15HeapReadM_spec hA
  obtain ⟨hb, hs2⟩ := r15HeapReadM_spec hB
  obtain ⟨hk, hs3⟩ := r15HeapKRootM_spec hK
  have hs01 := r15HeapStable_trans hs0 hs1
  have hs02 := r15HeapStable_trans hs01 hs2
  have hs03 := r15HeapStable_trans hs02 hs3
  have ha' : r15HeapLookup S.store a = some ca := by simpa only [hs0.1] using ha
  have hb' : r15HeapLookup S.store b = some cb := by simpa only [hs01.1] using hb
  have hk' : r15HeapKRoot S.store a = some lit := by simpa only [hs02.1] using hk
  have hfinish (hc : r15HeapConsultM a b ca cb S3 = some (q, T)) :
      r15HeapStable S T ∧ q =
        (match (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
         | some r => .answer r
         | none => .dispatch ca cb) := by
    obtain ⟨hst, hq⟩ := rhpConsult_raw hc
    exact ⟨r15HeapStable_trans hs03 hst, by simpa only [hs03.2.1] using hq⟩
  cases p with
  | app =>
    cases lit <;> obtain ⟨hst, hq⟩ := hfinish h <;>
      exact ⟨ca, cb, _, hst, ha', hb', hk', hq⟩
  | branch =>
    cases lit with
    | none =>
      obtain ⟨hst, hq⟩ := hfinish h
      exact ⟨ca, cb, none, hst, ha', hb', hk', hq⟩
    | some v =>
      obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
      exact ⟨ca, cb, some v, hs03, ha', hb', hk', rfl⟩

theorem rhpPrepare_dispatch_raw {S T : r15HeapMachine} {p : Pos} {a b : Nat}
    {ca cb : r15HeapCell}
    (h : r15HeapPrepareM p a b S = some (.dispatch ca cb, T)) :
    r15HeapStable S T ∧ r15HeapLookup S.store a = some ca ∧
      r15HeapLookup S.store b = some cb ∧
      (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none ∧
      ∃ lit, r15HeapKRoot S.store a = some lit ∧ (p = .app ∨ lit = none) := by
  obtain ⟨c, d, lit, hs, ha, hb, hk, hq⟩ := rhpPrepare_raw h
  have hconsult (he : r15HeapRequest.dispatch ca cb =
      (match (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
       | some r => .answer r
       | none => .dispatch c d)) (hp : p = .app ∨ lit = none) :
      r15HeapStable S T ∧ r15HeapLookup S.store a = some ca ∧
        r15HeapLookup S.store b = some cb ∧
        (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none ∧
        ∃ lit, r15HeapKRoot S.store a = some lit ∧ (p = .app ∨ lit = none) := by
    cases hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
    | some r => simp only [hm] at he; cases he
    | none =>
      simp only [hm, r15HeapRequest.dispatch.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hs, ha, hb, rfl, lit, hk, hp⟩
  cases p with
  | app => cases lit <;> exact hconsult hq (Or.inl rfl)
  | branch =>
    cases lit with
    | none => exact hconsult hq (Or.inr rfl)
    | some r => cases hq

def rhpInspectTarget (D : rhpRuntime) (f : rhpCall) (c : r15HeapCell)
    (lit : Option Nat) : rhpECfg :=
  match f.position, lit with
  | .branch, some r => rhpReturn D (rhpUnaryOf r)
  | _, _ => rhpConsult D f (rhpCellOf c)

/-- Computed literal inspection from the original three-read prepare prefix.
Every additional descriptor read is a primitive microstep path. -/
theorem rhpInspect_path (S : r15HeapMachine) (f : rhpCall) (a : Nat)
    (c d : r15HeapCell) (lit : Option Nat)
    (ha : r15HeapLookup S.store a = some c)
    (hk : r15HeapKRoot S.store a = some lit) :
    rhpEPath
      ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf c))) [])
        (.inspect f (rhpCellOf c) (rhpCellOf d))⟩
      (rhpInspectTarget (rhpRuntimeOf S) f c lit) := by
  let D := rhpRuntimeOf S
  cases c with
  | leaf =>
    have he : lit = none := by simpa [r15HeapKRoot, ha] using hk.symm
    subst lit
    apply rhpEPath_control (a := 0)
    cases hpos : f.position <;> simp only [rhpEControl, rhpInspectTarget, hpos, rhpCellOf]
  | stem u =>
    have he : lit = none := by simpa [r15HeapKRoot, ha] using hk.symm
    subst lit
    apply rhpEPath_control (a := 0)
    cases hpos : f.position <;> simp only [rhpEControl, rhpInspectTarget, hpos, rhpCellOf]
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
      have hU := rhpEPath_ofRuns (rhpERuns_primitive
        (by simpa only [hread, Option.map_some] using rhpRead_runs S.store u []) D resume)
      have hp := rhpEPath_trans (rhpEPath_control h0) hU
      cases head with
      | leaf =>
        have he : lit = some v := by simpa [r15HeapKRoot, ha, hu] using hk.symm
        subst lit
        have hc : rhpEControl
            ⟨D, .primitive (.ret (.read (some .leaf)) []) resume⟩ =
            some (0, rhpInspectTarget D f (.fork u v) (some v)) := by
          cases hpos : f.position <;> simp only [rhpEControl, resume, rhpInspectTarget, hpos, rhpCellOf]
        exact rhpEPath_trans hp (rhpEPath_control hc)
      | stem w =>
        have he : lit = none := by simpa [r15HeapKRoot, ha, hu] using hk.symm
        subst lit
        have hc : rhpEControl
            ⟨D, .primitive (.ret (.read (some (rhpCellOf (.stem w)))) []) resume⟩ =
            some (0, rhpInspectTarget D f (.fork u v) none) := by
          cases hpos : f.position <;> simp only [rhpEControl, resume, rhpInspectTarget, hpos, rhpCellOf]
        exact rhpEPath_trans hp (rhpEPath_control hc)
      | fork w x =>
        have he : lit = none := by simpa [r15HeapKRoot, ha, hu] using hk.symm
        subst lit
        have hc : rhpEControl
            ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork w x)))) []) resume⟩ =
            some (0, rhpInspectTarget D f (.fork u v) none) := by
          cases hpos : f.position <;> simp only [rhpEControl, resume, rhpInspectTarget, hpos, rhpCellOf]
        exact rhpEPath_trans hp (rhpEPath_control hc)

theorem rhpPrepare_path (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b : Nat)
    (c d : r15HeapCell) (lit : Option Nat)
    (ha : r15HeapLookup S.store a = some c) (hb : r15HeapLookup S.store b = some d)
    (hk : r15HeapKRoot S.store a = some lit) :
    rhpEPath ⟨rhpRuntimeOf S, .call (rhpCallOf (fuel + 1) p a b)⟩
      (rhpInspectTarget (rhpRuntimeOf S) (rhpCallOf fuel p a b) c lit) := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf fuel p a b
  have h0 : rhpEControl ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩ =
      some (8, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf a) []) (.readFunction f)⟩) := rfl
  have hreadA : (r15HeapRead S.store a).1 = some c := ha
  have hreadB : (r15HeapRead S.store b).1 = some d := hb
  have hA := rhpEPath_ofRuns (rhpERuns_primitive
    (by simpa only [hreadA, Option.map_some] using rhpRead_runs S.store a []) D (.readFunction f))
  have h1 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf c))) []) (.readFunction f)⟩ =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf b) [])
        (.readArgument f (rhpCellOf c))⟩) := rfl
  have hB := rhpEPath_ofRuns (rhpERuns_primitive
    (by simpa only [hreadB, Option.map_some] using rhpRead_runs S.store b [])
      D (.readArgument f (rhpCellOf c)))
  have h2 : rhpEControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf d))) []) (.readArgument f (rhpCellOf c))⟩ =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf a) [])
        (.inspect f (rhpCellOf c) (rhpCellOf d))⟩) := rfl
  have hK := rhpEPath_ofRuns (rhpERuns_primitive
    (by simpa only [hreadA, Option.map_some] using rhpRead_runs S.store a [])
      D (.inspect f (rhpCellOf c) (rhpCellOf d)))
  have h := rhpEPath_trans (rhpEPath_control h0) hA
  have h := rhpEPath_trans h (rhpEPath_control h1)
  have h := rhpEPath_trans h hB
  have h := rhpEPath_trans h (rhpEPath_control h2)
  have h := rhpEPath_trans h hK
  exact rhpEPath_trans h (rhpInspect_path S f a c d lit ha hk)

/-- Both literal-priority answers and arbitrary full-key memo hits are
realized, including fork-valued functions. The terminal engine's constructor
restriction is not a restriction of this theorem. -/
theorem rhpAnswer_path {S U T : r15HeapMachine} {fuel : Nat} {p : Pos}
    {a b r v : Nat} (hp : r15HeapPrepareM p a b S = some (.answer r, U))
    (hr : r15HeapReturnM a b r U = some (v, T)) (k : rhpRStack) :
    rhpRPath ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩
      ⟨rhpRuntimeOf T, .returning (rhpUnaryOf v), k⟩ := by
  obtain ⟨ev, hreturn⟩ := r15HeapReturn_spec hr
  subst v
  obtain ⟨c, d, lit, hstable, ha, hb, hk, hq⟩ := rhpPrepare_raw hp
  let D := rhpRuntimeOf S
  let f := rhpCallOf fuel p a b
  have he := rhpPrepare_path S fuel p a b c d lit ha hb hk
  have hrep : rhpRuntimeOf T = D :=
    rhpRuntimeOf_stable (r15HeapStable_trans hstable hreturn)
  have hfinish (h : rhpEPath
      ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩ (rhpReturn D (rhpUnaryOf r))) :
      rhpRPath ⟨D, .start (rhpCallOf (fuel + 1) p a b), k⟩
        ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩ := by
    have hd := rhpEPath_trans h (rhpEPath_ofRuns (rhpReturn_runs D r))
    simpa only [hrep] using rhpRPath_terminal hd k
  have hconsult
      (hentry : rhpInspectTarget D f c lit = rhpConsult D f (rhpCellOf c))
      (hanswer : r15HeapRequest.answer r =
        (match (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
         | some w => .answer w
         | none => .dispatch c d)) :
      rhpRPath ⟨D, .start (rhpCallOf (fuel + 1) p a b), k⟩
        ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩ := by
    have hentryPath : rhpEPath ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩
        (rhpConsult D f (rhpCellOf c)) := by
      have he' : rhpEPath ⟨D, .call (rhpCallOf (fuel + 1) p a b)⟩
          (rhpInspectTarget D f c lit) := he
      simpa only [hentry] using he'
    cases hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 with
    | none => simp only [hm] at hanswer; cases hanswer
    | some w =>
      have er : r = w := by simpa only [hm, r15HeapRequest.answer.injEq] using hanswer
      subst w
      have hM := rhpEPath_ofRuns (rhpERuns_primitive
        (by simpa only [hm, Option.map_some] using rhpMemo_runs S.memo ⟨a, b⟩ [])
          D (.consulted f (rhpCellOf c)))
      have hc : rhpEControl
          ⟨D, .primitive (.ret (.address (some (rhpUnaryOf r))) [])
            (.consulted f (rhpCellOf c))⟩ = some (0, rhpReturn D (rhpUnaryOf r)) := rfl
      exact hfinish (rhpEPath_trans (rhpEPath_trans hentryPath hM) (rhpEPath_control hc))
  cases p with
  | app => cases lit <;> exact hconsult rfl hq
  | branch =>
    cases lit with
    | none => exact hconsult rfl hq
    | some w =>
      have er : r = w := by simpa only [r15HeapRequest.answer.injEq] using hq
      subst w
      exact hfinish he

theorem rhpFullInternM_raw {S T : r15HeapMachine} {c : r15HeapCell} {r : Nat}
    (h : r15HeapInternM c S = some (r, T)) :
    ∃ q, r15HeapIntern S.store c = some q ∧ r = q.root := by
  unfold r15HeapInternM at h
  cases hi : r15HeapIntern S.store c with
  | none => simp only [hi] at h; cases h
  | some q =>
    simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨q, rfl, h.1.symm⟩

/-- A recursive return performs the actual unary dispatch increment and
full memo copies. Source Hold/Drop/Return ghost events have proved stable
runtime projections, rather than assumed operational resource fields. -/
theorem rhpRecord_return_path {S U T : r15HeapMachine} {fuel : Nat} {p : Pos}
    {a b r v : Nat} {unit : Unit}
    (hc : r15HeapRecordM ⟨a, b⟩ r 1 S = some (unit, U))
    (hr : r15HeapReturnM a b r U = some (v, T)) (k : rhpRStack) :
    rhpRPath ⟨rhpRuntimeOf S, .record (rhpCallOf fuel p a b) (rhpUnaryOf r), k⟩
      ⟨rhpRuntimeOf T, .returning (rhpUnaryOf v), k⟩ := by
  obtain ⟨ev, hs⟩ := r15HeapReturn_spec hr
  subst v
  have hfields : U.store = S.store ∧ U.memo = (⟨a, b⟩, r) :: S.memo ∧
      U.dispatches = S.dispatches + 1 := by cases hc; exact ⟨rfl, rfl, rfl⟩
  have hrep : rhpRuntimeOf T = rhpRuntimeOf (rhpKPost S a b r) := by
    simp only [rhpRuntimeOf, rhpKPost, hs.1, hs.2.1, hs.2.2,
      hfields.1, hfields.2.1, hfields.2.2]
  have hpath := rhpRPath_ofRuns (rhpRRecord_runs (rhpRuntimeOf S) fuel p a b r k)
  rw [hrep]
  simpa only [rhpRuntimeOf, rhpKPost, rhpMemoOf, List.map_cons, rhpUnaryOf] using hpath

theorem rhpTerminal_path {S T : r15HeapMachine} {fuel : Nat} {p : Pos}
    {a b r : Nat} {c d : r15HeapCell} (q : r15HeapInternResult)
    (h : r15HeapEval (fuel + 1) p a b S = some (r, T))
    (ht : rhpTerminal c) (ha : r15HeapLookup S.store a = some c)
    (hb : r15HeapLookup S.store b = some d)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none)
    (hi : r15HeapIntern S.store (rhpResultCell c b) = some q) (k : rhpRStack) :
    rhpRPath ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩
      ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩ := by
  obtain ⟨U, hu, hH, hM, hD⟩ := rhpOld_constructor_miss S fuel p a b c d q ht ha hb hm hi
  have he := Option.some.inj (hu.symm.trans h)
  have er : q.root = r := congrArg Prod.fst he
  have et : U = T := congrArg Prod.snd he
  have hrep : rhpRuntimeOf U = rhpRuntimeOf (rhpConstructorPost S a b q) := by
    simp only [rhpRuntimeOf, rhpConstructorPost, hH, hM, hD]
  have hp := rhpRPath_terminal
    (rhpEPath_ofRuns (rhpConstructor_miss_runs S fuel p a b c d q ht ha hb hm hi)) k
  simpa only [← hrep, er, et] using hp

/-- Actual successful source evaluation is simulated for every raw store and
ordered memo, with an arbitrary incoming continuation stack. The induction
uses the real smaller-fuel source calls. There is no assumed adequacy field,
semantic oracle transition, or terminal-constructor restriction. -/
theorem rhpFull_simulates (fuel : Nat) :
    ∀ p S T a b r, r15HeapEval fuel p a b S = some (r, T) → ∀ k,
      rhpRPath ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), k⟩
        ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩ := by
  induction fuel with
  | zero => intro p S T a b r h k; cases h
  | succ fuel ih =>
    intro p S T a b r h k
    have hwhole := h
    simp only [r15HeapEval, r15HeapBind_iff] at h
    obtain ⟨request, U, hprepare, h⟩ := h
    cases request with
    | answer rr => exact rhpAnswer_path hprepare h k
    | dispatch ca cb =>
      obtain ⟨hsU, ha, hb, hm, lit, hk, hguard⟩ := rhpPrepare_dispatch_raw hprepare
      simp only [r15HeapBind_iff] at h
      obtain ⟨⟨rr, dispatch⟩, V, hbody, recordUnit, W, hrecord, hreturn⟩ := h
      cases ca with
      | leaf =>
        simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
        obtain ⟨rr0, A, hi, ⟨rfl, rfl⟩, rfl⟩ := hbody
        obtain ⟨q, hq, _⟩ := rhpFullInternM_raw hi
        have hq' : r15HeapIntern S.store (rhpResultCell .leaf b) = some q := by
          simpa only [hsU.1, rhpResultCell] using hq
        exact rhpTerminal_path q hwhole (Or.inl rfl) ha hb hm hq' k
      | stem u =>
        simp only [r15HeapBodyM, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
        obtain ⟨rr0, A, hi, ⟨rfl, rfl⟩, rfl⟩ := hbody
        obtain ⟨q, hq, _⟩ := rhpFullInternM_raw hi
        have hq' : r15HeapIntern S.store (rhpResultCell (.stem u) b) = some q := by
          simpa only [hsU.1, rhpResultCell] using hq
        exact rhpTerminal_path q hwhole (Or.inr ⟨u, rfl⟩) ha hb hm hq' k
      | fork u v =>
        simp only [r15HeapBodyM, r15HeapBind_iff] at hbody
        obtain ⟨head, A, hread, hbody⟩ := hbody
        obtain ⟨hu, hUA⟩ := r15HeapReadM_spec hread
        have hSA := r15HeapStable_trans hsU hUA
        have repA : rhpRuntimeOf A = rhpRuntimeOf S := rhpRuntimeOf_stable hSA
        have huS : r15HeapLookup S.store u = some head := by simpa only [hsU.1] using hu
        let f := rhpCallOf (fuel + 1) p a b
        cases head with
        | leaf =>
          have hp : p = .app := by
            rcases hguard with hp | hn
            · exact hp
            · have hn' : r15HeapKRoot S.store a = some none := by simpa only [hn] using hk
              simp [r15HeapKRoot, ha, huS] at hn'
          have hprefix := rhpRPath_ofRuns
            (rhpRFork_prefix_runs S fuel p a b u v .leaf cb ha hb huS hm (Or.inl hp) k)
          have hpure := (r15HeapPure_iff (v, 1) (rr, dispatch) A V).1 hbody
          have erBody : rr = v := (congrArg Prod.fst hpure.1).symm
          have edBody : dispatch = 1 := (congrArg Prod.snd hpure.1).symm
          have eV : V = A := hpure.2.symm
          subst rr
          subst dispatch
          subst V
          have hc : (rhpRControl
              ⟨rhpRuntimeOf S, .primitive (.ret (.read (some .leaf)) [])
                (.head f (rhpUnaryOf v)), k⟩).map (fun q => (q.1.val, q.2)) =
              some (0, ⟨rhpRuntimeOf S, .record f (rhpUnaryOf v), k⟩) := rfl
          have hfinish := rhpRecord_return_path (fuel := fuel + 1) (p := p) hrecord hreturn k
          exact rhpRPath_trans (rhpRPath_trans hprefix (rhpRPath_control hc))
            (by simpa only [repA] using hfinish)
        | stem x =>
          have hprefix := rhpRPath_ofRuns (rhpRFork_prefix_runs S fuel p a b u v (.stem x) cb
            ha hb huS hm (Or.inr (by intro h; cases h)) k)
          simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
          obtain ⟨xz, B, hleft, holdUnit, C, hhold, combined, D, hcombine,
            dropUnit, E, hdrop, ⟨rfl, rfl⟩, rfl⟩ := hbody
          have h0 : (rhpRControl
              ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.stem x)))) [])
                (.head f (rhpUnaryOf v)), k⟩).map (fun q => (q.1.val, q.2)) =
              some (16, ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .branch x b),
                .sLeft f (rhpUnaryOf v) :: k⟩) := rfl
          have hleftPath := ih .branch A B x b xz hleft (.sLeft f (rhpUnaryOf v) :: k)
          have hleftPath' : rhpRPath
              ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .branch x b), .sLeft f (rhpUnaryOf v) :: k⟩
              ⟨rhpRuntimeOf B, .returning (rhpUnaryOf xz), .sLeft f (rhpUnaryOf v) :: k⟩ := by
            simpa only [repA] using hleftPath
          have hfirst := rhpRPath_trans (rhpRPath_trans hprefix (rhpRPath_control h0)) hleftPath'
          have hBC := r15HeapHold_spec hhold
          simp only [r15HeapSCombineM, r15HeapBind_iff] at hcombine
          obtain ⟨shortcut, K, hinspect, hcombine⟩ := hcombine
          obtain ⟨hshortcut, hCK⟩ := r15HeapKRootM_spec hinspect
          have hshortcutB : r15HeapKRoot B.store xz = some shortcut := by
            simpa only [hBC.1] using hshortcut
          have repK : rhpRuntimeOf K = rhpRuntimeOf B :=
            rhpRuntimeOf_stable (r15HeapStable_trans hBC hCK)
          have hinspect := rhpRPath_ofRuns (rhpRSInspect_runs B f v xz shortcut hshortcutB k)
          have hinspect := rhpRPath_trans hfirst hinspect
          cases shortcut with
          | some w =>
            obtain ⟨rfl, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 hcombine
            have hBV := r15HeapStable_trans hBC
              (r15HeapStable_trans hCK (r15HeapDrop_spec hdrop))
            have repV := rhpRuntimeOf_stable hBV
            have hfinish := rhpRecord_return_path (fuel := fuel + 1) (p := p) hrecord hreturn k
            apply rhpRPath_trans
              (by simpa only [rhpSAfterInspect] using hinspect)
              (by simpa only [repV] using hfinish)
          | none =>
            simp only [r15HeapBind_iff, r15HeapPure_iff] at hcombine
            obtain ⟨yz, A2, hright, holdUnit2, B2, hhold2, result, A3, happly,
              dropUnit2, B3, hdrop2, rfl, rfl⟩ := hcombine
            have hrightPath := ih .branch K A2 v b yz hright (.sRight f (rhpUnaryOf xz) :: k)
            have hrightPath' : rhpRPath
                (rhpSRight (rhpRuntimeOf B) f (rhpUnaryOf v) (rhpUnaryOf xz) k)
                ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf yz), .sRight f (rhpUnaryOf xz) :: k⟩ := by
              simpa only [repK, rhpSRight, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using hrightPath
            have hsecond := rhpRPath_trans
              (by simpa only [rhpSAfterInspect] using hinspect) hrightPath'
            have henter : rhpRPath
                ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf yz), .sRight f (rhpUnaryOf xz) :: k⟩
                ⟨rhpRuntimeOf A2, .start (rhpChild f .app (rhpUnaryOf xz) (rhpUnaryOf yz)),
                  .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩ :=
              ⟨1, 16, rhpRSApply_enter _ _ _ _ _⟩
            have repB2 := rhpRuntimeOf_stable (r15HeapHold_spec hhold2)
            have happlyPath := ih .app B2 A3 xz yz result happly
              (.sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k)
            have happlyPath' : rhpRPath
                ⟨rhpRuntimeOf A2, .start (rhpChild f .app (rhpUnaryOf xz) (rhpUnaryOf yz)),
                  .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩
                ⟨rhpRuntimeOf A3, .returning (rhpUnaryOf result),
                  .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩ := by
              simpa only [repB2, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using happlyPath
            have hthird := rhpRPath_trans (rhpRPath_trans hsecond henter) happlyPath'
            have hc : (rhpRControl
                ⟨rhpRuntimeOf A3, .returning (rhpUnaryOf result),
                  .sApply f (rhpUnaryOf xz) (rhpUnaryOf yz) :: k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (0, ⟨rhpRuntimeOf A3, .record f (rhpUnaryOf result), k⟩) := rfl
            have repV := rhpRuntimeOf_stable
              (r15HeapStable_trans (r15HeapDrop_spec hdrop2) (r15HeapDrop_spec hdrop))
            have hfinish := rhpRecord_return_path (fuel := fuel + 1) (p := p) hrecord hreturn k
            exact rhpRPath_trans (rhpRPath_trans hthird (rhpRPath_control hc))
              (by simpa only [repV] using hfinish)
        | fork w x =>
          have hprefix := rhpRPath_ofRuns (rhpRFork_prefix_runs S fuel p a b u v (.fork w x) cb
            ha hb huS hm (Or.inr (by intro h; cases h)) k)
          let resume := rhpRResume.triage f (rhpUnaryOf v) (rhpUnaryOf w) (rhpUnaryOf x)
          have h0 : (rhpRControl
              ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.fork w x)))) [])
                (.head f (rhpUnaryOf v)), k⟩).map (fun q => (q.1.val, q.2)) =
              some (0, ⟨rhpRuntimeOf S, .primitive
                (.read (rhpRuntimeOf S).store (rhpRuntimeOf S).capacity (rhpUnaryOf b) []) resume, k⟩) := rfl
          have hreadB : (r15HeapRead S.store b).1 = some cb := hb
          have harg := rhpRPath_ofRuns (rhpRRuns_primitive
            (by simpa only [hreadB, Option.map_some] using rhpRead_runs S.store b [])
              (rhpRuntimeOf S) resume k)
          have htriage := rhpRPath_trans (rhpRPath_trans hprefix (rhpRPath_control h0)) harg
          cases cb with
          | leaf =>
            have hpure := (r15HeapPure_iff (w, 1) (rr, dispatch) A V).1 hbody
            have erBody : rr = w := (congrArg Prod.fst hpure.1).symm
            have edBody : dispatch = 1 := (congrArg Prod.snd hpure.1).symm
            have eV : V = A := hpure.2.symm
            subst rr
            subst dispatch
            subst V
            have hc : (rhpRControl
                ⟨rhpRuntimeOf S, .primitive (.ret (.read (some .leaf)) []) resume, k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (0, ⟨rhpRuntimeOf S, .record f (rhpUnaryOf w), k⟩) := rfl
            have hfinish := rhpRecord_return_path (fuel := fuel + 1) (p := p) hrecord hreturn k
            exact rhpRPath_trans (rhpRPath_trans htriage (rhpRPath_control hc))
              (by simpa only [repA] using hfinish)
          | stem z =>
            simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
            obtain ⟨result, B, hchild, ⟨rfl, rfl⟩, rfl⟩ := hbody
            have henter : (rhpRControl
                ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.stem z)))) []) resume, k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (16, ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app x z), .tStem f :: k⟩) := rfl
            have hchildPath := ih .app A B x z result hchild (.tStem f :: k)
            have hchildPath' : rhpRPath
                ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app x z), .tStem f :: k⟩
                ⟨rhpRuntimeOf B, .returning (rhpUnaryOf result), .tStem f :: k⟩ := by
              simpa only [repA] using hchildPath
            have hbodyPath := rhpRPath_trans
              (rhpRPath_trans htriage (rhpRPath_control henter)) hchildPath'
            have hc : (rhpRControl
                ⟨rhpRuntimeOf B, .returning (rhpUnaryOf result), .tStem f :: k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (0, ⟨rhpRuntimeOf B, .record f (rhpUnaryOf result), k⟩) := rfl
            exact rhpRPath_trans (rhpRPath_trans hbodyPath (rhpRPath_control hc))
              (rhpRecord_return_path (fuel := fuel + 1) (p := p) hrecord hreturn k)
          | fork z t =>
            simp only [r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hbody
            obtain ⟨yz, A1, hfirst, holdUnit, B1, hhold, result, A2, hsecond,
              dropUnit, B2, hdrop, ⟨rfl, rfl⟩, rfl⟩ := hbody
            have henter : (rhpRControl
                ⟨rhpRuntimeOf S, .primitive (.ret (.read (some (rhpCellOf (.fork z t)))) []) resume, k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (16, ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app v z),
                  .tLeft f (rhpUnaryOf t) :: k⟩) := rfl
            have hfirstPath := ih .app A A1 v z yz hfirst (.tLeft f (rhpUnaryOf t) :: k)
            have hfirstPath' : rhpRPath
                ⟨rhpRuntimeOf S, .start (rhpCallOf fuel .app v z), .tLeft f (rhpUnaryOf t) :: k⟩
                ⟨rhpRuntimeOf A1, .returning (rhpUnaryOf yz), .tLeft f (rhpUnaryOf t) :: k⟩ := by
              simpa only [repA] using hfirstPath
            have hleft := rhpRPath_trans
              (rhpRPath_trans htriage (rhpRPath_control henter)) hfirstPath'
            have hnext : rhpRPath
                ⟨rhpRuntimeOf A1, .returning (rhpUnaryOf yz), .tLeft f (rhpUnaryOf t) :: k⟩
                ⟨rhpRuntimeOf A1, .start (rhpChild f .app (rhpUnaryOf yz) (rhpUnaryOf t)),
                  .tRight f (rhpUnaryOf yz) :: k⟩ :=
              ⟨1, 16, rhpRTApply_enter _ _ _ _ _⟩
            have repB1 := rhpRuntimeOf_stable (r15HeapHold_spec hhold)
            have hsecondPath := ih .app B1 A2 yz t result hsecond (.tRight f (rhpUnaryOf yz) :: k)
            have hsecondPath' : rhpRPath
                ⟨rhpRuntimeOf A1, .start (rhpChild f .app (rhpUnaryOf yz) (rhpUnaryOf t)),
                  .tRight f (rhpUnaryOf yz) :: k⟩
                ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf result), .tRight f (rhpUnaryOf yz) :: k⟩ := by
              simpa only [repB1, rhpChild, f, rhpCallOf, rhpUnaryOf, List.tail_cons] using hsecondPath
            have hright := rhpRPath_trans (rhpRPath_trans hleft hnext) hsecondPath'
            have hc : (rhpRControl
                ⟨rhpRuntimeOf A2, .returning (rhpUnaryOf result), .tRight f (rhpUnaryOf yz) :: k⟩).map
                (fun q => (q.1.val, q.2)) =
                some (0, ⟨rhpRuntimeOf A2, .record f (rhpUnaryOf result), k⟩) := rfl
            have repV := rhpRuntimeOf_stable (r15HeapDrop_spec hdrop)
            have hfinish := rhpRecord_return_path (fuel := fuel + 1) (p := p) hrecord hreturn k
            exact rhpRPath_trans (rhpRPath_trans hright (rhpRPath_control hc))
              (by simpa only [repV] using hfinish)

end Tree
end TreeCalculus

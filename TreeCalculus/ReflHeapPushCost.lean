/-
# Paying recursive machine work from exact fresh source events

This module develops quantitative simulation after the concrete full-control
and same-fixed-program path results. The clock is an observation of the
actual source ghost trace; it is not installed as a machine operation.
An inequality t + 32*clock(S) <= 32*clock(T) charges only NEW work.

Not proved here: external source/fuel layout construction, paid wire I/O,
all source failure outcomes, host runtime, or full delivered-pipeline
operational separation. All new source remains unchecked.
-/
import TreeCalculus.ReflHeapPushFixed

namespace TreeCalculus
namespace Tree

def rhpSourceWork (S : r15HeapMachine) : Nat :=
  r15HeapTrace_sum r15HeapEvent.steps S.traceRev

theorem rhpSourceWork_charge (S : r15HeapMachine) (e : r15HeapEvent) :
    rhpSourceWork (r15HeapCharge S e) = rhpSourceWork S + e.steps := by
  simp only [rhpSourceWork, r15HeapCharge, r15HeapTrace_sum, Nat.add_comm]

theorem rhpPay_work {S T : r15HeapMachine} {e : r15HeapEvent} {unit : Unit}
    (h : r15HeapPay e S = some (unit, T)) :
    rhpSourceWork T = rhpSourceWork S + e.steps := by
  cases h
  exact rhpSourceWork_charge S e

theorem rhpRead_work {S T : r15HeapMachine} {a : Nat} {c : r15HeapCell}
    (h : r15HeapReadM a S = some (c, T)) :
    rhpSourceWork T = rhpSourceWork S + (r15HeapRead S.store a).2 := by
  unfold r15HeapReadM at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact rhpSourceWork_charge _ _

theorem rhpMemo_work {S T : r15HeapMachine} {key : r15HeapKey} {hit : Option Nat}
    (h : r15HeapMemoM key S = some (hit, T)) :
    rhpSourceWork T = rhpSourceWork S + (r15HeapMemoRead S.memo key).2 := by
  cases h
  exact rhpSourceWork_charge _ _

theorem rhpRecord_work {S T : r15HeapMachine} {key : r15HeapKey} {r dispatch : Nat}
    {unit : Unit} (h : r15HeapRecordM key r dispatch S = some (unit, T)) :
    rhpSourceWork T = rhpSourceWork S + r15HeapKey_words key + r + 2 + dispatch := by
  cases h
  simp only [rhpSourceWork, r15HeapCharge, r15HeapTrace_sum]
  omega

theorem rhpReturn_work {S T : r15HeapMachine} {a b r v : Nat}
    (h : r15HeapReturnM a b r S = some (v, T)) :
    rhpSourceWork T = rhpSourceWork S + r15HeapFrame_words a b + r + 1 := by
  simp only [r15HeapReturnM, r15HeapBind_iff, r15HeapPure_iff] at h
  obtain ⟨unit, U, hp, er, rfl⟩ := h
  have hw := rhpPay_work hp
  simpa only [Nat.add_assoc] using hw

theorem rhpIntern_work {S T : r15HeapMachine} {c : r15HeapCell} {r : Nat}
    (h : r15HeapInternM c S = some (r, T)) :
    ∃ q, r15HeapIntern S.store c = some q ∧ r = q.root ∧
      rhpSourceWork T = rhpSourceWork S + q.steps := by
  unfold r15HeapInternM at h
  split at h
  · cases h
  · rename_i q hq
    cases h
    exact ⟨q, hq, rfl, rhpSourceWork_charge _ _⟩

def rhpKExtra (H : r15HeapStore) (a : Nat) : Nat :=
  match r15HeapLookup H a with
  | some (.fork u _) => (r15HeapRead H u).2
  | _ => 0

def rhpKWork (H : r15HeapStore) (a : Nat) : Nat :=
  (r15HeapRead H a).2 + rhpKExtra H a

theorem rhpKRoot_work {S T : r15HeapMachine} {a : Nat} {lit : Option Nat}
    (h : r15HeapKRootM a S = some (lit, T)) :
    rhpSourceWork T = rhpSourceWork S + rhpKWork S.store a := by
  unfold r15HeapKRootM at h
  simp only [r15HeapBind_iff] at h
  obtain ⟨c, U, hread, h⟩ := h
  obtain ⟨hc, hstable⟩ := r15HeapReadM_spec hread
  have hW := rhpRead_work hread
  cases c with
  | leaf =>
    obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    simpa only [rhpKWork, rhpKExtra, hc, Nat.add_zero] using hW
  | stem u =>
    obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    simpa only [rhpKWork, rhpKExtra, hc, Nat.add_zero] using hW
  | fork u v =>
    simp only [r15HeapBind_iff] at h
    obtain ⟨head, V, hhead, h⟩ := h
    have hWU := rhpRead_work hhead
    simp only [hstable.1] at hWU
    cases head <;> obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
    all_goals simp only [rhpKWork, rhpKExtra, hc]; omega

theorem rhpConsult_work {S T : r15HeapMachine} {a b : Nat}
    {ca cb : r15HeapCell} {request : r15HeapRequest}
    (h : r15HeapConsultM a b ca cb S = some (request, T)) :
    rhpSourceWork T = rhpSourceWork S + (r15HeapMemoRead S.memo ⟨a, b⟩).2 := by
  simp only [r15HeapConsultM, r15HeapBind_iff] at h
  obtain ⟨hit, U, hm, h⟩ := h
  have hW := rhpMemo_work hm
  cases hit <;> obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h <;> exact hW

def rhpConsultCharge (S : r15HeapMachine) (p : Pos) (lit : Option Nat) (a b : Nat) : Nat :=
  match p, lit with
  | .branch, some _ => 0
  | _, _ => (r15HeapMemoRead S.memo ⟨a, b⟩).2

theorem rhpPrepare_work {S T : r15HeapMachine} {p : Pos} {a b : Nat}
    {request : r15HeapRequest} (h : r15HeapPrepareM p a b S = some (request, T)) :
    ∃ lit, r15HeapKRoot S.store a = some lit ∧
      rhpSourceWork T = rhpSourceWork S + r15HeapFrame_words a b +
        (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 + rhpKWork S.store a +
        rhpConsultCharge S p lit a b := by
  simp only [r15HeapPrepareM, r15HeapBind_iff] at h
  obtain ⟨unit, S0, hp, ca, S1, hA, cb, S2, hB, lit, S3, hK, h⟩ := h
  have hs0 := r15HeapPush_spec hp
  have hs1 := (r15HeapReadM_spec hA).2
  have hs2 := (r15HeapReadM_spec hB).2
  obtain ⟨hklit, hs3⟩ := r15HeapKRootM_spec hK
  have hs01 := r15HeapStable_trans hs0 hs1
  have hs02 := r15HeapStable_trans hs01 hs2
  have hs03 := r15HeapStable_trans hs02 hs3
  have hklit' : r15HeapKRoot S.store a = some lit := by simpa only [hs02.1] using hklit
  have wp := rhpPay_work hp
  have wA := rhpRead_work hA
  have wB := rhpRead_work hB
  have wK := rhpKRoot_work hK
  simp only [hs0.1] at wA
  simp only [hs01.1] at wB
  simp only [hs02.1] at wK
  have hfinish (hc : r15HeapConsultM a b ca cb S3 = some (request, T)) :
      rhpSourceWork T = rhpSourceWork S + r15HeapFrame_words a b +
        (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 + rhpKWork S.store a +
        (r15HeapMemoRead S.memo ⟨a, b⟩).2 := by
    have wm := rhpConsult_work hc
    simp only [hs03.2.1] at wm
    change rhpSourceWork S0 = rhpSourceWork S + r15HeapFrame_words a b at wp
    omega
  cases p with
  | app => cases lit <;> exact ⟨_, hklit', hfinish h⟩
  | branch =>
    cases lit with
    | none => exact ⟨none, hklit', hfinish h⟩
    | some r =>
      obtain ⟨_, rfl⟩ := (r15HeapPure_iff _ _ _ _).1 h
      refine ⟨some r, hklit', ?_⟩
      change rhpSourceWork S0 = rhpSourceWork S + r15HeapFrame_words a b at wp
      simp only [rhpConsultCharge]
      omega

theorem rhpPrepare_dispatch_work {S T : r15HeapMachine} {p : Pos} {a b : Nat}
    {ca cb : r15HeapCell} (h : r15HeapPrepareM p a b S = some (.dispatch ca cb, T)) :
    rhpSourceWork T = rhpSourceWork S + r15HeapFrame_words a b +
      (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 + rhpKWork S.store a +
      (r15HeapMemoRead S.memo ⟨a, b⟩).2 := by
  obtain ⟨lit, hK, hW⟩ := rhpPrepare_work h
  obtain ⟨_, _, _, _, lit', hK', hguard⟩ := rhpPrepare_dispatch_raw h
  have he : lit' = lit := Option.some.inj (hK'.symm.trans hK)
  subst lit'
  rcases hguard with rfl | rfl
  · exact hW
  · cases p <;> exact hW

/-- Actual paths with a proved source-event payment inequality. This is an
output proposition, never an assumed result/cost field of the evaluator. -/
def rhpRated (S T : r15HeapMachine) (c d : rhpRCfg) : Prop :=
  ∃ steps allocated, rhpRExec c steps allocated d ∧
    steps + 32 * rhpSourceWork S ≤ 32 * rhpSourceWork T

theorem rhpRated_ofRuns {S T : r15HeapMachine} {c d : rhpRCfg} {budget : Nat}
    (h : rhpRRuns c d budget)
    (hb : budget + 32 * rhpSourceWork S ≤ 32 * rhpSourceWork T) : rhpRated S T c d := by
  obtain ⟨steps, allocated, he, ht⟩ := h
  exact ⟨steps, allocated, he, by omega⟩

theorem rhpRated_trans {S U T : r15HeapMachine} {c d e : rhpRCfg}
    (h : rhpRated S U c d) (g : rhpRated U T d e) : rhpRated S T c e := by
  obtain ⟨s, a, hs, hw⟩ := h
  obtain ⟨t, b, ht, gw⟩ := g
  exact ⟨s + t, a + b, rhpRExec_trans hs ht, by omega⟩

theorem rhpRated_before {S U T : r15HeapMachine} {c d : rhpRCfg}
    (h : rhpRated U T c d) (hw : rhpSourceWork S ≤ rhpSourceWork U) : rhpRated S T c d := by
  obtain ⟨s, a, hs, hb⟩ := h
  exact ⟨s, a, hs, by omega⟩

theorem rhpRated_after {S U T : r15HeapMachine} {c d : rhpRCfg}
    (h : rhpRated S U c d) (hw : rhpSourceWork U ≤ rhpSourceWork T) : rhpRated S T c d := by
  obtain ⟨s, a, hs, hb⟩ := h
  exact ⟨s, a, hs, by omega⟩

end Tree
end TreeCalculus

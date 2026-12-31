/-
# Row-sensitive bounds through the guarded solve-and-check wrapper

The maximum is a parameter of the proof. The program still runs the original
recognizer and guard. No preliminary scan, choice of a graph, or price for a
new preprocessing pass is part of the machine being bounded.
-/
import TreeCalculus.GatAffinePushRecordPipeD

namespace TreeCalculus
namespace Gat

def r15APWDWidth : List (List Nat) → Nat
  | [] => 0
  | row :: rows => max row.length (r15APWDWidth rows)

theorem r15APWDWidth_le (rows : List (List Nat)) (D : Nat) :
    r15APWDWidth rows ≤ D ↔ ∀ row ∈ rows, row.length ≤ D := by
  induction rows with
  | nil => simp [r15APWDWidth]
  | cons row rows ih =>
    simp [r15APWDWidth]
    rw [← ih]
    omega

/-- The suffix after the guard either propagates refusal or runs the solver
and verifier on the instance selected by that guard. Its budget is in EvalC. -/
def r15APWDWrapB (x : r15APIVRaw) (D : Nat) : Nat :=
  r15APQCRecB (Tree.size x.encode) + r15APCGPipeC x.n x.m x.K D +
    r15APSTSolveB x.n x.m + r15APPCVerC x.n x.m + 1100

/-- Any valid inbox bound works for the very same result and count. Retain
the recognizer and guard counts, held-list invariant and history bound. -/
theorem r15APWDWrap_run (x : r15APIVRaw) (hx : x.WF) (D : Nat)
    (hD : ∀ row ∈ x.ins, row.length ≤ D) {r : Tree} {c : Nat}
    (h : Tree.EvalC r15APIVGuardSolveCheck x.encode r c) :
    c ≤ r15APWDWrapB x D ∧ r15APHSWClass x r ∧
    ∃ N32 M,
      Tree.EvalC r15APIVRecognizer x.encode (gtBool true) (N32 + 18) ∧
      N32 ≤ r15APQCRecB (Tree.size x.encode) ∧
      Tree.EvalC r15APIVGuardPipe x.encode (r15APWHOut x) (M + 18) ∧
      M ≤ N32 + r15APCGPipeC x.n x.m x.K D + 1000 ∧
      c ≤ M + r15APSTSolveB x.n x.m + r15APPCVerC x.n x.m + 100 ∧
      (∀ w, w < x.n → r15APCGOk x.n x.m (r15APPVFinal x w)) ∧
      r15APRHistB (Tree.num x.n) (r15APHSHistX x) ≤ r15APCGHistC x.n x.K D := by
  obtain ⟨N32, M, _, hR, hN, hG, hM, _, hOk, hH, hcls⟩ := r15APWDGuard_run x hx D hD
  have hs : c ≤ M + r15APSTSolveB x.n x.m + r15APPCVerC x.n x.m + 100 ∧
      r15APHSWClass x r := by
    rcases hcls with ⟨hh, hl⟩ | ⟨hh, hc, hl⟩ | ⟨hh, hc, hNC, hME, G, b, hrG, hP⟩
    · rw [hl] at hG
      obtain ⟨hr, ht⟩ := h.det (r15APWHWrap_leaf hG)
      exact ⟨by omega, Or.inl ⟨hh, hr⟩⟩
    · rw [hl] at hG
      obtain ⟨hr, ht⟩ := h.det (r15APWHWrap_leaf hG)
      exact ⟨by omega, Or.inr (Or.inl ⟨hh, hc, hr⟩)⟩
    · rw [hrG] at hG
      obtain ⟨_, hT, hB⟩ := r15APWHWrap_stem G b hG
      obtain ⟨hr, ht⟩ := h.det hT
      exact ⟨by omega, Or.inr (Or.inr ⟨hh, hc, hNC, hME, G, b, hr, hP⟩)⟩
  exact ⟨by unfold r15APWDWrapB; omega, hs.2, N32, M, hR, hN, hG, hM, hs.1, hOk, hH⟩

/-- All raw inputs keep the original size bound and exact rejection guarantee.
On acceptance, the decoded maximum gives the least admissible row parameter. -/
theorem r15APWDWrap_every (I : Tree) :
    ∃ r c, Tree.EvalC r15APIVGuardSolveCheck I r c ∧
      c ≤ r15APQCRecB (Tree.size I) + r15APCGWrapC (Tree.size I) ∧
      (∀ {r' c'}, Tree.EvalC r15APIVGuardSolveCheck I r' c' → r' = r ∧ c' = c) ∧
      (r15APIVInputT I = false → r = .leaf ∧ c ≤ 20000 * Tree.size I + 21021) ∧
      (r15APIVInputT I = true → ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧
        r15APHSWClass x r ∧ c ≤ r15APWDWrapB x (r15APWDWidth x.ins) ∧
        ∀ D, (∀ row ∈ x.ins, row.length ≤ D) → c ≤ r15APWDWrapB x D) := by
  obtain ⟨r, c, h, hb, hu, hf, ht⟩ := r15APWHWrap_every I
  refine ⟨r, c, h, hb, hu, hf, ?_⟩
  intro hi
  obtain ⟨x, hx, he, _, hcls⟩ := ht hi
  rw [he] at h
  have hall := fun D hD => (r15APWDWrap_run x hx D hD h).1
  exact ⟨x, hx, he, hcls, hall _ ((r15APWDWidth_le x.ins _).mp (Nat.le_refl _)), hall⟩

/-- A strictly tighter bound for the same executed learning example.
This does not assert a reduction in its actual number of steps. -/
theorem r15APWDWrap_learning :
    let x := r15APWHLearnRaw
    r15APWDWidth x.ins = 1 ∧
    r15APWDWrapB x 1 < r15APWDWrapB x (Tree.size x.encode) ∧
    ∃ r c, Tree.EvalC r15APIVGuardSolveCheck x.encode r c ∧
      c ≤ r15APWDWrapB x 1 ∧ r15APHSWClass x r := by
  obtain ⟨hD, _, hlt, _⟩ := r15APWD_ctl_learning
  obtain ⟨r, c, h, _⟩ := r15APWHWrap_every r15APWHLearnRaw.encode
  obtain ⟨hb, hcls, _⟩ := r15APWDWrap_run _ r15APWH_learnWF 1 hD h
  have lift (x : r15APIVRaw) (D E : Nat)
      (hlt : r15APCGPipeC x.n x.m x.K D < r15APCGPipeC x.n x.m x.K E) :
      r15APWDWrapB x D < r15APWDWrapB x E := by
    unfold r15APWDWrapB
    omega
  exact ⟨rfl, lift r15APWHLearnRaw 1 _ hlt, r, c, h, hb, hcls⟩

end Gat
end TreeCalculus

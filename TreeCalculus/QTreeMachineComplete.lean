/-
# Every classical source run has an advancing machine path

**qtm14Body_walk** compiles each syntax-directed body rule into real machine
edges around its recursive calls. **qtm14Run_walk** handles arbitrary classical
runs, including eval and reverse execution. **qtm14Run_path** returns the actual
source output program rtcRev p and **qtm14Run_ticks** gives an executable budget.

Not proved here. The converse path theorem, finite parking and controlled
quantum evolution require separate arguments. No termination claim is made
for a source program which has no successful run.
-/
import TreeCalculus.QTreeMachineTrace

namespace TreeCalculus
namespace Gat

open Tree RevTC

theorem qtm14Walk_down {s t : qtm14State} (h : qtm14Down s = some t) :
    qtm14Walk false s false t :=
  .step (qtm14Down_edges h).1 (.refl _ _)

theorem qtm14Body_walk (R : Tree → Tree → Tree → Prop)
    (ih : ∀ p x y, R p x y → ∀ fs,
      qtm14Walk false ⟨.enter, p, x, fs⟩ false ⟨.leave, p, y, fs⟩)
    {q x y : Tree} (h : rtcBody R q x y) (fs : List qtm14Frame) :
    qtm14Walk false ⟨.enter, .fork .leaf q, x, fs⟩
      false ⟨.leave, .fork .leaf q, y, fs⟩ := by
  cases q with
  | leaf =>
    change y = .stem x at h
    subst y
    exact qtm14Walk_down rfl
  | stem u =>
    change y = .fork u x at h
    subst y
    exact qtm14Walk_down rfl
  | fork k c =>
    cases k with
    | leaf =>
      rcases h with ⟨u, v, w, z, rfl, hc, rfl⟩
      exact qtm14Walk_trans (qtm14Walk_down rfl)
        (qtm14Walk_trans (ih _ _ _ hc (.rot w :: fs)) (qtm14Walk_down rfl))
    | stem a =>
      rcases h with ⟨z, ha, hc⟩
      exact qtm14Walk_trans (qtm14Walk_down rfl)
        (qtm14Walk_trans (ih _ _ _ ha (.seqA c :: fs))
          (qtm14Walk_trans (qtm14Walk_down rfl)
            (qtm14Walk_trans (ih _ _ _ hc (.seqB a :: fs)) (qtm14Walk_down rfl))))
    | fork a b =>
      rcases h with ⟨r, r', rfl, rfl, ha⟩ |
        ⟨t, r, t', r', rfl, rfl, hb⟩ |
        ⟨t, u, r, t', u', r', rfl, rfl, hc⟩
      · exact qtm14Walk_trans (qtm14Walk_down rfl)
          (qtm14Walk_trans (ih _ _ _ ha (.triL b c :: fs)) (qtm14Walk_down rfl))
      · exact qtm14Walk_trans (qtm14Walk_down rfl)
          (qtm14Walk_trans (ih _ _ _ hb (.triS a c :: fs)) (qtm14Walk_down rfl))
      · exact qtm14Walk_trans (qtm14Walk_down rfl)
          (qtm14Walk_trans (ih _ _ _ hc (.triF a b :: fs)) (qtm14Walk_down rfl))

theorem qtm14RunN_walk {n : Nat} {p x y : Tree} (h : RtcRunN n p x y)
    (fs : List qtm14Frame) :
    qtm14Walk false ⟨.enter, p, x, fs⟩ false ⟨.leave, p, y, fs⟩ := by
  induction n generalizing p x y fs with
  | zero => exact False.elim (rtcRunN_zero h)
  | succ n ih =>
    rcases rtcRunN_step h with ⟨rfl, c, u, v, rfl, rfl, hc⟩ |
      ⟨q, rfl, hb⟩ | ⟨q, rfl, hb⟩
    · have he := qtm14Rev_of_run hc.toRun
      have henter : qtm14Down ⟨.enter, .leaf, .fork c u, fs⟩ =
          some ⟨.enter, c, u, .eval :: fs⟩ := rfl
      have hleave : qtm14Down ⟨.leave, c, v, .eval :: fs⟩ =
          some ⟨.leave, .leaf, .fork (qtm14Rev c) v, fs⟩ := rfl
      have hw := qtm14Walk_trans (qtm14Walk_down henter)
        (qtm14Walk_trans (ih hc (.eval :: fs)) (qtm14Walk_down hleave))
      simpa only [he] using hw
    · exact qtm14Body_walk (RtcRunN n) (fun _ _ _ h fs => ih h fs) hb fs
    · have hw := qtm14Body_walk (RtcRunN n) (fun _ _ _ h fs => ih h fs) hb (.bw :: fs)
      have hr := qtm14Walk_flip hw
      change qtm14Walk true ⟨.leave, .fork .leaf q, x, .bw :: fs⟩
        true ⟨.enter, .fork .leaf q, y, .bw :: fs⟩ at hr
      exact .step (by rfl) (qtm14Walk_trans hr (.step (by rfl) (.refl _ _)))

theorem qtm14Run_walk {p x y : Tree} (h : RtcRun p x y) (fs : List qtm14Frame) :
    qtm14Walk false ⟨.enter, p, x, fs⟩ false ⟨.leave, p, y, fs⟩ := by
  obtain ⟨n, hn⟩ := rtcRun_iff_exists_runN.mp h
  exact qtm14RunN_walk hn fs

theorem qtm14Run_path {p x y : Tree} (h : RtcRun p x y) :
    qtm14Path (.entry p x) (.ret (rtcRev p) y) := by
  have hw := qtm14Walk_path (qtm14Run_walk h [])
  have he := qtm14Rev_of_run h
  exact .step rfl (qtm14Path_trans hw (.step (by simp [qtm14Step, he]) (.refl _)))

theorem qtm14Run_ticks {p x y : Tree} (h : RtcRun p x y) :
    ∃ T, qtm14Ticks T (.entry p x) = some (.ret (rtcRev p) y) :=
  qtm14Path_ticks (qtm14Run_path h)

end Gat
end TreeCalculus

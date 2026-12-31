/-
An exact threshold for evaluation atoms at Ax0, for both checkers.
The auxiliary interpretation deliberately makes every box true. It is
used only to extract run witnesses, never as the intended truth predicate.
-/
import TreeCalculus.GatRefusalPushEliminate

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def grpWithin (B : Nat) : Tree → Prop
  | .fork .leaf (.fork A C) => grpWithin B A → grpWithin B C
  | .fork (.stem .leaf) (.fork f (.fork x v)) =>
    ∃ n, Tree.ap n f x = some v ∧ n + 1 + f.size + x.size + 7 ≤ B
  | _ => True

private theorem chain (B : Nat) (j s : Tree) : ∀ hs, grpWithin B (gpwChain hs (gpwQ j s))
  | .leaf | .stem _ => True.intro
  | .fork _ rest => fun _ => chain B j s rest

private theorem fuel (t : Tree) : gpwFuel t + 1 ≤ t.size := by
  induction t <;> simp only [gpwFuel, Tree.size] <;> omega

theorem grpWithin_old {B : Nat} : ∀ {ctx p s : Tree} {c : Nat},
    GpwChkR gpwAx0 ctx p s c → ctx = .leaf → c ≤ B → grpWithin B s := by
  intro ctx p s c h
  induction h with
  | k => exact fun _ _ a _ => a
  | s => exact fun _ _ f g a => f a (g a)
  | mp _ _ ih jh =>
    intro he le
    exact (ih he (by omega)) (jh he (by omega))
  | @run _ n _ _ _ hv =>
    intro _ le
    have := fuel n
    exact ⟨_, hv, by omega⟩
  | nec => exact fun _ _ => True.intro
  | bc => exact fun _ _ _ => True.intro
  | tmpl => exact fun _ _ => chain _ _ _ _
  | hyp ht => intro he; subst he; simp [gpwNth] at ht
  | ax hs =>
    have e := gpvAp_K hs
    subst e
    exact fun _ _ a => a

theorem grpWithin_shared {B : Nat} {p : grc14Dag} {s : Tree}
    (h : grc14DagR gpwAx0 p s) (le : grc14DagSize p ≤ B) : grpWithin B s := by
  induction h with
  | old hp => exact grpWithin_old hp rfl (by rw [gpwR_size hp rfl]; exact le)
  | mp _ _ ih jh =>
    rw [grc14DagSize_mp] at le
    exact (ih (by omega)) (jh (by omega))
  | nec => exact True.intro
  | reuse _ _ _ ih jh =>
    rw [grc14DagSize_reuse] at le
    exact (jh (by omega)) (ih (by omega)) True.intro
  | «seal» => exact fun _ => True.intro
  | tail _ _ _ ih _ =>
    rw [grc14DagSize_tail] at le
    exact (ih (by omega)) True.intro

theorem grpAtomic_exact (B : Nat) (f x v : Tree) :
    (gpwPrv gpwAx0 B (gpwEv f x v) ↔ grc14DagPrv gpwAx0 B (gpwEv f x v)) ∧
    (grc14DagPrv gpwAx0 B (gpwEv f x v) ↔
      ∃ n, Tree.ap n f x = some v ∧ n + 1 + f.size + x.size + 7 ≤ B) := by
  have forward : gpwPrv gpwAx0 B (gpwEv f x v) → grc14DagPrv gpwAx0 B (gpwEv f x v) := by
    rintro ⟨p, c, hp, le⟩
    exact ⟨.old p, .old hp, by rw [gpwR_size hp rfl] at le; exact le⟩
  have extract : grc14DagPrv gpwAx0 B (gpwEv f x v) → grpWithin B (gpwEv f x v) := by
    rintro ⟨p, hp, le⟩
    exact grpWithin_shared hp le
  have direct : grpWithin B (gpwEv f x v) → gpwPrv gpwAx0 B (gpwEv f x v) := by
    rintro ⟨n, hn, le⟩
    exact ⟨gpwPRun (Tree.num n) f x, _, .run (by rw [gpwFuel_num]; exact hn),
      by rw [Tree.size_num]; exact le⟩
  exact ⟨⟨forward, direct ∘ extract⟩, ⟨extract, forward ∘ direct⟩⟩

/-- Even an arbitrary shared certificate for the reflection premise
already pays for a direct old proof of the atomic conclusion. -/
theorem grpAtomic_reflection {f x v h : Tree} {k : Nat}
    (ok : grc14DagTreeCheck gpwAx0 h =
      some (gpwImp (gpwBx k (gpwEv f x v)) (gpwEv f x v))) :
    gpwSearch gpwAx0 h.size (gpwEv f x v) = true := by
  obtain ⟨p, rfl, hp⟩ := grc14DagTreeCheck_sound ok
  have ev := (grpWithin_shared hp (Nat.le_refl _)) True.intro
  exact gpwSearch_iff.mpr ((grpAtomic_exact _ f x v).1.mpr ((grpAtomic_exact _ f x v).2.mpr ev))

/-- Same fixed agent and goal on both sides of a one-node budget change. -/
theorem grpSafe_sharp (x : Tree) :
    let G := Tree.fork .leaf Tree.tt
    let s := gtiSafe G .leaf x
    let B := (gfbComp G .leaf).size + x.size + 9
    gpwTrue gpwAx0 s ∧ gpwSearch gpwAx0 B s = false ∧
    gpwSearch gpwAx0 (B+1) s = true ∧ ¬ grc14DagPrv gpwAx0 B s := by
  intro G s B
  have run : Tree.ap 2 (gfbComp G .leaf) x = some Tree.tt := rfl
  have low : ¬ grc14DagPrv gpwAx0 B s := by
    intro h
    obtain ⟨n, hn, le⟩ := (grpAtomic_exact B (gfbComp G .leaf) x Tree.tt).2.mp h
    unfold B at le
    have small : n = 0 ∨ n = 1 := by omega
    rcases small with rfl | rfl <;> cases hn
  have eq := (grpAtomic_exact B (gfbComp G .leaf) x Tree.tt).1
  have up := grpAtomic_exact (B+1) (gfbComp G .leaf) x Tree.tt
  refine ⟨⟨2, run⟩, ?_, gpwSearch_iff.mpr (up.1.mpr (up.2.mpr ⟨2, run, by unfold B; omega⟩)), low⟩
  cases he : gpwSearch gpwAx0 B s with
  | false => rfl
  | true => exact (low (eq.mp (gpwSearch_iff.mp he))).elim

end TreeCalculus.Gat

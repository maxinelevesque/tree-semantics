/-
# Completeness of guarded oracle fuel stages

**`pco14Evaln_complete`** proves that a value of the independent partial
semantics occurs at an actual finite guarded stage, and conversely. The
proof bounds all finite intermediate values as well as the program indices;
it does not identify a recursion-depth bound with an oracle-query bound.

Not proved here. The existence of a sufficient stage gives no complexity
estimate. Effective evaluation from the finite answer table and relative
universality are established separately.
-/
import TreeCalculusMathlib.PcaOracleSound

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus
namespace Bridge

/-- Any successful one-step calculation can be lifted past its entry guards. -/
theorem pco14Evaln_of_step (O : Nat → Bool) {k e n r : Nat}
    (h : pco14Step O (pco14Evaln O k) e n = some r) :
    ∃ l, pco14Evaln O l e n = some r := by
  let K := max k (max e n)
  refine ⟨K + 1, ?_⟩
  have hk : k ≤ K := le_max_left _ _
  have hb : e ≤ K ∧ n ≤ K :=
    ⟨le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  rw [pco14Evaln, if_pos hb]
  exact pco14Step_mono O (pco14Evaln_mono O hk) e n r h

theorem pco14Evaln_pair_exists (O : Nat → Bool) {f g n x y : Nat}
    (hf : ∃ k, pco14Evaln O k f n = some x)
    (hg : ∃ k, pco14Evaln O k g n = some y) :
    ∃ k, pco14Evaln O k (pco14Pair f g) n = some (Nat.pair x y) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  apply pco14Evaln_of_step O (k := max k l)
  simp [pco14Step, pco14Evaln_mono O (le_max_left k l) _ _ _ hk,
    pco14Evaln_mono O (le_max_right k l) _ _ _ hl]

theorem pco14Evaln_comp_exists (O : Nat → Bool) {f g n x y : Nat}
    (hg : ∃ k, pco14Evaln O k g n = some x)
    (hf : ∃ k, pco14Evaln O k f x = some y) :
    ∃ k, pco14Evaln O k (pco14Comp f g) n = some y := by
  obtain ⟨k, hk⟩ := hg
  obtain ⟨l, hl⟩ := hf
  apply pco14Evaln_of_step O (k := max k l)
  simp [pco14Step, pco14Evaln_mono O (le_max_left k l) _ _ _ hk,
    pco14Evaln_mono O (le_max_right k l) _ _ _ hl]

theorem pco14Evaln_prec_zero_exists (O : Nat → Bool) {f g a r : Nat}
    (hf : ∃ k, pco14Evaln O k f a = some r) :
    ∃ k, pco14Evaln O k (pco14Prec f g) (Nat.pair a 0) = some r := by
  obtain ⟨k, hk⟩ := hf
  apply pco14Evaln_of_step O (k := k)
  simpa [pco14Step] using hk

theorem pco14Evaln_prec_succ_exists (O : Nat → Bool) {f g a m x r : Nat}
    (hp : ∃ k, pco14Evaln O k (pco14Prec f g) (Nat.pair a m) = some x)
    (hg : ∃ k, pco14Evaln O k g (Nat.pair a (Nat.pair m x)) = some r) :
    ∃ k, pco14Evaln O k (pco14Prec f g) (Nat.pair a (m + 1)) = some r := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨l, hl⟩ := hg
  apply pco14Evaln_of_step O (k := max k l)
  simp [pco14Step, pco14Evaln_mono O (le_max_left k l) _ _ _ hk,
    pco14Evaln_mono O (le_max_right k l) _ _ _ hl]

theorem pco14Evaln_rfind_zero_exists (O : Nat → Bool) {f a m : Nat}
    (hf : ∃ k, pco14Evaln O k f (Nat.pair a m) = some 0) :
    ∃ k, pco14Evaln O k (pco14Rfind f) (Nat.pair a m) = some m := by
  obtain ⟨k, hk⟩ := hf
  apply pco14Evaln_of_step O (k := k)
  simp [pco14Step, hk]

theorem pco14Evaln_rfind_step_exists (O : Nat → Bool) {f a m v r : Nat}
    (hv : v ≠ 0)
    (hf : ∃ k, pco14Evaln O k f (Nat.pair a m) = some v)
    (ht : ∃ k, pco14Evaln O k (pco14Rfind f) (Nat.pair a (m + 1)) = some r) :
    ∃ k, pco14Evaln O k (pco14Rfind f) (Nat.pair a m) = some r := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := ht
  apply pco14Evaln_of_step O (k := max k l)
  simp [pco14Step, hv, pco14Evaln_mono O (le_max_left k l) _ _ _ hk,
    pco14Evaln_mono O (le_max_right k l) _ _ _ hl]

/-- Finite search retains every defined nonzero answer before the zero. -/
theorem pco14Evaln_rfind_exists (O : Nat → Bool) {f : Nat}
    (hf : ∀ n r, r ∈ pco14Eval O f n → ∃ k, pco14Evaln O k f n = some r)
    (a m y : Nat)
    (hy : 0 ∈ pco14Eval O f (Nat.pair a (y + m)))
    (hp : ∀ {i}, i < y → ∃ v, v ∈ pco14Eval O f (Nat.pair a (i + m)) ∧ v ≠ 0) :
    ∃ k, pco14Evaln O k (pco14Rfind f) (Nat.pair a m) = some (y + m) := by
  induction y generalizing m with
  | zero =>
    simpa only [Nat.zero_add] using
      pco14Evaln_rfind_zero_exists O (hf _ _ (by simpa using hy))
  | succ y ih =>
    obtain ⟨v, hv, hv0⟩ := hp (Nat.succ_pos y)
    have ht := ih (m + 1)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy)
      (fun {i} hi => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp (Nat.succ_lt_succ hi))
    have hs := pco14Evaln_rfind_step_exists O hv0 (hf _ _ (by simpa using hv)) ht
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

theorem pco14Evaln_exists (O : Nat → Bool) (e n r : Nat)
    (h : r ∈ pco14Eval O e n) : ∃ k, pco14Evaln O k e n = some r := by
  induction e using Nat.strongRecOn generalizing n r with
  | ind e ih =>
    have hs := pco14Head_smaller e
    cases hi : pco14Head e <;>
      have hc := pco14Code_of_head hi <;>
      simp only [hi] at hs <;>
      simp only [pco14Recode] at hc <;>
      subst e
    case zero =>
      have hr : r = 0 := by simpa using h
      subst r
      apply pco14Evaln_of_step O (k := 0)
      simp [pco14Step]
    case succ =>
      have hr : r = n + 1 := by simpa using h
      subst r
      apply pco14Evaln_of_step O (k := 0)
      simp [pco14Step]
    case left =>
      have hr : r = n.unpair.1 := by simpa using h
      subst r
      apply pco14Evaln_of_step O (k := 0)
      simp [pco14Step]
    case right =>
      have hr : r = n.unpair.2 := by simpa using h
      subst r
      apply pco14Evaln_of_step O (k := 0)
      simp [pco14Step]
    case oracle =>
      have hr : r = (if O n then 1 else 0) := by simpa using h
      subst r
      apply pco14Evaln_of_step O (k := 0)
      simp [pco14Step]
    case pair f g =>
      rw [pco14Eval_pair] at h
      simp only [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff,
        Part.mem_map_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact pco14Evaln_pair_exists O (ih f hs.1 n x hx) (ih g hs.2 n y hy)
    case comp f g =>
      obtain ⟨x, hx, hy⟩ := (pco14Eval_comp_mem O f g n r).mp h
      exact pco14Evaln_comp_exists O (ih g hs.2 n x hx) (ih f hs.1 x r hy)
    case prec f g =>
      suffices hall : ∀ a m r, r ∈ pco14Eval O (pco14Prec f g) (Nat.pair a m) →
          ∃ k, pco14Evaln O k (pco14Prec f g) (Nat.pair a m) = some r by
        simpa only [Nat.pair_unpair] using hall n.unpair.1 n.unpair.2 r
          (by simpa only [Nat.pair_unpair] using h)
      intro a m
      induction m with
      | zero =>
        intro r hr
        rw [pco14Eval_prec_zero] at hr
        exact pco14Evaln_prec_zero_exists O (ih f hs.1 a r hr)
      | succ m ihm =>
        intro r hr
        rw [pco14Eval_prec_succ] at hr
        obtain ⟨x, hx, hy⟩ := Part.mem_bind_iff.mp hr
        exact pco14Evaln_prec_succ_exists O (ihm x hx)
          (ih g hs.2 _ r hy)
    case rfind f =>
      rw [pco14Eval_rfind] at h
      simp only [Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind,
        decide_eq_false_iff_not] at h
      obtain ⟨y, ⟨hy, hp⟩, rfl⟩ := h
      have hy0 : 0 ∈ pco14Eval O f (Nat.pair n.unpair.1 (y + n.unpair.2)) := by
        simpa using hy
      have hp0 : ∀ {i}, i < y → ∃ v,
          v ∈ pco14Eval O f (Nat.pair n.unpair.1 (i + n.unpair.2)) ∧ v ≠ 0 := by
        intro i hi
        simpa using hp hi
      have ht := pco14Evaln_rfind_exists O (fun n r hr => ih f hs n r hr)
        n.unpair.1 n.unpair.2 y hy0 hp0
      simpa only [Nat.pair_unpair] using ht

/-- **Independent partial evaluation is exactly the union of actual guarded stages.** -/
theorem pco14Evaln_complete (O : Nat → Bool) (e n r : Nat) :
    r ∈ pco14Eval O e n ↔ ∃ k, pco14Evaln O k e n = some r :=
  ⟨pco14Evaln_exists O e n r, fun ⟨_, hk⟩ => pco14Evaln_sound O hk⟩

end Bridge
end TreeCalculus

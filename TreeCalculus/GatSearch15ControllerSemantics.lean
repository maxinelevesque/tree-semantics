/-
# Exact stopping, first witnesses, and exhaustion

The controller selects the first successful round, then the first candidate
in that round. All earlier rounds are exhausted. Its stored terminal bound
and certificate are observable in the actual compiled result.
Uncompiled continuation; no original bot-source theorem is changed.
-/
import TreeCalculus.GatSearch15Controller

namespace TreeCalculus
namespace Gat

theorem r15SearchController_first (Ax s : Tree) (d n m : Nat) (t : Tree) :
    r15SearchControllerSpec Ax s n d = (m,some t) ↔
      n ≤ m ∧ m ≤ n+d ∧ r15SearchControllerWitness Ax s m = some t ∧
        ∀ j, n ≤ j → j < m → r15SearchControllerWitness Ax s j = none := by
  induction d generalizing n with
  | zero =>
    simp only [r15SearchControllerSpec,Nat.add_zero]
    constructor
    · intro h
      have hn := congrArg Prod.fst h
      have hw := congrArg Prod.snd h
      simp only [] at hn hw
      subst m
      exact ⟨by omega,by omega,hw,by intro j hj hj'; omega⟩
    · rintro ⟨hn,hm,hw,_⟩
      have he : m=n := by omega
      subst m
      rw [hw]
  | succ d ih =>
    cases hw : r15SearchControllerWitness Ax s n with
    | none =>
      simp only [r15SearchControllerSpec,hw]
      rw [ih]
      constructor
      · rintro ⟨hn,hm,ht,hpre⟩
        refine ⟨by omega,by omega,ht,?_⟩
        intro j hj hjm
        by_cases he : j=n
        · subst j; exact hw
        · exact hpre j (by omega) hjm
      · rintro ⟨hn,hm,ht,hpre⟩
        have he : m≠n := by intro he; subst m; rw [hw] at ht; cases ht
        exact ⟨by omega,by omega,ht,by intro j hj hjm; exact hpre j (by omega) hjm⟩
    | some u =>
      simp only [r15SearchControllerSpec,hw]
      constructor
      · intro h
        have hn := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        simp only [Option.some.injEq] at hn ht
        subst m t
        exact ⟨by omega,by omega,hw,by intro j hj hj'; omega⟩
      · rintro ⟨hn,hm,ht,hpre⟩
        by_cases he : m=n
        · subst m; rw [hw] at ht; rw [ht]
        · have hf := hpre n (by omega) (by omega)
          rw [hw] at hf
          cases hf

theorem r15SearchController_none_rounds (Ax s : Tree) (d n : Nat) :
    (r15SearchControllerSpec Ax s n d).2 = none ↔
      ∀ i, i ≤ d → r15SearchControllerWitness Ax s (n+i) = none := by
  induction d generalizing n with
  | zero =>
    simp only [r15SearchControllerSpec]
    constructor
    · intro h i hi
      have he : i=0 := by omega
      subst i
      exact h
    · intro h; exact h 0 (by omega)
  | succ d ih =>
    cases hw : r15SearchControllerWitness Ax s n with
    | none =>
      simp only [r15SearchControllerSpec,hw]
      rw [ih]
      constructor
      · intro h i hi
        cases i with
        | zero => exact hw
        | succ i => have hs := h i (by omega); simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs
      · intro h i hi
        have hs := h (i+1) (by omega)
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs
    | some t =>
      simp only [r15SearchControllerSpec,hw,Option.some_ne_none,false_iff]
      intro h
      have hf := h 0 (by omega)
      simp only [Nat.add_zero,hw] at hf
      cases hf

theorem r15SearchController_exhaustion (Ax s : Tree) (d n : Nat) :
    (r15SearchControllerSpec Ax s n d).2 = none ↔ ¬gpwPrv Ax (n+d) s := by
  rw [r15SearchController_none_rounds]
  constructor
  · intro h hp
    have hf := h d (Nat.le_refl _)
    exact ((r15Search_exhaustion Ax s (n+d)).1 hf) hp
  · intro h i hi
    apply (r15Search_exhaustion Ax s (n+i)).2
    intro hp
    exact h (gpwPrv_mono (by omega) hp)

theorem r15SearchController_none_terminal (Ax s : Tree) (d n : Nat)
    (h : (r15SearchControllerSpec Ax s n d).2=none) :
    r15SearchControllerSpec Ax s n d = (n+d,none) := by
  induction d generalizing n with
  | zero => simpa only [r15SearchControllerSpec,Nat.add_zero,Prod.snd] using
      congrArg (fun w => (n,w)) h
  | succ d ih =>
    cases hw : r15SearchControllerWitness Ax s n with
    | some t => simp [r15SearchControllerSpec,hw] at h
    | none =>
      simp only [r15SearchControllerSpec,hw] at h ⊢
      have he := ih (n+1) h
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he

/-- The returned candidate also satisfies the full prefix-of-failures contract. -/
theorem r15SearchController_candidate (Ax s : Tree) (d n m : Nat) (t : Tree)
    (h : r15SearchControllerSpec Ax s n d=(m,some t)) :
    ∃ pre post, r15SearchCandidates (r15SearchRows m)=pre++t::post ∧
      (∀ u ∈ pre, gpwAccept Ax m s u=false) ∧ gpwAccept Ax m s t=true := by
  have hw := ((r15SearchController_first Ax s d n m t).1 h).2.2.1
  exact (r15SearchFirst_some _ _ _).1 hw

theorem r15SearchControllerOutput_injective (p q : Nat × Option Tree)
    (h : r15SearchControllerOutput p = r15SearchControllerOutput q) : p=q := by
  obtain ⟨n,a⟩ := p
  obtain ⟨m,b⟩ := q
  have hs := (Tree.fork.inj h).1
  have hn := (Tree.fork.inj hs).1
  have hz := congrArg Tree.size hn
  rw [gpwNum_size,gpwNum_size] at hz
  have he : n=m := by omega
  subst m
  have ho := (Tree.fork.inj h).2
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => cases ho
  | some a =>
    cases b with
    | none => cases ho
    | some b =>
      have hab : a=b := Tree.stem.inj ho
      subst b
      rfl

theorem r15SearchController_eval_first (Ax kN s : Tree) (d n m : Nat) (t : Tree)
    (hk : gpwVal kN=n) :
    Tree.Eval r15SearchControllerT (r15SearchControllerInput Ax kN s d n)
      (r15SearchControllerOutput (m,some t)) ↔
      n ≤ m ∧ m ≤ n+d ∧ r15SearchControllerWitness Ax s m = some t ∧
        ∀ j, n ≤ j → j < m → r15SearchControllerWitness Ax s j = none := by
  rw [r15SearchController_exact Ax kN s _ d n hk]
  constructor
  · intro h
    exact (r15SearchController_first Ax s d n m t).1
      (r15SearchControllerOutput_injective _ _ h).symm
  · intro h
    rw [(r15SearchController_first Ax s d n m t).2 h]

theorem r15SearchController_eval_exhaustion (Ax kN s : Tree) (d n : Nat)
    (hk : gpwVal kN=n) :
    Tree.Eval r15SearchControllerT (r15SearchControllerInput Ax kN s d n)
      (r15SearchControllerOutput (n+d,none)) ↔ ¬gpwPrv Ax (n+d) s := by
  rw [r15SearchController_exact Ax kN s _ d n hk]
  constructor
  · intro h
    apply (r15SearchController_exhaustion Ax s d n).1
    have he := r15SearchControllerOutput_injective _ _ h
    exact (congrArg Prod.snd he).symm
  · intro h
    have hn := (r15SearchController_exhaustion Ax s d n).2 h
    rw [r15SearchController_none_terminal Ax s d n hn]

end Gat
end TreeCalculus

/-
# Total native recognition of the existing recursive shared checker

The old checker, its literal extension, and this shared own-box checker have
separate meanings. This file concerns exactly r15RefRecursive, including raw
numerals and malformed syntax; it does not change the accepted checker.

Not proved here: original-S1 licensing, paid certificate generation, arbitrary
reference DAGs, or execution/physical resource bounds. See the companion cost
module for actual execution of the same 29-function program.
-/
import TreeCalculus.GatDagRef15LobRuntime

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- The result encoding preserves rejection separately from a proof of bottom. -/
def grpAnswer (r : Tree) : Prop := r = .leaf ∨ ∃ s, r = .stem s

theorem grpUnwrap_iff (Ax t s : Tree) :
    r15RefUnwrap (gpwChkT Ax .leaf t) = .stem s ↔
      ∃ c, GpwChkR Ax .leaf t s c := by
  constructor
  · intro h
    have hr := gpwChkT_rel Ax .leaf t
    cases hc : gpwChk Ax .leaf t with
    | none =>
      simp only [hc, gpwRelO] at hr
      simp only [hr, r15RefUnwrap] at h
      cases h
    | some v =>
      rcases v with ⟨s', c⟩
      simp only [hc, gpwRelO] at hr
      obtain ⟨cT, he, _⟩ := hr
      simp only [he, r15RefUnwrap, Tree.stem.injEq] at h
      subst s'
      exact ⟨c, gpwR_of_chk Ax .leaf t s c hc⟩
  · rintro ⟨c, hc⟩
    exact r15RefOld_unwrap hc

theorem grpMP_inv {x y s : Tree} (h : r15RefRecMP x y = .stem s) :
    ∃ A, x = .stem (gpwImp A s) ∧ y = .stem A := by
  rcases x with _ | (_ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨A, B⟩⟩) | ⟨_, _⟩
  all_goals first | (solve | simp [r15RefRecMP] at h) | skip
  rcases y with _ | A' | ⟨_, _⟩
  all_goals first | (solve | simp [r15RefRecMP] at h) | skip
  by_cases he : A = A'
  · subst A'
    simp only [r15RefRecMP, ite_true, Tree.stem.injEq] at h
    subst B
    exact ⟨A, rfl, rfl⟩
  · simp [r15RefRecMP, he] at h

theorem grpNec_inv {kN p x s : Tree} (h : r15RefRecNec kN p x = .stem s) :
    ∃ A, x = .stem A ∧ p.size ≤ gpwVal kN ∧ s = gpwQ kN A := by
  cases x with
  | leaf => simp [r15RefRecNec] at h
  | fork a b => simp [r15RefRecNec] at h
  | stem A =>
    by_cases hk : (gpwLL (gpwSizeB p) kN).1 = true
    · have hb : p.size ≤ gpwVal kN := by
        simpa only [gpwLL_eq, gpwSizeB_val, decide_eq_true_eq] using hk
      simp only [r15RefRecNec, hk, ite_true, Tree.stem.injEq] at h
      exact ⟨A, rfl, hb, h.symm⟩
    · simp [r15RefRecNec, hk] at h

theorem grpReuse_inv {kN p x y s : Tree}
    (h : r15RefRecReuse kN p x y = .stem s) :
    ∃ lam, x = .stem lam ∧
      y = .stem (gpwImp lam (gpwImp (gpwQ kN lam) s)) ∧ p.size ≤ gpwVal kN := by
  rcases x with _ | A | ⟨_, _⟩
  all_goals first | (solve | simp [r15RefRecReuse] at h) | skip
  rcases y with _ | (_ | _ | ⟨_ | _ | ⟨_, _⟩,
    _ | _ | ⟨lam, _ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨box, psi⟩⟩⟩⟩) | ⟨_, _⟩
  all_goals first | (solve | simp [r15RefRecReuse] at h) | skip
  by_cases he : A = lam ∧ box = gpwQ kN lam ∧
      (gpwLL (gpwSizeB p) kN).1 = true
  · obtain ⟨hA, hbox, hk⟩ := he
    subst A
    subst box
    have hout : psi = s := by simpa [r15RefRecReuse, hk] using h
    subst psi
    exact ⟨lam, rfl, rfl, by
      simpa only [gpwLL_eq, gpwSizeB_val, decide_eq_true_eq] using hk⟩
  · simp [r15RefRecReuse, he] at h

theorem grpSeal_inv {kN q x s : Tree} (h : r15RefRecSeal kN q x = .stem s) :
    ∃ lam psi, x = .stem (gpwImp lam (gpwImp (gpwQ kN lam) psi)) ∧
      s = gpwImp (gpwQ kN lam) (gpwBx (gpwVal kN+q.size+kN.size+7) psi) := by
  rcases x with _ | (_ | _ | ⟨_ | _ | ⟨_, _⟩,
    _ | _ | ⟨lam, _ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨box, psi⟩⟩⟩⟩) | ⟨_, _⟩
  all_goals first | (solve | simp [r15RefRecSeal] at h) | skip
  by_cases he : box = gpwQ kN lam
  · subst box
    simp only [r15RefRecSeal, ite_true, Tree.stem.injEq] at h
    refine ⟨lam, psi, rfl, ?_⟩
    rw [r15RefCanon_eq, gpwAdd_val, r15RefRecDelta_val] at h
    simpa only [gpwBx, Nat.add_assoc] using h.symm
  · simp [r15RefRecSeal, he] at h

theorem grpTail_inv {kN p q x y s : Tree}
    (h : r15RefRecTail kN p q x y = .stem s) :
    ∃ lam, x = .stem (gpwImp (gpwQ kN lam) s) ∧
      y = .stem (gpwImp (gpwImp (gpwQ kN lam) s) lam) ∧
      p.size+q.size+5 ≤ gpwVal kN := by
  rcases x with _ | (_ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨box, psi⟩⟩) | ⟨_, _⟩
  all_goals first | (solve | simp [r15RefRecTail] at h) | skip
  rcases y with _ | (_ | _ | ⟨_ | _ | ⟨_, _⟩, _ | _ | ⟨ante, lam⟩⟩) | ⟨_, _⟩
  all_goals first | (solve | simp [r15RefRecTail] at h) | skip
  by_cases he : box = gpwQ kN lam ∧ ante = gpwImp box psi ∧
      (gpwLL (r15RefRecTailGrade p q) kN).1 = true
  · obtain ⟨hb, ha, hk⟩ := he
    subst box
    subst ante
    have hout : psi = s := by simpa [r15RefRecTail, gpwImp, hk] using h
    subst psi
    exact ⟨lam, rfl, rfl, by
      simpa only [gpwLL_eq, r15RefRecTailGrade_val, decide_eq_true_eq] using hk⟩
  · simp only [gpwImp] at he
    simp [r15RefRecTail, he] at h

/-- Every helper returns either rejection or a single literal inferred sentence. -/
theorem grpMP_shape (x y : Tree) : grpAnswer (r15RefRecMP x y) := by
  unfold r15RefRecMP
  split <;> first
    | (split <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)
    | exact Or.inl rfl

theorem grpNec_shape (kN p x : Tree) : grpAnswer (r15RefRecNec kN p x) := by
  unfold r15RefRecNec
  split <;> first
    | (split <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)
    | exact Or.inl rfl

theorem grpReuse_shape (kN p x y : Tree) : grpAnswer (r15RefRecReuse kN p x y) := by
  unfold r15RefRecReuse
  split <;> first
    | (split <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)
    | exact Or.inl rfl

theorem grpSeal_shape (kN q x : Tree) : grpAnswer (r15RefRecSeal kN q x) := by
  unfold r15RefRecSeal
  split <;> first
    | (split <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)
    | exact Or.inl rfl

theorem grpTail_shape (kN p q x y : Tree) : grpAnswer (r15RefRecTail kN p q x y) := by
  unfold r15RefRecTail
  split <;> first
    | (split <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩)
    | exact Or.inl rfl

/-- Converse for ALL raw trees. It constructs the accepted derivation of the
same serialized input; no endpoint or well-formedness premise is supplied. -/
theorem grpNative_sound (Ax : Tree) : ∀ (t s : Tree),
    r15RefRecursive Ax t = .stem s →
      ∃ p, grc14DagCode p = t ∧ grc14DagR Ax p s
  | .fork a b, s, h => by
      obtain ⟨c, hc⟩ := (grpUnwrap_iff Ax (.fork a b) s).1 h
      exact ⟨.old (.fork a b), rfl, .old hc⟩
  | .stem (.fork (.stem (.leaf)) (.fork p q)), s, h => by
      obtain ⟨A, hp, hq⟩ := grpMP_inv h
      obtain ⟨p', ep, hp'⟩ := grpNative_sound Ax p (gpwImp A s) hp
      obtain ⟨q', eq, hq'⟩ := grpNative_sound Ax q A hq
      exact ⟨.mp p' q', by simp only [grc14DagCode, Tree.num, ep, eq], .mp hp' hq'⟩
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.fork kN p)), s, h => by
      obtain ⟨A, hp, hk, rfl⟩ := grpNec_inv h
      obtain ⟨p', ep, hp'⟩ := grpNative_sound Ax p A hp
      exact ⟨.nec kN p', by simp only [grc14DagCode, Tree.num, ep],
        .nec hp' (by simpa only [grc14DagSize, ep] using hk)⟩
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN (.fork p q))), s, h => by
      obtain ⟨lam, hp, hq, hk⟩ := grpReuse_inv h
      obtain ⟨p', ep, hp'⟩ := grpNative_sound Ax p lam hp
      obtain ⟨q', eq, hq'⟩ := grpNative_sound Ax q _ hq
      exact ⟨.reuse kN p' q', by simp only [grc14DagCode, Tree.num, ep, eq],
        .reuse hp' hq' (by simpa only [grc14DagSize, ep] using hk)⟩
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.fork kN q)), s, h => by
      obtain ⟨lam, psi, hq, rfl⟩ := grpSeal_inv h
      obtain ⟨q', eq, hq'⟩ := grpNative_sound Ax q _ hq
      refine ⟨.seal kN q', by simp only [grc14DagCode, Tree.num, eq], ?_⟩
      simpa only [grc14DagDelta, grc14DagSize, eq, Nat.add_assoc] using
        (grc14DagR.seal (kN := kN) hq')
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN (.fork p q))), s, h => by
      obtain ⟨lam, hp, hq, hk⟩ := grpTail_inv h
      obtain ⟨p', ep, hp'⟩ := grpNative_sound Ax p _ hp
      obtain ⟨q', eq, hq'⟩ := grpNative_sound Ax q _ hq
      exact ⟨.tail kN p' q', by simp only [grc14DagCode, Tree.num, ep, eq],
        .tail hp' hq' (by simpa only [grc14DagSize, ep, eq] using hk)⟩
  | .leaf, s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem .leaf, s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.stem a), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork .leaf a), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.fork a b) c), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.fork a b)) c), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.fork a b))) c), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.fork a b)))) c), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.stem (.fork a b))))) c), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.fork a b)))))) c), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.stem (a))))))) b), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.leaf)) (.leaf)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.leaf)) (.stem a)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.leaf))) (.leaf)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.leaf))) (.stem a)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN .leaf)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN (.stem a))), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.leaf)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.stem a)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.leaf)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.stem a)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.leaf)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.stem a)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN .leaf)), s, h => by simp only [r15RefRecursive] at h; cases h
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN (.stem a))), s, h => by simp only [r15RefRecursive] at h; cases h

/-- A bottom proof is stem leaf; bare leaf denotes failure. -/
theorem grpNative_shape (Ax : Tree) : ∀ t, grpAnswer (r15RefRecursive Ax t)
  | .fork a b => by
      rcases gpwChkT_shape Ax .leaf (.fork a b) with h | ⟨s, c, h⟩
      · exact Or.inl (by simp only [r15RefRecursive, h, r15RefUnwrap])
      · exact Or.inr ⟨s, by simp only [r15RefRecursive, h, r15RefUnwrap]⟩
  | .stem (.fork (.stem (.leaf)) (.fork p q)) => grpMP_shape _ _
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.fork kN p)) => grpNec_shape _ _ _
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN (.fork p q))) => grpReuse_shape _ _ _ _
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.fork kN q)) => grpSeal_shape _ _ _
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN (.fork p q))) => grpTail_shape _ _ _ _ _
  | .leaf => Or.inl rfl
  | .stem .leaf => Or.inl rfl
  | .stem (.stem a) => Or.inl rfl
  | .stem (.fork .leaf a) => Or.inl rfl
  | .stem (.fork (.fork a b) c) => Or.inl rfl
  | .stem (.fork (.stem (.fork a b)) c) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.fork a b))) c) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.fork a b)))) c) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.stem (.fork a b))))) c) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.fork a b)))))) c) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.stem (a))))))) b) => Or.inl rfl
  | .stem (.fork (.stem (.leaf)) (.leaf)) => Or.inl rfl
  | .stem (.fork (.stem (.leaf)) (.stem a)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.leaf))) (.leaf)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.leaf))) (.stem a)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN .leaf)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.leaf))) (.fork kN (.stem a))) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.leaf)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.leaf)))) (.stem a)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.leaf)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.stem (.leaf))))) (.stem a)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.leaf)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.stem a)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN .leaf)) => Or.inl rfl
  | .stem (.fork (.stem (.stem (.stem (.stem (.stem (.leaf)))))) (.fork kN (.stem a))) => Or.inl rfl

/-- Native recognition and the reviewed baseline coincide in both directions. -/
theorem grpNative_iff (Ax t s : Tree) :
    r15RefRecursive Ax t = .stem s ↔ grc14DagTreeCheck Ax t = some s := by
  constructor
  · intro h
    obtain ⟨p, ep, hp⟩ := grpNative_sound Ax t s h
    rw [← ep]
    exact grc14DagTreeCheck_complete hp
  · intro h
    obtain ⟨p, ep, hp⟩ := grc14DagTreeCheck_sound h
    rw [← ep]
    exact r15RefRecursive_complete hp

theorem grpNative_reject_iff (Ax t : Tree) :
    r15RefRecursive Ax t = .leaf ↔ grc14DagTreeCheck Ax t = none := by
  constructor
  · intro h
    cases hc : grc14DagTreeCheck Ax t with
    | none => rfl
    | some s => have hs := (grpNative_iff Ax t s).2 hc; rw [h] at hs; cases hs
  · intro h
    rcases grpNative_shape Ax t with hr | ⟨s, hr⟩
    · exact hr
    · have hs := (grpNative_iff Ax t s).1 hr; rw [h] at hs; cases hs

end Gat
end TreeCalculus

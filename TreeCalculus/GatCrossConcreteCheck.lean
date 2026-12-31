/-
# Exact rules and cost bounds for the heterogeneous checker

**`gh14Chk_of_R`** and **`gh14R_of_chk`** identify the executable checker
with its literal indexed rules. **`gh14Private_separation`** distinguishes
the two actual theorem sets at budget one. The primitive guarded foreign
reflection rule and each literal quotation are checked, not assumed.

Not proved here. Soundness uses the compiled indexed search adequacy in a
subsequent simultaneous induction. No checker runtime bound is asserted.
-/
import TreeCalculus.GatCrossConcreteCore

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem gh14Decode_code {jN : Tree} {j : Bool} (h : gh14Decode jN=some j) : gh14Index j=jN := by
  cases jN with
  | leaf => cases h;rfl
  | fork a b => cases h
  | stem u =>
    cases u with
    | leaf => cases h;rfl
    | stem v => cases h
    | fork a b => cases h

theorem gh14Chk_old {S t φ : Tree} {i : Bool} {c : Nat}
    (h : gbe14OwnChk (gh14SearchOf S i) t=some (φ,c)) : gh14Chk S i t=some (φ,c) := by
  rw [gh14Chk.eq_def,h]

theorem gh14Old_mp (S : Tree) (i : Bool) (p q : Tree) :
    gbe14OwnChk (gh14SearchOf S i) (gbsPMP p q)=
      gpwMPC (gbe14OwnChk (gh14SearchOf S i) p) (gbe14OwnChk (gh14SearchOf S i) q) := by
  simp [gbsPMP,gbe14OwnChk]

theorem gh14Chk_mp (S : Tree) (i : Bool) (p q : Tree) :
    gh14Chk S i (gbsPMP p q)=gpwMPC (gh14Chk S i p) (gh14Chk S i q) := by
  cases ho : gbe14OwnChk (gh14SearchOf S i) (gbsPMP p q) with
  | none =>
    rw [gh14Chk.eq_def,ho]
    simp only [gbsPMP,ite_true]
  | some v =>
    obtain ⟨φ,c⟩ := v
    have hm := ho
    rw [gh14Old_mp] at hm
    obtain ⟨A,a,b,hp,hq,rfl⟩ := gpwMPC_inv hm
    rw [gh14Chk_old ho,gh14Chk_old hp,gh14Chk_old hq]
    simp [gpwMPC,gpwImp]

theorem gh14Chk_nec (S : Tree) (i : Bool) (kN p : Tree) :
    gh14Chk S i (gbe14OwnNec kN p)=
      gbe14OwnNecC (gh14SearchOf S i) (gbe14OwnNec kN p) kN (gh14Chk S i p) := by
  have he : gbe14OwnChk (gh14SearchOf S i) (gbe14OwnNec kN p)=
      gbe14OwnNecC (gh14SearchOf S i) (gbe14OwnNec kN p) kN
        (gbe14OwnChk (gh14SearchOf S i) p) := by
    simp [gbe14OwnChk,gbe14OwnNec,Tree.num]
  cases hp : gbe14OwnChk (gh14SearchOf S i) p with
  | none =>
    have hn : gbe14OwnChk (gh14SearchOf S i) (gbe14OwnNec kN p)=none := by
      rw [he,hp];rfl
    rw [gh14Chk.eq_def,hn]
    simp [gbe14OwnNec,Tree.num]
  | some v =>
    obtain ⟨φ,c⟩ := v
    rw [gh14Chk_old hp]
    by_cases hk : c≤gpwVal kN
    · have hn : gbe14OwnChk (gh14SearchOf S i) (gbe14OwnNec kN p)=
          some (gh14Q S i kN φ,(gbe14OwnNec kN p).size) := by
        rw [he,hp];simp [gbe14OwnNecC,hk,gh14Q]
      rw [gh14Chk_old hn]
      simp [gbe14OwnNecC,hk,gh14Q]
    · have hn : gbe14OwnChk (gh14SearchOf S i) (gbe14OwnNec kN p)=none := by
        rw [he,hp];simp [gbe14OwnNecC,hk]
      rw [gh14Chk.eq_def,hn]
      simp [gbe14OwnNec,Tree.num,gh14Chk_old hp,gbe14OwnNecC,hk]

theorem gh14Old_refl_none (S : Tree) (i j : Bool) (kN φ w : Tree) :
    gbe14OwnChk (gh14SearchOf S i) (gh14Refl j kN φ w)=none := by
  simp [gh14Refl,gh14CrossTag,gbe14OwnChk,gbsChk,gpwChk,Tree.num]

theorem gh14Old_incl_none (S : Tree) (i : Bool) (pl : Tree) :
    gbe14OwnChk (gh14SearchOf S i) (.fork gh14InclTag pl)=none := by
  rw [gbe14OwnChk.eq_def]
  simp only [gh14InclTag,Tree.fork.injEq,reduceCtorEq,false_and,and_false,ite_false]
  rw [gbsChk.eq_def]
  simp [gpwChk,Tree.num]

theorem gh14Chk_of_R {S t φ : Tree} {i : Bool} {c : Nat} (h : gh14R S i t φ c) :
    gh14Chk S i t=some (φ,c) := by
  induction h with
  | core h => exact gh14Chk_old (gbe14OwnChk_of_R h)
  | atomAx i => rw [gh14Chk.eq_def];rfl
  | mp hp hq ip iq => rw [gh14Chk_mp,ip,iq];simp [gpwMPC,gpwImp]
  | nec hp hk ih => rw [gh14Chk_nec,ih];simp [gbe14OwnNecC,hk,gh14Q]
  | quote hp hk ih =>
    rw [gh14Chk.eq_def]
    simp [gh14Quote,gbe14OwnChk,gbsChk,gpwChk,gh14Decode_index,ih,gbe14OwnNecC,hk,gh14Q]
  | refl hg =>
    simp only [gh14Refl,gh14CrossTag] at hg
    rw [gh14Chk.eq_def,gh14Old_refl_none]
    simp [gh14Refl,gh14CrossTag,gh14ReflC,gh14Decode_index,gbe14OwnReflC,hg,gh14Q]
  | incl hc =>
    rw [gh14Chk.eq_def,gh14Old_incl_none]
    simpa only [gh14InclTag,gh14CrossTag,Tree.num,Tree.fork.injEq,Tree.stem.injEq,
      reduceCtorEq,false_and,and_false,ite_false,ite_true] using hc

/-- Every accepted new certificate has a literal finite derivation. -/
theorem gh14R_of_chk (S : Tree) (i : Bool) (t φ : Tree) (c : Nat)
    (h : gh14Chk S i t=some (φ,c)) : gh14R S i t φ c := by
  have key : ∀ N, ∀ i t φ c, t.size≤N → gh14Chk S i t=some (φ,c) → gh14R S i t φ c := by
    intro N
    induction N using Nat.strongRecOn with
    | _ N ih =>
      intro i t φ c hbound h
      cases ho : gbe14OwnChk (gh14SearchOf S i) t with
      | some v =>
        rw [gh14Chk.eq_def,ho] at h
        cases h
        exact .core (gbe14OwnR_of_chk _ _ _ _ ho)
      | none =>
        rw [gh14Chk.eq_def,ho] at h
        simp only at h
        cases t with
        | leaf => cases h;exact .atomAx i
        | stem pl =>
          rcases hpl : pl with _ | _ | ⟨jN,_ | _ | ⟨kN,p⟩⟩
          all_goals try (simp only [hpl,reduceCtorEq] at h)
          all_goals try contradiction
          cases hj : gh14Decode jN with
          | none => simp [hj] at h
          | some j =>
            rw [hj] at h
            cases hp : gh14Chk S j p with
            | none => simp [hp,gbe14OwnNecC] at h
            | some v =>
              obtain ⟨ψ,d⟩ := v
              by_cases hk : d≤gpwVal kN
              · simp only [hp,gbe14OwnNecC,hk,ite_true,Option.some.injEq,Prod.mk.injEq] at h
                obtain ⟨rfl,rfl⟩ := h
                have hpR := ih p.size (by simp_all only [Tree.size];omega) j p _ _ (Nat.le_refl _) hp
                have hindex := gh14Decode_code hj
                simpa only [gh14Quote,gh14Q,hpl,← hindex] using (gh14R.quote (i := i) hpR hk)
              · simp [hp,gbe14OwnNecC,hk] at h
        | fork tag pl =>
          by_cases hm : tag=.fork .leaf .leaf
          · subst tag
            cases pl with
            | leaf => simp at h
            | stem u => simp at h
            | fork p q =>
              simp only [ite_true] at h
              obtain ⟨A,a,b,hp,hq,rfl⟩ := gpwMPC_inv h
              exact .mp (ih p.size (by simp_all only [Tree.size];omega) i p _ _ (Nat.le_refl _) hp) (ih q.size (by simp_all only [Tree.size];omega) i q _ _ (Nat.le_refl _) hq)
          · by_cases hn : tag=.fork .leaf (Tree.num 1)
            · subst tag
              cases pl with
              | leaf => simp [hm] at h
              | stem u => simp [hm] at h
              | fork kN p =>
                simp only [hm,ite_false,ite_true] at h
                cases hp : gh14Chk S i p with
                | none => simp [hp,gbe14OwnNecC] at h
                | some v =>
                  obtain ⟨ψ,d⟩ := v
                  by_cases hk : d≤gpwVal kN
                  · simp only [hp,gbe14OwnNecC,hk,ite_true,Option.some.injEq,Prod.mk.injEq] at h
                    obtain ⟨rfl,rfl⟩ := h
                    exact .nec (ih p.size (by simp_all only [Tree.size];omega) i p _ _ (Nat.le_refl _) hp) hk
                  · simp [hp,gbe14OwnNecC,hk] at h
            · by_cases hr : tag=gh14CrossTag
              · subst tag
                simp only [hm,hn,ite_false,ite_true] at h
                rcases pl with _ | _ | ⟨jN,_ | _ | ⟨kN,_ | _ | ⟨ψ,w⟩⟩⟩
                all_goals try (simp [gh14ReflC] at h)
                cases hj : gh14Decode jN with
                | none => simp [hj] at h
                | some j =>
                  have hindex := gh14Decode_code hj
                  rw [← hindex] at h ⊢
                  simp only [gh14Decode_index] at h
                  change (if gpwVal kN < (gh14Refl j kN ψ w).size then
                    some (gpwImp (gh14Q S j kN ψ) ψ,(gh14Refl j kN ψ w).size) else none)=some (φ,c) at h
                  by_cases hk : gpwVal kN < (gh14Refl j kN ψ w).size
                  · simp only [hk,ite_true,Option.some.injEq,Prod.mk.injEq] at h
                    obtain ⟨rfl,rfl⟩ := h
                    exact .refl hk
                  · simp only [hk,ite_false,reduceCtorEq] at h
              · by_cases hi : tag=gh14InclTag
                · subst tag
                  simp only [hm,hn,hr,ite_false,ite_true] at h
                  have hs : c=(.fork gh14InclTag pl : Tree).size := by
                    unfold gh14InclC at h
                    split at h <;> first
                      | contradiction
                      | (split at h <;> first
                        | contradiction
                        | (split at h <;> simp_all))
                  subst c
                  exact .incl h
                · simp [hm,hn,hr,hi] at h
  exact key t.size i t φ c (Nat.le_refl _) h

theorem gh14Chk_iff {S t φ : Tree} {i : Bool} {c : Nat} :
    gh14Chk S i t=some (φ,c) ↔ gh14R S i t φ c :=
  ⟨gh14R_of_chk S i t φ c,gh14Chk_of_R⟩

theorem gh14Leaf_of_size_one (t : Tree) (h : t.size≤1) : t=.leaf := by
  cases t with
  | leaf => rfl
  | stem u => have hu := gsc14Size_pos u;simp only [Tree.size] at h;omega
  | fork a b => have ha := gsc14Size_pos a;have hb := gsc14Size_pos b;simp only [Tree.size] at h;omega

/-- The low-budget theorem sets really differ, despite sharing many modal rules. -/
theorem gh14Private_separation (S : Tree) :
    gh14Prv S false 1 (gh14Atom 0) ∧ ¬ gh14Prv S true 1 (gh14Atom 0) ∧
    gh14Prv S true 1 (gh14Atom 1) ∧ ¬ gh14Prv S false 1 (gh14Atom 1) := by
  have key : ∀ i n, gh14Prv S i 1 (gh14Atom n) → n=(if i then 1 else 0) := by
    rintro i n ⟨t,c,ht,hc⟩
    have hs := gh14R_size ht
    have he := gh14Leaf_of_size_one t (by omega)
    subst t
    have hh := gh14Chk_of_R ht
    rw [gh14Chk.eq_def] at hh
    change some (gh14Private i,1)=some (gh14Atom n,c) at hh
    have hf := (Prod.mk.inj (Option.some.inj hh)).1
    exact (gh14Atom_inj hf).symm
  refine ⟨⟨.leaf,1,.atomAx false,Nat.le_refl _⟩,?_,⟨.leaf,1,.atomAx true,Nat.le_refl _⟩,?_⟩
  · intro h;have he := key true 0 h;cases he
  · intro h;have he := key false 1 h;cases he

end Gat
end TreeCalculus

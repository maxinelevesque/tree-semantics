/-
# Simultaneous guarded soundness and explicit one-way inclusion

**`gh14Sound_of_search`** proves soundness of both indexed schemes by one
strong induction on complete certificate size. Every own or foreign
reflection retrieves a certificate at strictly smaller grade. No whole
scheme's soundness is an input. **`gh14Incl_sound`** validates the cheap
internal inclusion production by actually constructing its foreign quote,
padded reflection and modus-ponens certificate, at the checked target grade.

Not proved here. Search adequacy and totality remain explicit interfaces in
this module; the subsequent compiled finite-code fixed point discharges
them. Stored proof grade is distinct from runtime.
-/
import TreeCalculus.GatCrossConcreteCheck

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Reader-independent meaning of the literal indexed evaluation-shaped box. -/
theorem gh14Q_true_of_search (S R : Tree)
    (hS : ∀ i kN φ, Tree.Eval (gh14SearchOf S i) (.fork kN φ) Tree.tt ↔
      gh14Prv S i (gpwVal kN) φ) (i : Bool) (kN φ : Tree) :
    gpwTrue R (gh14Q S i kN φ) ↔ gh14Prv S i (gpwVal kN) φ := by
  change (∃ n, Tree.ap n (gh14SearchOf S i) (.fork kN φ)=some Tree.tt) ↔ _
  rw [← Tree.eval_iff_ap,hS]

/-- The transformer also accepts the source's literal, possibly noncanonical numeral. -/
def gh14TransferNP (j : Bool) (kN φ p : Tree) : Tree :=
  gbsPMP (gh14Refl j kN φ (Tree.num (gpwVal kN))) (gh14Quote j kN p)

theorem gh14TransferNP_checked {S p φ kN : Tree} {i j : Bool} {c : Nat}
    (hp : gh14R S j p φ c) (hk : c≤gpwVal kN) :
    gh14R S i (gh14TransferNP j kN φ p) φ (gh14TransferNP j kN φ p).size := by
  have hg : gpwVal kN < (gh14Refl j kN φ (Tree.num (gpwVal kN))).size := by
    simp only [gh14Refl,gh14CrossTag,Tree.size,gpwNum_size]
    omega
  have h := gh14R.mp (gh14R.refl (i := i) hg) (gh14R.quote (i := i) hp hk)
  have hs := gh14R_size h
  rw [hs] at h
  exact h

theorem gh14TransferNP_size {S p φ kN : Tree} {j : Bool} {c : Nat}
    (hp : gh14R S j p φ c) (hk : c≤gpwVal kN) :
    (gh14TransferNP j kN φ p).size ≤ 2*gpwVal kN+2*kN.size+φ.size+30 := by
  have hs := gh14R_size hp
  have hi := gh14Index_size j
  simp only [gh14TransferNP,gbsPMP,gh14Refl,gh14CrossTag,gh14Quote,Tree.size,gpwNum_size]
  omega

/-- Internal inclusion is backed by an actual foreign-proof transformer. -/
theorem gh14Incl_sound (S : Tree)
    (hS : ∀ i kN φ, Tree.Eval (gh14SearchOf S i) (.fork kN φ) Tree.tt ↔
      gh14Prv S i (gpwVal kN) φ) (i : Bool) (t pl φ : Tree)
    (h : gh14InclC S i t pl=some (φ,t.size)) : gpwTrue gpbAx φ := by
  rcases pl with _ | _ | ⟨jN,_ | _ | ⟨a,_ | _ | ⟨b,ψ⟩⟩⟩
  all_goals try (simp [gh14InclC] at h)
  cases hj : gh14Decode jN with
  | none => simp [hj] at h
  | some j =>
    by_cases hg : 2*gpwVal a+2*a.size+ψ.size+30≤gpwVal b
    · simp only [hj,hg,ite_true,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      intro hb
      obtain ⟨p,c,hp,hc⟩ := (gh14Q_true_of_search S gpbAx hS j a ψ).1 hb
      apply (gh14Q_true_of_search S gpbAx hS i b ψ).2
      exact ⟨_,_,gh14TransferNP_checked hp hc,
        Nat.le_trans (gh14TransferNP_size hp hc) hg⟩
    · simp [hj,hg] at h

/-- Inherited modal-law syntax is valid for the full new indexed proof relation. -/
theorem gh14Law_sound (S : Tree)
    (hS : ∀ i kN φ, Tree.Eval (gh14SearchOf S i) (.fork kN φ) Tree.tt ↔
      gh14Prv S i (gpwVal kN) φ) (i : Bool) (t pl φ : Tree)
    (h : gbe14OwnLawC (gh14SearchOf S i) t pl=some (φ,t.size)) : gpwTrue gpbAx φ := by
  have hQ := gh14Q_true_of_search S gpbAx hS i
  unfold gbe14OwnLawC at h
  split at h
  · rename_i a b ψ
    split at h
    · rename_i hab
      cases h
      intro hp
      exact (hQ _ _).2 (gh14Prv_mono hab ((hQ _ _).1 hp))
    · contradiction
  · rename_i a b c ψ χ
    split at h
    · rename_i hab
      cases h
      intro hp hq
      exact (hQ _ _).2 (gh14Prv_mono hab
        (gh14MP ((hQ _ _).1 hp) ((hQ _ _).1 hq)))
    · contradiction
  · rename_i a e ψ
    split at h
    · rename_i hae
      cases h
      intro hp
      obtain ⟨p,c,hp,hc⟩ := (hQ _ _).1 hp
      apply (hQ _ _).2
      refine ⟨_,_,.nec hp hc,?_⟩
      have hs := gh14R_size hp
      simp only [gbe14OwnNec,Tree.size,Tree.num]
      omega
    · contradiction
  · contradiction

/-- Soundness simultaneously covers both indices and all foreign reflection. -/
theorem gh14Sound_of_search (S : Tree)
    (hS : ∀ i kN φ, Tree.Eval (gh14SearchOf S i) (.fork kN φ) Tree.tt ↔
      gh14Prv S i (gpwVal kN) φ)
    (hT : ∀ i q, Tree.Eval (gh14SearchOf S i) q Tree.tt ∨
      Tree.Eval (gh14SearchOf S i) q Tree.ff)
    {i : Bool} {k : Nat} {φ : Tree} (hp : gh14Prv S i k φ) : gpwTrue gpbAx φ := by
  have key : ∀ N, ∀ {i t ψ c}, gh14R S i t ψ c → c≤N → gpwTrue gpbAx ψ := by
    intro N
    induction N using Nat.strongRecOn with
    | _ N ih =>
      intro i t ψ c h hc
      cases h with
      | core h =>
        cases h with
        | frozen h => exact gbsR_sound h
        | mp h1 h2 =>
          exact (ih _ (by omega) (gh14R.core h1) (Nat.le_refl _))
            (ih _ (by omega) (gh14R.core h2) (Nat.le_refl _))
        | nec h hk =>
          exact (gh14Q_true_of_search S gpbAx hS _ _ _).2 ⟨_,_,.core h,hk⟩
        | refl hg =>
          intro hb
          obtain ⟨q,d,hq,hd⟩ := (gh14Q_true_of_search S gpbAx hS _ _ _).1 hb
          exact ih _ (by omega) hq hd
        | law h => exact gh14Law_sound S hS _ _ _ _ h
        | bc h => exact gbe14OwnBc_sound _ _ _ _ h
        | r3 h => exact gbe14OwnR3_sound _ (hT _) _ _ _ h
      | atomAx i => exact gh14Atom_true gpbAx _
      | mp h1 h2 =>
        exact (ih _ (by omega) h1 (Nat.le_refl _)) (ih _ (by omega) h2 (Nat.le_refl _))
      | nec h hk => exact (gh14Q_true_of_search S gpbAx hS _ _ _).2 ⟨_,_,h,hk⟩
      | quote h hk => exact (gh14Q_true_of_search S gpbAx hS _ _ _).2 ⟨_,_,h,hk⟩
      | refl hg =>
        intro hb
        obtain ⟨q,d,hq,hd⟩ := (gh14Q_true_of_search S gpbAx hS _ _ _).1 hb
        exact ih _ (by omega) hq hd
      | incl h => exact gh14Incl_sound S hS _ _ _ _ h
  obtain ⟨t,c,h,hc⟩ := hp
  exact key c h (Nat.le_refl _)

end Gat
end TreeCalculus

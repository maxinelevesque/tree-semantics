/-
# Exact rejection grammar for the paid fixed-benchmark bit wrapper

Every successful family has the real whole-pipeline execution. Elementary
determinism rules out a second rejecting path on that same input. Conversely
the actual all-raw terminal path either rejects or exhibits the exact family
grammar. Thus rejection is EXACTLY nonmembership in that benchmark grammar,
including bit-tag, prefix-tree and numeral-shape failures.

This is the explicitly restricted benchmark WRAPPER, not a restriction of the
generic evaluator. Not proved here: packed-byte/host runtime, or language-wide resource extraction.
-/
import TreeCalculus.ReflHeapPushBinaryPeak

namespace TreeCalculus
namespace Tree

def rhpBinaryRejected : rhpBinaryCfg → Prop
  | .failed => True
  | .execute .failed => True
  | _ => False

def rhpBinaryFamilyMember (bs : List Bool) : Prop :=
  ∃ j s, bs = rhpBinaryFamilyInput j s

theorem rhpBinaryStep_deterministic {c d e : rhpBinaryCfg} {a b : Nat}
    (h : rhpBinaryStep c a d) (g : rhpBinaryStep c b e) : a = b ∧ d = e := by
  exact Prod.mk.inj (Option.some.inj ((rhpBinaryStep_next h).symm.trans (rhpBinaryStep_next g)))

theorem rhpBinaryExec_halt_unique {c d e : rhpBinaryCfg} {s t a b : Nat}
    (h : rhpBinaryExec c s a d) (g : rhpBinaryExec c t b e)
    (hd : rhpBinaryNext d = none) (he : rhpBinaryNext e = none) :
    d = e ∧ s = t ∧ a = b := by
  have main : ∀ {c d : rhpBinaryCfg} {s a : Nat}, rhpBinaryExec c s a d →
      ∀ {e : rhpBinaryCfg} {t b : Nat}, rhpBinaryExec c t b e →
        rhpBinaryNext d = none → rhpBinaryNext e = none → d = e ∧ s = t ∧ a = b := by
    intro c d s a h
    induction h with
    | refl c =>
      intro e t b g hd he
      cases g with
      | refl => exact ⟨rfl, rfl, rfl⟩
      | cons hs ht =>
        have hn := rhpBinaryStep_next hs
        rw [hd] at hn
        cases hn
    | cons hs ht ih =>
      intro e t b g hd he
      cases g with
      | refl =>
        have hn := rhpBinaryStep_next hs
        rw [he] at hn
        cases hn
      | cons hs' ht' =>
        obtain ⟨rfl, rfl⟩ := rhpBinaryStep_deterministic hs hs'
        obtain ⟨hend, hsteps, halloc⟩ := ih ht' hd he
        exact ⟨hend, by omega, by omega⟩
  exact main h g hd he

theorem rhpBinaryRejected_next_none {c : rhpBinaryCfg} (h : rhpBinaryRejected c) :
    rhpBinaryNext c = none := by
  cases c with
  | decode q code boot => cases h
  | failed => rfl
  | execute q =>
    cases q with
    | readCode q arg boot => cases h
    | readArg q code boot => cases h
    | fuel q code arg => cases h
    | execute q => cases h
    | done D out H capacity root => cases h
    | failed => rfl

theorem rhpBinaryOutcome_reject_or_member {bs : List Bool} {c : rhpBinaryCfg}
    (h : rhpBinaryOutcome bs c) : rhpBinaryRejected c ∨ rhpBinaryFamilyMember bs := by
  cases c with
  | decode q code boot => cases h
  | failed => exact Or.inl True.intro
  | execute q =>
    obtain ⟨xs, hbits, hout⟩ := h
    cases q with
    | readCode q arg boot => cases hout
    | readArg q code boot => cases hout
    | fuel q code arg => cases hout
    | execute q => cases hout
    | failed => exact Or.inl True.intro
    | done D out H capacity root =>
      obtain ⟨j, s, n, r, T, N, hxs, _⟩ := hout
      exact Or.inr ⟨j, s, hbits.trans (congrArg rhpSourceTokensBits hxs)⟩

/-- Exact raw-input rejection by the real paid wrapper. Valid benchmark
inputs are never silently replaced by safe rejection in the total theorem. -/
theorem rhpBinary_reject_iff (bs : List Bool) :
    (∃ c steps allocated, rhpBinaryExec (rhpBinaryStart bs) steps allocated c ∧ rhpBinaryRejected c) ↔
      ¬ rhpBinaryFamilyMember bs := by
  constructor
  · rintro ⟨c, steps, allocated, hp, hreject⟩ ⟨j, s, rfl⟩
    obtain ⟨n, r, out, T, N, t, a, es, hpipe, he, hm, hv, hwire, hlen,
      hs, hrun, ht, ha, hn, hsum, hvalid, hpeak, hdecoded, hord, hsize⟩ := rhpBinary_family_success j s
    have hdone : rhpBinaryNext (.execute (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
        (rhpUnaryOf T.store.length) (rhpUnaryOf r))) = none := rfl
    obtain ⟨hc, _, _⟩ := rhpBinaryExec_halt_unique hp hs (rhpBinaryRejected_next_none hreject) hdone
    rw [hc] at hreject
    exact hreject
  · intro hnot
    obtain ⟨c, steps, allocated, es, hp, hrun, hout, ht, ha, hn, hsum, hv, hpeak⟩ := rhpBinary_raw_total bs
    rcases rhpBinaryOutcome_reject_or_member hout with hreject | hmember
    · exact ⟨c, steps, allocated, hp, hreject⟩
    · exact False.elim (hnot hmember)

end Tree
end TreeCalculus

/-
# Original stored provenance of demand-normalized proofs

K/S computation can remove or repeat original stored leaves. It cannot
invent a new opaque proof leaf. The resulting native proof is therefore
an MP rebuild over the very same original source, with multiplicity.

Not proved here. Finite original support does not bound repeated uses.
No affordable premise extraction, modal law or diagonal claim. NEW c2
source only, unbuilt and unreviewed; all earlier modules are unchanged.
-/
import TreeCalculus.GatBarePushDemand

namespace TreeCalculus
namespace Gat

theorem gbpRebuild_mp_inv {t p q B : Tree}
    (h : gbpRebuild t (gpwPMP p q) B) :
    ∃ A, gbpRebuild t p (gpwImp A B) ∧ gbpRebuild t q A := by
  cases h with
  | source ha hp =>
    generalize hgrade : (gpwPMP p q).size = c at hp
    cases hp with
    | mp hf hq =>
      exact ⟨_, .source (gbpAt_trans (.left (.refl _)) ha) (gbpClosed_R_size hf),
        .source (gbpAt_trans (.right (.refl _)) ha) (gbpClosed_R_size hq)⟩
  | mp hp hq => exact ⟨_, hp, hq⟩

/-- The normalized proof has original source provenance as well as its
own native acceptance. Duplication creates two rebuild branches. -/
theorem gbpDemandStep_rebuild {p q : Tree} {a b : Nat}
    (h : gbpDemandStep p q a b) :
    ∀ {t s : Tree}, gbpRebuild t p s → gbpRebuild t q s := by
  induction h with
  | k A B p q =>
    intro t s hc
    obtain ⟨D, hf, hq⟩ := gbpRebuild_mp_inv hc
    obtain ⟨E, hk, hp⟩ := gbpRebuild_mp_inv hf
    have hK := gbpRebuild_native hk
    generalize hgrade : (gpwPK A B).size = c at hK
    cases hK
    exact hp
  | s A B C p q r =>
    intro t s hc
    obtain ⟨D, hf, hr⟩ := gbpRebuild_mp_inv hc
    obtain ⟨E, hg, hq⟩ := gbpRebuild_mp_inv hf
    obtain ⟨F, hs, hp⟩ := gbpRebuild_mp_inv hg
    have hS := gbpRebuild_native hs
    generalize hgrade : (gpwPS A B C).size = c at hS
    cases hS
    exact .mp (.mp hp hr) (.mp hq hr)
  | left h r ih =>
    intro t s hc
    obtain ⟨A, hp, hr⟩ := gbpRebuild_mp_inv hc
    exact .mp (ih hp) hr
  | right r h ih =>
    intro t s hc
    obtain ⟨A, hr, hp⟩ := gbpRebuild_mp_inv hc
    exact .mp hr (ih hp)

theorem gbpDemandSteps_rebuild {p q : Tree} {a b : Nat}
    (h : gbpDemandSteps p q a b) :
    ∀ {t s : Tree}, gbpRebuild t p s → gbpRebuild t q s := by
  induction h with
  | refl => intro t s hc; exact hc
  | one h => exact gbpDemandStep_rebuild h
  | trans h1 h2 ih1 ih2 => intro t s hc; exact ih2 (ih1 hc)

/-- An actual opaque node of a reconstructed proof was already present
on an MP checker path of the original source. -/
theorem gbpRebuild_opaque_at {t p s l : Tree} (h : gbpRebuild t p s)
    (hl : gbpAt l p) (ho : gbpDemandOpaque l) : gbpAt l t := by
  revert hl ho
  induction h with
  | source ha hp => intro hl ho; exact gbpAt_trans hl ha
  | mp hp hq ihp ihq =>
    intro hl ho
    cases hl with
    | refl => cases ho
    | left hh => exact ihp hh ho
    | right hh => exact ihq hh ho

theorem gbpDemandNF_mp_inv {p q : Tree} (h : gbpDemandNF (gpwPMP p q)) :
    gbpDemandNF p ∧ gbpDemandNF q := by
  cases h with
  | neutral hn =>
    cases hn with
    | atom ho => cases ho
    | app hp hq => exact ⟨.neutral hp, hq⟩
  | k1 A B hp => exact ⟨.k0 A B, hp⟩
  | s1 A B C hp => exact ⟨.s0 A B C, hp⟩
  | s2 A B C hp hq => exact ⟨.s1 A B C hp, hq⟩

theorem gbpDemandNF_at {p q : Tree} (h : gbpAt p q) :
    gbpDemandNF q → gbpDemandNF p := by
  induction h with
  | refl => intro hn; exact hn
  | left h ih => intro hn; exact ih (gbpDemandNF_mp_inv hn).1
  | right h ih => intro hn; exact ih (gbpDemandNF_mp_inv hn).2

/-- Source-aware normalization: a quantitative dependency object exists
for every original certificate, without an a priori duplication bound. -/
theorem gbpChecked_demand_rebuild {t s : Tree} {c : Nat}
    (h : gpwChk gpbAx .leaf t = some (s, c)) :
    ∃ n copied discarded,
      gbpDemandSteps t n copied discarded ∧ gbpDemandNF n ∧
      gbpRebuild t n s ∧ gpwChk gpbAx .leaf n = some (s, n.size) ∧
      n.size + 5 + discarded = c + 5 + copied := by
  obtain ⟨n, a, b, htn, hn, hc, hm⟩ := gbpChecked_demand_normalize h
  have hs : gbpRebuild t t s := .source (.refl _) (gbpClosed_R_size (gpwChk_iff.1 h))
  exact ⟨n, a, b, htn, hn, gbpDemandSteps_rebuild htn hs, hc, hm⟩

end Gat
end TreeCalculus

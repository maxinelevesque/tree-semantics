/-
# Relevant MP computation with paid duplication

This is K/S normalization of the original checked proof code, through MP
edges only. Necessitation and seals remain opaque original constructors.
K actually discards its unused argument; S physically copies its last
argument. A finite reduction has the exact balance

  result.size + 5 + discarded = source.size + 5 + copied.

Normalization is proved by formula-indexed computability for every
original checker constructor. It is not assumed, and no uniform bound on
the copied mass is asserted. An open template's nominal grade is separate
from this physical code mass. Later modules use the resulting demand tree
to identify supplied premises, rather than every checked hypothesis.

Not proved here. No size-preserving normalization, affordable unboxing,
joint Ak/Bk exclusion or original diagonal result. This is NEW source-only
c2 research, unbuilt and unreviewed. All c1/queued sources stay frozen.
-/
import TreeCalculus.GatBarePushPaid

namespace TreeCalculus
namespace Gat

/-- Original constructors whose computation is opaque to propositional
MP demand. In particular a seal body is not silently substituted. -/
inductive gbpDemandOpaque : Tree → Prop where
  | run (u f x : Tree) : gbpDemandOpaque (gpwPRun u f x)
  | nec (kN p : Tree) : gbpDemandOpaque (gpwPNec kN p)
  | bc (kN n f x m g y : Tree) : gbpDemandOpaque (gpwPBc kN n f x m g y)
  | seal (hs kN T : Tree) : gbpDemandOpaque (gpwPSeal hs kN T)
  | hyp (i : Tree) : gbpDemandOpaque (gpwPHyp i)
  | ax (u Y : Tree) : gbpDemandOpaque (gpwPAx u Y)

/-- A backwards demand step, with explicit copied and discarded physical
mass. These are the original proof trees, not a graph-cost substitution. -/
inductive gbpDemandStep : Tree → Tree → Nat → Nat → Prop where
  | k (A B p q : Tree) :
      gbpDemandStep (gpwPMP (gpwPMP (gpwPK A B) p) q) p
        0 ((gpwPK A B).size + 5 + (q.size + 5))
  | s (A B C p q r : Tree) :
      gbpDemandStep (gpwPMP (gpwPMP (gpwPMP (gpwPS A B C) p) q) r)
        (gpwPMP (gpwPMP p r) (gpwPMP q r))
        (r.size + 5) ((gpwPS A B C).size + 5)
  | left {p q : Tree} {copied discarded : Nat} :
      gbpDemandStep p q copied discarded → (r : Tree) →
      gbpDemandStep (gpwPMP p r) (gpwPMP q r) copied discarded
  | right {p q : Tree} {copied discarded : Nat} :
      (r : Tree) → gbpDemandStep p q copied discarded →
      gbpDemandStep (gpwPMP r p) (gpwPMP r q) copied discarded

inductive gbpDemandSteps : Tree → Tree → Nat → Nat → Prop where
  | refl (p : Tree) : gbpDemandSteps p p 0 0
  | one {p q : Tree} {copied discarded : Nat} :
      gbpDemandStep p q copied discarded → gbpDemandSteps p q copied discarded
  | trans {p q r : Tree} {a b c d : Nat} :
      gbpDemandSteps p q a b → gbpDemandSteps q r c d →
      gbpDemandSteps p r (a + c) (b + d)

theorem gbpDemandSteps_left {p q : Tree} {a b : Nat}
    (h : gbpDemandSteps p q a b) (r : Tree) :
    gbpDemandSteps (gpwPMP p r) (gpwPMP q r) a b := by
  induction h with
  | refl p => exact .refl _
  | one h => exact .one (.left h r)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem gbpDemandSteps_right (r : Tree) {p q : Tree} {a b : Nat}
    (h : gbpDemandSteps p q a b) :
    gbpDemandSteps (gpwPMP r p) (gpwPMP r q) a b := by
  induction h with
  | refl p => exact .refl _
  | one h => exact .one (.right r h)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem gbpDemandStep_mass {p q : Tree} {a b : Nat}
    (h : gbpDemandStep p q a b) : q.size + 5 + b = p.size + 5 + a := by
  induction h with
  | k => simp only [gbpPMP_size]; omega
  | s => simp only [gbpPMP_size]; omega
  | left h r ih => simp only [gbpPMP_size]; omega
  | right r h ih => simp only [gbpPMP_size]; omega

theorem gbpDemandSteps_mass {p q : Tree} {a b : Nat}
    (h : gbpDemandSteps p q a b) : q.size + 5 + b = p.size + 5 + a := by
  induction h with
  | refl => omega
  | one h => exact gbpDemandStep_mass h
  | trans _ _ ih1 ih2 => omega

/-- Every reduction preserves the formula in the literal original checker.
The new nominal grade is its actual checked grade, not an assumed bound. -/
theorem gbpDemandStep_native {p q : Tree} {a b : Nat}
    (h : gbpDemandStep p q a b) :
    ∀ {ctx s : Tree} {c : Nat}, GpwChkR gpbAx ctx p s c →
      ∃ d, GpwChkR gpbAx ctx q s d := by
  induction h with
  | k A B p q =>
    intro ctx s c hc
    cases hc with
    | mp hf hq =>
      cases hf with
      | mp hk hp =>
        cases hk
        exact ⟨_, hp⟩
  | s A B C p q r =>
    intro ctx s c hc
    cases hc with
    | mp hf hr =>
      cases hf with
      | mp hg hq =>
        cases hg with
        | mp hs hp =>
          cases hs
          exact ⟨_, .mp (.mp hp hr) (.mp hq hr)⟩
  | left h r ih =>
    intro ctx s c hc
    cases hc with
    | mp hp hr =>
      obtain ⟨d, hd⟩ := ih hp
      exact ⟨_, .mp hd hr⟩
  | right r h ih =>
    intro ctx s c hc
    cases hc with
    | mp hr hp =>
      obtain ⟨d, hd⟩ := ih hp
      exact ⟨_, .mp hr hd⟩

theorem gbpDemandSteps_native {p q : Tree} {a b : Nat}
    (h : gbpDemandSteps p q a b) :
    ∀ {ctx s : Tree} {c : Nat}, GpwChkR gpbAx ctx p s c →
      ∃ d, GpwChkR gpbAx ctx q s d := by
  induction h with
  | refl => intro ctx s c hc; exact ⟨c, hc⟩
  | one h => exact gbpDemandStep_native h
  | trans h1 h2 ih1 ih2 =>
    intro ctx s c hc
    obtain ⟨d, hd⟩ := ih1 hc
    exact ih2 hd

mutual
  /-- All MP arguments are themselves normalized. The opaque constructors
  are leaves of this computation, even when they contain checked code. -/
  inductive gbpDemandNF : Tree → Prop where
    | neutral {p : Tree} : gbpDemandNeutralNF p → gbpDemandNF p
    | k0 (A B : Tree) : gbpDemandNF (gpwPK A B)
    | k1 (A B : Tree) {p : Tree} : gbpDemandNF p →
        gbpDemandNF (gpwPMP (gpwPK A B) p)
    | s0 (A B C : Tree) : gbpDemandNF (gpwPS A B C)
    | s1 (A B C : Tree) {p : Tree} : gbpDemandNF p →
        gbpDemandNF (gpwPMP (gpwPS A B C) p)
    | s2 (A B C : Tree) {p q : Tree} : gbpDemandNF p → gbpDemandNF q →
        gbpDemandNF (gpwPMP (gpwPMP (gpwPS A B C) p) q)

  inductive gbpDemandNeutralNF : Tree → Prop where
    | atom {p : Tree} : gbpDemandOpaque p → gbpDemandNeutralNF p
    | app {p q : Tree} : gbpDemandNeutralNF p → gbpDemandNF q →
        gbpDemandNeutralNF (gpwPMP p q)
end

def gbpDemandTerminates (p : Tree) : Prop :=
  ∃ n copied discarded, gbpDemandSteps p n copied discarded ∧ gbpDemandNF n

theorem gbpDemandTerminates_of_nf {p : Tree} (h : gbpDemandNF p) :
    gbpDemandTerminates p := ⟨p, 0, 0, .refl p, h⟩

theorem gbpDemandTerminates_back {p q : Tree} {a b : Nat}
    (h : gbpDemandSteps p q a b) (hq : gbpDemandTerminates q) :
    gbpDemandTerminates p := by
  obtain ⟨n, c, d, hn, hnf⟩ := hq
  exact ⟨n, a + c, b + d, .trans h hn, hnf⟩

/-- Formula-indexed computability proves normalization; it supplies no
grade inequality. It uses only the implication shape of original formulas. -/
def gbpDemandComputable (s p : Tree) : Prop :=
  gbpDemandTerminates p ∧ match s with
  | .fork .leaf (.fork A B) =>
      ∀ q, gbpDemandComputable A q → gbpDemandComputable B (gpwPMP p q)
  | _ => True

theorem gbpDemandComputable_terminates {s p : Tree} (h : gbpDemandComputable s p) :
    gbpDemandTerminates p := by
  rw [gbpDemandComputable.eq_def] at h
  exact h.1

theorem gbpDemandComputable_back : ∀ (s p q : Tree) (a b : Nat),
    gbpDemandSteps p q a b → gbpDemandComputable s q → gbpDemandComputable s p
  | .fork .leaf (.fork A B), p, q, a, b, h, hq => by
    refine ⟨gbpDemandTerminates_back h hq.1, ?_⟩
    intro r hr
    exact gbpDemandComputable_back B _ _ a b (gbpDemandSteps_left h r) (hq.2 r hr)
  | .leaf, _, _, _, _, h, hq => ⟨gbpDemandTerminates_back h hq.1, True.intro⟩
  | .stem _, _, _, _, _, h, hq => ⟨gbpDemandTerminates_back h hq.1, True.intro⟩
  | .fork (.stem _) _, _, _, _, _, h, hq =>
      ⟨gbpDemandTerminates_back h hq.1, True.intro⟩
  | .fork (.fork _ _) _, _, _, _, _, h, hq =>
      ⟨gbpDemandTerminates_back h hq.1, True.intro⟩
  | .fork .leaf .leaf, _, _, _, _, h, hq => ⟨gbpDemandTerminates_back h hq.1, True.intro⟩
  | .fork .leaf (.stem _), _, _, _, _, h, hq =>
      ⟨gbpDemandTerminates_back h hq.1, True.intro⟩

theorem gbpDemandComputable_neutral : ∀ (s p : Tree),
    gbpDemandNeutralNF p → gbpDemandComputable s p
  | .fork .leaf (.fork A B), p, hp => by
    refine ⟨gbpDemandTerminates_of_nf (.neutral hp), ?_⟩
    intro q hq
    obtain ⟨n, a, b, hqn, hn⟩ := gbpDemandComputable_terminates hq
    exact gbpDemandComputable_back B _ _ a b (gbpDemandSteps_right p hqn)
      (gbpDemandComputable_neutral B _ (.app hp hn))
  | .leaf, _, hp => ⟨gbpDemandTerminates_of_nf (.neutral hp), True.intro⟩
  | .stem _, _, hp => ⟨gbpDemandTerminates_of_nf (.neutral hp), True.intro⟩
  | .fork (.stem _) _, _, hp => ⟨gbpDemandTerminates_of_nf (.neutral hp), True.intro⟩
  | .fork (.fork _ _) _, _, hp => ⟨gbpDemandTerminates_of_nf (.neutral hp), True.intro⟩
  | .fork .leaf .leaf, _, hp => ⟨gbpDemandTerminates_of_nf (.neutral hp), True.intro⟩
  | .fork .leaf (.stem _), _, hp => ⟨gbpDemandTerminates_of_nf (.neutral hp), True.intro⟩

theorem gbpDemandComputable_k (A B : Tree) :
    gbpDemandComputable (gpwImp A (gpwImp B A)) (gpwPK A B) := by
  refine ⟨gbpDemandTerminates_of_nf (.k0 A B), ?_⟩
  intro p hp
  refine ⟨?_, ?_⟩
  · obtain ⟨n, a, b, hn, hnf⟩ := gbpDemandComputable_terminates hp
    exact ⟨_, a, b, gbpDemandSteps_right (gpwPK A B) hn, .k1 A B hnf⟩
  · intro q hq
    exact gbpDemandComputable_back A _ _ _ _ (.one (.k A B p q)) hp

theorem gbpDemandComputable_s (A B C : Tree) :
    gbpDemandComputable (gpwSAx A B C) (gpwPS A B C) := by
  refine ⟨gbpDemandTerminates_of_nf (.s0 A B C), ?_⟩
  intro p hp
  refine ⟨?_, ?_⟩
  · obtain ⟨n, a, b, hn, hnf⟩ := hp.1
    exact ⟨_, a, b, gbpDemandSteps_right (gpwPS A B C) hn, .s1 A B C hnf⟩
  · intro q hq
    refine ⟨?_, ?_⟩
    · obtain ⟨pn, a, b, hpn, hpf⟩ := hp.1
      obtain ⟨qn, c, d, hqn, hqf⟩ := hq.1
      exact ⟨_, a + c, b + d,
        .trans (gbpDemandSteps_left (gbpDemandSteps_right (gpwPS A B C) hpn) q)
          (gbpDemandSteps_right (gpwPMP (gpwPS A B C) pn) hqn),
        .s2 A B C hpf hqf⟩
    · intro r hr
      exact gbpDemandComputable_back C _ _ _ _ (.one (.s A B C p q r))
        ((hp.2 r hr).2 (gpwPMP q r) (hq.2 r hr))

/-- The full accepted constructor set, with arbitrary MP intermediates.
Hypotheses are opaque neutral constants for this normalization theorem;
this does not treat them as closed proofs or change their nominal grades. -/
theorem gbpDemandComputable_sound {ctx t s : Tree} {c : Nat}
    (h : GpwChkR gpbAx ctx t s c) : gbpDemandComputable s t := by
  induction h with
  | k ctx A B => exact gbpDemandComputable_k A B
  | s ctx A B C => exact gbpDemandComputable_s A B C
  | mp hp hq ihp ihq => exact ihp.2 _ ihq
  | run hv => exact gbpDemandComputable_neutral _ _ (.atom (.run _ _ _))
  | nec hp hc ih => exact gbpDemandComputable_neutral _ _ (.atom (.nec _ _))
  | bc h1 h2 => exact gbpDemandComputable_neutral _ _ (.atom (.bc _ _ _ _ _ _ _))
  | tmpl hT hc ih => exact gbpDemandComputable_neutral _ _ (.atom (.seal _ _ _))
  | hyp hi => exact gbpDemandComputable_neutral _ _ (.atom (.hyp _))
  | ax hv => exact gbpDemandComputable_neutral _ _ (.atom (.ax _ _))

/-- Original native certificate normalization with an exact, dynamically
paid multiplicity balance. Nothing bounds `copied` by the source size. -/
theorem gbpChecked_demand_normalize {t s : Tree} {c : Nat}
    (h : gpwChk gpbAx .leaf t = some (s, c)) :
    ∃ n copied discarded,
      gbpDemandSteps t n copied discarded ∧ gbpDemandNF n ∧
      gpwChk gpbAx .leaf n = some (s, n.size) ∧
      n.size + 5 + discarded = c + 5 + copied := by
  have ht := gpwChk_iff.1 h
  obtain ⟨n, a, b, htn, hn⟩ := gbpDemandComputable_terminates (gbpDemandComputable_sound ht)
  obtain ⟨d, hd⟩ := gbpDemandSteps_native htn ht
  have he := gpwR_size ht rfl
  exact ⟨n, a, b, htn, hn, gbpClosed_checked hd, by
    have hm := gbpDemandSteps_mass htn
    omega⟩

end Gat
end TreeCalculus

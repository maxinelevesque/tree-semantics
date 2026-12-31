/-
# Head demand leaves supplied arguments intact

Only head K/S steps and their left application contexts are evaluated.
Opaque native heads keep their arguments unchanged. This avoids charging
normalization inside an R1/R3 premise which is already a native proof.
Formula computability proves head termination for the full original
constructor set; quotation, templates and box meaning are unchanged.

Not proved here. Head demand may still copy a large supplied argument.
No uniform copied-mass bound or original diagonal theorem. NEW c2 source
only, unbuilt and unreviewed, separate from every frozen checkpoint.
-/
import TreeCalculus.GatBarePushRelevant

namespace TreeCalculus
namespace Gat

inductive gbpHeadStep : Tree → Tree → Nat → Nat → Prop where
  | k (A B p q : Tree) :
      gbpHeadStep (gpwPMP (gpwPMP (gpwPK A B) p) q) p
        0 ((gpwPK A B).size + 5 + (q.size + 5))
  | s (A B C p q r : Tree) :
      gbpHeadStep (gpwPMP (gpwPMP (gpwPMP (gpwPS A B C) p) q) r)
        (gpwPMP (gpwPMP p r) (gpwPMP q r))
        (r.size + 5) ((gpwPS A B C).size + 5)
  | left {p q : Tree} {a b : Nat} : gbpHeadStep p q a b → (r : Tree) →
      gbpHeadStep (gpwPMP p r) (gpwPMP q r) a b

inductive gbpHeadSteps : Tree → Tree → Nat → Nat → Prop where
  | refl (p : Tree) : gbpHeadSteps p p 0 0
  | one {p q : Tree} {a b : Nat} : gbpHeadStep p q a b → gbpHeadSteps p q a b
  | trans {p q r : Tree} {a b c d : Nat} :
      gbpHeadSteps p q a b → gbpHeadSteps q r c d → gbpHeadSteps p r (a + c) (b + d)

theorem gbpHeadStep_erase {p q : Tree} {a b : Nat} (h : gbpHeadStep p q a b) :
    gbpDemandStep p q a b := by
  induction h with
  | k A B p q => exact .k A B p q
  | s A B C p q r => exact .s A B C p q r
  | left h r ih => exact .left ih r

theorem gbpHeadSteps_erase {p q : Tree} {a b : Nat} (h : gbpHeadSteps p q a b) :
    gbpDemandSteps p q a b := by
  induction h with
  | refl p => exact .refl p
  | one h => exact .one (gbpHeadStep_erase h)
  | trans h1 h2 ih1 ih2 => exact .trans ih1 ih2

theorem gbpHeadSteps_left {p q : Tree} {a b : Nat} (h : gbpHeadSteps p q a b) (r : Tree) :
    gbpHeadSteps (gpwPMP p r) (gpwPMP q r) a b := by
  induction h with
  | refl p => exact .refl _
  | one h => exact .one (.left h r)
  | trans h1 h2 ih1 ih2 => exact .trans ih1 ih2

inductive gbpHeadNeutral : Tree → Prop where
  | atom {p : Tree} : gbpDemandOpaque p → gbpHeadNeutral p
  | app {p : Tree} : gbpHeadNeutral p → (q : Tree) → gbpHeadNeutral (gpwPMP p q)

inductive gbpHeadNF : Tree → Prop where
  | neutral {p : Tree} : gbpHeadNeutral p → gbpHeadNF p
  | k0 (A B : Tree) : gbpHeadNF (gpwPK A B)
  | k1 (A B p : Tree) : gbpHeadNF (gpwPMP (gpwPK A B) p)
  | s0 (A B C : Tree) : gbpHeadNF (gpwPS A B C)
  | s1 (A B C p : Tree) : gbpHeadNF (gpwPMP (gpwPS A B C) p)
  | s2 (A B C p q : Tree) : gbpHeadNF (gpwPMP (gpwPMP (gpwPS A B C) p) q)

def gbpHeadTerminates (p : Tree) : Prop :=
  ∃ n a b, gbpHeadSteps p n a b ∧ gbpHeadNF n

theorem gbpHeadTerminates_of_nf {p : Tree} (h : gbpHeadNF p) : gbpHeadTerminates p :=
  ⟨p, 0, 0, .refl p, h⟩

theorem gbpHeadTerminates_back {p q : Tree} {a b : Nat}
    (h : gbpHeadSteps p q a b) (hq : gbpHeadTerminates q) : gbpHeadTerminates p := by
  obtain ⟨n, c, d, hn, hnf⟩ := hq
  exact ⟨n, a + c, b + d, .trans h hn, hnf⟩

def gbpHeadComputable (s p : Tree) : Prop :=
  gbpHeadTerminates p ∧ match s with
  | .fork .leaf (.fork A B) => ∀ q, gbpHeadComputable A q → gbpHeadComputable B (gpwPMP p q)
  | _ => True

theorem gbpHeadComputable_back : ∀ (s p q : Tree) (a b : Nat),
    gbpHeadSteps p q a b → gbpHeadComputable s q → gbpHeadComputable s p
  | .fork .leaf (.fork A B), p, q, a, b, h, hq => by
    refine ⟨gbpHeadTerminates_back h hq.1, ?_⟩
    intro r hr
    exact gbpHeadComputable_back B _ _ a b (gbpHeadSteps_left h r) (hq.2 r hr)
  | .leaf, _, _, _, _, h, hq => ⟨gbpHeadTerminates_back h hq.1, True.intro⟩
  | .stem _, _, _, _, _, h, hq => ⟨gbpHeadTerminates_back h hq.1, True.intro⟩
  | .fork (.stem _) _, _, _, _, _, h, hq => ⟨gbpHeadTerminates_back h hq.1, True.intro⟩
  | .fork (.fork _ _) _, _, _, _, _, h, hq => ⟨gbpHeadTerminates_back h hq.1, True.intro⟩
  | .fork .leaf .leaf, _, _, _, _, h, hq => ⟨gbpHeadTerminates_back h hq.1, True.intro⟩
  | .fork .leaf (.stem _), _, _, _, _, h, hq => ⟨gbpHeadTerminates_back h hq.1, True.intro⟩

theorem gbpHeadComputable_neutral : ∀ (s p : Tree), gbpHeadNeutral p → gbpHeadComputable s p
  | .fork .leaf (.fork A B), p, hp =>
      ⟨gbpHeadTerminates_of_nf (.neutral hp), fun q hq =>
        gbpHeadComputable_neutral B _ (.app hp q)⟩
  | .leaf, _, hp => ⟨gbpHeadTerminates_of_nf (.neutral hp), True.intro⟩
  | .stem _, _, hp => ⟨gbpHeadTerminates_of_nf (.neutral hp), True.intro⟩
  | .fork (.stem _) _, _, hp => ⟨gbpHeadTerminates_of_nf (.neutral hp), True.intro⟩
  | .fork (.fork _ _) _, _, hp => ⟨gbpHeadTerminates_of_nf (.neutral hp), True.intro⟩
  | .fork .leaf .leaf, _, hp => ⟨gbpHeadTerminates_of_nf (.neutral hp), True.intro⟩
  | .fork .leaf (.stem _), _, hp => ⟨gbpHeadTerminates_of_nf (.neutral hp), True.intro⟩

theorem gbpHeadComputable_k (A B : Tree) :
    gbpHeadComputable (gpwImp A (gpwImp B A)) (gpwPK A B) := by
  refine ⟨gbpHeadTerminates_of_nf (.k0 A B), ?_⟩
  intro p hp
  exact ⟨gbpHeadTerminates_of_nf (.k1 A B p), fun q hq =>
    gbpHeadComputable_back A _ _ _ _ (.one (.k A B p q)) hp⟩

theorem gbpHeadComputable_s (A B C : Tree) : gbpHeadComputable (gpwSAx A B C) (gpwPS A B C) := by
  refine ⟨gbpHeadTerminates_of_nf (.s0 A B C), ?_⟩
  intro p hp
  refine ⟨gbpHeadTerminates_of_nf (.s1 A B C p), ?_⟩
  intro q hq
  exact ⟨gbpHeadTerminates_of_nf (.s2 A B C p q), fun r hr =>
    gbpHeadComputable_back C _ _ _ _ (.one (.s A B C p q r))
      ((hp.2 r hr).2 (gpwPMP q r) (hq.2 r hr))⟩

theorem gbpHeadComputable_sound {ctx t s : Tree} {c : Nat}
    (h : GpwChkR gpbAx ctx t s c) : gbpHeadComputable s t := by
  induction h with
  | k ctx A B => exact gbpHeadComputable_k A B
  | s ctx A B C => exact gbpHeadComputable_s A B C
  | mp hp hq ihp ihq => exact ihp.2 _ ihq
  | run hv => exact gbpHeadComputable_neutral _ _ (.atom (.run _ _ _))
  | nec hp hb ih => exact gbpHeadComputable_neutral _ _ (.atom (.nec _ _))
  | bc h1 h2 => exact gbpHeadComputable_neutral _ _ (.atom (.bc _ _ _ _ _ _ _))
  | tmpl hT hb ih => exact gbpHeadComputable_neutral _ _ (.atom (.seal _ _ _))
  | hyp hh => exact gbpHeadComputable_neutral _ _ (.atom (.hyp _))
  | ax hv => exact gbpHeadComputable_neutral _ _ (.atom (.ax _ _))

theorem gbpHeadNeutral_meaning {p : Tree} (h : gbpHeadNeutral p) :
    ∀ {s : Tree}, GpwChkR gpbAx .leaf p s p.size → gbpDemandMeaning p s := by
  induction h with
  | atom ho => exact gbpDemandMeaning_opaque ho
  | @app p hp q ih =>
    intro s hc
    generalize hgrade : (gpwPMP p q).size = c at hc
    cases hc with
    | mp hf hq => exact (ih (gbpClosed_R_size hf)) q (gbpClosed_R_size hq)

theorem gbpHeadNF_root {p f x v : Tree} (hn : gbpHeadNF p)
    (hc : GpwChkR gpbAx .leaf p (gpwEv f x v) p.size) : gbpDemandRoot p f x v := by
  generalize hgrade : p.size = c at hc
  cases hn with
  | neutral hn => exact gbpHeadNeutral_meaning hn (gbpClosed_R_size hc)
  | k0 A B => cases hc
  | k1 A B p => cases hc with | mp hf hq => cases hf
  | s0 A B C => cases hc
  | s1 A B C p => cases hc with | mp hf hq => cases hf
  | s2 A B C p q => cases hc with | mp hf hq => cases hf with | mp hg hp => cases hg

theorem gbpChecked_head_demand {t f x v : Tree}
    (h : GpwChkR gpbAx .leaf t (gpwEv f x v) t.size) :
    ∃ n a b, gbpHeadSteps t n a b ∧ gbpDemandRoot n f x v := by
  obtain ⟨n, a, b, htn, hn⟩ := (gbpHeadComputable_sound h).1
  obtain ⟨d, hd⟩ := gbpDemandSteps_native (gbpHeadSteps_erase htn) h
  exact ⟨n, a, b, htn, gbpHeadNF_root hn (gbpClosed_R_size hd)⟩

end Gat
end TreeCalculus

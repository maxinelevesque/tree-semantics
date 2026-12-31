/-
# Logical demand at an original evaluation proof's actual head

A K/S-normalized positive proof has a run, R1, R3 or R2 head. In R1/R3
the premise below is the literal supplied argument of that native MP
node. In R2 the three evaluation arguments are recursively demanded.
K-discarded source arguments are not nodes of this demand derivation.

All conclusions and all premise checks use gpwChk gpbAx unchanged. A
negative-box premise is a proof of an implication, not cheap unboxing.
Quotation/seals stay opaque here; subsequent producer analysis must
inspect a demanded boxed argument instead of every context lookup.

Not proved here. Normalization may amplify the demanded premise. The
bound is the original source cost plus explicitly copied mass, with
discarded mass credited. No uniform amplification bound, joint exclusion
or diagonal result. NEW c2 source, unbuilt and unreviewed.
-/
import TreeCalculus.GatBarePushDemandSupport

namespace TreeCalculus
namespace Gat

def gbpDemandR2Node (u a b tail p q r : Tree) : Tree :=
  gpwPMP (gpwPMP (gpwPMP (gpwPAx u (.fork (.fork a b) tail)) p) q) r

/-- A literal native head application. R1/R3 record their exact supplying
proof; the R2 constructor records all three exact original premises. -/
inductive gbpDemandRoot : Tree → Tree → Tree → Tree → Prop where
  | run {u f x v : Tree} : Tree.ap (gpwFuel u) f x = some v →
      gbpDemandRoot (gpwPRun u f x) f x v
  | r1 {u tail q : Tree} :
      GpwChkR gpbAx .leaf (gpwPAx u (.stem (.stem tail)))
        (gfbR1 gpwSearchT gpbAx (gfbFst tail) (gfbSnd tail))
        (gpwPAx u (.stem (.stem tail))).size →
      GpwChkR gpbAx .leaf q (gpwQ (gfbFst tail) (gfbSnd tail)) q.size →
      gbpDemandRoot (gpwPMP (gpwPAx u (.stem (.stem tail))) q)
        gpwSearchT (.fork gpbAx (.fork (gfbFst tail) (gfbSnd tail))) Tree.tt
  | r3 {u kN φ q : Tree} :
      GpwChkR gpbAx .leaf (gpwPAx u (.stem (.fork kN φ)))
        (gpbR3 gpwSearchT gpbAx kN φ) (gpwPAx u (.stem (.fork kN φ))).size →
      GpwChkR gpbAx .leaf q (gpwImp (gpwQ kN φ) .leaf) q.size →
      gbpDemandRoot (gpwPMP (gpwPAx u (.stem (.fork kN φ))) q)
        gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.ff
  | step {u a b tail p q r : Tree} :
      GpwChkR gpbAx .leaf (gpwPAx u (.fork (.fork a b) tail))
        (gpbR2Out a b tail) (gpwPAx u (.fork (.fork a b) tail)).size →
      GpwChkR gpbAx .leaf p
        (gpwEv a (gfbFst tail) (gfbFst (gfbSnd tail))) p.size →
      GpwChkR gpbAx .leaf q
        (gpwEv b (gfbFst tail) (gfbFst (gfbSnd (gfbSnd tail)))) q.size →
      GpwChkR gpbAx .leaf r
        (gpwEv (gfbFst (gfbSnd tail)) (gfbFst (gfbSnd (gfbSnd tail)))
          (gfbSnd (gfbSnd (gfbSnd tail)))) r.size →
      gbpDemandRoot (gbpDemandR2Node u a b tail p q r)
        (.fork (.stem a) b) (gfbFst tail) (gfbSnd (gfbSnd (gfbSnd tail)))

/-- An implication demands the actual native argument. At evaluation
atoms the conclusion is a literal head application, not semantic truth. -/
def gbpDemandMeaning (p s : Tree) : Prop := match s with
  | .fork .leaf (.fork A B) => ∀ q,
      GpwChkR gpbAx .leaf q A q.size → gbpDemandMeaning (gpwPMP p q) B
  | .fork (.stem .leaf) (.fork f (.fork x v)) => gbpDemandRoot p f x v
  | .fork (.stem (.stem .leaf)) (.fork _ (.fork _ _)) => True
  | _ => False

theorem gbpDemandMeaning_chain : ∀ hs kN s p,
    gbpDemandMeaning p (gpwChain hs (gpwQ kN s))
  | .leaf, _, _, _ => True.intro
  | .stem _, _, _, _ => True.intro
  | .fork e rest, kN, s, p => by
    intro q hq
    exact gbpDemandMeaning_chain rest kN s (gpwPMP p q)

/-- Full original axiom parser, including R4. Two native checked
contradictory evaluation arguments cannot supply R4 in a closed proof. -/
theorem gbpDemandMeaning_ax {u Y : Tree}
    (ha : GpwChkR gpbAx .leaf (gpwPAx u Y)
      (gpbOut gpwSearchT Y) (gpwPAx u Y).size) :
    gbpDemandMeaning (gpwPAx u Y) (gpbOut gpwSearchT Y) := by
  rcases Y with _ | (_ | tail | ⟨kN, φ⟩) | ⟨(_ | z | ⟨a, b⟩), tail⟩
  · intro q hq
    exact False.elim (gpwSound gpbAx_true hq rfl)
  · intro q hq
    exact False.elim (gpwSound gpbAx_true hq rfl)
  · intro q hq
    exact .r1 ha hq
  · intro q hq
    exact .r3 ha hq
  · intro p hp q hq
    obtain ⟨n, hn⟩ := gpwSound gpbAx_true hp rfl
    obtain ⟨m, hm⟩ := gpwSound gpbAx_true hq rfl
    exact False.elim (gpbTT_ne_FF (gpvAp_det hn hm))
  · intro q hq
    exact False.elim (gpwSound gpbAx_true hq rfl)
  · intro p hp q hq r hr
    exact .step ha hp hq hr

theorem gbpDemandMeaning_opaque {p s : Tree} (ho : gbpDemandOpaque p)
    (hc : GpwChkR gpbAx .leaf p s p.size) : gbpDemandMeaning p s := by
  generalize hgrade : p.size = c at hc
  cases ho with
  | run u f x => cases hc with | run hv => exact .run hv
  | nec kN p => cases hc with | nec hp hb => exact True.intro
  | bc kN n f x m g y => cases hc with | bc h1 h2 => intro q hq; exact True.intro
  | «seal» hs kN T => cases hc with | tmpl hT hb => exact gbpDemandMeaning_chain _ _ _ _
  | hyp i => cases hc with | hyp hh => simp [gpwNth] at hh
  | ax u Y =>
    cases hc with
    | ax hv =>
      have he := Tree.Eval.det (Tree.ap_sound _ _ _ _ hv) (gpbAx_eval gpwSearchT Y)
      subst he
      exact gbpDemandMeaning_ax (gbpClosed_R_size (.ax hv))

theorem gbpDemandNeutralNF_meaning : ∀ {p : Tree}, gbpDemandNeutralNF p →
    ∀ {s : Tree}, GpwChkR gpbAx .leaf p s p.size → gbpDemandMeaning p s
  | _, .atom ho, _, hc => gbpDemandMeaning_opaque ho hc
  | _, @gbpDemandNeutralNF.app p q hp hq, _, hc => by
    generalize hgrade : (gpwPMP p q).size = c at hc
    cases hc with
    | mp hf hq' =>
      exact (gbpDemandNeutralNF_meaning hp (gbpClosed_R_size hf)) _ (gbpClosed_R_size hq')

/-- A normal positive proof is supplied by its actual opaque head.
Partially applied K/S have implication types, so cannot be such a head. -/
theorem gbpDemandNF_root {p f x v : Tree} (hn : gbpDemandNF p)
    (hc : GpwChkR gpbAx .leaf p (gpwEv f x v) p.size) :
    gbpDemandRoot p f x v := by
  generalize hgrade : p.size = c at hc
  cases hn with
  | neutral hn => exact gbpDemandNeutralNF_meaning hn (gbpClosed_R_size hc)
  | k0 A B => cases hc
  | k1 A B hp => cases hc with | mp hf hq => cases hf
  | s0 A B C => cases hc
  | s1 A B C hp => cases hc with | mp hf hq => cases hf
  | s2 A B C hp hq =>
    cases hc with
    | mp hf hq => cases hf with | mp hg hp => cases hg

/-- A demanded positive dependency tree. Unlike a mere checked lookup,
every child here actually supplies the parent's original R2 application.
R1/R3 stop at their literal accepted boxed/negative-box argument. -/
inductive gbpRelevantEval : Tree → Tree → Tree → Tree → Prop where
  | run {u f x v : Tree} : Tree.ap (gpwFuel u) f x = some v →
      gbpRelevantEval (gpwPRun u f x) f x v
  | r1 {u tail q : Tree} :
      GpwChkR gpbAx .leaf (gpwPAx u (.stem (.stem tail)))
        (gfbR1 gpwSearchT gpbAx (gfbFst tail) (gfbSnd tail))
        (gpwPAx u (.stem (.stem tail))).size →
      GpwChkR gpbAx .leaf q (gpwQ (gfbFst tail) (gfbSnd tail)) q.size →
      gbpRelevantEval (gpwPMP (gpwPAx u (.stem (.stem tail))) q)
        gpwSearchT (.fork gpbAx (.fork (gfbFst tail) (gfbSnd tail))) Tree.tt
  | r3 {u kN φ q : Tree} :
      GpwChkR gpbAx .leaf (gpwPAx u (.stem (.fork kN φ)))
        (gpbR3 gpwSearchT gpbAx kN φ) (gpwPAx u (.stem (.fork kN φ))).size →
      GpwChkR gpbAx .leaf q (gpwImp (gpwQ kN φ) .leaf) q.size →
      gbpRelevantEval (gpwPMP (gpwPAx u (.stem (.fork kN φ))) q)
        gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.ff
  | step {u a b tail p q r : Tree} :
      GpwChkR gpbAx .leaf (gpwPAx u (.fork (.fork a b) tail))
        (gpbR2Out a b tail) (gpwPAx u (.fork (.fork a b) tail)).size →
      gbpRelevantEval p a (gfbFst tail) (gfbFst (gfbSnd tail)) →
      gbpRelevantEval q b (gfbFst tail) (gfbFst (gfbSnd (gfbSnd tail))) →
      gbpRelevantEval r (gfbFst (gfbSnd tail)) (gfbFst (gfbSnd (gfbSnd tail)))
        (gfbSnd (gfbSnd (gfbSnd tail))) →
      gbpRelevantEval (gbpDemandR2Node u a b tail p q r)
        (.fork (.stem a) b) (gfbFst tail) (gfbSnd (gfbSnd (gfbSnd tail)))

theorem gbpRelevantEval_native {p f x v : Tree} (h : gbpRelevantEval p f x v) :
    GpwChkR gpbAx .leaf p (gpwEv f x v) p.size := by
  induction h with
  | run hv => exact gbpClosed_R_size (.run hv)
  | r1 ha hq => exact gbpClosed_R_size (.mp ha hq)
  | r3 ha hq => exact gbpClosed_R_size (.mp ha hq)
  | step ha h1 h2 h3 ih1 ih2 ih3 => exact gbpClosed_R_size (.mp (.mp (.mp ha ih1) ih2) ih3)

/-- Full source-derived positive relevance, by induction over the
normalized physical tree. No expanded-size descent is assumed earlier. -/
theorem gbpDemandNF_relevant {p f x v : Tree} (hn : gbpDemandNF p)
    (hc : GpwChkR gpbAx .leaf p (gpwEv f x v) p.size) :
    gbpRelevantEval p f x v := by
  have go : ∀ n, ∀ p : Tree, p.size = n → gbpDemandNF p →
      ∀ f x v, GpwChkR gpbAx .leaf p (gpwEv f x v) p.size →
        gbpRelevantEval p f x v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p he hn f x v hc
      have hroot := gbpDemandNF_root hn hc
      cases hroot with
      | run hv => exact .run hv
      | r1 ha hq => exact .r1 ha hq
      | r3 ha hq => exact .r3 ha hq
      | @step u a b tail p q r ha hp hq hr =>
        have hnp := gbpDemandNF_at (gbpAt.left (.left (.right (.refl p)))) hn
        have hnq := gbpDemandNF_at (gbpAt.left (.right (.refl q))) hn
        have hnr := gbpDemandNF_at (gbpAt.right (.refl r)) hn
        have hs : p.size < n ∧ q.size < n ∧ r.size < n := by
          simp only [gbpDemandR2Node, gbpPMP_size] at he
          omega
        exact .step ha
          (ih p.size hs.1 p rfl hnp _ _ _ hp)
          (ih q.size hs.2.1 q rfl hnq _ _ _ hq)
          (ih r.size hs.2.2 r rfl hnr _ _ _ hr)
  exact go p.size p rfl hn f x v hc

/-- Every original positive certificate has a relevant native dependency
tree and an exact cost account of how that tree was obtained. The source
cost c is unchanged; copied/discarded mass is additional explicit data. -/
theorem gbpChecked_relevant_normalize {t f x v : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv f x v, c)) :
    ∃ n copied discarded,
      gbpDemandSteps t n copied discarded ∧ gbpDemandNF n ∧
      gbpRebuild t n (gpwEv f x v) ∧ gbpRelevantEval n f x v ∧
      n.size + 5 + discarded = c + 5 + copied := by
  obtain ⟨n, a, b, htn, hn, hr, hcN, hm⟩ := gbpChecked_demand_rebuild hc
  exact ⟨n, a, b, htn, hn, hr, gbpDemandNF_relevant hn (gpwChk_iff.1 hcN), hm⟩

end Gat
end TreeCalculus

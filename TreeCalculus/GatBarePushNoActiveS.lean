/-
# Original bare second-query obstruction without active S

This independent proof-code fragment excludes only S leaves reached by
MP computation. Necessitation and seal bodies are opaque and may use the
entire original checker, including S and arbitrary hypotheses. Original
R1--R4, K, arbitrary MP, BC and runs are all retained.

Zero active copying gives an exact paid extracted R3 antecedent. A
separate syntactic admissibility argument shows that this fragment has
no closed proof of a negated box. Consequently it has no affordable Bk
proof for k>=9. It still has symbolic R1 certificates and, at larger
grades, primitive run certificates of every true original Bk.

Not proved here. The unrestricted original checker does admit active S.
This is a new explicit fragment theorem, not unrestricted equal-budget
defection. The admissibility predicate is a proof-analysis device, not a
replacement meaning for original boxes. NEW c2, unbuilt and unreviewed.
-/
import TreeCalculus.GatBarePushRelevantTrace

namespace TreeCalculus
namespace Gat

inductive gbpDemandNoS : Tree → Prop where
  | k (A B : Tree) : gbpDemandNoS (gpwPK A B)
  | opaque {p : Tree} : gbpDemandOpaque p → gbpDemandNoS p
  | mp {p q : Tree} : gbpDemandNoS p → gbpDemandNoS q → gbpDemandNoS (gpwPMP p q)

theorem gbpDemandNoS_mp_inv {p q : Tree} (h : gbpDemandNoS (gpwPMP p q)) :
    gbpDemandNoS p ∧ gbpDemandNoS q := by
  cases h with
  | «opaque» ho => cases ho
  | mp hp hq => exact ⟨hp, hq⟩

theorem gbpDemandNoS_not_s {A B C : Tree} : ¬ gbpDemandNoS (gpwPS A B C) := by
  intro h
  cases h with
  | «opaque» ho => cases ho

theorem gbpDemandNoS_at {p q : Tree} (h : gbpAt p q) :
    gbpDemandNoS q → gbpDemandNoS p := by
  induction h with
  | refl => intro hn; exact hn
  | left h ih => intro hn; exact ih (gbpDemandNoS_mp_inv hn).1
  | right h ih => intro hn; exact ih (gbpDemandNoS_mp_inv hn).2

theorem gbpDemandNoS_step {p q : Tree} {a b : Nat} (h : gbpDemandStep p q a b) :
    gbpDemandNoS p → gbpDemandNoS q ∧ a = 0 := by
  induction h with
  | k A B p q =>
    intro hn
    exact ⟨(gbpDemandNoS_mp_inv (gbpDemandNoS_mp_inv hn).1).2, rfl⟩
  | s A B C p q r =>
    intro hn
    have hS := (gbpDemandNoS_mp_inv (gbpDemandNoS_mp_inv (gbpDemandNoS_mp_inv hn).1).1).1
    exact False.elim (gbpDemandNoS_not_s hS)
  | left h r ih =>
    intro hn
    obtain ⟨hp, hr⟩ := gbpDemandNoS_mp_inv hn
    obtain ⟨hq, hz⟩ := ih hp
    exact ⟨.mp hq hr, hz⟩
  | right r h ih =>
    intro hn
    obtain ⟨hr, hp⟩ := gbpDemandNoS_mp_inv hn
    obtain ⟨hq, hz⟩ := ih hp
    exact ⟨.mp hr hq, hz⟩

theorem gbpDemandNoS_steps {p q : Tree} {a b : Nat} (h : gbpDemandSteps p q a b) :
    gbpDemandNoS p → gbpDemandNoS q ∧ a = 0 := by
  induction h with
  | refl => intro hn; exact ⟨hn, rfl⟩
  | one h => exact gbpDemandNoS_step h
  | trans h1 h2 ih1 ih2 =>
    intro hn
    obtain ⟨hm, hz1⟩ := ih1 hn
    obtain ⟨hq, hz2⟩ := ih2 hm
    exact ⟨hq, by omega⟩

def gbpNegativeBox (s : Tree) : Prop :=
  ∃ kN f x, s = gpwImp (gpwBox kN f x) .leaf

/-- Syntactic admissibility with actual native argument checks. It does
not assert that a box is true, inhabited, or cheaply provable. -/
def gbpNoSAdmissible (s : Tree) : Prop :=
  (¬ gbpNegativeBox s) ∧ match s with
  | .fork .leaf (.fork A B) => ∀ q,
      GpwChkR gpbAx .leaf q A q.size → gbpNoSAdmissible A → gbpNoSAdmissible B
  | _ => True

theorem gbpNotNegativeBox_imp {A B : Tree} (hB : B ≠ .leaf) :
    ¬ gbpNegativeBox (gpwImp A B) := by
  rintro ⟨kN, f, x, he⟩
  have h := congrArg (fun t => gfbSnd (gfbSnd t)) he
  simp only [gpwImp, gfbSnd] at h
  exact hB h

theorem gbpNoSAdmissible_ev (f x v : Tree) : gbpNoSAdmissible (gpwEv f x v) := by
  refine ⟨?_, True.intro⟩
  rintro ⟨kN, g, y, he⟩
  cases he

theorem gbpNoSAdmissible_box (kN f x : Tree) : gbpNoSAdmissible (gpwBox kN f x) := by
  refine ⟨?_, True.intro⟩
  rintro ⟨jN, g, y, he⟩
  cases he

theorem gbpNoSAdmissible_k (A B : Tree) : gbpNoSAdmissible (gpwImp A (gpwImp B A)) := by
  refine ⟨gbpNotNegativeBox_imp (by intro h; cases h), ?_⟩
  intro p hp hA
  have hA0 : A ≠ .leaf := by
    intro h
    subst A
    exact gpwSound gpbAx_true hp rfl
  exact ⟨gbpNotNegativeBox_imp hA0, fun q hq hB => hA⟩

theorem gbpBoxChain_nonleaf : ∀ hs kN s,
    gpwChain hs (gpwQ kN s) ≠ .leaf
  | .leaf, _, _ => by intro h; cases h
  | .stem _, _, _ => by intro h; cases h
  | .fork _ _, _, _ => by intro h; cases h

theorem gbpNoSAdmissible_chain : ∀ hs kN s,
    gbpNoSAdmissible (gpwChain hs (gpwQ kN s))
  | .leaf, kN, s => gbpNoSAdmissible_box _ _ _
  | .stem _, kN, s => gbpNoSAdmissible_box _ _ _
  | .fork e rest, kN, s =>
      ⟨gbpNotNegativeBox_imp (gbpBoxChain_nonleaf rest kN s),
        fun q hq hA => gbpNoSAdmissible_chain rest kN s⟩

/-- Every original axiom remains admitted. R4's full application is
impossible by actual original soundness and evaluation determinism. -/
theorem gbpNoSAdmissible_ax (Y : Tree) : gbpNoSAdmissible (gpbOut gpwSearchT Y) := by
  rcases Y with _ | (_ | tail | ⟨kN, φ⟩) | ⟨(_ | z | ⟨a, b⟩), tail⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨kN, f, x, he⟩; cases he
    · intro q hq hA; exact False.elim (gpwSound gpbAx_true hq rfl)
  · refine ⟨?_, ?_⟩
    · rintro ⟨kN, f, x, he⟩; cases he
    · intro q hq hA; exact False.elim (gpwSound gpbAx_true hq rfl)
  · exact ⟨gbpNotNegativeBox_imp (by intro h; cases h),
      fun q hq hA => gbpNoSAdmissible_ev _ _ _⟩
  · exact ⟨gbpNotNegativeBox_imp (by intro h; cases h),
      fun q hq hA => gbpNoSAdmissible_ev _ _ _⟩
  · refine ⟨gbpNotNegativeBox_imp (by intro h; cases h), ?_⟩
    intro p hp hA
    refine ⟨?_, ?_⟩
    · rintro ⟨kN, f, x, he⟩; cases he
    · intro q hq hB
      obtain ⟨n, hn⟩ := gpwSound gpbAx_true hp rfl
      obtain ⟨m, hm⟩ := gpwSound gpbAx_true hq rfl
      exact False.elim (gpbTT_ne_FF (gpvAp_det hn hm))
  · refine ⟨?_, ?_⟩
    · rintro ⟨kN, f, x, he⟩; cases he
    · intro q hq hA; exact False.elim (gpwSound gpbAx_true hq rfl)
  · refine ⟨gbpNotNegativeBox_imp (by intro h; cases h), ?_⟩
    intro p hp hA
    refine ⟨gbpNotNegativeBox_imp (by intro h; cases h), ?_⟩
    intro q hq hB
    exact ⟨gbpNotNegativeBox_imp (by intro h; cases h),
      fun r hr hC => gbpNoSAdmissible_ev _ _ _⟩

theorem gbpNoSAdmissible_opaque {p s : Tree} (ho : gbpDemandOpaque p)
    (hc : GpwChkR gpbAx .leaf p s p.size) : gbpNoSAdmissible s := by
  generalize hgrade : p.size = c at hc
  cases ho with
  | run u f x => cases hc with | run hv => exact gbpNoSAdmissible_ev _ _ _
  | nec kN p => cases hc with | nec hp hb => exact gbpNoSAdmissible_box _ _ _
  | bc kN n f x m g y =>
    cases hc with
    | bc h1 h2 => exact ⟨gbpNotNegativeBox_imp (by intro h; cases h),
        fun q hq hA => gbpNoSAdmissible_box _ _ _⟩
  | «seal» hs kN T => cases hc with | tmpl hT hb => exact gbpNoSAdmissible_chain _ _ _
  | hyp i => cases hc with | hyp hh => simp [gpwNth] at hh
  | ax u Y =>
    cases hc with
    | ax hv =>
      have he := Tree.Eval.det (Tree.ap_sound _ _ _ _ hv) (gpbAx_eval gpwSearchT Y)
      subst he
      exact gbpNoSAdmissible_ax Y

theorem gbpDemandNoS_admissible {p : Tree} (h : gbpDemandNoS p) :
    ∀ {s : Tree}, GpwChkR gpbAx .leaf p s p.size → gbpNoSAdmissible s := by
  induction h with
  | k A B =>
    intro s hc
    generalize hgrade : (gpwPK A B).size = c at hc
    cases hc
    exact gbpNoSAdmissible_k A B
  | «opaque» ho => exact gbpNoSAdmissible_opaque ho
  | @mp p q hp hq ihp ihq =>
    intro s hc
    generalize hgrade : (gpwPMP p q).size = c at hc
    cases hc with
    | mp hf ha => exact (ihp (gbpClosed_R_size hf)).2 _ (gbpClosed_R_size ha) (ihq (gbpClosed_R_size ha))

/-- An unconditional proof-code barrier, with unrestricted native seal
and quotation bodies. No assumption that the boxed sentence is cheap. -/
theorem gbpDemandNoS_no_negative_box {p kN f x : Tree} (h : gbpDemandNoS p) :
    ∀ c, gpwChk gpbAx .leaf p ≠ some (gpwImp (gpwBox kN f x) .leaf, c) := by
  intro c hc
  have ha := gbpDemandNoS_admissible h (gbpClosed_R_size (gpwChk_iff.1 hc))
  exact ha.1 ⟨kN, f, x, rfl⟩

/-- Nontrivial original-bot consequence for a literal syntactic fragment:
every affordable Bk proof at k>=9 must use an active S leaf. Arbitrary
seals, BC, quotation and every original reflection rule remain permitted. -/
theorem gbpAffordable_DB_requires_active_S {k j : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) gfbDB Tree.ff, c))
    (hb : c ≤ k) : ¬ gbpDemandNoS t := by
  intro hno
  obtain ⟨n, copied, discarded, u, q, hsteps, hnf, hrel, hnode, hq, hreb, hpaid⟩ :=
    gbpAffordable_DB_relevant_negative hk hc hb
  have hn := (gbpDemandNoS_steps hsteps hno).1
  have hqpath := gbpAt_trans (.right (.refl q)) (gbpDemandNode_at hnode)
  have hqno := gbpDemandNoS_at hqpath hn
  exact gbpDemandNoS_no_negative_box hqno q.size hq

/-- For accepted source code, failure of the fragment really identifies
a stored S axiom, rather than malformed proof code or formula data. -/
theorem gbpChecked_active_S_or_noS {ctx t s : Tree} {c : Nat}
    (hc : GpwChkR gpbAx ctx t s c) :
    gbpDemandNoS t ∨ ∃ A B C, gbpAt (gpwPS A B C) t := by
  induction hc with
  | k ctx A B => exact Or.inl (.k A B)
  | s ctx A B C => exact Or.inr ⟨A, B, C, .refl _⟩
  | mp hp hq ihp ihq =>
    rcases ihp with hp | ⟨A, B, C, hpath⟩
    · rcases ihq with hq | ⟨A, B, C, hpath⟩
      · exact Or.inl (.mp hp hq)
      · exact Or.inr ⟨A, B, C, .right hpath⟩
    · exact Or.inr ⟨A, B, C, .left hpath⟩
  | run hv => exact Or.inl (.opaque (.run _ _ _))
  | nec hp hb ih => exact Or.inl (.opaque (.nec _ _))
  | bc h1 h2 => exact Or.inl (.opaque (.bc _ _ _ _ _ _ _))
  | tmpl hT hb ih => exact Or.inl (.opaque (.seal _ _ _))
  | hyp hh => exact Or.inl (.opaque (.hyp _))
  | ax hv => exact Or.inl (.opaque (.ax _ _))

/-- An exact native S-leaf necessity theorem for the full original
checker, with its paid grade. No logical relevance of THIS S occurrence
or necessary reduction of an S redex is inferred: an implication-valued
S may remain partially applied. -/
theorem gbpAffordable_DB_active_S_leaf {k j : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    ∃ A B C, gbpAt (gpwPS A B C) t ∧
      gpwChk gpbAx .leaf (gpwPS A B C) = some (gpwSAx A B C, (gpwPS A B C).size) ∧
      A.size + B.size + C.size + 5 ≤ c := by
  rcases gbpChecked_active_S_or_noS (gpwChk_iff.1 hc) with hno | ⟨A, B, C, hpath⟩
  · exact False.elim (gbpAffordable_DB_requires_active_S hk hc hb hno)
  · have hs := gbpAt_size hpath
    have he := gpwR_size (gpwChk_iff.1 hc) rfl
    exact ⟨A, B, C, hpath, gbpClosed_checked (.s .leaf A B C), by
      simp only [gpwPS, Tree.size] at hs
      omega⟩

/-- The fragment proves every actual Bk at some grade by native running.
The affordable obstruction is therefore quantitative, not inconsistency
or absence of all proofs of the sentence. -/
theorem gbpDemandNoS_Bk_run_witness (k j : Nat) :
    ∃ t, gbpDemandNoS t ∧ gpwChk gpbAx .leaf t =
      some (gpwEv (gbsBareP k j) gfbDB Tree.ff, t.size) := by
  obtain ⟨n, hn⟩ := Tree.eval_iff_ap.1 (gbsBareP_DB k j)
  let t := gpwPRun (Tree.num n) (gbsBareP k j) gfbDB
  have hrun : Tree.ap (gpwFuel (Tree.num n)) (gbsBareP k j) gfbDB = some Tree.ff := by
    rw [gpwFuel_num]
    exact hn
  exact ⟨t, .opaque (.run _ _ _), gbpClosed_checked (.run hrun)⟩

/-- Original symbolic R1 reflection is also genuinely present, at every
B>=5. The excluded constructor is active S, not reflection itself. -/
theorem gbpDemandNoS_R1_witness (B : Nat) (hB : 5 ≤ B) :
    ∃ t, let φ := gpwImp .leaf (gpwImp .leaf .leaf)
      gbpDemandNoS t ∧ gpwChk gpbAx .leaf t = some
        (gpwEv gpwSearchT (.fork gpbAx (.fork (gpwN B) φ)) Tree.tt, t.size) ∧
      t.size ≤ 2 * (gpwN B).size + 1041 := by
  let φ := gpwImp .leaf (gpwImp .leaf .leaf)
  let p := gpwPK .leaf .leaf
  obtain ⟨n, hn, hax⟩ := gpbRun1 gpwSearchT (.fork (gpwN B) φ)
  let Y : Tree := .stem (.stem (.fork (gpwN B) φ))
  let a := gpwPAx (Tree.num n) Y
  have hp : GpwChkR gpbAx .leaf p φ 5 := .k .leaf .leaf .leaf
  have hq := GpwChkR.nec (kN := gpwN B) hp (by simpa only [gpwVal_N] using hB)
  have hv : Tree.ap (gpwFuel (Tree.num n)) gpbAx Y =
      some (gfbR1 gpwSearchT gpbAx (gpwN B) φ) := by
    rw [gpwFuel_num]
    exact hax.ap
  have ha : GpwChkR gpbAx .leaf a (gfbR1 gpwSearchT gpbAx (gpwN B) φ) _ := .ax hv
  let t := gpwPMP a (gpwPNec (gpwN B) p)
  refine ⟨t, .mp (.opaque (.ax _ _)) (.opaque (.nec _ _)), gbpClosed_checked (.mp ha hq), ?_⟩
  simp only [t, a, Y, p, φ, gpwPMP, gpwPAx, gpwPNec, gpwPK, gpwImp, Tree.size, gpwNum_size]
  omega

end Gat
end TreeCalculus

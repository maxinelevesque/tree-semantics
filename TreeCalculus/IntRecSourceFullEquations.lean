/-
# Full-ground permitted-context source equation soundness

**`irs14FullEq_sound`** proves equal Bool/Nat observations for every declared
full source equation in exactly the permitted typed closing contexts. This
includes unrestricted beta with divergent arguments, the actual source fix
RHS at all types, paired box-beta, lazy products, PCF ground reductions and
the explicit closed-source AST primitive. Observation is proved transitive
separately; finite-index simulations are never assumed transitive.

Not proved here. No hole beneath box/fix is admitted. This operational source
equation theorem supplies no categorical exposure/naturality laws and does
not preserve the old executable-tree equality primitive.
-/
import TreeCalculus.IntRecSourceFullEquationTyping

namespace TreeCalculus

open Tree

/-- Reflexive CBN simulation follows from actual typing. -/
theorem irs14FullBoth_refl {Δ Γ : List irs14Ty} {M : irs14Tm} {A : irs14Ty} (h : irs14Has Δ Γ M A) :
    irs14FullBoth Δ Γ M M A := ⟨irs14FullFundamental h, irs14FullFundamental h⟩

/-- Every permitted typed context preserves both directed CBN simulations. -/
theorem irs14FullCtx_binary {Δ Γ D G : List irs14Ty} {A B : irs14Ty}
    (K : irs14FullCtx Δ Γ A D G B) {M N : irs14Tm} (h : irs14FullBoth Δ Γ M N A) :
    irs14FullBoth D G (irs14FullPlug K M) (irs14FullPlug K N) B := by
  induction K with
  | hole => exact h
  | lam K ih => exact ⟨irs14FullSem_lam ih.1, irs14FullSem_lam ih.2⟩
  | appLeft K hN ih => exact ⟨irs14FullSem_app ih.1 (irs14FullFundamental hN),
      irs14FullSem_app ih.2 (irs14FullFundamental hN)⟩
  | appRight hN K ih => exact ⟨irs14FullSem_app (irs14FullFundamental hN) ih.1,
      irs14FullSem_app (irs14FullFundamental hN) ih.2⟩
  | pairLeft K hN ih => exact ⟨irs14FullSem_pair ih.1 (irs14FullFundamental hN),
      irs14FullSem_pair ih.2 (irs14FullFundamental hN)⟩
  | pairRight hN K ih => exact ⟨irs14FullSem_pair (irs14FullFundamental hN) ih.1,
      irs14FullSem_pair (irs14FullFundamental hN) ih.2⟩
  | fst K ih => exact ⟨irs14FullSem_fst ih.1, irs14FullSem_fst ih.2⟩
  | snd K ih => exact ⟨irs14FullSem_snd ih.1, irs14FullSem_snd ih.2⟩
  | iteCond K hN hP ih => exact ⟨irs14FullSem_ite ih.1 (irs14FullFundamental hN) (irs14FullFundamental hP),
      irs14FullSem_ite ih.2 (irs14FullFundamental hN) (irs14FullFundamental hP)⟩
  | iteTrue hN K hP ih => exact ⟨irs14FullSem_ite (irs14FullFundamental hN) ih.1 (irs14FullFundamental hP),
      irs14FullSem_ite (irs14FullFundamental hN) ih.2 (irs14FullFundamental hP)⟩
  | iteFalse hN hP K ih => exact ⟨irs14FullSem_ite (irs14FullFundamental hN) (irs14FullFundamental hP) ih.1,
      irs14FullSem_ite (irs14FullFundamental hN) (irs14FullFundamental hP) ih.2⟩
  | letboxArg K hN ih => exact ⟨irs14FullSem_letbox ih.1 (irs14FullFundamental hN),
      irs14FullSem_letbox ih.2 (irs14FullFundamental hN)⟩
  | letboxBody hN K ih => exact ⟨irs14FullSem_letbox (irs14FullFundamental hN) ih.1,
      irs14FullSem_letbox (irs14FullFundamental hN) ih.2⟩

/-- A closed ground simulation preserves exactly the observed Bool/Nat result. -/
theorem irs14FullClosed_ground {M N : irs14Tm} {B : irs14Ty} (hB : irs14FullGround B)
    (h : irs14FullSem [] [] M N B) (δ : Nat → Tree)
    {γ r : Tree} (he : Eval (irs14FullC δ M) γ r) (γ' : Tree) :
    Eval (irs14FullC δ N) γ' r := by
  obtain ⟨m, hm⟩ := he.cost
  obtain ⟨s, hs, hrs⟩ := h m δ γ γ' (by intro i A hi; simp at hi) trivial r m hm (Nat.le_refl m)
  cases hB with
  | bool =>
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hs
  | nat => obtain ⟨q, rfl, rfl⟩ := hrs; exact hs

/-- Binary equations preserve all declared ground observations in the permitted grammar. -/
theorem irs14FullObs_binary {Δ Γ : List irs14Ty} {M N : irs14Tm} {A : irs14Ty}
    (h : irs14FullBoth Δ Γ M N A) : irs14FullObsEq irs14FullC Δ Γ M N A := by
  intro B hB K δ γ r
  have hk := irs14FullCtx_binary K h
  exact ⟨fun he => irs14FullClosed_ground hB hk.1 δ he γ,
    fun he => irs14FullClosed_ground hB hk.2 δ he γ⟩

/-- Exact evaluation equations can replace the right side of a CBN simulation. -/
theorem irs14FullSem_exact_right {Δ Γ : List irs14Ty} {M N P : irs14Tm} {A : irs14Ty}
    (h : irs14FullSem Δ Γ M N A)
    (he : ∀ δ γ r, Eval (irs14FullC δ N) γ r ↔ Eval (irs14FullC δ P) γ r) :
    irs14FullSem Δ Γ M P A := by
  intro n δ γ γ' hδ hγ r m hev hm
  obtain ⟨s, hs, hrs⟩ := h n δ γ γ' hδ hγ r m hev hm
  exact ⟨s, (he δ γ' s).mp hs, hrs⟩

theorem irs14FullExact {Δ Γ : List irs14Ty} {M N : irs14Tm} {A : irs14Ty}
    (hM : irs14Has Δ Γ M A) (hN : irs14Has Δ Γ N A)
    (he : ∀ δ γ r, Eval (irs14FullC δ M) γ r ↔ Eval (irs14FullC δ N) γ r) :
    irs14FullBoth Δ Γ M N A :=
  ⟨irs14FullSem_exact_right (irs14FullFundamental hM) he,
    irs14FullSem_exact_right (irs14FullFundamental hN) (fun δ γ r => (he δ γ r).symm)⟩

theorem irs14FullForce_exact (c γ r : Tree) : Eval irs14Force (.fork c γ) r ↔ Eval c γ r := by
  constructor
  · intro h
    cases h with
    | s h1 h2 h3 =>
      cases h1.det (fstT_eval c γ)
      cases h2.det (sndT_eval c γ)
      exact h3
  · exact irs14Force_eval

theorem irs14FullFstPair_exact (δ : Nat → Tree) (M N : irs14Tm) (γ r : Tree) :
    Eval (irs14FullC δ (.fst (.pair M N))) γ r ↔ Eval (irs14FullC δ M) γ r := by
  constructor
  · intro h
    simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at h
    cases h with
    | s h1 h2 h3 =>
      cases h1
      cases h2 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (irs14Full_pair δ M N γ)
        cases g3.det (fstT_eval _ _)
        exact (irs14FullForce_exact _ _ _).mp h3
  · intro h
    exact Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) (irs14Full_pair δ M N γ) (fstT_eval _ _))
      (irs14Force_eval h)

theorem irs14FullSndPair_exact (δ : Nat → Tree) (M N : irs14Tm) (γ r : Tree) :
    Eval (irs14FullC δ (.snd (.pair M N))) γ r ↔ Eval (irs14FullC δ N) γ r := by
  constructor
  · intro h
    simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at h
    cases h with
    | s h1 h2 h3 =>
      cases h1
      cases h2 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (irs14Full_pair δ M N γ)
        cases g3.det (sndT_eval _ _)
        exact (irs14FullForce_exact _ _ _).mp h3
  · intro h
    exact Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) (irs14Full_pair δ M N γ) (sndT_eval _ _))
      (irs14Force_eval h)

theorem irs14FullIteTrue_exact (δ : Nat → Tree) (M N : irs14Tm) (γ r : Tree) :
    Eval (irs14FullC δ (.ite .tru M N)) γ r ↔ Eval (irs14FullC δ M) γ r := by
  constructor
  · intro h
    simp only [irs14FullC, irs14FullTmpl, ircS, ircK, ircTriT, IrcT.plug, IrcT.plug_ofTree] at h
    cases h with
    | s h1 h2 h3 =>
      cases h1 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (irs14Full_tru δ γ)
        cases h2.det (idT_eval γ)
        cases g3 with
        | tstem g4 => cases g4; exact h3
  · intro h
    exact Eval.s (Eval.s (Eval.k _ _) (irs14Full_tru δ γ) (Eval.tstem (Eval.k _ _))) (idT_eval γ) h

theorem irs14FullIteFalse_exact (δ : Nat → Tree) (M N : irs14Tm) (γ r : Tree) :
    Eval (irs14FullC δ (.ite .fls M N)) γ r ↔ Eval (irs14FullC δ N) γ r := by
  constructor
  · intro h
    simp only [irs14FullC, irs14FullTmpl, ircS, ircK, ircTriT, IrcT.plug, IrcT.plug_ofTree] at h
    cases h with
    | s h1 h2 h3 =>
      cases h1 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (irs14Full_fls δ γ)
        cases h2.det (idT_eval γ)
        cases g3
        exact h3
  · intro h
    exact Eval.s (Eval.s (Eval.k _ _) (irs14Full_fls δ γ) (Eval.tleaf _ _ _)) (idT_eval γ) h

/-- Actual paired quotation beta, with the syntactically substituted RHS. -/
theorem irs14FullBetaBox (δ : Nat → Tree) (M N : irs14Tm) (γ r : Tree) :
    Eval (irs14FullC δ (.letbox (.box M) N)) γ r ↔
      Eval (irs14FullC δ (N.msubst (irs14FullMInst M))) γ r := by
  rw [irs14FullC_minst]
  constructor
  · intro h
    change Eval (.fork (.stem (.fork (.stem (.fork .leaf
      ((irs14Build2 (irs14FullTmpl N)).plug δ))) (irs14FullC δ (.box M)))) idT) γ r at h
    cases h with
    | s e1 e2 e3 =>
      cases e1 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (irs14Full_box δ M γ)
        cases g3.det (irs14Build2_eval δ _ _ _)
        cases e2.det (idT_eval γ)
        exact e3
  · intro h
    exact irs14FullLetbox (irs14Full_box δ M γ) h

/-- Deterministic known runs give an exact ground reduction. -/
theorem irs14FullKnown_exact {c d γ v : Tree} (hc : Eval c γ v) (hd : Eval d γ v) (r : Tree) :
    Eval c γ r ↔ Eval d γ r := by
  constructor
  · intro h; cases h.det hc; exact hd
  · intro h; cases h.det hd; exact hc

theorem irs14FullSucc_run (δ : Nat → Tree) (γ : Tree) (q : Nat) :
    Eval (irs14FullC δ (.app .succ (.numeral q))) γ (num (q + 1)) := by
  apply irs14Full_app
  · simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]; exact Eval.k _ _
  · exact irs14FullNatSucc q (irs14Force_eval (irs14Full_numeral δ γ q))

theorem irs14FullPred_run (δ : Nat → Tree) (γ : Tree) (q : Nat) :
    Eval (irs14FullC δ (.app .pred (.numeral q))) γ (num (q - 1)) := by
  apply irs14Full_app
  · simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]; exact Eval.k _ _
  · exact irs14FullNatPred q (irs14Force_eval (irs14Full_numeral δ γ q))

theorem irs14FullZero_run (δ : Nat → Tree) (γ : Tree) (q : Nat) :
    Eval (irs14FullC δ (.app .iszero (.numeral q))) γ (if q = 0 then tt else ff) := by
  apply irs14Full_app
  · simp only [irs14FullC, irs14FullTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]; exact Eval.k _ _
  · exact irs14FullNatZero q (irs14Force_eval (irs14Full_numeral δ γ q))

/-- The primitive reduction on modal-closed code uses injective source ASTs. -/
theorem irs14FullEqCode_exact (δ : Nat → Tree) (A : irs14Ty) (M N : irs14Tm) (γ r : Tree)
    (hm : irs14FullMBound 0 M) (hn : irs14FullMBound 0 N) :
    Eval (irs14FullC δ (.app (.app (.eqc A) (.box M)) (.box N))) γ r ↔
      Eval (irs14FullC δ (if M = N then .tru else .fls)) γ r := by
  have h := irs14FullEqCode δ A M N γ
  rw [irs14FullAst_bound M 0 hm, irs14FullAst_bound N 0 hn,
    IrcT.plug_ofTree, IrcT.plug_ofTree] at h
  simp only [irs14TmCode_inj] at h
  by_cases he : M = N
  · simp only [ite_eq_left he] at h ⊢
    exact irs14FullKnown_exact h (irs14Full_tru δ γ) r
  · simp only [ite_eq_right he] at h ⊢
    exact irs14FullKnown_exact h (irs14Full_fls δ γ) r

/-- **Every declared CBN equation preserves Boolean/Nat observations in all
permitted typed closing contexts**, including unrestricted beta and fix. -/
theorem irs14FullEq_sound {Δ Γ : List irs14Ty} {M N : irs14Tm} {A : irs14Ty}
    (h : irs14FullEq Δ Γ M N A) : irs14FullObsEq irs14FullC Δ Γ M N A := by
  induction h with
  | refl ht => exact irs14FullObs_binary (irs14FullBoth_refl ht)
  | symm _ ih => exact irs14FullObsEq_symm ih
  | trans _ _ ih ih' => exact irs14FullObsEq_trans ih ih'
  | congr K _ ih => exact irs14FullObsEq_context ih K
  | beta hM hN => exact irs14FullObs_binary (irs14FullBeta hM hN)
  | betaBox hM hN =>
    exact irs14FullObs_binary
      (irs14FullExact (.letbox (.box hM) hN) (irs14FullBetaBox_typed hM hN)
        (fun δ γ r => irs14FullBetaBox δ _ _ γ r))
  | fix hM => exact irs14FullObs_binary (irs14FullFixSource hM)
  | fst hM hN =>
    exact irs14FullObs_binary
      (irs14FullExact (.fst (.pair hM hN)) hM (fun δ γ r => irs14FullFstPair_exact δ _ _ γ r))
  | snd hM hN =>
    exact irs14FullObs_binary
      (irs14FullExact (.snd (.pair hM hN)) hN (fun δ γ r => irs14FullSndPair_exact δ _ _ γ r))
  | iteTrue hM hN =>
    exact irs14FullObs_binary
      (irs14FullExact (.ite .tru hM hN) hM (fun δ γ r => irs14FullIteTrue_exact δ _ _ γ r))
  | iteFalse hM hN =>
    exact irs14FullObs_binary
      (irs14FullExact (.ite .fls hM hN) hN (fun δ γ r => irs14FullIteFalse_exact δ _ _ γ r))

  | natSucc q =>
    exact irs14FullObs_binary
      (irs14FullExact (.app .succ (.numeral q)) (.numeral (q + 1))
        (fun δ γ r => irs14FullKnown_exact (irs14FullSucc_run δ γ q) (irs14Full_numeral δ γ (q + 1)) r))
  | natPred q =>
    exact irs14FullObs_binary
      (irs14FullExact (.app .pred (.numeral q)) (.numeral (q - 1))
        (fun δ γ r => irs14FullKnown_exact (irs14FullPred_run δ γ q) (irs14Full_numeral δ γ (q - 1)) r))
  | natZeroTrue =>
    exact irs14FullObs_binary
      (irs14FullExact (.app .iszero (.numeral 0)) .tru
        (fun δ γ r => irs14FullKnown_exact (by simpa only [ite_true] using irs14FullZero_run δ γ 0)
          (irs14Full_tru δ γ) r))
  | natZeroFalse q =>
    exact irs14FullObs_binary
      (irs14FullExact (.app .iszero (.numeral (q + 1))) .fls
        (fun δ γ r => irs14FullKnown_exact
          (by simpa only [Nat.succ_ne_zero, ite_false] using irs14FullZero_run δ γ (q + 1))
          (irs14Full_fls δ γ) r))
  | @eqCode Δ Γ A M N hM hN hm hn =>
    have ht : irs14Has Δ Γ (if M = N then irs14Tm.tru else irs14Tm.fls) .bool := by
      split <;> first | exact .tru | exact .fls
    exact irs14FullObs_binary
      (irs14FullExact (.app (.app .eqc (.box hM)) (.box hN)) ht
        (fun δ γ r => irs14FullEqCode_exact δ _ _ _ γ r hm hn))

end TreeCalculus

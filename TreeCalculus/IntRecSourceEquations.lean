/-
# Complete observational soundness of the declared CBN fragment equations

**`irs14CbnEq_sound`** validates every derivation of `irs14CbnEq` in exact
Boolean observations of the explicit permitted typed closing contexts. It
includes unrestricted lambda beta with the actual substituted source RHS,
modal beta, source fix unfolding at every existing type, lazy product laws,
conditionals, context congruence, symmetry and transitivity. Observation is
proved transitive; no finite-index transitivity assumption is used.

Not proved here. The source remains the existing Boolean/product fragment,
with the direct compiler's executable-code primitive. Nat and injective AST
quotation have not been integrated into this compiler; categorical exposure
and naturality laws are not asserted.
-/
import TreeCalculus.IntRecSourceBeta
import TreeCalculus.IntRecSourceObservation

namespace TreeCalculus

open Tree

/-- Reflexive CBN simulation follows from actual typing. -/
theorem irs14CbnBoth_refl {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy} (h : IrcHas Δ Γ M A) :
    irs14CbnBoth Δ Γ M M A := ⟨irs14CbnFundamental h, irs14CbnFundamental h⟩

/-- Every permitted typed context preserves both directed CBN simulations. -/
theorem irs14CbnCtx_binary {Δ Γ D G : List IrcTy} {A B : IrcTy}
    (K : irs14Ctx Δ Γ A D G B) {M N : IrcTm} (h : irs14CbnBoth Δ Γ M N A) :
    irs14CbnBoth D G (irs14Plug K M) (irs14Plug K N) B := by
  induction K with
  | hole => exact h
  | lam K ih => exact ⟨irs14CbnSem_lam ih.1, irs14CbnSem_lam ih.2⟩
  | appLeft K hN ih => exact ⟨irs14CbnSem_app ih.1 (irs14CbnFundamental hN),
      irs14CbnSem_app ih.2 (irs14CbnFundamental hN)⟩
  | appRight hN K ih => exact ⟨irs14CbnSem_app (irs14CbnFundamental hN) ih.1,
      irs14CbnSem_app (irs14CbnFundamental hN) ih.2⟩
  | pairLeft K hN ih => exact ⟨irs14CbnSem_pair ih.1 (irs14CbnFundamental hN),
      irs14CbnSem_pair ih.2 (irs14CbnFundamental hN)⟩
  | pairRight hN K ih => exact ⟨irs14CbnSem_pair (irs14CbnFundamental hN) ih.1,
      irs14CbnSem_pair (irs14CbnFundamental hN) ih.2⟩
  | fst K ih => exact ⟨irs14CbnSem_fst ih.1, irs14CbnSem_fst ih.2⟩
  | snd K ih => exact ⟨irs14CbnSem_snd ih.1, irs14CbnSem_snd ih.2⟩
  | iteCond K hN hP ih => exact ⟨irs14CbnSem_ite ih.1 (irs14CbnFundamental hN) (irs14CbnFundamental hP),
      irs14CbnSem_ite ih.2 (irs14CbnFundamental hN) (irs14CbnFundamental hP)⟩
  | iteTrue hN K hP ih => exact ⟨irs14CbnSem_ite (irs14CbnFundamental hN) ih.1 (irs14CbnFundamental hP),
      irs14CbnSem_ite (irs14CbnFundamental hN) ih.2 (irs14CbnFundamental hP)⟩
  | iteFalse hN hP K ih => exact ⟨irs14CbnSem_ite (irs14CbnFundamental hN) (irs14CbnFundamental hP) ih.1,
      irs14CbnSem_ite (irs14CbnFundamental hN) (irs14CbnFundamental hP) ih.2⟩
  | letboxArg K hN ih => exact ⟨irs14CbnSem_letbox ih.1 (irs14CbnFundamental hN),
      irs14CbnSem_letbox ih.2 (irs14CbnFundamental hN)⟩
  | letboxBody hN K ih => exact ⟨irs14CbnSem_letbox (irs14CbnFundamental hN) ih.1,
      irs14CbnSem_letbox (irs14CbnFundamental hN) ih.2⟩

/-- A closed Boolean simulation preserves exactly the observed result. -/
theorem irs14CbnClosed_bool {M N : IrcTm} (h : irs14CbnSem [] [] M N .bool)
    (δ : Nat → Tree) {γ r : Tree} (he : Eval (irs14CbnC δ M) γ r) (γ' : Tree) :
    Eval (irs14CbnC δ N) γ' r := by
  obtain ⟨m, hm⟩ := he.cost
  obtain ⟨s, hs, hrs⟩ := h m δ γ γ' (by intro i A hi; simp at hi) trivial r m hm (Nat.le_refl m)
  rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hs
  · exact hs

/-- Binary CBN equations are sound in every permitted Boolean closing context. -/
theorem irs14CbnObs_binary {Δ Γ : List IrcTy} {M N : IrcTm} {A : IrcTy}
    (h : irs14CbnBoth Δ Γ M N A) : irs14ObsEq irs14CbnC Δ Γ M N A := by
  intro K δ γ r
  have hk := irs14CbnCtx_binary K h
  exact ⟨fun he => irs14CbnClosed_bool hk.1 δ he γ,
    fun he => irs14CbnClosed_bool hk.2 δ he γ⟩

/-- Exact evaluation equations can replace the right side of a CBN simulation. -/
theorem irs14CbnSem_exact_right {Δ Γ : List IrcTy} {M N P : IrcTm} {A : IrcTy}
    (h : irs14CbnSem Δ Γ M N A)
    (he : ∀ δ γ r, Eval (irs14CbnC δ N) γ r ↔ Eval (irs14CbnC δ P) γ r) :
    irs14CbnSem Δ Γ M P A := by
  intro n δ γ γ' hδ hγ r m hev hm
  obtain ⟨s, hs, hrs⟩ := h n δ γ γ' hδ hγ r m hev hm
  exact ⟨s, (he δ γ' s).mp hs, hrs⟩

theorem irs14CbnExact {Δ Γ : List IrcTy} {M N : IrcTm} {A : IrcTy}
    (hM : IrcHas Δ Γ M A) (hN : IrcHas Δ Γ N A)
    (he : ∀ δ γ r, Eval (irs14CbnC δ M) γ r ↔ Eval (irs14CbnC δ N) γ r) :
    irs14CbnBoth Δ Γ M N A :=
  ⟨irs14CbnSem_exact_right (irs14CbnFundamental hM) he,
    irs14CbnSem_exact_right (irs14CbnFundamental hN) (fun δ γ r => (he δ γ r).symm)⟩

theorem irs14CbnForce_exact (c γ r : Tree) : Eval irs14Force (.fork c γ) r ↔ Eval c γ r := by
  constructor
  · intro h
    cases h with
    | s h1 h2 h3 =>
      cases h1.det (fstT_eval c γ)
      cases h2.det (sndT_eval c γ)
      exact h3
  · exact irs14Force_eval

theorem irs14CbnFstPair_exact (δ : Nat → Tree) (M N : IrcTm) (γ r : Tree) :
    Eval (irs14CbnC δ (.fst (.pair M N))) γ r ↔ Eval (irs14CbnC δ M) γ r := by
  constructor
  · intro h
    simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at h
    cases h with
    | s h1 h2 h3 =>
      cases h1
      cases h2 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (irs14Cbn_pair δ M N γ)
        cases g3.det (fstT_eval _ _)
        exact (irs14CbnForce_exact _ _ _).mp h3
  · intro h
    exact irs14Cbn_fst (irs14Cbn_pair δ M N γ) h

theorem irs14CbnSndPair_exact (δ : Nat → Tree) (M N : IrcTm) (γ r : Tree) :
    Eval (irs14CbnC δ (.snd (.pair M N))) γ r ↔ Eval (irs14CbnC δ N) γ r := by
  constructor
  · intro h
    simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at h
    cases h with
    | s h1 h2 h3 =>
      cases h1
      cases h2 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (irs14Cbn_pair δ M N γ)
        cases g3.det (sndT_eval _ _)
        exact (irs14CbnForce_exact _ _ _).mp h3
  · intro h
    exact irs14Cbn_snd (irs14Cbn_pair δ M N γ) h

theorem irs14CbnIteTrue_exact (δ : Nat → Tree) (M N : IrcTm) (γ r : Tree) :
    Eval (irs14CbnC δ (.ite .tru M N)) γ r ↔ Eval (irs14CbnC δ M) γ r := by
  constructor
  · intro h
    simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, ircTriT, IrcT.plug, IrcT.plug_ofTree] at h
    cases h with
    | s h1 h2 h3 =>
      cases h1 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (irs14Cbn_tru δ γ)
        cases h2.det (idT_eval γ)
        cases g3 with
        | tstem g4 => cases g4; exact h3
  · intro h
    exact Eval.s (Eval.s (Eval.k _ _) (irs14Cbn_tru δ γ) (Eval.tstem (Eval.k _ _))) (idT_eval γ) h

theorem irs14CbnIteFalse_exact (δ : Nat → Tree) (M N : IrcTm) (γ r : Tree) :
    Eval (irs14CbnC δ (.ite .fls M N)) γ r ↔ Eval (irs14CbnC δ N) γ r := by
  constructor
  · intro h
    simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, ircTriT, IrcT.plug, IrcT.plug_ofTree] at h
    cases h with
    | s h1 h2 h3 =>
      cases h1 with
      | s g1 g2 g3 =>
        cases g1
        cases g2.det (irs14Cbn_fls δ γ)
        cases h2.det (idT_eval γ)
        cases g3
        exact h3
  · intro h
    exact Eval.s (Eval.s (Eval.k _ _) (irs14Cbn_fls δ γ) (Eval.tleaf _ _ _)) (idT_eval γ) h

/-- **Every declared CBN equation preserves Boolean observations in all
permitted typed closing contexts**, including unrestricted beta and fix. -/
theorem irs14CbnEq_sound {Δ Γ : List IrcTy} {M N : IrcTm} {A : IrcTy}
    (h : irs14CbnEq Δ Γ M N A) : irs14ObsEq irs14CbnC Δ Γ M N A := by
  induction h with
  | refl ht => exact irs14CbnObs_binary (irs14CbnBoth_refl ht)
  | symm _ ih => exact irs14ObsEq_symm ih
  | trans _ _ ih ih' => exact irs14ObsEq_trans ih ih'
  | congr K _ ih => exact irs14ObsEq_context ih K
  | beta hM hN => exact irs14CbnObs_binary (irs14CbnBeta hM hN)
  | betaBox hM hN =>
    exact irs14CbnObs_binary
      (irs14CbnExact (.letbox (.box hM) hN) (irbBetaBox_typed hM hN)
        (fun δ γ r => irs14CbnBetaBox δ _ _ γ r))
  | fix hM => exact irs14CbnObs_binary (irs14CbnFixSource hM)
  | fst hM hN =>
    exact irs14CbnObs_binary
      (irs14CbnExact (.fst (.pair hM hN)) hM (fun δ γ r => irs14CbnFstPair_exact δ _ _ γ r))
  | snd hM hN =>
    exact irs14CbnObs_binary
      (irs14CbnExact (.snd (.pair hM hN)) hN (fun δ γ r => irs14CbnSndPair_exact δ _ _ γ r))
  | iteTrue hM hN =>
    exact irs14CbnObs_binary
      (irs14CbnExact (.ite .tru hM hN) hM (fun δ γ r => irs14CbnIteTrue_exact δ _ _ γ r))
  | iteFalse hM hN =>
    exact irs14CbnObs_binary
      (irs14CbnExact (.ite .fls hM hN) hN (fun δ γ r => irs14CbnIteFalse_exact δ _ _ γ r))

end TreeCalculus

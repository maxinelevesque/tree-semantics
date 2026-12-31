/-
# Termination-sensitive source closure and actual-tree adequacy

**`irs14CbnSource_completeC`** reconstructs a typed source evaluation from
any terminating actual tree run. Induction is lexicographic: strict tree-cost
descent for computation, finite modal-environment descent for literal code
jumps. **`irs14CbnAdequate`** gives both directions between the independent
source closure evaluator and actual tree execution for every well-typed
closure of the existing Boolean/product source fragment.

Not proved here. This direct compiler's primitive compares executable CBN
codes; it does not implement the separate injective-AST signature. The full
Nat/reified-source compiler and contextual source-equation soundness remain
separate obligations; no categorical naturality claim is made.
-/
import TreeCalculus.IntRecSourceMachineInverse

namespace TreeCalculus

open Tree
open Expr

/-- Costed actual execution of a source closure. -/
def irs14CbnClosRunC (a : irs14CbnClos) (r : Tree) (n : Nat) : Prop :=
  match a with
  | .mk M δ γ => EvalC (irs14CbnC (irs14CbnModalTree δ) M) (irs14CbnOrdTree γ) r n

def irs14CbnClosDepth : irs14CbnClos → Nat
  | .mk _ δ _ => irs14CbnModDepth δ

/-- Reverse simulation with an explicit secondary bound for zero-cost modal jumps. -/
theorem irs14CbnSource_complete_aux : ∀ n d a A r,
    irs14CbnClosDepth a ≤ d → irs14CbnClosHas a A → irs14CbnClosRunC a r n →
      ∃ v, irs14CbnSourceEval a v ∧ irs14CbnValTree v = r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    intro d
    induction d using Nat.strongRecOn with
    | _ d ihd =>
      intro a A r hd ha he
      have lower : ∀ {b B s k}, k < n → irs14CbnClosHas b B → irs14CbnClosRunC b s k →
          ∃ v, irs14CbnSourceEval b v ∧ irs14CbnValTree v = s := by
        intro b B s k hkn hb he
        exact ihn k hkn (irs14CbnClosDepth b) b B s (Nat.le_refl _) hb he
      cases a with
      | mk M δ γ =>
        cases ha with
        | mk ht hδ hγ =>
          change EvalC (irs14CbnC (irs14CbnModalTree δ) M) (irs14CbnOrdTree γ) r n at he
          cases ht with
          | mv hi =>
            obtain ⟨c, hc, hcT⟩ := irs14CbnModal_lookup hδ hi
            cases c with
            | mk Q δ' =>
              change EvalC (irs14CbnModalTree δ _) _ _ _ at he
              rw [irs14CbnCodeAt_tree hc] at he
              have hlt := irs14CbnModal_depth hc
              obtain ⟨v, hv, hvr⟩ := ihd (irs14CbnModDepth δ') (by
                change irs14CbnModDepth δ ≤ d at hd
                omega) (.mk Q δ' γ) A r (Nat.le_refl _)
                (irs14CbnCode_ambient hcT hγ) he
              exact ⟨v, .mv hc hv, hvr⟩
          | v hi =>
            obtain ⟨b, hb, hbT⟩ := irs14CbnOrd_lookup hγ hi
            simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | s e1 e2 e3 =>
              cases e1
              cases e2.eval.det (irs14CbnClosAt_tree hb)
              obtain ⟨k, hk, hkn⟩ := irs14CbnClosForce_invC e3
              obtain ⟨v, hv, hvr⟩ := lower (by omega) hbT hk
              exact ⟨v, .var hb hv, hvr⟩
          | lam hb =>
            cases he.eval.det (irs14Cbn_lam _ _ _ _)
            exact ⟨_, .lam, rfl⟩
          | @app Δ Γ X Y M N htM htN =>
            change EvalC (.fork (.stem (irs14CbnC (irs14CbnModalTree δ) M))
              ((irs14ThunkT (irs14CbnTmpl N)).plug (irs14CbnModalTree δ))) _ _ _ at he
            cases he with
            | s e1 e2 e3 =>
              cases e2.eval.det (irs14Thunk_eval _ _ _)
              obtain ⟨f, hf, hfr⟩ := lower (by omega) (.mk htM hδ hγ) e1
              rw [← hfr] at e3
              have hfT := irs14CbnSource_preserves hf (.mk htM hδ hγ)
              cases hfT with
              | fn hb hδ' hγ' =>
                obtain ⟨k, hk, heq⟩ := ircClo_apply_inv e3
                obtain ⟨v, hv, hvr⟩ := lower (by omega)
                  (.mk hb hδ' (.cons (.mk htN hδ hγ) hγ')) hk
                exact ⟨v, .appFn hf hv, hvr⟩
              | eq0 X =>
                cases e3.eval.det (irs14EqThunk_first _)
                exact ⟨_, .eqFirst hf, rfl⟩
              | eq1 hfirst =>
                obtain ⟨c, q, k, l, hforceC, hforceQ, hkn, hln, hr⟩ := irs14EqThunk_invC e3
                obtain ⟨k', hk', hkk⟩ := irs14CbnClosForce_invC hforceC
                obtain ⟨vC, hvC, hC⟩ := lower (by omega) hfirst hk'
                have htC := irs14CbnSource_preserves hvC hfirst
                cases htC with
                | code hcT =>
                  change irs14CbnCodeTree _ = c at hC
                  cases hC
                  obtain ⟨l', hl', hll⟩ := irs14CbnForce_invC hforceQ
                  obtain ⟨vQ, hvQ, hQ⟩ := lower (by omega) (.mk htN hδ hγ) hl'
                  have htQ := irs14CbnSource_preserves hvQ (.mk htN hδ hγ)
                  cases htQ with
                  | code hqT =>
                    change irs14CbnCodeTree _ = q at hQ
                    cases hQ
                    split at hr
                    · next heq => exact ⟨.tru, .eqTrue hf hvC hvQ heq, hr.symm⟩
                    · next heq => exact ⟨.fls, .eqFalse hf hvC hvQ heq, hr.symm⟩
          | pair htM htN =>
            cases he.eval.det (irs14Cbn_pair _ _ _ _)
            exact ⟨_, .pair, rfl⟩
          | fst htP =>
            simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | s e1 e2 e3 =>
              cases e1
              cases e2 with
              | s g1 g2 g3 =>
                cases g1
                obtain ⟨vP, hvP, hP⟩ := lower (by omega) (.mk htP hδ hγ) g2
                have htV := irs14CbnSource_preserves hvP (.mk htP hδ hγ)
                cases htV with
                | pair ha hb =>
                  cases hP
                  cases g3.eval.det (fstT_eval _ _)
                  obtain ⟨k, hk, hkn⟩ := irs14CbnClosForce_invC e3
                  obtain ⟨v, hv, hvr⟩ := lower (by omega) ha hk
                  exact ⟨v, .fst hvP hv, hvr⟩
          | snd htP =>
            simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | s e1 e2 e3 =>
              cases e1
              cases e2 with
              | s g1 g2 g3 =>
                cases g1
                obtain ⟨vP, hvP, hP⟩ := lower (by omega) (.mk htP hδ hγ) g2
                have htV := irs14CbnSource_preserves hvP (.mk htP hδ hγ)
                cases htV with
                | pair ha hb =>
                  cases hP
                  cases g3.eval.det (sndT_eval _ _)
                  obtain ⟨k, hk, hkn⟩ := irs14CbnClosForce_invC e3
                  obtain ⟨v, hv, hvr⟩ := lower (by omega) hb hk
                  exact ⟨v, .snd hvP hv, hvr⟩
          | tru =>
            cases he.eval.det (irs14Cbn_tru _ _)
            exact ⟨.tru, .tru, rfl⟩
          | fls =>
            cases he.eval.det (irs14Cbn_fls _ _)
            exact ⟨.fls, .fls, rfl⟩
          | ite htC htT htF =>
            simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, ircTriT,
              IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | s e1 e2 e3 =>
              cases e1 with
              | s g1 g2 g3 =>
                cases g1
                cases e2.eval.det (idT_eval _)
                obtain ⟨vC, hvC, hC⟩ := lower (by omega) (.mk htC hδ hγ) g2
                have htV := irs14CbnSource_preserves hvC (.mk htC hδ hγ)
                cases htV with
                | tru =>
                  cases hC
                  cases g3 with
                  | tstem g4 =>
                    cases g4
                    obtain ⟨v, hv, hvr⟩ := lower (by omega) (.mk htT hδ hγ) e3
                    exact ⟨v, .iteTrue hvC hv, hvr⟩
                | fls =>
                  cases hC
                  cases g3
                  obtain ⟨v, hv, hvr⟩ := lower (by omega) (.mk htF hδ hγ) e3
                  exact ⟨v, .iteFalse hvC hv, hvr⟩
          | box htB =>
            cases he.eval.det (irs14Cbn_box _ _ _)
            exact ⟨_, .box, rfl⟩
          | letbox htM htN =>
            simp only [irs14CbnC, irs14CbnTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | @s _ _ _ _ _ _ n1 n2 n3 e1 e2 e3 =>
              cases e1 with
              | s g1 g2 g3 =>
                cases g1
                cases e2.eval.det (idT_eval _)
                obtain ⟨vC, hvC, hC⟩ := lower (by omega) (.mk htM hδ hγ) g2
                have htV := irs14CbnSource_preserves hvC (.mk htM hδ hγ)
                cases htV with
                | code hcT =>
                  cases hC
                  cases g3.eval.det (ircBuild_eval _ _ _)
                  obtain ⟨v, hv, hvr⟩ := lower (k := n3) (by omega) (.mk htN (.cons hcT hδ) hγ)
                    (by simpa only [irs14CbnClosRunC, irs14CbnModalTree_cons, irs14CbnValTree, irs14CbnC] using e3)
                  exact ⟨v, .letbox hvC hv, hvr⟩
          | fix htB =>
            obtain ⟨k, hk, hkn⟩ := irs14CbnFix_unfoldC he
            obtain ⟨v, hv, hvr⟩ := lower hkn
              (.mk htB hδ (.cons (.mk (.box (.fix htB)) hδ .nil) .nil)) hk
            exact ⟨v, .fix hv, hvr⟩
          | eqc =>
            cases he.eval.det (irs14Cbn_eqc _ _ _)
            exact ⟨_, .eqc, rfl⟩

/-- **Actual terminating tree execution reconstructs typed source evaluation.** -/
theorem irs14CbnSource_completeC {a : irs14CbnClos} {A : IrcTy} {r : Tree} {n : Nat}
    (ha : irs14CbnClosHas a A) (he : irs14CbnClosRunC a r n) :
    ∃ v, irs14CbnSourceEval a v ∧ irs14CbnValTree v = r :=
  irs14CbnSource_complete_aux n (irs14CbnClosDepth a) a A r (Nat.le_refl _) ha he

/-- **Two-way source closure / actual-tree operational adequacy.** -/
theorem irs14CbnAdequate {a : irs14CbnClos} {A : IrcTy} (ha : irs14CbnClosHas a A) (r : Tree) :
    irs14CbnClosRuns a r ↔ ∃ v, irs14CbnSourceEval a v ∧ irs14CbnValTree v = r := by
  constructor
  · intro he
    cases a with
    | mk M δ γ =>
      obtain ⟨n, hn⟩ := he.cost
      exact irs14CbnSource_completeC ha hn
  · rintro ⟨v, hv, rfl⟩
    exact irs14CbnSource_sound hv

end TreeCalculus

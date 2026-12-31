/-
# Two-way adequacy for the full-ground paired-code compiler

**`irs14FullSource_completeC`** reconstructs a typed independent source
closure evaluation from actual terminating tree execution, using actual cost
and finite modal-environment depth. **`irs14FullAdequate`** gives both
operational directions for every full Bool/Nat/product/arrow/box source
closure, including recursive functions and the declared source-AST primitive.

Not proved here. Two-way operational adequacy does not supply the separate
permitted-context source-equation theorem or categorical naturality claim.
-/
import TreeCalculus.IntRecSourceFullInverse

namespace TreeCalculus

open Tree
open Expr

/-- Costed actual execution of a source closure. -/
def irs14FullClosRunC (a : irs14FullClos) (r : Tree) (n : Nat) : Prop :=
  match a with
  | .mk M δ γ => EvalC (irs14FullC (irs14FullModalTree δ) M) (irs14FullOrdTree γ) r n

def irs14FullClosDepth : irs14FullClos → Nat
  | .mk _ δ _ => irs14FullModDepth δ

/-- Reverse simulation with an explicit secondary bound for zero-cost modal jumps. -/
theorem irs14FullSource_complete_aux : ∀ n d a A r,
    irs14FullClosDepth a ≤ d → irs14FullClosHas a A → irs14FullClosRunC a r n →
      ∃ v, irs14FullSourceEval a v ∧ irs14FullValTree v = r := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    intro d
    induction d using Nat.strongRecOn with
    | _ d ihd =>
      intro a A r hd ha he
      have lower : ∀ {b B s k}, k < n → irs14FullClosHas b B → irs14FullClosRunC b s k →
          ∃ v, irs14FullSourceEval b v ∧ irs14FullValTree v = s := by
        intro b B s k hkn hb he
        exact ihn k hkn (irs14FullClosDepth b) b B s (Nat.le_refl _) hb he
      cases a with
      | mk M δ γ =>
        cases ha with
        | mk ht hδ hγ =>
          change EvalC (irs14FullC (irs14FullModalTree δ) M) (irs14FullOrdTree γ) r n at he
          cases ht with
          | mv hi =>
            obtain ⟨c, hc, hcT⟩ := irs14FullModal_lookup hδ hi
            cases c with
            | mk Q δ' =>
              change EvalC (irs14FullModalTree δ _) _ _ _ at he
              rw [irs14FullCodeAt_exec hc] at he
              have hlt := irs14FullModal_depth hc
              obtain ⟨v, hv, hvr⟩ := ihd (irs14FullModDepth δ') (by
                change irs14FullModDepth δ ≤ d at hd
                omega) (.mk Q δ' γ) A r (Nat.le_refl _)
                (irs14FullCode_ambient hcT hγ) he
              exact ⟨v, .mv hc hv, hvr⟩
          | v hi =>
            obtain ⟨b, hb, hbT⟩ := irs14FullOrd_lookup hγ hi
            simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | s e1 e2 e3 =>
              cases e1
              cases e2.eval.det (irs14FullClosAt_tree hb)
              obtain ⟨k, hk, hkn⟩ := irs14FullClosForce_invC e3
              obtain ⟨v, hv, hvr⟩ := lower (by omega) hbT hk
              exact ⟨v, .var hb hv, hvr⟩
          | lam hb =>
            cases he.eval.det (irs14Full_lam _ _ _ _)
            exact ⟨_, .lam, rfl⟩
          | @app Δ Γ X Y M N htM htN =>
            change EvalC (.fork (.stem (irs14FullC (irs14FullModalTree δ) M))
              ((irs14ThunkT (irs14FullTmpl N)).plug (irs14FullModalTree δ))) _ _ _ at he
            cases he with
            | s e1 e2 e3 =>
              cases e2.eval.det (irs14Thunk_eval _ _ _)
              obtain ⟨f, hf, hfr⟩ := lower (by omega) (.mk htM hδ hγ) e1
              rw [← hfr] at e3
              have hfT := irs14FullSource_preserves hf (.mk htM hδ hγ)
              cases hfT with
              | fn hb hδ' hγ' =>
                obtain ⟨k, hk, heq⟩ := ircClo_apply_inv e3
                obtain ⟨v, hv, hvr⟩ := lower (by omega)
                  (.mk hb hδ' (.cons (.mk htN hδ hγ) hγ')) hk
                exact ⟨v, .appFn hf hv, hvr⟩
              | eq0 X =>
                cases e3.eval.det (irs14AstEq_first _)
                exact ⟨_, .eqFirst hf, rfl⟩
              | eq1 hfirst =>
                obtain ⟨c, q, ast, ast', k, l, hforceC, hforceQ, hAst, hAst', hkn, hln, hr⟩ := irs14AstEq_invC e3
                obtain ⟨k', hk', hkk⟩ := irs14FullClosForce_invC hforceC
                obtain ⟨vC, hvC, hC⟩ := lower (by omega) hfirst hk'
                have htC := irs14FullSource_preserves hvC hfirst
                cases htC with
                | @code c hcA hcT =>
                  change irs14FullCodeTree c = _ at hC
                  cases hC
                  cases hAst.det (fstT_eval _ _)
                  obtain ⟨l', hl', hll⟩ := irs14CbnForce_invC hforceQ
                  obtain ⟨vQ, hvQ, hQ⟩ := lower (by omega) (.mk htN hδ hγ) hl'
                  have htQ := irs14FullSource_preserves hvQ (.mk htN hδ hγ)
                  cases htQ with
                  | @code q hqA hqT =>
                    change irs14FullCodeTree q = _ at hQ
                    cases hQ
                    cases hAst'.det (fstT_eval _ _)
                    split at hr
                    · next heq =>
                      exact ⟨.tru, .eqTrue hf hvC hvQ ((irs14TmCode_inj _ _).mp heq), hr.symm⟩
                    · next heq =>
                      exact ⟨.fls, .eqFalse hf hvC hvQ (fun hh => heq (congrArg irs14TmCode hh)), hr.symm⟩
              | succ =>
                obtain ⟨vN, k, hforce, hkn, hop⟩ := irs14NatThunk_invC e3
                obtain ⟨k', hk', hkk⟩ := irs14CbnForce_invC hforce
                obtain ⟨v, hv, hvr⟩ := lower (by omega) (.mk htN hδ hγ) hk'
                have htV := irs14FullSource_preserves hv (.mk htN hδ hγ)
                cases htV with
                | nat q =>
                  cases hvr
                  cases hop.det (Eval.leaf (num q))
                  exact ⟨_, .appSucc hf hv, rfl⟩
              | pred =>
                obtain ⟨vN, k, hforce, hkn, hop⟩ := irs14NatThunk_invC e3
                obtain ⟨k', hk', hkk⟩ := irs14CbnForce_invC hforce
                obtain ⟨v, hv, hvr⟩ := lower (by omega) (.mk htN hδ hγ) hk'
                have htV := irs14FullSource_preserves hv (.mk htN hδ hγ)
                cases htV with
                | nat q =>
                  cases hvr
                  cases q with
                  | zero =>
                    cases hop.det (Eval.tleaf _ _ _)
                    exact ⟨_, .appPred hf hv, rfl⟩
                  | succ q =>
                    cases hop.det (Eval.tstem (idT_eval _))
                    exact ⟨_, .appPred hf hv, rfl⟩
              | iszero =>
                obtain ⟨vN, k, hforce, hkn, hop⟩ := irs14NatThunk_invC e3
                obtain ⟨k', hk', hkk⟩ := irs14CbnForce_invC hforce
                obtain ⟨v, hv, hvr⟩ := lower (by omega) (.mk htN hδ hγ) hk'
                have htV := irs14FullSource_preserves hv (.mk htN hδ hγ)
                cases htV with
                | nat q =>
                  cases hvr
                  cases q with
                  | zero =>
                    cases hop.det (Eval.tleaf _ _ _)
                    exact ⟨_, .appZeroTrue hf hv, rfl⟩
                  | succ q =>
                    cases hop.det (Eval.tstem (Eval.k _ _))
                    exact ⟨_, .appZeroFalse hf hv, rfl⟩
          | pair htM htN =>
            cases he.eval.det (irs14Full_pair _ _ _ _)
            exact ⟨_, .pair, rfl⟩
          | fst htP =>
            simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | s e1 e2 e3 =>
              cases e1
              cases e2 with
              | s g1 g2 g3 =>
                cases g1
                obtain ⟨vP, hvP, hP⟩ := lower (by omega) (.mk htP hδ hγ) g2
                have htV := irs14FullSource_preserves hvP (.mk htP hδ hγ)
                cases htV with
                | pair ha hb =>
                  cases hP
                  cases g3.eval.det (fstT_eval _ _)
                  obtain ⟨k, hk, hkn⟩ := irs14FullClosForce_invC e3
                  obtain ⟨v, hv, hvr⟩ := lower (by omega) ha hk
                  exact ⟨v, .fst hvP hv, hvr⟩
          | snd htP =>
            simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | s e1 e2 e3 =>
              cases e1
              cases e2 with
              | s g1 g2 g3 =>
                cases g1
                obtain ⟨vP, hvP, hP⟩ := lower (by omega) (.mk htP hδ hγ) g2
                have htV := irs14FullSource_preserves hvP (.mk htP hδ hγ)
                cases htV with
                | pair ha hb =>
                  cases hP
                  cases g3.eval.det (sndT_eval _ _)
                  obtain ⟨k, hk, hkn⟩ := irs14FullClosForce_invC e3
                  obtain ⟨v, hv, hvr⟩ := lower (by omega) hb hk
                  exact ⟨v, .snd hvP hv, hvr⟩
          | tru =>
            cases he.eval.det (irs14Full_tru _ _)
            exact ⟨.tru, .tru, rfl⟩
          | fls =>
            cases he.eval.det (irs14Full_fls _ _)
            exact ⟨.fls, .fls, rfl⟩
          | ite htC htT htF =>
            simp only [irs14FullC, irs14FullTmpl, ircS, ircK, ircTriT,
              IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | s e1 e2 e3 =>
              cases e1 with
              | s g1 g2 g3 =>
                cases g1
                cases e2.eval.det (idT_eval _)
                obtain ⟨vC, hvC, hC⟩ := lower (by omega) (.mk htC hδ hγ) g2
                have htV := irs14FullSource_preserves hvC (.mk htC hδ hγ)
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
            cases he.eval.det (irs14Full_box _ _ _)
            refine ⟨_, .box, ?_⟩
            simp only [irs14FullValTree, irs14FullCodeTree, irs14FullCodeExec, irs14FullCodeAst_eq]
          | letbox htM htN =>
            simp only [irs14FullC, irs14FullTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree] at he
            cases he with
            | @s _ _ _ _ _ _ n1 n2 n3 e1 e2 e3 =>
              cases e1 with
              | s g1 g2 g3 =>
                cases g1
                cases e2.eval.det (idT_eval _)
                obtain ⟨vC, hvC, hC⟩ := lower (by omega) (.mk htM hδ hγ) g2
                have htV := irs14FullSource_preserves hvC (.mk htM hδ hγ)
                cases htV with
                | code hcT =>
                  cases hC
                  cases g3.eval.det (irs14Build2_eval _ _ _ _)
                  obtain ⟨v, hv, hvr⟩ := lower (k := n3) (by omega) (.mk htN (.cons hcT hδ) hγ)
                    (by simpa only [irs14FullClosRunC, irs14FullModalTree_cons, irs14FullValTree, irs14FullCodeTree, irs14FullC] using e3)
                  exact ⟨v, .letbox hvC hv, hvr⟩
          | fix htB =>
            obtain ⟨k, hk, hkn⟩ := irs14FullFix_unfoldC he
            obtain ⟨v, hv, hvr⟩ := lower hkn
              (.mk htB hδ (.cons (.mk (.box (.fix htB)) hδ .nil) .nil)) hk
            exact ⟨v, .fix hv, hvr⟩
          | eqc =>
            cases he.eval.det (irs14FullSource_sound (.eqc (δ := δ) (γ := γ)))
            exact ⟨_, .eqc, rfl⟩
          | numeral q =>
            cases he.eval.det (irs14Full_numeral _ _ q)
            exact ⟨_, .numeral q, rfl⟩
          | succ =>
            cases he.eval.det (irs14FullSource_sound (.succ (δ := δ) (γ := γ)))
            exact ⟨_, .succ, rfl⟩
          | pred =>
            cases he.eval.det (irs14FullSource_sound (.pred (δ := δ) (γ := γ)))
            exact ⟨_, .pred, rfl⟩
          | iszero =>
            cases he.eval.det (irs14FullSource_sound (.iszero (δ := δ) (γ := γ)))
            exact ⟨_, .iszero, rfl⟩

/-- **Actual terminating tree execution reconstructs typed source evaluation.** -/
theorem irs14FullSource_completeC {a : irs14FullClos} {A : irs14Ty} {r : Tree} {n : Nat}
    (ha : irs14FullClosHas a A) (he : irs14FullClosRunC a r n) :
    ∃ v, irs14FullSourceEval a v ∧ irs14FullValTree v = r :=
  irs14FullSource_complete_aux n (irs14FullClosDepth a) a A r (Nat.le_refl _) ha he

/-- **Two-way source closure / actual-tree operational adequacy.** -/
theorem irs14FullAdequate {a : irs14FullClos} {A : irs14Ty} (ha : irs14FullClosHas a A) (r : Tree) :
    irs14FullClosRuns a r ↔ ∃ v, irs14FullSourceEval a v ∧ irs14FullValTree v = r := by
  constructor
  · intro he
    cases a with
    | mk M δ γ =>
      obtain ⟨n, hn⟩ := he.cost
      exact irs14FullSource_completeC ha hn
  · rintro ⟨v, hv, rfl⟩
    exact irs14FullSource_sound hv

end TreeCalculus

/-
# Stage-indexed boxes: a program model with a non-trivial box equality

A model of `gblPres` (`GatBoxFix`: the type theory `TT.pres` with grades and
their addition, the box `□ₙ A`, delays, guarded steps, Löb with its
fixed-point equation, `done?` and the total box) whose contexts, types, terms
and substitutions are trees, so the extension is consistent
(`gblConsistent`).

**How it is built.** As `gbModel` (`GatBoxModel`), over the codes of
`GatBoxFixCore`, whose modal codes now denote stage-indexed PERs: below
position 73 the operations are those of `gpModel`, and the proof that the 73
declarations hold is that of `gpModel_isModel` run again over the new code
universe (`gblModel_isModelTT`). A grade is the numeral `stemⁿ △`, and `n + m`
is `gblPlus`; the operations are the programs of `GatBoxFixSem`.

**What changed from `gbModel`.** There, every element of a partial box was
equal to every other, so every equation between boxes held and none said
anything. Here two elements of `□ₙ A` are equal exactly when they agree at
the first `n` stages; `now true` and `now false` are different in `□₁ Bool`
(`GatBoxFixFacts`), and the equations of `gblExtra` are checked against this
equality, among them Löb's fixed-point equation (axiom 100,
`gblUnfold_rel`).

* `gblConPER`, `gblTyPER`, `gblTmPER`, `gblSort`, `gblOp`, **`gblModel`**   the model
* `gblModel_isModelTT`            the 73 declarations of `TT.pres` hold
* `gblTm_box`, `gblTm_gd`, `gblTm_tbox`, `gblTm_tgd`   terms of the modal types
* **`gblExtra_holds`**            the thirty-seven new declarations hold
* **`gblModel_isModel`**, `gblModel_sound`, **`gblConsistent`**   `gblModel` is a model of all
                                  110 declarations of `gblPres`; soundness; `◇ ⊢ true = false :
                                  Bool` is not derivable

Not proved here. The consequences for derivability (grades seen through
equations, non-derivable equations, the total-Löb boundary) are in
`GatBoxFixFacts`. As in `gpModel`, the relations are Lean propositions, not
realized by trees, and the model has junk (every tree is a context, unknown
operations give `△`). `gblModel` and `gbModel` are not related by a theorem;
they share the operation definitions and the proof structure for `TT.pres`
(this module repeats `GatBoxModel`'s proof after renaming), but their codes,
hence their semantic carriers, differ.
-/
import TreeCalculus.GatBoxFixSem
import TreeCalculus.GatBoxFix

namespace TreeCalculus
namespace Gat

open Tree

/-! ## The model -/

/-- Contexts with their equality. -/
def gblConPER : PER where
  rel := gblConRel
  symm := fun h p q => (h p q).symm
  trans := fun h1 h2 p q => (h1 p q).trans (h2 p q)

/-- Types over `R` with their equality. -/
def gblTyPER (R : PER) : PER where
  rel := gblTyRel R
  symm := gblTyU_symm
  trans := gblTyU_trans

/-- Terms of type `a` over `R` with their equality. -/
def gblTmPER (R : PER) (a : Tree) : PER where
  rel := gblTmRel R a
  symm := gblTmRel_symm
  trans := gblTmRel_trans

/-- **The sorts**: `Con` (0), `Sub Γ Δ` (1), `Ty Γ` (2), `Tm Γ A` (3),
`Fam Γ A = Ty (Γ.A)` (71) and the grades `Gr` (73), each a PER on trees. The
box types need no sorts of their own: they are types. -/
def gblSort : Nat → List Tree → PER
  | 0, _ => gblConPER
  | 1, as => (gblCtxEl (as.getD 0 .leaf)).arrow (gblCtxEl (as.getD 1 .leaf))
  | 2, as => gblTyPER (gblCtxEl (as.getD 0 .leaf))
  | 3, as => gblTmPER (gblCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf)
  | 71, as => gblTyPER (gblCtxEl (.fork (as.getD 0 .leaf) (as.getD 1 .leaf)))
  | 73, _ => gdGrPER
  | _, _ => grEmpty

/-- **The operations**, at the positions of `gblPres` (and of `gblPresT`), on
the arguments of each declaration's context: those of `gpModel` below 73,
then grades as numerals with `gblPlus`, the box types as programs computing
modal codes, `löb` (and `löbT`) as `K fixT`, the rest as in `GatBoxFixSem`. -/
def gblOp : Nat → List Tree → Tree
  | 4, _ => idT
  | 5, as => compT (as.getD 4 .leaf) (as.getD 3 .leaf)
  | 9, as => compT (as.getD 2 .leaf) (as.getD 3 .leaf)
  | 12, as => compT (as.getD 3 .leaf) (as.getD 4 .leaf)
  | 14, as => .fork (as.getD 0 .leaf) (as.getD 1 .leaf)
  | 15, _ => fstT
  | 16, _ => sndT
  | 17, as => pairT (as.getD 3 .leaf) (as.getD 4 .leaf)
  | 21, _ => .leaf
  | 22, _ => .fork .leaf .leaf
  | 26, as => gpPiP (as.getD 1 .leaf) (as.getD 2 .leaf)
  | 27, as => curryT (as.getD 3 .leaf)
  | 28, as => uncurryT (as.getD 3 .leaf)
  | 31, as => gpLiftP (as.getD 3 .leaf)
  | 35, as => pairT idT (as.getD 2 .leaf)
  | 37, as => compT (uncurryT (as.getD 3 .leaf)) (pairT idT (as.getD 4 .leaf))
  | 39, as => gpSgP (as.getD 1 .leaf) (as.getD 2 .leaf)
  | 40, as => pairT (as.getD 3 .leaf) (as.getD 4 .leaf)
  | 41, as => compT fstT (as.getD 3 .leaf)
  | 42, as => compT sndT (as.getD 3 .leaf)
  | 48, _ => .fork .leaf .leaf
  | 50, _ => .fork .leaf tt
  | 51, _ => .fork .leaf ff
  | 54, as => gpIfP (as.getD 2 .leaf) (as.getD 3 .leaf) (as.getD 4 .leaf)
  | 58, _ => .fork .leaf (.stem .leaf)
  | 60, as => as.getD 1 .leaf
  | 62, as => gpPiP (as.getD 1 .leaf) (as.getD 2 .leaf)
  | 65, as => gpSgP (as.getD 1 .leaf) (as.getD 2 .leaf)
  | 68, _ => .fork .leaf .leaf
  | 74, _ => .leaf
  | 75, as => .stem (as.getD 0 .leaf)
  | 76, as => gblPlus (as.getD 0 .leaf) (as.getD 1 .leaf)
  | 79, as => gblModP gblTag0 (as.getD 2 .leaf) (as.getD 1 .leaf)
  | 81, as => gblNowP (as.getD 3 .leaf)
  | 82, as => gblLaterP (as.getD 3 .leaf)
  | 83, as => as.getD 3 .leaf
  | 84, as => gblMapP (as.getD 4 .leaf) (as.getD 5 .leaf)
  | 88, as => gblDelayP (as.getD 3 .leaf) (as.getD 4 .leaf)
  | 92, as => gblModP gblTag1 (as.getD 2 .leaf) (as.getD 1 .leaf)
  | 94, as => gblLmapP (as.getD 3 .leaf)
  | 95, as => gdLkP (as.getD 3 .leaf)
  | 96, as => gblApP (as.getD 3 .leaf) (as.getD 4 .leaf)
  | 99, _ => .fork .leaf fixT
  | 101, as => gblDoneP (as.getD 2 .leaf) (as.getD 3 .leaf)
  | 105, as => gblModP gblTag2 (as.getD 2 .leaf) (as.getD 1 .leaf)
  | 107, as => gblNowP (as.getD 3 .leaf)
  | 108, as => as.getD 3 .leaf
  | 110, as => gblModP gblTag3 (as.getD 2 .leaf) (as.getD 1 .leaf)
  | 111, _ => .fork .leaf idT
  | 112, _ => .fork .leaf fixT
  | _, _ => .leaf

/-- **The program model of the type theory with stage-indexed boxes.** -/
def gblModel : Model Tree := ⟨fun S as => (gblSort S as).rel, gblOp⟩

@[simp] theorem gblModel_rel0 (as : List Tree) (g g' : Tree) :
    gblModel.rel 0 as g g' ↔ gblConRel g g' := Iff.rfl
@[simp] theorem gblModel_rel1 (as : List Tree) (f f' : Tree) :
    gblModel.rel 1 as f f' ↔
      ((gblCtxEl (as.getD 0 .leaf)).arrow (gblCtxEl (as.getD 1 .leaf))).rel f f' := Iff.rfl
@[simp] theorem gblModel_rel2 (as : List Tree) (a a' : Tree) :
    gblModel.rel 2 as a a' ↔ gblTyRel (gblCtxEl (as.getD 0 .leaf)) a a' := Iff.rfl
@[simp] theorem gblModel_rel3 (as : List Tree) (t t' : Tree) :
    gblModel.rel 3 as t t' ↔ gblTmRel (gblCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf) t t' := Iff.rfl
@[simp] theorem gblModel_rel71 (as : List Tree) (a a' : Tree) :
    gblModel.rel 71 as a a' ↔
      gblTyRel (gblCtxEl (.fork (as.getD 0 .leaf) (as.getD 1 .leaf))) a a' := Iff.rfl

theorem gblModel_op4 (as : List Tree) : gblModel.op 4 as = idT := rfl
theorem gblModel_op5 (as : List Tree) :
    gblModel.op 5 as = compT (as.getD 4 .leaf) (as.getD 3 .leaf) := rfl
theorem gblModel_op9 (as : List Tree) :
    gblModel.op 9 as = compT (as.getD 2 .leaf) (as.getD 3 .leaf) := rfl
theorem gblModel_op12 (as : List Tree) :
    gblModel.op 12 as = compT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gblModel_op14 (as : List Tree) :
    gblModel.op 14 as = .fork (as.getD 0 .leaf) (as.getD 1 .leaf) := rfl
theorem gblModel_op15 (as : List Tree) : gblModel.op 15 as = fstT := rfl
theorem gblModel_op16 (as : List Tree) : gblModel.op 16 as = sndT := rfl
theorem gblModel_op17 (as : List Tree) :
    gblModel.op 17 as = pairT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gblModel_op21 (as : List Tree) : gblModel.op 21 as = .leaf := rfl
theorem gblModel_op22 (as : List Tree) : gblModel.op 22 as = .fork .leaf .leaf := rfl
theorem gblModel_op26 (as : List Tree) :
    gblModel.op 26 as = gpPiP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gblModel_op27 (as : List Tree) : gblModel.op 27 as = curryT (as.getD 3 .leaf) := rfl
theorem gblModel_op28 (as : List Tree) : gblModel.op 28 as = uncurryT (as.getD 3 .leaf) := rfl
theorem gblModel_op31 (as : List Tree) : gblModel.op 31 as = gpLiftP (as.getD 3 .leaf) := rfl
theorem gblModel_op35 (as : List Tree) : gblModel.op 35 as = pairT idT (as.getD 2 .leaf) := rfl
theorem gblModel_op37 (as : List Tree) :
    gblModel.op 37 as = compT (uncurryT (as.getD 3 .leaf)) (pairT idT (as.getD 4 .leaf)) := rfl
theorem gblModel_op39 (as : List Tree) :
    gblModel.op 39 as = gpSgP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gblModel_op40 (as : List Tree) :
    gblModel.op 40 as = pairT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gblModel_op41 (as : List Tree) : gblModel.op 41 as = compT fstT (as.getD 3 .leaf) := rfl
theorem gblModel_op42 (as : List Tree) : gblModel.op 42 as = compT sndT (as.getD 3 .leaf) := rfl
theorem gblModel_op48 (as : List Tree) : gblModel.op 48 as = .fork .leaf .leaf := rfl
theorem gblModel_op50 (as : List Tree) : gblModel.op 50 as = .fork .leaf tt := rfl
theorem gblModel_op51 (as : List Tree) : gblModel.op 51 as = .fork .leaf ff := rfl
theorem gblModel_op54 (as : List Tree) :
    gblModel.op 54 as = gpIfP (as.getD 2 .leaf) (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gblModel_op58 (as : List Tree) : gblModel.op 58 as = .fork .leaf (.stem .leaf) := rfl
theorem gblModel_op60 (as : List Tree) : gblModel.op 60 as = as.getD 1 .leaf := rfl
theorem gblModel_op62 (as : List Tree) :
    gblModel.op 62 as = gpPiP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gblModel_op65 (as : List Tree) :
    gblModel.op 65 as = gpSgP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gblModel_op68 (as : List Tree) : gblModel.op 68 as = .fork .leaf .leaf := rfl

/-! ## Checking the declarations -/

/-- Unfold the syntax of `TT.pres` and the model, everywhere. -/
macro "gbl_simp" : tactic => `(tactic| simp only [Nat.reduceAdd, Model.srel, Model.ev_op,
  Model.ev_var, Model.evL_cons, Model.evL_nil, List.getD_cons_zero, List.getD_cons_succ, gblModel_rel0,
  gblModel_rel1, gblModel_rel2, gblModel_rel3, gblModel_rel71, gblModel_op4, gblModel_op5, gblModel_op9,
  gblModel_op12, gblModel_op14, gblModel_op15, gblModel_op16, gblModel_op17, gblModel_op21,
  gblModel_op22, gblModel_op26, gblModel_op27, gblModel_op28, gblModel_op31, gblModel_op35,
  gblModel_op37, gblModel_op39, gblModel_op40, gblModel_op41, gblModel_op42, gblModel_op48,
  gblModel_op50, gblModel_op51, gblModel_op54, gblModel_op58, gblModel_op60, gblModel_op62,
  gblModel_op65, gblModel_op68, gblCtxEl_fork, gblCtxEl_leaf, Examples.CwF.Con, Examples.CwF.Sub,
  Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.idS, Examples.CwF.compS, Examples.CwF.tySub,
  Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS, Examples.CwF.qS, Examples.CwF.pair,
  Examples.TT.emp, Examples.TT.epsS, Examples.TT.piTy, Examples.TT.lamTm, Examples.TT.appTm,
  Examples.TT.liftS, Examples.TT.sgS, Examples.TT.aplTm, Examples.TT.sgTy, Examples.TT.prTm,
  Examples.TT.fstTm, Examples.TT.sndTm, Examples.TT.boolTy, Examples.TT.trueTm,
  Examples.TT.falseTm, Examples.TT.ifTm, Examples.TT.uTy, Examples.TT.elTy, Examples.TT.piCode,
  Examples.TT.sgCode, Examples.TT.boolCode, Examples.TT.famS, Examples.TT.e01,
  Examples.TT.aSig3, Examples.TT.aSig4, Examples.TT.bLift4, Examples.TT.boolE, Examples.TT.sgB,
  Examples.TT.elE, Examples.TT.aSigU, Examples.TT.bLiftU, Examples.TT.cLift, Examples.TT.cAt]
  at *)

/-- Unfold the environments of an operation or sort declaration. -/
macro "gbl_env" h:ident : tactic => `(tactic| simp only [Model.envRel, Examples.CwF.pairCtx,
  Examples.TT.piCtx, Examples.TT.liftCtx, Examples.TT.subCtx, Examples.TT.codeCtx,
  Examples.TT.codeSubCtx, Examples.TT.ifCtx4, Examples.TT.ifCtx, Examples.TT.ifSubCtx,
  List.cons_append, List.nil_append, grArgsRel_cons, grArgsRel_nil] at $h:ident)

/-- Unfold the environments of an axiom. -/
macro "gbl_envd" h:ident : tactic => `(tactic| simp only [Model.envRel, Examples.CwF.pairCtx,
  Examples.TT.piCtx, Examples.TT.liftCtx, Examples.TT.subCtx, Examples.TT.codeCtx,
  Examples.TT.codeSubCtx, Examples.TT.ifCtx4, Examples.TT.ifCtx, Examples.TT.ifSubCtx,
  List.cons_append, List.nil_append, grArgsRel_cons_diag, grArgsRel_nil_diag] at $h:ident)

set_option maxHeartbeats 4000000 in
/-- **The 73 declarations of `TT.pres` hold in `gblModel`**: the proof of
`gpModel_isModel`, over the codes of `GatBoxFixCore`. -/
theorem gblModel_isModelTT : gblModel.IsModel Examples.TT.pres where
  symm := fun S as _ _ h => (gblSort S as).symm h
  trans := fun S as _ _ _ h1 h2 => (gblSort S as).trans h1 h2
  decl := by
    intro k D hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      <;> simp [Examples.TT.pres, Examples.CwF.pres, Examples.TT.extra, Examples.TT.extraCwF,
        Examples.TT.extraTT] at hk <;> subst hk
    · -- 0 `Con`
      intro ρ ρ' _ x y
      exact Iff.rfl
    · -- 1 `Sub Γ Δ`
      intro ρ ρ' hρ x y
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, d, _, d', _, rfl, rfl, hd, rfl, rfl⟩ := hρ
      gbl_simp
      rw [gblCtxEl_congr hg, gblCtxEl_congr hd]
    · -- 2 `Ty Γ`
      intro ρ ρ' hρ x y
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, rfl, rfl⟩ := hρ
      gbl_simp
      rw [gblCtxEl_congr hg]
    · -- 3 `Tm Γ A`
      intro ρ ρ' hρ x y
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gbl_simp
      rw [← gblCtxEl_congr hg]
      exact gblTmRel_congr ha
    · -- 4 `id`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gbl_simp
      exact id_typed _
    · -- 5 composition
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, t, _, t', _, rfl, rfl, -,
        s, _, s', _, rfl, rfl, hs, u, _, u', _, rfl, rfl, hu, rfl, rfl⟩ := hρ
      gbl_simp
      exact comp_typed hs hu
    · -- 6 `σ ∘ id = σ`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact grArrow_comp_id hs
    · -- 7 `id ∘ σ = σ`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact grArrow_id_comp hs
    · -- 8 associativity
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨a, _, rfl, -, b, _, rfl, -, c, _, rfl, -, d, _, rfl, -,
        f, _, rfl, hf, g, _, rfl, hg, h, _, rfl, hh, rfl⟩ := hρ
      gbl_simp
      exact grArrow_assoc hf hg hh
    · -- 9 `A[σ]`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblTyU_comp hs ha
    · -- 10 `A[id] = A`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, rfl⟩ := hρ
      gbl_simp
      exact gblTyU_comp_id ha
    · -- 11 `A[τ ∘ σ] = A[τ][σ]`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha,
        s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gbl_simp
      exact gblTyU_assoc hs ht ha
    · -- 12 `t[σ]`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -,
        t, _, t', _, rfl, rfl, ht, s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblTmRel_sub hs ht
    · -- 13 `t[id] = t`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
      gbl_simp
      exact gblTmRel_comp_id ht
    · -- 14 `Γ.A`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblConRel_ext hg ha
    · -- 15 `p`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblExt_fst _ _
    · -- 16 `q`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblExt_snd _ _
    · -- 17 `⟨σ, t⟩`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblExt_pair hs (gblTyU_left ha) ht
    · -- 18 `p ∘ ⟨σ, t⟩ = σ`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gbl_simp
      exact gblArrow_fst_pairT hs ht
    · -- 19 `q[⟨σ, t⟩] = t`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gbl_simp
      exact gblTm_snd_pairT hs ht
    · -- 20 `t[τ ∘ σ] = t[τ][σ]`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, -, s, _, rfl, hs,
        t, _, rfl, ht, u, _, rfl, hu, rfl⟩ := hρ
      gbl_simp
      exact gblTmRel_assoc hs ht hu
    · -- 21 `◇`
      intro ρ ρ' _
      gbl_simp
      intro p q
      exact Iff.rfl
    · -- 22 `ε`
      intro ρ ρ' _
      gbl_simp
      exact gblEps_arrow _
    · -- 23 `σ = ε`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblEps_unique hs
    · -- 24 `⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs,
        t, _, rfl, ht, τ, _, rfl, hτ, rfl⟩ := hρ
      gbl_simp
      exact gblPairComp hτ hs ha ht
    · -- 25 `⟨p, q⟩ = id`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, rfl⟩ := hρ
      gbl_simp
      exact gblPairEta _ _
    · -- 26 `Π A B`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gbl_simp
      exact gblPiP_rel gblUp_L ha hb
    · -- 27 `λ`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblLam_rel (gblTyU_left ha) (gblTyU_left hb) ht
    · -- 28 `app`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblApp_rel (gblTyU_left hb) ht
    · -- 29 β
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, b, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
      gbl_simp
      exact gblBeta ht
    · -- 30 η
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht, rfl⟩ := hρ
      gbl_simp
      exact gblEta ha hb ht
    · -- 31 `σ↑`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblLift_rel (gblTyU_left ha) hs
    · -- 32 `σ↑ = ⟨σ ∘ p, q⟩`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblLift_rel ha hs
    · -- 33 `(Π A B)[σ]`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblPiP_sub gblUp_L hs ha hb
    · -- 34 `(λ t)[σ] = λ (t[σ↑])`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht,
        s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblLamSub hs ha hb ht
    · -- 35 `⟨u⟩`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, u, _, u', _, rfl, rfl, hu,
        rfl, rfl⟩ := hρ
      gbl_simp
      exact gblSgl_rel (gblTyU_left ha) hu
    · -- 36 `⟨u⟩ = ⟨id, u⟩`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, u, _, rfl, hu, rfl⟩ := hρ
      gbl_simp
      exact gblSgl_rel ha hu
    · -- 37 `t · u`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, u, _, u', _, rfl, rfl, hu, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblTmRel_sub (gblSgl_rel (gblTyU_left ha) hu) (gblApp_rel (gblTyU_left hb) ht)
    · -- 38 `t · u = (app t)[⟨u⟩]`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht, u, _, rfl, hu, rfl⟩ := hρ
      gbl_simp
      exact gblTmRel_sub (gblSgl_rel ha hu) (gblApp_rel hb ht)
    · -- 39 `Σ A B`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gbl_simp
      exact gblSgP_rel gblUp_L ha hb
    · -- 40 `(x, y)`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        x, _, x', _, rfl, rfl, hx, y, _, y', _, rfl, rfl, hy, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblPair_rel (gblTyU_left ha) (gblTyU_left hb) hx hy
    · -- 41 `fst`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblFst_rel (gblTyU_left ha) (gblTyU_left hb) ht
    · -- 42 `snd`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblSnd_rel (gblTyU_left ha) (gblTyU_left hb) ht
    · -- 43 `fst (x, y) = x`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, b, _, rfl, -, x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hρ
      gbl_simp
      exact gblFstPair hx hy
    · -- 44 `snd (x, y) = y`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, b, _, rfl, -, x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hρ
      gbl_simp
      exact gblSndPair hx hy
    · -- 45 `(fst t, snd t) = t`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht, rfl⟩ := hρ
      gbl_simp
      exact gblSgEta ha hb ht
    · -- 46 `(Σ A B)[σ]`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblSgP_sub gblUp_L hs ha hb
    · -- 47 `(x, y)[σ] = (x[σ], y[σ])`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, x, _, rfl, hx,
        y, _, rfl, hy, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblPairSub hs ha hb hx hy
    · -- 48 `Bool`
      intro ρ ρ' _
      gbl_simp
      exact gblKTy .bool _
    · -- 49 `Bool[σ] = Bool`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblKTy_sub .bool hs
    · -- 50 `true`
      intro ρ ρ' _
      gbl_simp
      exact gblKTm .bool gpTt _
    · -- 51 `false`
      intro ρ ρ' _
      gbl_simp
      exact gblKTm .bool gpFf _
    · -- 52 `true[σ] = true`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblKTm_sub .bool gpTt hs
    · -- 53 `false[σ] = false`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblKTm_sub .bool gpFf hs
    · -- 54 `if`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, c, _, c', _, rfl, rfl, -, ct, _, ct', _, rfl, rfl, hct,
        cf, _, cf', _, rfl, rfl, hcf, b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblIf_rel hct hcf hb
    · -- 55 `if C ct cf true = ct`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, c, _, rfl, -, ct, _, rfl, hct, cf, _, rfl, -, rfl⟩ := hρ
      gbl_simp
      exact gblIfTrue hct
    · -- 56 `if C ct cf false = cf`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, c, _, rfl, -, ct, _, rfl, -, cf, _, rfl, hcf, rfl⟩ := hρ
      gbl_simp
      exact gblIfFalse hcf
    · -- 57 `(if C ct cf b)[σ]`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, c, _, rfl, -, ct, _, rfl, hct, cf, _, rfl, hcf,
        b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblIfSub hs hct hcf hb
    · -- 58 `U`
      intro ρ ρ' _
      gbl_simp
      exact gblKTy (.univ rfl) _
    · -- 59 `U[σ] = U`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblKTy_sub (.univ rfl) hs
    · -- 60 `El a`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gbl_simp
      exact gblEl_rel ha
    · -- 61 `(El a)[σ] = El (a[σ])`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblTyU_comp hs (gblEl_rel ha)
    · -- 62 `π a b`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gbl_simp
      exact gblPiC_rel ha hb
    · -- 63 `El (π a b) = Π (El a) (El b)`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, rfl⟩ := hρ
      gbl_simp
      exact gblTyU_up gblUp_none (gblPiP_rel gblUp_none (gblTmU_iff.1 ha) (gblTmU_iff.1 hb))
    · -- 64 `(π a b)[σ]`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblTmU_iff.2 (gblPiP_sub gblUp_none hs (gblTmU_iff.1 ha) (gblTmU_iff.1 hb))
    · -- 65 `σ a b`
      intro ρ ρ' hρ
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gbl_simp
      exact gblSgC_rel ha hb
    · -- 66 `El (σ a b) = Σ (El a) (El b)`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, rfl⟩ := hρ
      gbl_simp
      exact gblTyU_up gblUp_none (gblSgP_rel gblUp_none (gblTmU_iff.1 ha) (gblTmU_iff.1 hb))
    · -- 67 `(σ a b)[σ]`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblTmU_iff.2 (gblSgP_sub gblUp_none hs (gblTmU_iff.1 ha) (gblTmU_iff.1 hb))
    · -- 68 `bool`
      intro ρ ρ' _
      gbl_simp
      exact gblTmU_iff.2 (gblKTy .bool _)
    · -- 69 `El bool = Bool`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, rfl⟩ := hρ
      gbl_simp
      exact gblKTy .bool _
    · -- 70 `bool[σ] = bool`
      intro ρ hρ
      gbl_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gbl_simp
      exact gblTmU_iff.2 (gblKTy_sub .bool hs)
    · -- 71 `Fam Γ A`
      intro ρ ρ' hρ x y
      gbl_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gbl_simp
      have e : gblExt (gblCtxEl g) a = gblExt (gblCtxEl g') a' := gblCtxEl_congr (gblConRel_ext hg ha)
      rw [e]
    · -- 72 `Fam Γ A = Ty (Γ.A)`
      intro ρ _ x y
      exact Iff.rfl

/-! ## The stage-indexed boxes -/

theorem gblModel_rel73 (as : List Tree) (x y : Tree) :
    gblModel.rel 73 as x y ↔ (x = y ∧ ∃ n, x = gdNat n) := Iff.rfl
theorem gblModel_op74 (as : List Tree) : gblModel.op 74 as = .leaf := rfl
theorem gblModel_op75 (as : List Tree) : gblModel.op 75 as = .stem (as.getD 0 .leaf) := rfl
theorem gblModel_op76 (as : List Tree) :
    gblModel.op 76 as = gblPlus (as.getD 0 .leaf) (as.getD 1 .leaf) := rfl
theorem gblModel_op79 (as : List Tree) :
    gblModel.op 79 as = gblModP gblTag0 (as.getD 2 .leaf) (as.getD 1 .leaf) := rfl
theorem gblModel_op81 (as : List Tree) : gblModel.op 81 as = gblNowP (as.getD 3 .leaf) := rfl
theorem gblModel_op82 (as : List Tree) : gblModel.op 82 as = gblLaterP (as.getD 3 .leaf) := rfl
theorem gblModel_op83 (as : List Tree) : gblModel.op 83 as = as.getD 3 .leaf := rfl
theorem gblModel_op84 (as : List Tree) :
    gblModel.op 84 as = gblMapP (as.getD 4 .leaf) (as.getD 5 .leaf) := rfl
theorem gblModel_op88 (as : List Tree) :
    gblModel.op 88 as = gblDelayP (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gblModel_op92 (as : List Tree) :
    gblModel.op 92 as = gblModP gblTag1 (as.getD 2 .leaf) (as.getD 1 .leaf) := rfl
theorem gblModel_op94 (as : List Tree) : gblModel.op 94 as = gblLmapP (as.getD 3 .leaf) := rfl
theorem gblModel_op95 (as : List Tree) : gblModel.op 95 as = gdLkP (as.getD 3 .leaf) := rfl
theorem gblModel_op96 (as : List Tree) :
    gblModel.op 96 as = gblApP (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gblModel_op99 (as : List Tree) : gblModel.op 99 as = .fork .leaf fixT := rfl
theorem gblModel_op101 (as : List Tree) :
    gblModel.op 101 as = gblDoneP (as.getD 2 .leaf) (as.getD 3 .leaf) := rfl
theorem gblModel_op105 (as : List Tree) :
    gblModel.op 105 as = gblModP gblTag2 (as.getD 2 .leaf) (as.getD 1 .leaf) := rfl
theorem gblModel_op107 (as : List Tree) : gblModel.op 107 as = gblNowP (as.getD 3 .leaf) := rfl
theorem gblModel_op108 (as : List Tree) : gblModel.op 108 as = as.getD 3 .leaf := rfl
theorem gblModel_op110 (as : List Tree) :
    gblModel.op 110 as = gblModP gblTag3 (as.getD 2 .leaf) (as.getD 1 .leaf) := rfl
theorem gblModel_op111 (as : List Tree) : gblModel.op 111 as = .fork .leaf idT := rfl
theorem gblModel_op112 (as : List Tree) : gblModel.op 112 as = .fork .leaf fixT := rfl

/-- Terms of the box, of guarded steps, of the total box, of total steps. -/
theorem gblTm_box {R : PER} {n a t t' : Tree} (ha : gblTyRel R a a) :
    gblTmRel R (gblModP gblTag0 n a) t t' ↔ gblModRel (gblBox (gdGrade n)) R a t t' :=
  gblTm_mod gblTag0_lt ha
theorem gblTm_gd {R : PER} {n a t t' : Tree} (ha : gblTyRel R a a) :
    gblTmRel R (gblModP gblTag1 n a) t t' ↔ gblModRel (gblStepP (gdGrade n)) R a t t' :=
  gblTm_mod gblTag1_lt ha
theorem gblTm_tbox {R : PER} {n a t t' : Tree} (ha : gblTyRel R a a) :
    gblTmRel R (gblModP gblTag2 n a) t t' ↔ gblModRel (gblTBox (gdGrade n)) R a t t' :=
  gblTm_mod gblTag2_lt ha
theorem gblTm_tgd {R : PER} {n a t t' : Tree} (ha : gblTyRel R a a) :
    gblTmRel R (gblModP gblTag3 n a) t t' ↔ gblModRel (gblTStepP (gdGrade n)) R a t t' :=
  gblTm_mod gblTag3_lt ha

/-- Unfold the syntax of `gblPres` and the model. -/
macro "gblx_simp" : tactic => `(tactic| simp only [Nat.reduceAdd, Model.srel, Model.ev_op,
  Model.ev_var, Model.evL_cons, Model.evL_nil, List.getD_cons_zero, List.getD_cons_succ,
  gblModel_rel0, gblModel_rel1, gblModel_rel2, gblModel_rel3, gblModel_rel73, gblModel_op9,
  gblModel_op12, gblModel_op14, gblModel_op15, gblModel_op16, gblModel_op21, gblModel_op26,
  gblModel_op37, gblModel_op48, gblModel_op50, gblModel_op51, gblModel_op74, gblModel_op75,
  gblModel_op76, gblModel_op79, gblModel_op81, gblModel_op82, gblModel_op83, gblModel_op84,
  gblModel_op88, gblModel_op92, gblModel_op94, gblModel_op95, gblModel_op96, gblModel_op99,
  gblModel_op101, gblModel_op105, gblModel_op107, gblModel_op108, gblModel_op110,
  gblModel_op111, gblModel_op112, gblCtxEl_fork, gblCtxEl_leaf, Examples.CwF.Con,
  Examples.CwF.Sub, Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.tySub, Examples.CwF.tmSub,
  Examples.CwF.ext, Examples.CwF.pS, Examples.CwF.qS, Examples.TT.emp, Examples.TT.piTy,
  Examples.TT.aplTm, Examples.TT.boolTy, Examples.TT.trueTm, Examples.TT.falseTm,
  Examples.TT.bool0, gblGrS, gblZ, gblSuc, gblPlusTm, gblBoxTy, gblNowTm, gblLaterTm,
  gblDownTm, gblMapTm, gblDelayTm, gblGdTy, gblLmapTm, gblLkTm, gblApTm, gblLobTm, gblDoneTm,
  gblTBoxTy, gblTNowTm, gblForgetTm, gblTGdTy, gblTidTm, gblTLobTm, gblArr, gblLobTy,
  gblTLobTy, gblLobAt, gblBoxS] at *)

/-- Unfold the environments of an operation or sort declaration of `gblExtra`. -/
macro "gblx_env" h:ident : tactic => `(tactic| simp only [Model.envRel, gblC3, gblC4, gblSubC,
  gblBoxS, List.cons_append, List.nil_append, grArgsRel_cons, grArgsRel_nil] at $h:ident)

/-- Unfold the environments of an axiom of `gblExtra`. -/
macro "gblx_envd" h:ident : tactic => `(tactic| simp only [Model.envRel, gblC3, gblC4, gblSubC,
  gblBoxS, List.cons_append, List.nil_append, grArgsRel_cons_diag, grArgsRel_nil_diag]
  at $h:ident)

set_option maxHeartbeats 4000000 in
/-- **The thirty-seven new declarations hold in the model.** -/
theorem gblExtra_holds : ∀ (i : Nat) (D : Decl), gblExtra[i]? = some D →
    gblModel.DeclHolds (73 + i) D := by
  intro i D hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    <;> simp [gblExtra, gblTySubAx] at hi <;> subst hi
  · -- 73 `Gr`
    intro ρ ρ' _ x y
    exact Iff.rfl
  · -- 74 `0`
    intro ρ ρ' _
    exact (gblModel_rel73 _ _ _).2 ⟨rfl, 0, rfl⟩
  · -- 75 `succ`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨k, _, k', _, rfl, rfl, hk, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, n, rfl⟩ := hk
    exact ⟨rfl, n + 1, rfl⟩
  · -- 76 `n + m`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨k, _, k', _, rfl, rfl, hk, l, _, l', _, rfl, rfl, hl, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, a, rfl⟩ := hk
    obtain ⟨rfl, b, rfl⟩ := hl
    exact ⟨rfl, a + b, gblPlus_nat a b⟩
  · -- 77 `n + 0 = n`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨k, _, rfl, hk, rfl⟩ := hρ
    gblx_simp
    obtain ⟨-, a, rfl⟩ := hk
    exact ⟨rfl, a, rfl⟩
  · -- 78 `n + succ m = succ (n + m)`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨k, _, rfl, hk, l, _, rfl, hl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨-, a, rfl⟩ := hk
    obtain ⟨-, b, rfl⟩ := hl
    exact ⟨rfl, a + (b + 1), gblPlus_nat a (b + 1)⟩
  · -- 79 `□ₙ A`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gblModP_rel gblTag0_lt ha
  · -- 80 `(□ₙ A)[σ]`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
    gblx_simp
    exact gblModP_sub gblTag0_lt hs ha
  · -- 81 `now`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gblTm_box (gblTyU_left ha)).2 (gblNow_rel ht)
  · -- 82 `later`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      c, _, c', _, rfl, rfl, hc, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gblTm_box (gblTyU_left ha)).2 (gblLater_rel ((gblTm_box (gblTyU_left ha)).1 hc))
  · -- 83 `down`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      c, _, c', _, rfl, rfl, hc, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gblTm_box (gblTyU_left ha)).2 (gblDown_rel ((gblTm_box (gblTyU_left ha)).1 hc))
  · -- 84 `map`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
      k, _, k', _, rfl, rfl, hk, f, _, f', _, rfl, rfl, hf, c, _, c', _, rfl, rfl, hc,
      rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gblTm_box (gblTyU_left hb)).2 (gblMap_rel (gblTyU_left ha) (gblTyU_left hb) hf
      ((gblTm_box (gblTyU_left ha)).1 hc))
  · -- 85 `map f (now t) = now (f · t)`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, k, _, rfl, -, f, _, rfl, hf,
      t, _, rfl, ht, rfl⟩ := hρ
    gblx_simp
    exact (gblTm_box hb).2 (gblMapNow_rel ha hb hf ht)
  · -- 86 `map f (later c) = later (map f c)`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, k, _, rfl, -, f, _, rfl, hf,
      c, _, rfl, hc, rfl⟩ := hρ
    gblx_simp
    exact (gblTm_box hb).2 (gblMapLater_rel ha hb hf ((gblTm_box ha).1 hc))
  · -- 87 all elements of `□₀ A` are equal
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hρ
    gblx_simp
    exact (gblTm_box ha).2 (gblTriv_rel ((gblTm_box ha).1 hx) ((gblTm_box ha).1 hy))
  · -- 88 `delay`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      m, _, m', _, rfl, rfl, hm, c, _, c', _, rfl, rfl, hc, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    obtain ⟨rfl, -⟩ := hm
    refine (gblTm_box (gblTyU_left ha)).2 ?_
    rw [gblPlus_grade]
    exact gblDelay_rel ((gblTm_box (gblTyU_left ha)).1 hc) _
  · -- 89 `delay 0 c = c`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, c, _, rfl, hc, rfl⟩ := hρ
    gblx_simp
    exact hc
  · -- 90 `delay (succ m) c = later (delay m c)`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, m, _, rfl, -, c, _, rfl, hc, rfl⟩ := hρ
    gblx_simp
    refine (gblTm_box ha).2 ?_
    rw [gdGrade_stem, gblPlus_grade]
    exact gblLater_rel (gblDelay_rel ((gblTm_box ha).1 hc) m)
  · -- 91 `map f (delay m c) = delay m (map f c)`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, k, _, rfl, -, m, _, rfl, -,
      f, _, rfl, hf, c, _, rfl, hc, rfl⟩ := hρ
    gblx_simp
    refine (gblTm_box hb).2 ?_
    rw [gblPlus_grade]
    exact gblMapDelay_rel ha hb hf ((gblTm_box ha).1 hc) m
  · -- 92 `Gd A n`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gblModP_rel gblTag1_lt ha
  · -- 93 `(Gd A n)[σ]`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
    gblx_simp
    exact gblModP_sub gblTag1_lt hs ha
  · -- 94 `lmap`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      f, _, f', _, rfl, rfl, hf, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gblTm_gd (gblTyU_left ha)).2 (gblLmap_rel (gblTyU_left ha) hf)
  · -- 95 `lk`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      d, _, d', _, rfl, rfl, hd, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gblTm_gd (gblTyU_left ha)).2 (gblLk_rel ((gblTm_box (gblTyU_left ha)).1 hd))
  · -- 96 `ap`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      s, _, s', _, rfl, rfl, hs, c, _, c', _, rfl, rfl, hc, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gblTm_box (gblTyU_left ha)).2 (gblAp_rel ((gblTm_gd (gblTyU_left ha)).1 hs)
      ((gblTm_box (gblTyU_left ha)).1 hc))
  · -- 97 `ap (lmap f) c = later (map f c)`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, f, _, rfl, hf, c, _, rfl, hc, rfl⟩ := hρ
    gblx_simp
    exact (gblTm_box ha).2 (gblApLmap_rel ha hf ((gblTm_box ha).1 hc))
  · -- 98 `ap (lk d) c = d`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, d, _, rfl, hd, c, _, rfl, hc, rfl⟩ := hρ
    gblx_simp
    exact (gblTm_box ha).2 (gblApLk_rel ((gblTm_box ha).1 hd) ((gblTm_box ha).1 hc))
  · -- 99 `löb`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gblLob_tm (gblTyU_left ha)
  · -- 100 `löb · s = ap s (down (löb · s))`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
    gblx_simp
    exact (gblTm_box ha).2 (gblUnfold_rel ((gblTm_gd ha).1 hs))
  · -- 101 `done?`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      c, _, c', _, rfl, rfl, hc, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, n, rfl⟩ := hk
    have hc' := (gblTm_box (gblTyU_left ha)).1 hc
    rw [gdGrade_stem, gdGrade_nat] at hc'
    exact gblDone_rel hc'
  · -- 102 `done? (now t) = true`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
    gblx_simp
    exact gblDoneNow_rel ht
  · -- 103 `done? (later c) = done? c`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, k, _, rfl, hk, c, _, rfl, hc, rfl⟩ := hρ
    gblx_simp
    obtain ⟨-, n, rfl⟩ := hk
    have hc' := (gblTm_box ha).1 hc
    rw [gdGrade_stem, gdGrade_nat] at hc'
    exact gblDoneLater_rel hc'
  · -- 104 `done? (later c) = false` at grade `0`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, c, _, rfl, hc, rfl⟩ := hρ
    gblx_simp
    exact gblDoneLater0_rel ((gblTm_box ha).1 hc)
  · -- 105 `■ₙ A`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gblModP_rel gblTag2_lt ha
  · -- 106 `(■ₙ A)[σ]`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
    gblx_simp
    exact gblModP_sub gblTag2_lt hs ha
  · -- 107 `tnow`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gblTm_tbox (gblTyU_left ha)).2 (gblTNow_rel ht)
  · -- 108 `forget`
    intro ρ ρ' hρ
    gblx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
    gblx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gblTm_box (gblTyU_left ha)).2 (gblForget_rel ((gblTm_tbox (gblTyU_left ha)).1 hb))
  · -- 109 `forget (tnow t) = now t`
    intro ρ hρ
    gblx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
    gblx_simp
    exact (gblTm_box ha).2 (gblNow_rel ht)

/-- **The program model of the type theory with stage-indexed boxes**: all
110 declarations of `gblPres` hold. -/
theorem gblModel_isModel : gblModel.IsModel gblPres where
  symm := fun S as _ _ h => (gblSort S as).symm h
  trans := fun S as _ _ _ h1 h2 => (gblSort S as).trans h1 h2
  decl := by
    intro k D hk
    by_cases hk73 : k < 73
    · rw [gblPres, List.getElem?_append_left (by rw [Examples.TT.pres_length]; exact hk73)] at hk
      exact gblModel_isModelTT.decl k D hk
    · obtain ⟨i, rfl⟩ : ∃ i, k = 73 + i := ⟨k - 73, by omega⟩
      have hi : gblExtra[i]? = some D := by
        rw [gblPres, List.getElem?_append_right (by rw [Examples.TT.pres_length]; omega),
          Examples.TT.pres_length, Nat.add_sub_cancel_left] at hk
        exact hk
      exact gblExtra_holds i D hi

/-- **Soundness**: every judgement derivable in `gblPres` holds in the model. -/
theorem gblModel_sound {J : Judgement} (h : Derivable gblPres J) : gblModel.Holds J :=
  Model.sound_of_WF gblPres_wf gblModel_isModel h

/-- **The type theory with stage-indexed boxes is consistent**: `◇ ⊢ true =
false : Bool` is not derivable. -/
theorem gblConsistent : ¬ Derivable gblPres
    (.tmEq [] (Examples.TT.trueTm Examples.TT.emp) (Examples.TT.falseTm Examples.TT.emp)
      (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) := by
  intro h
  have H := gblModel_sound h [] trivial
  gblx_simp
  obtain ⟨S, y, y', k1, -, e1, e2, hy⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := e1.det (Eval.k _ _)
  obtain rfl := e2.det (Eval.k _ _)
  obtain rfl := gblAt_det k1 (gblK_at .bool)
  rcases hy with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end Gat
end TreeCalculus

/-
# Graded boxes as types: a program model with box codes

A model of `gbPres` (`GatBox`: the type theory `TT.pres` with grades, the
partial box `□ₙ A`, guarded steps `Gd A n`, Löb as a term, the total box
`■ₙ A` and a universe code for boxes) whose contexts, types, terms and
substitutions are trees, so the extension is consistent (`gbConsistent`).

**How it is built.** The program model `gpModel` of `TT.pres`
(`GatPerModel`) reads a type as a program computing a *code*, and its codes
(`GpDec`) have nothing for a box. This model is the same construction over
the codes of `GatBoxCore`, which add modal codes `fork (stem (stem k)) (fork
n a)`: below position 73 its operations are those of `gpModel` and the proof
that the 73 declarations hold is that of `gpModel_isModel`, run again over
the larger universe (`gbModel_isModelTT`: the statements of `GatPerCore` are
unchanged, only the inductive they quantify over has grown). The box types
are programs computing modal codes (`gbModP`); a grade is the numeral
`stemⁿ △`; the operations are those of `GatBoxSem`:
* `next t` and `tnext t` give, at `x`, the thunk `K (t x)` (one step);
  `down` and `forget` are the identity; `run b` runs the thunk;
* `map f c` gives the thunk `λ_. (f x) ((c x) △)`; `lmap f` the step
  `c ↦ λ_. (f x) (c △)`; `lk d` the constant step `c ↦ d x`;
* **`löb` is the constant program `K fixT`**: at every environment the term
  `löb : Π (Gd A n) (□ₙ A)[p]` is the fixed-point combinator `fixT` of
  `Guarded`, so `löb · s` computes, at `x`, the fixed point `fixOf (s x)`;
* `□ₙ`, `Gd`, `■ₙ` and the code `box` compute modal codes with tags 0, 1, 2,
  0; `El` is the identity, so `El (box a n) = □ₙ (El a)` holds on the nose.

The model also interprets the symbols of `gbPresT` (total steps by the tag 3,
`tid` by `K idT`, `löbT` by `K fixT` as `löb`); `GatBoxFacts` shows that
`löbT`'s declaration fails there.

* `gbConPER`, `gbTyPER`, `gbTmPER`, `gbSort`, `gbOp`, **`gbModel`**   the model
* `gbModel_isModelTT`             the 73 declarations of `TT.pres` hold (the proof of
                                  `gpModel_isModel` over the codes of `GatBoxCore`)
* `gbTm_box`, `gbTm_gd`, `gbTm_tbox`, `gbTm_tgd`   terms of the modal types
* **`gbExtra_holds`**             the twenty-six new declarations hold
* **`gbModel_isModel`**, `gbModel_sound`, **`gbConsistent`**   `gbModel` is a model of all 99
                                  declarations of `gbPres`; soundness; `◇ ⊢ true = false : Bool`
                                  is not derivable

Not proved here. The grade-sensitive consequences, the reading of `löb`, and
the failure of total Löb are in `GatBoxFacts`. The costs are those of
`EvalC` on the model's own programs, counted only when a thunk is run;
computing a thunk from an environment, and anything a term does outside a
thunk, is free. As in `gpModel`, the relations are Lean propositions, not
realized by trees, and the model has junk (every tree is a context, unknown
operations give `△`). The equality of `□ₙ A` and of `Gd A n` is trivial (all
elements at an environment are equal), so the model validates every
equation between terms of these types; only `■ₙ A` compares results. The
copy of `GatPerModel`'s proof is a copy: `gpModel` and `gbModel` are not
related by a theorem here (every code of `GpDec` is a code of `GbDec` with
the same meaning, by induction, but that is not stated).
-/
import TreeCalculus.GatBoxSem
import TreeCalculus.GatBox

namespace TreeCalculus
namespace Gat

open Tree

/-! ## The model -/

/-- Contexts with their equality. -/
def gbConPER : PER where
  rel := gbConRel
  symm := fun h p q => (h p q).symm
  trans := fun h1 h2 p q => (h1 p q).trans (h2 p q)

/-- Types over `R` with their equality. -/
def gbTyPER (R : PER) : PER where
  rel := gbTyRel R
  symm := gbTyU_symm
  trans := gbTyU_trans

/-- Terms of type `a` over `R` with their equality. -/
def gbTmPER (R : PER) (a : Tree) : PER where
  rel := gbTmRel R a
  symm := gbTmRel_symm
  trans := gbTmRel_trans

/-- **The sorts**: `Con` (0), `Sub Γ Δ` (1), `Ty Γ` (2), `Tm Γ A` (3),
`Fam Γ A = Ty (Γ.A)` (71) and the grades `Gr` (73), each a PER on trees. The
box types need no sorts of their own: they are types. -/
def gbSort : Nat → List Tree → PER
  | 0, _ => gbConPER
  | 1, as => (gbCtxEl (as.getD 0 .leaf)).arrow (gbCtxEl (as.getD 1 .leaf))
  | 2, as => gbTyPER (gbCtxEl (as.getD 0 .leaf))
  | 3, as => gbTmPER (gbCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf)
  | 71, as => gbTyPER (gbCtxEl (.fork (as.getD 0 .leaf) (as.getD 1 .leaf)))
  | 73, _ => gdGrPER
  | _, _ => grEmpty

/-- **The operations**, at the positions of `gbPres` (and of `gbPresT`), on
the arguments of each declaration's context: those of `gpModel` below 73,
then grades as numerals, the box types as programs computing modal codes,
`löb` (and `löbT`) as `K fixT`, the rest as in `GatBoxSem`. -/
def gbOp : Nat → List Tree → Tree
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
  | 76, as => gbModP gbTag0 (as.getD 2 .leaf) (as.getD 1 .leaf)
  | 78, as => compT (.stem .leaf) (as.getD 3 .leaf)
  | 80, as => as.getD 3 .leaf
  | 81, as => gbMapP (as.getD 4 .leaf) (as.getD 5 .leaf)
  | 82, as => gbModP gbTag1 (as.getD 2 .leaf) (as.getD 1 .leaf)
  | 84, as => gbLmapP (as.getD 3 .leaf)
  | 85, as => gdLkP (as.getD 3 .leaf)
  | 86, _ => .fork .leaf fixT
  | 88, as => gbModP gbTag2 (as.getD 2 .leaf) (as.getD 1 .leaf)
  | 90, as => compT (.stem .leaf) (as.getD 3 .leaf)
  | 92, as => gdRunP (as.getD 3 .leaf)
  | 95, as => as.getD 3 .leaf
  | 96, as => gbModP gbTag0 (as.getD 2 .leaf) (as.getD 1 .leaf)
  | 99, as => gbModP gbTag3 (as.getD 2 .leaf) (as.getD 1 .leaf)
  | 100, _ => .fork .leaf idT
  | 101, _ => .fork .leaf fixT
  | _, _ => .leaf

/-- **The program model of the type theory with graded box types.** -/
def gbModel : Model Tree := ⟨fun S as => (gbSort S as).rel, gbOp⟩

@[simp] theorem gbModel_rel0 (as : List Tree) (g g' : Tree) :
    gbModel.rel 0 as g g' ↔ gbConRel g g' := Iff.rfl
@[simp] theorem gbModel_rel1 (as : List Tree) (f f' : Tree) :
    gbModel.rel 1 as f f' ↔
      ((gbCtxEl (as.getD 0 .leaf)).arrow (gbCtxEl (as.getD 1 .leaf))).rel f f' := Iff.rfl
@[simp] theorem gbModel_rel2 (as : List Tree) (a a' : Tree) :
    gbModel.rel 2 as a a' ↔ gbTyRel (gbCtxEl (as.getD 0 .leaf)) a a' := Iff.rfl
@[simp] theorem gbModel_rel3 (as : List Tree) (t t' : Tree) :
    gbModel.rel 3 as t t' ↔ gbTmRel (gbCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf) t t' := Iff.rfl
@[simp] theorem gbModel_rel71 (as : List Tree) (a a' : Tree) :
    gbModel.rel 71 as a a' ↔
      gbTyRel (gbCtxEl (.fork (as.getD 0 .leaf) (as.getD 1 .leaf))) a a' := Iff.rfl

theorem gbModel_op4 (as : List Tree) : gbModel.op 4 as = idT := rfl
theorem gbModel_op5 (as : List Tree) :
    gbModel.op 5 as = compT (as.getD 4 .leaf) (as.getD 3 .leaf) := rfl
theorem gbModel_op9 (as : List Tree) :
    gbModel.op 9 as = compT (as.getD 2 .leaf) (as.getD 3 .leaf) := rfl
theorem gbModel_op12 (as : List Tree) :
    gbModel.op 12 as = compT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gbModel_op14 (as : List Tree) :
    gbModel.op 14 as = .fork (as.getD 0 .leaf) (as.getD 1 .leaf) := rfl
theorem gbModel_op15 (as : List Tree) : gbModel.op 15 as = fstT := rfl
theorem gbModel_op16 (as : List Tree) : gbModel.op 16 as = sndT := rfl
theorem gbModel_op17 (as : List Tree) :
    gbModel.op 17 as = pairT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gbModel_op21 (as : List Tree) : gbModel.op 21 as = .leaf := rfl
theorem gbModel_op22 (as : List Tree) : gbModel.op 22 as = .fork .leaf .leaf := rfl
theorem gbModel_op26 (as : List Tree) :
    gbModel.op 26 as = gpPiP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gbModel_op27 (as : List Tree) : gbModel.op 27 as = curryT (as.getD 3 .leaf) := rfl
theorem gbModel_op28 (as : List Tree) : gbModel.op 28 as = uncurryT (as.getD 3 .leaf) := rfl
theorem gbModel_op31 (as : List Tree) : gbModel.op 31 as = gpLiftP (as.getD 3 .leaf) := rfl
theorem gbModel_op35 (as : List Tree) : gbModel.op 35 as = pairT idT (as.getD 2 .leaf) := rfl
theorem gbModel_op37 (as : List Tree) :
    gbModel.op 37 as = compT (uncurryT (as.getD 3 .leaf)) (pairT idT (as.getD 4 .leaf)) := rfl
theorem gbModel_op39 (as : List Tree) :
    gbModel.op 39 as = gpSgP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gbModel_op40 (as : List Tree) :
    gbModel.op 40 as = pairT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gbModel_op41 (as : List Tree) : gbModel.op 41 as = compT fstT (as.getD 3 .leaf) := rfl
theorem gbModel_op42 (as : List Tree) : gbModel.op 42 as = compT sndT (as.getD 3 .leaf) := rfl
theorem gbModel_op48 (as : List Tree) : gbModel.op 48 as = .fork .leaf .leaf := rfl
theorem gbModel_op50 (as : List Tree) : gbModel.op 50 as = .fork .leaf tt := rfl
theorem gbModel_op51 (as : List Tree) : gbModel.op 51 as = .fork .leaf ff := rfl
theorem gbModel_op54 (as : List Tree) :
    gbModel.op 54 as = gpIfP (as.getD 2 .leaf) (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gbModel_op58 (as : List Tree) : gbModel.op 58 as = .fork .leaf (.stem .leaf) := rfl
theorem gbModel_op60 (as : List Tree) : gbModel.op 60 as = as.getD 1 .leaf := rfl
theorem gbModel_op62 (as : List Tree) :
    gbModel.op 62 as = gpPiP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gbModel_op65 (as : List Tree) :
    gbModel.op 65 as = gpSgP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gbModel_op68 (as : List Tree) : gbModel.op 68 as = .fork .leaf .leaf := rfl

/-! ## Checking the declarations -/

/-- Unfold the syntax of `TT.pres` and the model, everywhere. -/
macro "gb_simp" : tactic => `(tactic| simp only [Nat.reduceAdd, Model.srel, Model.ev_op,
  Model.ev_var, Model.evL_cons, Model.evL_nil, List.getD_cons_zero, List.getD_cons_succ, gbModel_rel0,
  gbModel_rel1, gbModel_rel2, gbModel_rel3, gbModel_rel71, gbModel_op4, gbModel_op5, gbModel_op9,
  gbModel_op12, gbModel_op14, gbModel_op15, gbModel_op16, gbModel_op17, gbModel_op21,
  gbModel_op22, gbModel_op26, gbModel_op27, gbModel_op28, gbModel_op31, gbModel_op35,
  gbModel_op37, gbModel_op39, gbModel_op40, gbModel_op41, gbModel_op42, gbModel_op48,
  gbModel_op50, gbModel_op51, gbModel_op54, gbModel_op58, gbModel_op60, gbModel_op62,
  gbModel_op65, gbModel_op68, gbCtxEl_fork, gbCtxEl_leaf, Examples.CwF.Con, Examples.CwF.Sub,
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
macro "gb_env" h:ident : tactic => `(tactic| simp only [Model.envRel, Examples.CwF.pairCtx,
  Examples.TT.piCtx, Examples.TT.liftCtx, Examples.TT.subCtx, Examples.TT.codeCtx,
  Examples.TT.codeSubCtx, Examples.TT.ifCtx4, Examples.TT.ifCtx, Examples.TT.ifSubCtx,
  List.cons_append, List.nil_append, grArgsRel_cons, grArgsRel_nil] at $h:ident)

/-- Unfold the environments of an axiom. -/
macro "gb_envd" h:ident : tactic => `(tactic| simp only [Model.envRel, Examples.CwF.pairCtx,
  Examples.TT.piCtx, Examples.TT.liftCtx, Examples.TT.subCtx, Examples.TT.codeCtx,
  Examples.TT.codeSubCtx, Examples.TT.ifCtx4, Examples.TT.ifCtx, Examples.TT.ifSubCtx,
  List.cons_append, List.nil_append, grArgsRel_cons_diag, grArgsRel_nil_diag] at $h:ident)

set_option maxHeartbeats 4000000 in
/-- **The 73 declarations of `TT.pres` hold in `gbModel`**: the proof of
`gpModel_isModel`, over the codes of `GatBoxCore`. -/
theorem gbModel_isModelTT : gbModel.IsModel Examples.TT.pres where
  symm := fun S as _ _ h => (gbSort S as).symm h
  trans := fun S as _ _ _ h1 h2 => (gbSort S as).trans h1 h2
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
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, d, _, d', _, rfl, rfl, hd, rfl, rfl⟩ := hρ
      gb_simp
      rw [gbCtxEl_congr hg, gbCtxEl_congr hd]
    · -- 2 `Ty Γ`
      intro ρ ρ' hρ x y
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, rfl, rfl⟩ := hρ
      gb_simp
      rw [gbCtxEl_congr hg]
    · -- 3 `Tm Γ A`
      intro ρ ρ' hρ x y
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gb_simp
      rw [← gbCtxEl_congr hg]
      exact gbTmRel_congr ha
    · -- 4 `id`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gb_simp
      exact id_typed _
    · -- 5 composition
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, t, _, t', _, rfl, rfl, -,
        s, _, s', _, rfl, rfl, hs, u, _, u', _, rfl, rfl, hu, rfl, rfl⟩ := hρ
      gb_simp
      exact comp_typed hs hu
    · -- 6 `σ ∘ id = σ`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact grArrow_comp_id hs
    · -- 7 `id ∘ σ = σ`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact grArrow_id_comp hs
    · -- 8 associativity
      intro ρ hρ
      gb_envd hρ
      obtain ⟨a, _, rfl, -, b, _, rfl, -, c, _, rfl, -, d, _, rfl, -,
        f, _, rfl, hf, g, _, rfl, hg, h, _, rfl, hh, rfl⟩ := hρ
      gb_simp
      exact grArrow_assoc hf hg hh
    · -- 9 `A[σ]`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gb_simp
      exact gbTyU_comp hs ha
    · -- 10 `A[id] = A`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, rfl⟩ := hρ
      gb_simp
      exact gbTyU_comp_id ha
    · -- 11 `A[τ ∘ σ] = A[τ][σ]`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha,
        s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gb_simp
      exact gbTyU_assoc hs ht ha
    · -- 12 `t[σ]`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -,
        t, _, t', _, rfl, rfl, ht, s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gb_simp
      exact gbTmRel_sub hs ht
    · -- 13 `t[id] = t`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
      gb_simp
      exact gbTmRel_comp_id ht
    · -- 14 `Γ.A`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gb_simp
      exact gbConRel_ext hg ha
    · -- 15 `p`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gb_simp
      exact gbExt_fst _ _
    · -- 16 `q`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gb_simp
      exact gbExt_snd _ _
    · -- 17 `⟨σ, t⟩`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gb_simp
      exact gbExt_pair hs (gbTyU_left ha) ht
    · -- 18 `p ∘ ⟨σ, t⟩ = σ`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gb_simp
      exact gbArrow_fst_pairT hs ht
    · -- 19 `q[⟨σ, t⟩] = t`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gb_simp
      exact gbTm_snd_pairT hs ht
    · -- 20 `t[τ ∘ σ] = t[τ][σ]`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, -, s, _, rfl, hs,
        t, _, rfl, ht, u, _, rfl, hu, rfl⟩ := hρ
      gb_simp
      exact gbTmRel_assoc hs ht hu
    · -- 21 `◇`
      intro ρ ρ' _
      gb_simp
      intro p q
      exact Iff.rfl
    · -- 22 `ε`
      intro ρ ρ' _
      gb_simp
      exact gbEps_arrow _
    · -- 23 `σ = ε`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbEps_unique hs
    · -- 24 `⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs,
        t, _, rfl, ht, τ, _, rfl, hτ, rfl⟩ := hρ
      gb_simp
      exact gbPairComp hτ hs ha ht
    · -- 25 `⟨p, q⟩ = id`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, rfl⟩ := hρ
      gb_simp
      exact gbPairEta _ _
    · -- 26 `Π A B`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gb_simp
      exact gbPiP_rel gbUp_L ha hb
    · -- 27 `λ`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gb_simp
      exact gbLam_rel (gbTyU_left ha) (gbTyU_left hb) ht
    · -- 28 `app`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gb_simp
      exact gbApp_rel (gbTyU_left hb) ht
    · -- 29 β
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, b, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
      gb_simp
      exact gbBeta ht
    · -- 30 η
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht, rfl⟩ := hρ
      gb_simp
      exact gbEta ha hb ht
    · -- 31 `σ↑`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gb_simp
      exact gbLift_rel (gbTyU_left ha) hs
    · -- 32 `σ↑ = ⟨σ ∘ p, q⟩`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbLift_rel ha hs
    · -- 33 `(Π A B)[σ]`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbPiP_sub gbUp_L hs ha hb
    · -- 34 `(λ t)[σ] = λ (t[σ↑])`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht,
        s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbLamSub hs ha hb ht
    · -- 35 `⟨u⟩`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, u, _, u', _, rfl, rfl, hu,
        rfl, rfl⟩ := hρ
      gb_simp
      exact gbSgl_rel (gbTyU_left ha) hu
    · -- 36 `⟨u⟩ = ⟨id, u⟩`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, u, _, rfl, hu, rfl⟩ := hρ
      gb_simp
      exact gbSgl_rel ha hu
    · -- 37 `t · u`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, u, _, u', _, rfl, rfl, hu, rfl, rfl⟩ := hρ
      gb_simp
      exact gbTmRel_sub (gbSgl_rel (gbTyU_left ha) hu) (gbApp_rel (gbTyU_left hb) ht)
    · -- 38 `t · u = (app t)[⟨u⟩]`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht, u, _, rfl, hu, rfl⟩ := hρ
      gb_simp
      exact gbTmRel_sub (gbSgl_rel ha hu) (gbApp_rel hb ht)
    · -- 39 `Σ A B`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gb_simp
      exact gbSgP_rel gbUp_L ha hb
    · -- 40 `(x, y)`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        x, _, x', _, rfl, rfl, hx, y, _, y', _, rfl, rfl, hy, rfl, rfl⟩ := hρ
      gb_simp
      exact gbPair_rel (gbTyU_left ha) (gbTyU_left hb) hx hy
    · -- 41 `fst`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gb_simp
      exact gbFst_rel (gbTyU_left ha) (gbTyU_left hb) ht
    · -- 42 `snd`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gb_simp
      exact gbSnd_rel (gbTyU_left ha) (gbTyU_left hb) ht
    · -- 43 `fst (x, y) = x`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, b, _, rfl, -, x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hρ
      gb_simp
      exact gbFstPair hx hy
    · -- 44 `snd (x, y) = y`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, b, _, rfl, -, x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hρ
      gb_simp
      exact gbSndPair hx hy
    · -- 45 `(fst t, snd t) = t`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht, rfl⟩ := hρ
      gb_simp
      exact gbSgEta ha hb ht
    · -- 46 `(Σ A B)[σ]`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbSgP_sub gbUp_L hs ha hb
    · -- 47 `(x, y)[σ] = (x[σ], y[σ])`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, x, _, rfl, hx,
        y, _, rfl, hy, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbPairSub hs ha hb hx hy
    · -- 48 `Bool`
      intro ρ ρ' _
      gb_simp
      exact gbKTy .bool _
    · -- 49 `Bool[σ] = Bool`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbKTy_sub .bool hs
    · -- 50 `true`
      intro ρ ρ' _
      gb_simp
      exact gbKTm .bool gpTt _
    · -- 51 `false`
      intro ρ ρ' _
      gb_simp
      exact gbKTm .bool gpFf _
    · -- 52 `true[σ] = true`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbKTm_sub .bool gpTt hs
    · -- 53 `false[σ] = false`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbKTm_sub .bool gpFf hs
    · -- 54 `if`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, c, _, c', _, rfl, rfl, -, ct, _, ct', _, rfl, rfl, hct,
        cf, _, cf', _, rfl, rfl, hcf, b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
      gb_simp
      exact gbIf_rel hct hcf hb
    · -- 55 `if C ct cf true = ct`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, c, _, rfl, -, ct, _, rfl, hct, cf, _, rfl, -, rfl⟩ := hρ
      gb_simp
      exact gbIfTrue hct
    · -- 56 `if C ct cf false = cf`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, c, _, rfl, -, ct, _, rfl, -, cf, _, rfl, hcf, rfl⟩ := hρ
      gb_simp
      exact gbIfFalse hcf
    · -- 57 `(if C ct cf b)[σ]`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, c, _, rfl, -, ct, _, rfl, hct, cf, _, rfl, hcf,
        b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbIfSub hs hct hcf hb
    · -- 58 `U`
      intro ρ ρ' _
      gb_simp
      exact gbKTy (.univ rfl) _
    · -- 59 `U[σ] = U`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbKTy_sub (.univ rfl) hs
    · -- 60 `El a`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gb_simp
      exact gbEl_rel ha
    · -- 61 `(El a)[σ] = El (a[σ])`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbTyU_comp hs (gbEl_rel ha)
    · -- 62 `π a b`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gb_simp
      exact gbPiC_rel ha hb
    · -- 63 `El (π a b) = Π (El a) (El b)`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, rfl⟩ := hρ
      gb_simp
      exact gbTyU_up gbUp_none (gbPiP_rel gbUp_none (gbTmU_iff.1 ha) (gbTmU_iff.1 hb))
    · -- 64 `(π a b)[σ]`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbTmU_iff.2 (gbPiP_sub gbUp_none hs (gbTmU_iff.1 ha) (gbTmU_iff.1 hb))
    · -- 65 `σ a b`
      intro ρ ρ' hρ
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gb_simp
      exact gbSgC_rel ha hb
    · -- 66 `El (σ a b) = Σ (El a) (El b)`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, rfl⟩ := hρ
      gb_simp
      exact gbTyU_up gbUp_none (gbSgP_rel gbUp_none (gbTmU_iff.1 ha) (gbTmU_iff.1 hb))
    · -- 67 `(σ a b)[σ]`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbTmU_iff.2 (gbSgP_sub gbUp_none hs (gbTmU_iff.1 ha) (gbTmU_iff.1 hb))
    · -- 68 `bool`
      intro ρ ρ' _
      gb_simp
      exact gbTmU_iff.2 (gbKTy .bool _)
    · -- 69 `El bool = Bool`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, rfl⟩ := hρ
      gb_simp
      exact gbKTy .bool _
    · -- 70 `bool[σ] = bool`
      intro ρ hρ
      gb_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gb_simp
      exact gbTmU_iff.2 (gbKTy_sub .bool hs)
    · -- 71 `Fam Γ A`
      intro ρ ρ' hρ x y
      gb_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gb_simp
      have e : gbExt (gbCtxEl g) a = gbExt (gbCtxEl g') a' := gbCtxEl_congr (gbConRel_ext hg ha)
      rw [e]
    · -- 72 `Fam Γ A = Ty (Γ.A)`
      intro ρ _ x y
      exact Iff.rfl

/-! ## The graded boxes -/

theorem gbModel_rel73 (as : List Tree) (x y : Tree) :
    gbModel.rel 73 as x y ↔ (x = y ∧ ∃ n, x = gdNat n) := Iff.rfl
theorem gbModel_op74 (as : List Tree) : gbModel.op 74 as = .leaf := rfl
theorem gbModel_op75 (as : List Tree) : gbModel.op 75 as = .stem (as.getD 0 .leaf) := rfl
theorem gbModel_op76 (as : List Tree) :
    gbModel.op 76 as = gbModP gbTag0 (as.getD 2 .leaf) (as.getD 1 .leaf) := rfl
theorem gbModel_op78 (as : List Tree) :
    gbModel.op 78 as = compT (.stem .leaf) (as.getD 3 .leaf) := rfl
theorem gbModel_op80 (as : List Tree) : gbModel.op 80 as = as.getD 3 .leaf := rfl
theorem gbModel_op81 (as : List Tree) :
    gbModel.op 81 as = gbMapP (as.getD 4 .leaf) (as.getD 5 .leaf) := rfl
theorem gbModel_op82 (as : List Tree) :
    gbModel.op 82 as = gbModP gbTag1 (as.getD 2 .leaf) (as.getD 1 .leaf) := rfl
theorem gbModel_op84 (as : List Tree) : gbModel.op 84 as = gbLmapP (as.getD 3 .leaf) := rfl
theorem gbModel_op85 (as : List Tree) : gbModel.op 85 as = gdLkP (as.getD 3 .leaf) := rfl
theorem gbModel_op86 (as : List Tree) : gbModel.op 86 as = .fork .leaf fixT := rfl
theorem gbModel_op88 (as : List Tree) :
    gbModel.op 88 as = gbModP gbTag2 (as.getD 2 .leaf) (as.getD 1 .leaf) := rfl
theorem gbModel_op90 (as : List Tree) :
    gbModel.op 90 as = compT (.stem .leaf) (as.getD 3 .leaf) := rfl
theorem gbModel_op92 (as : List Tree) : gbModel.op 92 as = gdRunP (as.getD 3 .leaf) := rfl
theorem gbModel_op95 (as : List Tree) : gbModel.op 95 as = as.getD 3 .leaf := rfl
theorem gbModel_op96 (as : List Tree) :
    gbModel.op 96 as = gbModP gbTag0 (as.getD 2 .leaf) (as.getD 1 .leaf) := rfl
theorem gbModel_op99 (as : List Tree) :
    gbModel.op 99 as = gbModP gbTag3 (as.getD 2 .leaf) (as.getD 1 .leaf) := rfl
theorem gbModel_op100 (as : List Tree) : gbModel.op 100 as = .fork .leaf idT := rfl
theorem gbModel_op101 (as : List Tree) : gbModel.op 101 as = .fork .leaf fixT := rfl

/-- Terms of the partial box, of guarded steps, of the total box, of total
steps. -/
theorem gbTm_box {R : PER} {n a t t' : Tree} (ha : gbTyRel R a a) :
    gbTmRel R (gbModP gbTag0 n a) t t' ↔ gbModRel (gdPBox (gdGrade n)) R a t t' :=
  gbTm_mod gbTag0_lt ha
theorem gbTm_gd {R : PER} {n a t t' : Tree} (ha : gbTyRel R a a) :
    gbTmRel R (gbModP gbTag1 n a) t t' ↔ gbModRel (gdStepP (gdGrade n)) R a t t' :=
  gbTm_mod gbTag1_lt ha
theorem gbTm_tbox {R : PER} {n a t t' : Tree} (ha : gbTyRel R a a) :
    gbTmRel R (gbModP gbTag2 n a) t t' ↔ gbModRel (gdTBox (gdGrade n)) R a t t' :=
  gbTm_mod gbTag2_lt ha
theorem gbTm_tgd {R : PER} {n a t t' : Tree} (ha : gbTyRel R a a) :
    gbTmRel R (gbModP gbTag3 n a) t t' ↔ gbModRel (gdStepTP (gdGrade n)) R a t t' :=
  gbTm_mod gbTag3_lt ha

/-- Unfold the syntax of `gbPres` and the model. -/
macro "gbx_simp" : tactic => `(tactic| simp only [Nat.reduceAdd, Model.srel, Model.ev_op,
  Model.ev_var, Model.evL_cons, Model.evL_nil, List.getD_cons_zero, List.getD_cons_succ,
  gbModel_rel0, gbModel_rel1, gbModel_rel2, gbModel_rel3, gbModel_rel73, gbModel_op9,
  gbModel_op12, gbModel_op14, gbModel_op15, gbModel_op16, gbModel_op21, gbModel_op26,
  gbModel_op48, gbModel_op50, gbModel_op51, gbModel_op58, gbModel_op60, gbModel_op68,
  gbModel_op74, gbModel_op75, gbModel_op76, gbModel_op78, gbModel_op80, gbModel_op81,
  gbModel_op82, gbModel_op84, gbModel_op85, gbModel_op86, gbModel_op88, gbModel_op90,
  gbModel_op92, gbModel_op95, gbModel_op96, gbModel_op99, gbModel_op100, gbModel_op101,
  gbCtxEl_fork, gbCtxEl_leaf, Examples.CwF.Con, Examples.CwF.Sub, Examples.CwF.Ty,
  Examples.CwF.TmS, Examples.CwF.tySub, Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS,
  Examples.CwF.qS, Examples.TT.emp, Examples.TT.piTy, Examples.TT.boolTy, Examples.TT.trueTm,
  Examples.TT.falseTm, Examples.TT.uTy, Examples.TT.elTy, Examples.TT.boolCode,
  Examples.TT.bool0, gbGrS, gbZ, gbSuc, gbBoxTy, gbNextTm, gbDownTm, gbMapTm, gbGdTy,
  gbLmapTm, gbLkTm, gbLobTm, gbTBoxTy, gbTNextTm, gbRunTm, gbForgetTm, gbBoxCode, gbTGdTy,
  gbTidTm, gbTLobTm, gbArr, gbLobTy, gbTLobTy] at *)

/-- Unfold the environments of an operation or sort declaration of `gbExtra`. -/
macro "gbx_env" h:ident : tactic => `(tactic| simp only [Model.envRel, gbC3, gbSubC, gbSubC1,
  List.cons_append, List.nil_append, grArgsRel_cons, grArgsRel_nil] at $h:ident)

/-- Unfold the environments of an axiom of `gbExtra`. -/
macro "gbx_envd" h:ident : tactic => `(tactic| simp only [Model.envRel, gbC3, gbSubC, gbSubC1,
  List.cons_append, List.nil_append, grArgsRel_cons_diag, grArgsRel_nil_diag] at $h:ident)

set_option maxHeartbeats 2000000 in
/-- **The twenty-six new declarations hold in the model.** -/
theorem gbExtra_holds : ∀ (i : Nat) (D : Decl), gbExtra[i]? = some D →
    gbModel.DeclHolds (73 + i) D := by
  intro i D hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | i
    <;> simp [gbExtra, gbTySubAx] at hi <;> subst hi
  · -- 73 `Gr`
    intro ρ ρ' _ x y
    exact Iff.rfl
  · -- 74 `0`
    intro ρ ρ' _
    exact (gbModel_rel73 _ _ _).2 ⟨rfl, 0, rfl⟩
  · -- 75 `succ`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨k, _, k', _, rfl, rfl, hk, rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, n, rfl⟩ := hk
    exact ⟨rfl, n + 1, rfl⟩
  · -- 76 `□ₙ A`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gbModP_rel gbTag0_lt ha
  · -- 77 `(□ₙ A)[σ]`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
    gbx_simp
    exact gbModP_sub gbTag0_lt hs ha
  · -- 78 `next`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gbTm_box (gbTyU_left ha)).2 (gbNext_rel ht)
  · -- 79 `(next t)[σ]`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, t, _, rfl, ht,
      s, _, rfl, hs, rfl⟩ := hρ
    gbx_simp
    exact gbTmMod_sub gbTag0_lt hs ha (gbNextSub hs ht)
  · -- 80 `down`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    refine (gbTm_box (gbTyU_left ha)).2 (gbModRel_mono ?_ ((gbTm_box (gbTyU_left ha)).1 hb))
    intro S c c' h
    exact ⟨gdPB_mono (Nat.le_succ _) h.1, gdPB_mono (Nat.le_succ _) h.2⟩
  · -- 81 `map`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
      k, _, k', _, rfl, rfl, hk, f, _, f', _, rfl, rfl, hf, c, _, c', _, rfl, rfl, hc,
      rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gbTm_box (gbTyU_left hb)).2 (gbMap_rel (gbTyU_left ha) (gbTyU_left hb) hf
      ((gbTm_box (gbTyU_left ha)).1 hc))
  · -- 82 `Gd A n`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gbModP_rel gbTag1_lt ha
  · -- 83 `(Gd A n)[σ]`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
    gbx_simp
    exact gbModP_sub gbTag1_lt hs ha
  · -- 84 `lmap`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      f, _, f', _, rfl, rfl, hf, rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gbTm_gd (gbTyU_left ha)).2 (gbLmap_rel (gbTyU_left ha) hf)
  · -- 85 `lk`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      d, _, d', _, rfl, rfl, hd, rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gbTm_gd (gbTyU_left ha)).2 (gbLk_rel ((gbTm_box (gbTyU_left ha)).1 hd))
  · -- 86 `löb`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gbLob_tm (gbTyU_left ha)
  · -- 87 `löb[σ]`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
    gbx_simp
    exact gbLobSub hs ha
  · -- 88 `■ₙ A`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gbModP_rel gbTag2_lt ha
  · -- 89 `(■ₙ A)[σ]`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
    gbx_simp
    exact gbModP_sub gbTag2_lt hs ha
  · -- 90 `tnext`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact (gbTm_tbox (gbTyU_left ha)).2 (gbTNext_rel ht)
  · -- 91 `(tnext t)[σ]`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, t, _, rfl, ht,
      s, _, rfl, hs, rfl⟩ := hρ
    gbx_simp
    exact gbTmMod_sub gbTag2_lt hs ha (gbTNextSub hs ht)
  · -- 92 `run`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gbRun_rel ((gbTm_tbox (gbTyU_left ha)).1 hb)
  · -- 93 `(run b)[σ]`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, b, _, rfl, hb,
      s, _, rfl, hs, rfl⟩ := hρ
    gbx_simp
    exact gbRunSub hs ((gbTm_tbox ha).1 hb)
  · -- 94 `run (tnext t) = t`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, -, k, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
    gbx_simp
    exact gbRunNext_rel ht
  · -- 95 `forget`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    refine (gbTm_box (gbTyU_left ha)).2 (gbModRel_mono ?_ ((gbTm_tbox (gbTyU_left ha)).1 hb))
    intro S c c' h
    exact gdTBox_PBox h
  · -- 96 `box a n`
    intro ρ ρ' hρ
    gbx_env hρ
    obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, k, _, k', _, rfl, rfl, hk,
      rfl, rfl⟩ := hρ
    gbx_simp
    obtain ⟨rfl, -⟩ := hk
    exact gbTmU_iff.2 (gbModP_rel gbTag0_lt (gbTmU_iff.1 ha))
  · -- 97 `El (box a n) = □ₙ (El a)`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, rfl⟩ := hρ
    gbx_simp
    exact gbModP_rel gbTag0_lt (gbEl_rel ha)
  · -- 98 `(box a n)[σ]`
    intro ρ hρ
    gbx_envd hρ
    obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, k, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
    gbx_simp
    exact gbTmU_iff.2 (gbModP_sub gbTag0_lt hs (gbTmU_iff.1 ha))

/-- **The program model of the type theory with graded box types**: all 99
declarations of `gbPres` hold, the 73 of `TT.pres` by `gbModel_isModelTT`,
the twenty-six new ones by `gbExtra_holds`. -/
theorem gbModel_isModel : gbModel.IsModel gbPres where
  symm := fun S as _ _ h => (gbSort S as).symm h
  trans := fun S as _ _ _ h1 h2 => (gbSort S as).trans h1 h2
  decl := by
    intro k D hk
    by_cases hk73 : k < 73
    · rw [gbPres, List.getElem?_append_left (by rw [Examples.TT.pres_length]; exact hk73)] at hk
      exact gbModel_isModelTT.decl k D hk
    · obtain ⟨i, rfl⟩ : ∃ i, k = 73 + i := ⟨k - 73, by omega⟩
      have hi : gbExtra[i]? = some D := by
        rw [gbPres, List.getElem?_append_right (by rw [Examples.TT.pres_length]; omega),
          Examples.TT.pres_length, Nat.add_sub_cancel_left] at hk
        exact hk
      exact gbExtra_holds i D hi

/-- **Soundness**: every judgement derivable in `gbPres` holds in the model. -/
theorem gbModel_sound {J : Judgement} (h : Derivable gbPres J) : gbModel.Holds J :=
  Model.sound_of_WF gbPres_wf gbModel_isModel h

/-- **The type theory with graded box types is consistent**: `◇ ⊢ true = false :
Bool` is not derivable. -/
theorem gbConsistent : ¬ Derivable gbPres
    (.tmEq [] (Examples.TT.trueTm Examples.TT.emp) (Examples.TT.falseTm Examples.TT.emp)
      (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) := by
  intro h
  have H := gbModel_sound h [] trivial
  gbx_simp
  obtain ⟨S, y, y', k1, -, e1, e2, hy⟩ := H .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := e1.det (Eval.k _ _)
  obtain rfl := e2.det (Eval.k _ _)
  obtain rfl := gbAt_det k1 (gbK_at .bool)
  rcases hy with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

end Gat
end TreeCalculus

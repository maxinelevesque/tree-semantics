/-
# A model of the whole type theory made of programs

`TT.pres` (`GatTT`) presents a dependent type theory as a GAT in 73
declarations: categories with families with all their axioms, Π, Σ, booleans
with dependent elimination, a Tarski universe closed under `π`, `σ` and
`bool`, and a sort defined by a sort axiom. `GatTTSem` gives it a model in
Lean's types; `GatTTModel` gives its CwF part (positions 0 to 25) a model whose
elements are trees. This module gives **all 73 declarations** a model whose
elements are trees: the realizability (PER) model of dependent type theory
with a universe, carried out over tree calculus with the codes of
`GatPerCore`.

**The model** (`gpModel : Model Tree`). Every value is a tree, and every
operation builds a tree from trees:
* a **context** is a tree read as a telescope (`△` empty, `fork Γ A`
  extended), whose environments form the PER `gpCtxEl Γ`; two contexts are
  equal when they have the same environments;
* a **type** in `Γ` is a program computing, from each environment, a code of
  `GpDec`; two types are equal when they compute codes denoting the same PER
  at related environments;
* a **term** is a program computing, from each environment, an element of
  the PER its type denotes there, compared extensionally; a **substitution**
  is a program between environments, compared extensionally;
* substitution is composition `compT`, `Γ.A = fork Γ A`, `p = fstT`,
  `q = sndT`, `⟨σ, t⟩ = pairT σ t`, `◇ = △`, `ε = K △`;
* `Π A B` and the code `π a b` are the same program `gpPiP`, which at `x`
  computes the code `fork △ (fork (A x) (curryAt B x))`; `λ = curryT`,
  `app = uncurryT`, `σ↑ = pairT (σ ∘ fstT) sndT`, `⟨u⟩ = pairT idT u`,
  `t · u = uncurryT t ∘ ⟨u⟩`;
* `Σ A B` and `σ a b` are `gpSgP`, pairs are `pairT`, projections
  `fstT ∘ t`, `sndT ∘ t`;
* `Bool` and the code `bool` are `K △`, `true = K tt`, `false = K ff`, and
  `if` is the triage program `gpIfP`;
* `U = K (stem △)`, whose PER is the small codes compared by meaning, and
  `El a = a`: a term of the universe *is* a type, since small codes are codes.

So `El (π a b) = Π (El a) (El b)` and `El bool = Bool` hold on the nose, as
equal trees; every other axiom holds up to the model's equality, by the lemmas
of `GatPerCore`. The trees `K △` play four roles (`Bool`, `bool`, `false`,
`ε`): the interpretation is untyped, and only behaviour at the right sorts
matters.

* `gpConPER`, `gpTyPER`, `gpTmPER`, `gpSort`, `gpOp`, **`gpModel`**   the model
* **`gpModel_isModel`**           **`gpModel` is a model of all 73 declarations of `TT.pres`**
* `gpModel_sound`                  every derivable judgement holds in it (`Model.sound_of_WF`)

Not proved here. Consequences (consistency, the polymorphic identity, the
comparison with `ttCwF`) are in `GatPerFacts`. The model's meanings of types
are Lean PERs and its equality of types is equality of those PERs, which no
tree decides; the trees interpret the syntax, but the relations are
propositions of Lean, not realized by trees here (`GatPerReal` later builds a
realized model on this one, whose realizers carry the two values but no
evidence of their equality). The operations are total
Lean functions on trees, so the model also interprets ill-typed terms, and it
has semantic objects no syntax needs: every tree is a context (related to
itself), an unknown operation gives `△`, which is a context, and over the
context `stem △`, which has no environments, every pair of programs is related
as types and as terms, vacuously. None of this touches the closed judgements
used for consistency, whose context `△` has the one environment `△`. Nothing about normalization, canonicity
or decidability of the type theory is shown.
-/
import TreeCalculus.GatPerCore
import TreeCalculus.GatTT

namespace TreeCalculus
namespace Gat

open Tree

/-! ## The model -/

/-- Contexts with their equality. -/
def gpConPER : PER where
  rel := gpConRel
  symm := fun h p q => (h p q).symm
  trans := fun h1 h2 p q => (h1 p q).trans (h2 p q)

/-- Types over `R` with their equality. -/
def gpTyPER (R : PER) : PER where
  rel := gpTyRel R
  symm := gpTyU_symm
  trans := gpTyU_trans

/-- Terms of type `a` over `R` with their equality. -/
def gpTmPER (R : PER) (a : Tree) : PER where
  rel := gpTmRel R a
  symm := gpTmRel_symm
  trans := gpTmRel_trans

/-- **The sorts**: `Con` (0), `Sub Γ Δ` (1), `Ty Γ` (2), `Tm Γ A` (3) and
`Fam Γ A = Ty (Γ.A)` (71), each a PER on trees. -/
def gpSort : Nat → List Tree → PER
  | 0, _ => gpConPER
  | 1, as => (gpCtxEl (as.getD 0 .leaf)).arrow (gpCtxEl (as.getD 1 .leaf))
  | 2, as => gpTyPER (gpCtxEl (as.getD 0 .leaf))
  | 3, as => gpTmPER (gpCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf)
  | 71, as => gpTyPER (gpCtxEl (.fork (as.getD 0 .leaf) (as.getD 1 .leaf)))
  | _, _ => grEmpty

/-- **The operations**, at the positions of `TT.pres`, on the arguments of
each declaration's context. -/
def gpOp : Nat → List Tree → Tree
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
  | _, _ => .leaf

/-- **The model of the type theory made of programs.** -/
def gpModel : Model Tree := ⟨fun S as => (gpSort S as).rel, gpOp⟩

@[simp] theorem gpModel_rel0 (as : List Tree) (g g' : Tree) :
    gpModel.rel 0 as g g' ↔ gpConRel g g' := Iff.rfl
@[simp] theorem gpModel_rel1 (as : List Tree) (f f' : Tree) :
    gpModel.rel 1 as f f' ↔
      ((gpCtxEl (as.getD 0 .leaf)).arrow (gpCtxEl (as.getD 1 .leaf))).rel f f' := Iff.rfl
@[simp] theorem gpModel_rel2 (as : List Tree) (a a' : Tree) :
    gpModel.rel 2 as a a' ↔ gpTyRel (gpCtxEl (as.getD 0 .leaf)) a a' := Iff.rfl
@[simp] theorem gpModel_rel3 (as : List Tree) (t t' : Tree) :
    gpModel.rel 3 as t t' ↔ gpTmRel (gpCtxEl (as.getD 0 .leaf)) (as.getD 1 .leaf) t t' := Iff.rfl
@[simp] theorem gpModel_rel71 (as : List Tree) (a a' : Tree) :
    gpModel.rel 71 as a a' ↔
      gpTyRel (gpCtxEl (.fork (as.getD 0 .leaf) (as.getD 1 .leaf))) a a' := Iff.rfl

theorem gpModel_op4 (as : List Tree) : gpModel.op 4 as = idT := rfl
theorem gpModel_op5 (as : List Tree) :
    gpModel.op 5 as = compT (as.getD 4 .leaf) (as.getD 3 .leaf) := rfl
theorem gpModel_op9 (as : List Tree) :
    gpModel.op 9 as = compT (as.getD 2 .leaf) (as.getD 3 .leaf) := rfl
theorem gpModel_op12 (as : List Tree) :
    gpModel.op 12 as = compT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gpModel_op14 (as : List Tree) :
    gpModel.op 14 as = .fork (as.getD 0 .leaf) (as.getD 1 .leaf) := rfl
theorem gpModel_op15 (as : List Tree) : gpModel.op 15 as = fstT := rfl
theorem gpModel_op16 (as : List Tree) : gpModel.op 16 as = sndT := rfl
theorem gpModel_op17 (as : List Tree) :
    gpModel.op 17 as = pairT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gpModel_op21 (as : List Tree) : gpModel.op 21 as = .leaf := rfl
theorem gpModel_op22 (as : List Tree) : gpModel.op 22 as = .fork .leaf .leaf := rfl
theorem gpModel_op26 (as : List Tree) :
    gpModel.op 26 as = gpPiP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gpModel_op27 (as : List Tree) : gpModel.op 27 as = curryT (as.getD 3 .leaf) := rfl
theorem gpModel_op28 (as : List Tree) : gpModel.op 28 as = uncurryT (as.getD 3 .leaf) := rfl
theorem gpModel_op31 (as : List Tree) : gpModel.op 31 as = gpLiftP (as.getD 3 .leaf) := rfl
theorem gpModel_op35 (as : List Tree) : gpModel.op 35 as = pairT idT (as.getD 2 .leaf) := rfl
theorem gpModel_op37 (as : List Tree) :
    gpModel.op 37 as = compT (uncurryT (as.getD 3 .leaf)) (pairT idT (as.getD 4 .leaf)) := rfl
theorem gpModel_op39 (as : List Tree) :
    gpModel.op 39 as = gpSgP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gpModel_op40 (as : List Tree) :
    gpModel.op 40 as = pairT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gpModel_op41 (as : List Tree) : gpModel.op 41 as = compT fstT (as.getD 3 .leaf) := rfl
theorem gpModel_op42 (as : List Tree) : gpModel.op 42 as = compT sndT (as.getD 3 .leaf) := rfl
theorem gpModel_op48 (as : List Tree) : gpModel.op 48 as = .fork .leaf .leaf := rfl
theorem gpModel_op50 (as : List Tree) : gpModel.op 50 as = .fork .leaf tt := rfl
theorem gpModel_op51 (as : List Tree) : gpModel.op 51 as = .fork .leaf ff := rfl
theorem gpModel_op54 (as : List Tree) :
    gpModel.op 54 as = gpIfP (as.getD 2 .leaf) (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
theorem gpModel_op58 (as : List Tree) : gpModel.op 58 as = .fork .leaf (.stem .leaf) := rfl
theorem gpModel_op60 (as : List Tree) : gpModel.op 60 as = as.getD 1 .leaf := rfl
theorem gpModel_op62 (as : List Tree) :
    gpModel.op 62 as = gpPiP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gpModel_op65 (as : List Tree) :
    gpModel.op 65 as = gpSgP (as.getD 1 .leaf) (as.getD 2 .leaf) := rfl
theorem gpModel_op68 (as : List Tree) : gpModel.op 68 as = .fork .leaf .leaf := rfl

/-! ## Checking the declarations -/

/-- Unfold the syntax of `TT.pres` and the model, everywhere. -/
macro "gp_simp" : tactic => `(tactic| simp only [Nat.reduceAdd, Model.srel, Model.ev_op,
  Model.ev_var, Model.evL_cons, Model.evL_nil, List.getD_cons_zero, List.getD_cons_succ, gpModel_rel0,
  gpModel_rel1, gpModel_rel2, gpModel_rel3, gpModel_rel71, gpModel_op4, gpModel_op5, gpModel_op9,
  gpModel_op12, gpModel_op14, gpModel_op15, gpModel_op16, gpModel_op17, gpModel_op21,
  gpModel_op22, gpModel_op26, gpModel_op27, gpModel_op28, gpModel_op31, gpModel_op35,
  gpModel_op37, gpModel_op39, gpModel_op40, gpModel_op41, gpModel_op42, gpModel_op48,
  gpModel_op50, gpModel_op51, gpModel_op54, gpModel_op58, gpModel_op60, gpModel_op62,
  gpModel_op65, gpModel_op68, gpCtxEl_fork, gpCtxEl_leaf, Examples.CwF.Con, Examples.CwF.Sub,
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
macro "gp_env" h:ident : tactic => `(tactic| simp only [Model.envRel, Examples.CwF.pairCtx,
  Examples.TT.piCtx, Examples.TT.liftCtx, Examples.TT.subCtx, Examples.TT.codeCtx,
  Examples.TT.codeSubCtx, Examples.TT.ifCtx4, Examples.TT.ifCtx, Examples.TT.ifSubCtx,
  List.cons_append, List.nil_append, grArgsRel_cons, grArgsRel_nil] at $h:ident)

/-- Unfold the environments of an axiom. -/
macro "gp_envd" h:ident : tactic => `(tactic| simp only [Model.envRel, Examples.CwF.pairCtx,
  Examples.TT.piCtx, Examples.TT.liftCtx, Examples.TT.subCtx, Examples.TT.codeCtx,
  Examples.TT.codeSubCtx, Examples.TT.ifCtx4, Examples.TT.ifCtx, Examples.TT.ifSubCtx,
  List.cons_append, List.nil_append, grArgsRel_cons_diag, grArgsRel_nil_diag] at $h:ident)

set_option maxHeartbeats 4000000 in
/-- **Programs form a model of the whole type theory**: all 73 declarations
of `TT.pres`, with Π, Σ, the booleans and the universe interpreted by
programs. -/
theorem gpModel_isModel : gpModel.IsModel Examples.TT.pres where
  symm := fun S as _ _ h => (gpSort S as).symm h
  trans := fun S as _ _ _ h1 h2 => (gpSort S as).trans h1 h2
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
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, d, _, d', _, rfl, rfl, hd, rfl, rfl⟩ := hρ
      gp_simp
      rw [gpCtxEl_congr hg, gpCtxEl_congr hd]
    · -- 2 `Ty Γ`
      intro ρ ρ' hρ x y
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, rfl, rfl⟩ := hρ
      gp_simp
      rw [gpCtxEl_congr hg]
    · -- 3 `Tm Γ A`
      intro ρ ρ' hρ x y
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gp_simp
      rw [← gpCtxEl_congr hg]
      exact gpTmRel_congr ha
    · -- 4 `id`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gp_simp
      exact id_typed _
    · -- 5 composition
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, t, _, t', _, rfl, rfl, -,
        s, _, s', _, rfl, rfl, hs, u, _, u', _, rfl, rfl, hu, rfl, rfl⟩ := hρ
      gp_simp
      exact comp_typed hs hu
    · -- 6 `σ ∘ id = σ`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact grArrow_comp_id hs
    · -- 7 `id ∘ σ = σ`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact grArrow_id_comp hs
    · -- 8 associativity
      intro ρ hρ
      gp_envd hρ
      obtain ⟨a, _, rfl, -, b, _, rfl, -, c, _, rfl, -, d, _, rfl, -,
        f, _, rfl, hf, g, _, rfl, hg, h, _, rfl, hh, rfl⟩ := hρ
      gp_simp
      exact grArrow_assoc hf hg hh
    · -- 9 `A[σ]`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gp_simp
      exact gpTyU_comp hs ha
    · -- 10 `A[id] = A`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, rfl⟩ := hρ
      gp_simp
      exact gpTyU_comp_id ha
    · -- 11 `A[τ ∘ σ] = A[τ][σ]`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha,
        s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gp_simp
      exact gpTyU_assoc hs ht ha
    · -- 12 `t[σ]`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -,
        t, _, t', _, rfl, rfl, ht, s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gp_simp
      exact gpTmRel_sub hs ht
    · -- 13 `t[id] = t`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
      gp_simp
      exact gpTmRel_comp_id ht
    · -- 14 `Γ.A`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gp_simp
      exact gpConRel_ext hg ha
    · -- 15 `p`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gp_simp
      exact gpExt_fst _ _
    · -- 16 `q`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      gp_simp
      exact gpExt_snd _ _
    · -- 17 `⟨σ, t⟩`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gp_simp
      exact gpExt_pair hs (gpTyU_left ha) ht
    · -- 18 `p ∘ ⟨σ, t⟩ = σ`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gp_simp
      exact gpArrow_fst_pairT hs ht
    · -- 19 `q[⟨σ, t⟩] = t`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      gp_simp
      exact gpTm_snd_pairT hs ht
    · -- 20 `t[τ ∘ σ] = t[τ][σ]`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, -, s, _, rfl, hs,
        t, _, rfl, ht, u, _, rfl, hu, rfl⟩ := hρ
      gp_simp
      exact gpTmRel_assoc hs ht hu
    · -- 21 `◇`
      intro ρ ρ' _
      gp_simp
      intro p q
      exact Iff.rfl
    · -- 22 `ε`
      intro ρ ρ' _
      gp_simp
      exact gpEps_arrow _
    · -- 23 `σ = ε`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpEps_unique hs
    · -- 24 `⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs,
        t, _, rfl, ht, τ, _, rfl, hτ, rfl⟩ := hρ
      gp_simp
      exact gpPairComp hτ hs ha ht
    · -- 25 `⟨p, q⟩ = id`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, rfl⟩ := hρ
      gp_simp
      exact gpPairEta _ _
    · -- 26 `Π A B`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gp_simp
      exact gpPiP_rel gpUp_L ha hb
    · -- 27 `λ`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gp_simp
      exact gpLam_rel (gpTyU_left ha) (gpTyU_left hb) ht
    · -- 28 `app`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gp_simp
      exact gpApp_rel (gpTyU_left hb) ht
    · -- 29 β
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, b, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
      gp_simp
      exact gpBeta ht
    · -- 30 η
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht, rfl⟩ := hρ
      gp_simp
      exact gpEta ha hb ht
    · -- 31 `σ↑`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      gp_simp
      exact gpLift_rel (gpTyU_left ha) hs
    · -- 32 `σ↑ = ⟨σ ∘ p, q⟩`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpLift_rel ha hs
    · -- 33 `(Π A B)[σ]`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpPiP_sub gpUp_L hs ha hb
    · -- 34 `(λ t)[σ] = λ (t[σ↑])`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht,
        s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpLamSub hs ha hb ht
    · -- 35 `⟨u⟩`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, u, _, u', _, rfl, rfl, hu,
        rfl, rfl⟩ := hρ
      gp_simp
      exact gpSgl_rel (gpTyU_left ha) hu
    · -- 36 `⟨u⟩ = ⟨id, u⟩`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, u, _, rfl, hu, rfl⟩ := hρ
      gp_simp
      exact gpSgl_rel ha hu
    · -- 37 `t · u`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, u, _, u', _, rfl, rfl, hu, rfl, rfl⟩ := hρ
      gp_simp
      exact gpTmRel_sub (gpSgl_rel (gpTyU_left ha) hu) (gpApp_rel (gpTyU_left hb) ht)
    · -- 38 `t · u = (app t)[⟨u⟩]`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht, u, _, rfl, hu, rfl⟩ := hρ
      gp_simp
      exact gpTmRel_sub (gpSgl_rel ha hu) (gpApp_rel hb ht)
    · -- 39 `Σ A B`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gp_simp
      exact gpSgP_rel gpUp_L ha hb
    · -- 40 `(x, y)`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        x, _, x', _, rfl, rfl, hx, y, _, y', _, rfl, rfl, hy, rfl, rfl⟩ := hρ
      gp_simp
      exact gpPair_rel (gpTyU_left ha) (gpTyU_left hb) hx hy
    · -- 41 `fst`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gp_simp
      exact gpFst_rel (gpTyU_left ha) (gpTyU_left hb) ht
    · -- 42 `snd`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      gp_simp
      exact gpSnd_rel (gpTyU_left ha) (gpTyU_left hb) ht
    · -- 43 `fst (x, y) = x`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, b, _, rfl, -, x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hρ
      gp_simp
      exact gpFstPair hx hy
    · -- 44 `snd (x, y) = y`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, b, _, rfl, -, x, _, rfl, hx, y, _, rfl, hy, rfl⟩ := hρ
      gp_simp
      exact gpSndPair hx hy
    · -- 45 `(fst t, snd t) = t`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, t, _, rfl, ht, rfl⟩ := hρ
      gp_simp
      exact gpSgEta ha hb ht
    · -- 46 `(Σ A B)[σ]`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpSgP_sub gpUp_L hs ha hb
    · -- 47 `(x, y)[σ] = (x[σ], y[σ])`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, x, _, rfl, hx,
        y, _, rfl, hy, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpPairSub hs ha hb hx hy
    · -- 48 `Bool`
      intro ρ ρ' _
      gp_simp
      exact gpKTy .bool _
    · -- 49 `Bool[σ] = Bool`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpKTy_sub .bool hs
    · -- 50 `true`
      intro ρ ρ' _
      gp_simp
      exact gpKTm .bool gpTt _
    · -- 51 `false`
      intro ρ ρ' _
      gp_simp
      exact gpKTm .bool gpFf _
    · -- 52 `true[σ] = true`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpKTm_sub .bool gpTt hs
    · -- 53 `false[σ] = false`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpKTm_sub .bool gpFf hs
    · -- 54 `if`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, c, _, c', _, rfl, rfl, -, ct, _, ct', _, rfl, rfl, hct,
        cf, _, cf', _, rfl, rfl, hcf, b, _, b', _, rfl, rfl, hb, rfl, rfl⟩ := hρ
      gp_simp
      exact gpIf_rel hct hcf hb
    · -- 55 `if C ct cf true = ct`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, c, _, rfl, -, ct, _, rfl, hct, cf, _, rfl, -, rfl⟩ := hρ
      gp_simp
      exact gpIfTrue hct
    · -- 56 `if C ct cf false = cf`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, c, _, rfl, -, ct, _, rfl, -, cf, _, rfl, hcf, rfl⟩ := hρ
      gp_simp
      exact gpIfFalse hcf
    · -- 57 `(if C ct cf b)[σ]`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, c, _, rfl, -, ct, _, rfl, hct, cf, _, rfl, hcf,
        b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpIfSub hs hct hcf hb
    · -- 58 `U`
      intro ρ ρ' _
      gp_simp
      exact gpKTy (.univ rfl) _
    · -- 59 `U[σ] = U`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpKTy_sub (.univ rfl) hs
    · -- 60 `El a`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gp_simp
      exact gpEl_rel ha
    · -- 61 `(El a)[σ] = El (a[σ])`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpTyU_comp hs (gpEl_rel ha)
    · -- 62 `π a b`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gp_simp
      exact gpPiC_rel ha hb
    · -- 63 `El (π a b) = Π (El a) (El b)`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, rfl⟩ := hρ
      gp_simp
      exact gpTyU_up gpUp_none (gpPiP_rel gpUp_none (gpTmU_iff.1 ha) (gpTmU_iff.1 hb))
    · -- 64 `(π a b)[σ]`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpTmU_iff.2 (gpPiP_sub gpUp_none hs (gpTmU_iff.1 ha) (gpTmU_iff.1 hb))
    · -- 65 `σ a b`
      intro ρ ρ' hρ
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha, b, _, b', _, rfl, rfl, hb,
        rfl, rfl⟩ := hρ
      gp_simp
      exact gpSgC_rel ha hb
    · -- 66 `El (σ a b) = Σ (El a) (El b)`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, rfl⟩ := hρ
      gp_simp
      exact gpTyU_up gpUp_none (gpSgP_rel gpUp_none (gpTmU_iff.1 ha) (gpTmU_iff.1 hb))
    · -- 67 `(σ a b)[σ]`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, ha, b, _, rfl, hb, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpTmU_iff.2 (gpSgP_sub gpUp_none hs (gpTmU_iff.1 ha) (gpTmU_iff.1 hb))
    · -- 68 `bool`
      intro ρ ρ' _
      gp_simp
      exact gpTmU_iff.2 (gpKTy .bool _)
    · -- 69 `El bool = Bool`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, rfl⟩ := hρ
      gp_simp
      exact gpKTy .bool _
    · -- 70 `bool[σ] = bool`
      intro ρ hρ
      gp_envd hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      gp_simp
      exact gpTmU_iff.2 (gpKTy_sub .bool hs)
    · -- 71 `Fam Γ A`
      intro ρ ρ' hρ x y
      gp_env hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      gp_simp
      have e : gpExt (gpCtxEl g) a = gpExt (gpCtxEl g') a' := gpCtxEl_congr (gpConRel_ext hg ha)
      rw [e]
    · -- 72 `Fam Γ A = Ty (Γ.A)`
      intro ρ _ x y
      exact Iff.rfl

/-- **Soundness**: every judgement derivable in the type theory holds in the
model made of programs. -/
theorem gpModel_sound {J : Judgement} (h : Derivable Examples.TT.pres J) : gpModel.Holds J :=
  Model.sound_of_WF Examples.TT.pres_wf gpModel_isModel h

end Gat
end TreeCalculus

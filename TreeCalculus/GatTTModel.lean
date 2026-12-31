/-
# A dependent type theory as a GAT: the program model of its CwF part

The dependent CwF of programs `grDCwF` (`GatRealCwF`) is a model of the
20-declaration fragment `CwF.pres`. This module extends it to the CwF axioms
that the fragment left out, which are positions 20 to 25 of the type theory
`TT.pres` (`GatTT`): functoriality of substitution in terms
(`t[τ ∘ σ] = t[τ][σ]`), the terminal object `◇` with `ε : Sub Γ ◇` and
`σ = ε`, and the η-law of comprehension in two halves
(`⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`, `⟨p, q⟩ = id`). The interpretation is
`grDCwF`'s, with `◇` the empty telescope `△` (its environments: the unit
type) and `ε` the constant program `K △`.

* `ttCwFOp`, `ttCwF`              `grDCwF` with `ε := K △`
* `grTmRel_assoc`, `ttEps_arrow`, `ttEps_unique`, `ttPairComp`, `ttPairEta`
                                  the new laws, up to the model's equality
* `cwfAll`, `cwfAll_eq`           the first 26 declarations of `TT.pres`
* **`ttCwF_isModel`**             **programs form a model of all the CwF axioms**
* `cwfAll_scoped`, `ttCwF_sound`  so every judgement derivable from them holds there

Not proved here. A model of the rest of `TT.pres` (Π, Σ, booleans, the
universe) made of programs; `GatTTSem` has a model of all of it in Lean's
types, and `GatPerModel` one made of programs, with types as PERs decoded
from code trees. Here the types of `grDCwF` are programs computing codes of the simple
types of `Tree.Ty`, compared by their codes, so a dependent product, whose
code would have to contain the program computing its family, has no code;
the next step is a universe of dependent type codes defined inductively
together with their PERs, with types compared by their decoded PERs.
-/
import TreeCalculus.GatTT
import TreeCalculus.GatRealCwF

namespace TreeCalculus
namespace Gat

open Tree

/-! ## The model -/

/-- `grDCwF`'s operations, with `ε := K △` (position 22); `◇` (position 21)
is `△` already. -/
def ttCwFOp : Nat → List Tree → Tree
  | 22, _ => .fork .leaf .leaf
  | f, as => grDCwFOp f as

/-- **The CwF of dependent types over trees, with a terminal object.** -/
def ttCwF : Model Tree := ⟨grDCwFRel, ttCwFOp⟩

@[simp] theorem ttCwF_rel (S : Nat) (as : List Tree) (x y : Tree) :
    ttCwF.rel S as x y = grDCwF.rel S as x y := rfl
@[simp] theorem ttCwF_op4 (as : List Tree) : ttCwF.op 4 as = idT := rfl
@[simp] theorem ttCwF_op5 (as : List Tree) :
    ttCwF.op 5 as = compT (as.getD 4 .leaf) (as.getD 3 .leaf) := rfl
@[simp] theorem ttCwF_op9 (as : List Tree) :
    ttCwF.op 9 as = compT (as.getD 2 .leaf) (as.getD 3 .leaf) := rfl
@[simp] theorem ttCwF_op12 (as : List Tree) :
    ttCwF.op 12 as = compT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
@[simp] theorem ttCwF_op14 (as : List Tree) :
    ttCwF.op 14 as = .fork (as.getD 0 .leaf) (as.getD 1 .leaf) := rfl
@[simp] theorem ttCwF_op15 (as : List Tree) : ttCwF.op 15 as = fstT := rfl
@[simp] theorem ttCwF_op16 (as : List Tree) : ttCwF.op 16 as = sndT := rfl
@[simp] theorem ttCwF_op17 (as : List Tree) :
    ttCwF.op 17 as = pairT (as.getD 3 .leaf) (as.getD 4 .leaf) := rfl
@[simp] theorem ttCwF_op21 (as : List Tree) : ttCwF.op 21 as = .leaf := rfl
@[simp] theorem ttCwF_op22 (as : List Tree) : ttCwF.op 22 as = .fork .leaf .leaf := rfl

/-! ## The new laws -/

/-- Functoriality of substitution in terms: `t[τ ∘ σ] = t[τ][σ]`. -/
theorem grTmRel_assoc {R S T : PER} {s t a u : Tree} (hs : (R.arrow S).rel s s)
    (ht : (S.arrow T).rel t t) (hu : grTmRel T a u u) :
    grTmRel R (compT a (compT t s)) (compT u (compT t s)) (compT (compT u t) s) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨z, z', f1, f2, hz⟩ := ht y y' hy
  obtain ⟨c, w, w', g1, g2, g3, g4, hw⟩ := hu z z' hz
  exact ⟨c, w, w', compT_eval (compT_eval e1 f1) g1, compT_eval (compT_eval e2 f2) g2,
    compT_eval (compT_eval e1 f1) g3, compT_eval e2 (compT_eval f2 g4), hw⟩

/-- `ε = K △` is a substitution into `◇`. -/
theorem ttEps_arrow (R : PER) : (R.arrow grUnit).rel (.fork .leaf .leaf) (.fork .leaf .leaf) :=
  fun _ _ _ => ⟨.leaf, .leaf, Eval.k _ _, Eval.k _ _, rfl, rfl⟩

/-- Every substitution into `◇` is `ε`. -/
theorem ttEps_unique {R : PER} {s : Tree} (hs : (R.arrow grUnit).rel s s) :
    (R.arrow grUnit).rel s (.fork .leaf .leaf) := by
  intro x x' hx
  obtain ⟨c, d, e1, -, hc, -⟩ := hs x x' hx
  exact ⟨c, .leaf, e1, Eval.k _ _, hc, rfl⟩

/-- `⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`. -/
theorem ttPairComp {R S T : PER} {a s t τ : Tree} (hτ : (R.arrow S).rel τ τ)
    (hs : (S.arrow T).rel s s) (ha : grTyRel T a a) (ht : grTmRel S (compT a s) t t) :
    (R.arrow (grSigma T a)).rel (compT (pairT s t) τ) (pairT (compT s τ) (compT t τ)) := by
  have hp := grSigma_pair hs ha ht
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hτ x x' hx
  obtain ⟨p, p', f1, f2, hpp⟩ := hp y y' hy
  obtain ⟨b, _, g1, _, _⟩ := hs y' y' (grRel_right hy)
  obtain ⟨_, u, _, _, _, g3, _, _⟩ := ht y' y' (grRel_right hy)
  obtain rfl := f2.det (pairT_eval g1 g3)
  exact ⟨p, _, compT_eval e1 f1, pairT_eval (compT_eval e2 g1) (compT_eval e2 g3), hpp⟩

/-- `⟨p, q⟩ = id` on the environments of `Γ.A`. -/
theorem ttPairEta (R : PER) (a : Tree) :
    ((grSigma R a).arrow (grSigma R a)).rel (pairT fstT sndT) idT := by
  intro p q hpq
  obtain ⟨x, y, x', y', rfl, rfl, -⟩ := id hpq
  exact ⟨_, _, pairT_eval (fstT_eval x y) (sndT_eval x y), idT_eval _, hpq⟩

/-! ## All the CwF axioms -/

namespace Examples.TT

/-- The first 26 declarations of `TT.pres`: the CwF fragment and the CwF
axioms it left out. -/
def cwfAll : Pres := CwF.pres ++ extraCwF

theorem cwfAll_eq : cwfAll = pres.take 26 := rfl

end Examples.TT

/-- Unfold the syntax of the CwF part and the model. -/
macro "tt_cwf_simp" : tactic => `(tactic| simp [Model.srel, Examples.CwF.Con, Examples.CwF.Sub,
  Examples.CwF.Ty, Examples.CwF.TmS, Examples.CwF.idS, Examples.CwF.compS, Examples.CwF.tySub,
  Examples.CwF.tmSub, Examples.CwF.ext, Examples.CwF.pS, Examples.CwF.qS,
  Examples.CwF.pair, Examples.TT.emp, Examples.TT.epsS, Examples.TT.e01] at *)

/-- **Dependent types over trees form a model of all the CwF axioms**: the
fragment, functoriality of substitution in terms, the terminal object and the
η-law of comprehension. -/
theorem ttCwF_isModel : ttCwF.IsModel Examples.TT.cwfAll where
  symm := fun _ _ _ _ h => grDCwFRel_symm h
  trans := fun _ _ _ _ _ h1 h2 => grDCwFRel_trans h1 h2
  decl := by
    intro k D hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | k
      <;> simp [Examples.TT.cwfAll, Examples.CwF.pres, Examples.TT.extraCwF] at hk <;> subst hk
    · -- 0 `Con`
      intro ρ ρ' _ x y
      exact Iff.rfl
    · -- 1 `Sub Γ Δ`
      intro ρ ρ' hρ x y
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, d, _, d', _, rfl, rfl, hd, rfl, rfl⟩ := hρ
      tt_cwf_simp
      rw [grCtxEl_congr hg, grCtxEl_congr hd]
    · -- 2 `Ty Γ`
      intro ρ ρ' hρ x y
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, rfl, rfl⟩ := hρ
      tt_cwf_simp
      rw [grCtxEl_congr hg]
    · -- 3 `Tm Γ A`
      intro ρ ρ' hρ x y
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      tt_cwf_simp
      rw [← grCtxEl_congr hg]
      exact grTmRel_congr ha
    · -- 4 `id`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      tt_cwf_simp
      exact id_typed _
    · -- 5 composition
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, t, _, t', _, rfl, rfl, -,
        s, _, s', _, rfl, rfl, hs, u, _, u', _, rfl, rfl, hu, rfl, rfl⟩ := hρ
      tt_cwf_simp
      exact comp_typed hs hu
    · -- 6 `σ ∘ id = σ`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      tt_cwf_simp
      exact grArrow_comp_id hs
    · -- 7 `id ∘ σ = σ`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      tt_cwf_simp
      exact grArrow_id_comp hs
    · -- 8 associativity
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨a, _, rfl, -, b, _, rfl, -, c, _, rfl, -, d, _, rfl, -,
        f, _, rfl, hf, g, _, rfl, hg, h, _, rfl, hh, rfl⟩ := hρ
      tt_cwf_simp
      exact grArrow_assoc hf hg hh
    · -- 9 `A[σ]`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      tt_cwf_simp
      exact grTyRel_comp hs ha
    · -- 10 `A[id] = A`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, ha, rfl⟩ := hρ
      tt_cwf_simp
      exact grTyRel_comp_id ha
    · -- 11 `A[τ ∘ σ] = A[τ][σ]`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha,
        s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      tt_cwf_simp
      exact grTyRel_assoc hs ht ha
    · -- 12 `t[σ]`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -,
        t, _, t', _, rfl, rfl, ht, s, _, s', _, rfl, rfl, hs, rfl, rfl⟩ := hρ
      tt_cwf_simp
      exact grTmRel_sub hs ht
    · -- 13 `t[id] = t`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, t, _, rfl, ht, rfl⟩ := hρ
      tt_cwf_simp
      exact grTmRel_comp_id ht
    · -- 14 `Γ.A`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, hg, a, _, a', _, rfl, rfl, ha, rfl, rfl⟩ := hρ
      tt_cwf_simp
      exact grConRel_ext hg ha
    · -- 15 `p`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      tt_cwf_simp
      exact grSigma_fst _ _
    · -- 16 `q`
      intro ρ ρ' hρ
      simp only [Model.envRel, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, a, _, a', _, rfl, rfl, -, rfl, rfl⟩ := hρ
      tt_cwf_simp
      exact grSigma_snd _ _
    · -- 17 `⟨σ, t⟩`
      intro ρ ρ' hρ
      simp only [Model.envRel, Examples.CwF.pairCtx, grArgsRel_cons, grArgsRel_nil] at hρ
      obtain ⟨g, _, g', _, rfl, rfl, -, d, _, d', _, rfl, rfl, -, a, _, a', _, rfl, rfl, ha,
        s, _, s', _, rfl, rfl, hs, t, _, t', _, rfl, rfl, ht, rfl, rfl⟩ := hρ
      tt_cwf_simp
      exact grSigma_pair hs (grTyRel_left ha) ht
    · -- 18 `p ∘ ⟨σ, t⟩ = σ`
      intro ρ hρ
      simp only [Model.envRel, Examples.CwF.pairCtx, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      tt_cwf_simp
      exact grArrow_fst_pairT hs ht
    · -- 19 `q[⟨σ, t⟩] = t`
      intro ρ hρ
      simp only [Model.envRel, Examples.CwF.pairCtx, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, a, _, rfl, -, s, _, rfl, hs, t, _, rfl, ht, rfl⟩ := hρ
      tt_cwf_simp
      exact grTm_snd_pairT hs ht
    · -- 20 `t[τ ∘ σ] = t[τ][σ]`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, -, s, _, rfl, hs,
        t, _, rfl, ht, u, _, rfl, hu, rfl⟩ := hρ
      tt_cwf_simp
      all_goals exact grTmRel_assoc hs ht hu
    · -- 21 `◇`
      intro ρ ρ' _
      tt_cwf_simp
      all_goals exact fun _ _ => Iff.rfl
    · -- 22 `ε`
      intro ρ ρ' _
      tt_cwf_simp
      all_goals exact ttEps_arrow _
    · -- 23 `σ = ε`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, s, _, rfl, hs, rfl⟩ := hρ
      tt_cwf_simp
      all_goals exact ttEps_unique hs
    · -- 24 `⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, d, _, rfl, -, e, _, rfl, -, a, _, rfl, ha, s, _, rfl, hs,
        t, _, rfl, ht, τ, _, rfl, hτ, rfl⟩ := hρ
      tt_cwf_simp
      all_goals exact ttPairComp hτ hs ha ht
    · -- 25 `⟨p, q⟩ = id`
      intro ρ hρ
      simp only [Model.envRel, grArgsRel_cons_diag, grArgsRel_nil_diag] at hρ
      obtain ⟨g, _, rfl, -, a, _, rfl, -, rfl⟩ := hρ
      tt_cwf_simp
      all_goals exact ttPairEta _ _

theorem Examples.TT.cwfAll_scoped : Examples.TT.cwfAll.scoped = true := by decide +kernel

/-- **Soundness**: every judgement derivable from the CwF axioms holds in the
model of programs. -/
theorem ttCwF_sound {J : Judgement} (h : Derivable Examples.TT.cwfAll J) : ttCwF.Holds J :=
  Model.sound Examples.TT.cwfAll_scoped ttCwF_isModel h

end Gat
end TreeCalculus

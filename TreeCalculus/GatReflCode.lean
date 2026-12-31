/-
# The reflection rule inside a GAT: a theory of codes and verdicts

`GatRefl` and `GatReflLob` state reflection in Lean, about trees. Here it is
stated inside a GAT. `glCodeTh` is a small dependently sorted theory of the
checker's inputs and its verdict:

* sorts `PCode`, `JCode`, `DCode` (codes of presentations, judgements,
  derivations) and `Bit`, with `yes : Bit`;
* `acc (p, j, d) : Bit`, the checker's verdict;
* the proposition-as-sort `IsYes (b)` with `yesI : IsYes (yes)`; a GAT has no
  implication, and a hypothesis "`acc (p, j, d)` is yes" is a variable of sort
  `IsYes (acc (p, j, d))`;
* the sorts `Holds (p, j)` ("the judgement `j` holds in the theory `p`") and
  `Good (p, j, d)` ("`d` is a correct derivation");
* **the reflection rule** `refl (p, j, d, q) : Holds (p, j)` for
  `q : IsYes (acc (p, j, d))`: if the checker says yes, the judgement holds.

`glTotalTh` adds the total principle `will (p, j, d, g) : IsYes (acc (p, j, d))`
for `g : Good (p, j, d)`: every correct derivation will be accepted. Both
theories are well formed, checked by the kernel (`glCodeTh_wf`,
`glTotalTh_wf`), and the presentation checker tree accepts the first
(`glCodeTh_gxPresT`); the checker tree accepts the typing of the reflection
rule (`glReflTm_gx`).

**Models whose verdict is the checker.** `glCM` interprets the theory over
trees, given which trees are codes, what `Holds` and `Good` mean, and a verdict
function: `PCode`, `JCode`, `DCode` are codes with equality, `IsYes (b)` is
inhabited (by anything) exactly when `b = tt`. Then:

* `glCM` is a model of `glCodeTh` **iff its verdict is partially correct**:
  a verdict `tt` on codes implies `Holds` (`glCM_isModel_iff`). The internal
  reflection rule is exactly partial correctness;
* it is a model of `glTotalTh` iff, in addition, the verdict is `tt` on every
  good code (`glCM_isModel_total_iff`), for every interpretation `w` of the
  operations other than `yes` and `acc` (the relations being those of `glCM`).

Two verdicts are given, both obtained by running `gxCheckT`:
* `glRunVerdict`: the result of `gxCheckT` on `△ p (△ j d)`
  (`glRunVerdict_eq`; chosen classically off codes, where `gxCheckT` may not
  halt). Its model satisfies `glTotalTh` (`glRun_model_total`): the checker
  halts on every code, so "will be accepted" holds when nothing bounds the
  run;
* `glBudgetVerdict k`: the computable verdict of the run with fuel
  `3k + 1`, `tt` iff `gxCheckT` accepts within `k` steps (`glRunK`). Its model
  satisfies `glCodeTh` at **every** budget (`glBudget_model`), and fails
  `glTotalTh` for every `k < 3659` (`glBudget_not_total`), since
  `⊢ [] tele` in monoids needs 3,659 steps. The reflection rule has a sound
  interpretation at every external budget; the total principle fails in this
  interpretation below 3,659 steps; `GatCost` extends this to every budget
  (`gcBudget_not_total`). (The model is built with `glRun_partial`,
  which uses `check_sound`, so `glReflect_internal` is a semantic round trip,
  not an independent internal proof of the checker's soundness.)

**From inside to outside.** `glReflect_internal` recovers the metatheoretic
reflection principle (`gxCheckT` accepts `(P, J, d)` → `Derivable P J`) from
the *internal* derivation of the reflection rule's typing and soundness of the
model: the inference is made in the theory and read off in the model.

* `glPC`, `glJC`, `glDC`, `glBit`, `glYesT`, `glAccT`, `glIsYes`, `glHoldsS`, `glGoodS`,
  `glReflDecl`, **`glCodeTh`**, `glWillDecl`, **`glTotalTh`**
* **`glCodeTh_wf`**, `glTotalTh_wf`, `glCodeTh_gxPresT`, `glReflTm_check`, `glReflTm_gx`
* `glCM`, `glPartial`, `glTotal`, `glAllDecls`, `glAllDecls_get`, `glAllDecls_append`
* **`glCM_isModel_iff`**, **`glCM_isModel_total_iff`**   reflection inside is partial correctness;
                                  the total principle is completeness of the verdict
* `glRunVerdict`, `glRunVerdict_eq`, `glRun_partial`, `glRun_total`, `glRun_model_total`
* **`glBudgetVerdict`**, **`glBudget_partial`**, **`glBudget_model`**, **`glBudget_not_total`**
* **`glReflect_internal`**        the reflection principle, through the internal theory

Not proved here. A model of the total principle at a budget fails only
below 3,659 steps here; that it fails at every budget needs a lower bound on
the cost of `gxCheckT`, proved in `GatCost` (`gcBudget_not_total`). (For the self-trusting checker of `GatReflLob`, whose marks
have an exact cost, total trust fails at every grade, but it is not
internalized here). The codes in the model are those of `GatTree`; the sorts
`PCode`, `JCode`, `DCode` carry no structure (no operations building codes,
no internal substitution or rules), so the theory speaks of the checker's
verdict, not of derivations. Typing of the verdict's arguments is up to the
model: `acc` is applied to codes of any presentation, judgement and
derivation, and nothing internal relates `p`, `j` and `d`. Löb's theorem
inside the theory is not stated (the theory has no provability predicate of
its own, only the verdict of a fixed checker on codes).
-/
import TreeCalculus.GatReflLob

namespace TreeCalculus
namespace Gat
open Examples

/-- Trees, pointed by the leaf (the value of an out-of-range variable). -/
instance glInhabitedTree : Inhabited Tree := ⟨Tree.leaf⟩

/-! ## The theory of codes and verdicts -/

/-- Codes of presentations. -/
def glPC : Srt := ⟨0, []⟩
/-- Codes of judgements. -/
def glJC : Srt := ⟨1, []⟩
/-- Codes of derivations. -/
def glDC : Srt := ⟨2, []⟩
/-- Verdicts. -/
def glBit : Srt := ⟨3, []⟩
/-- The verdict yes. -/
def glYesT : Tm := .op 4 []
/-- **The checker's verdict** on a presentation, a judgement and a derivation. -/
def glAccT (p j d : Tm) : Tm := .op 5 [p, j, d]
/-- `IsYes (b)`: proofs that `b` is yes. -/
def glIsYes (b : Tm) : Srt := ⟨6, [b]⟩
/-- `Holds (p, j)`: the judgement `j` holds in the theory `p`. -/
def glHoldsS (p j : Tm) : Srt := ⟨8, [p, j]⟩
/-- `Good (p, j, d)`: `d` is a correct derivation of `j` in `p`. -/
def glGoodS (p j d : Tm) : Srt := ⟨9, [p, j, d]⟩

/-- **The reflection rule**: `p, j, d, q : IsYes (acc (p, j, d)) ⊢ refl : Holds (p, j)`. -/
def glReflDecl : Decl :=
  .op [glPC, glJC, glDC, glIsYes (glAccT (v 0) (v 1) (v 2))] (glHoldsS (v 0) (v 1))

/-- **The theory of codes and verdicts, with the reflection rule.** -/
def glCodeTh : Pres :=
  [ .sort [],                                 -- 0  PCode
    .sort [],                                 -- 1  JCode
    .sort [],                                 -- 2  DCode
    .sort [],                                 -- 3  Bit
    .op [] glBit,                             -- 4  yes
    .op [glPC, glJC, glDC] glBit,             -- 5  acc
    .sort [glBit],                            -- 6  IsYes
    .op [] (glIsYes glYesT),                  -- 7  yesI
    .sort [glPC, glJC],                       -- 8  Holds
    .sort [glPC, glJC, glDC],                 -- 9  Good
    glReflDecl ]                              -- 10 refl

/-- **The total principle**: `p, j, d, g : Good (p, j, d) ⊢ will : IsYes (acc (p, j, d))`. -/
def glWillDecl : Decl :=
  .op [glPC, glJC, glDC, glGoodS (v 0) (v 1) (v 2)] (glIsYes (glAccT (v 0) (v 1) (v 2)))

/-- The theory with the total principle. -/
def glTotalTh : Pres := glCodeTh ++ [glWillDecl]

theorem glCodeTh_wf : glCodeTh.WF := checkPres_sound (dss := autoPres glCodeTh) (by decide +kernel)

theorem glTotalTh_wf : glTotalTh.WF := checkPres_sound (dss := autoPres glTotalTh) (by decide +kernel)

/-- The presentation checker tree accepts the theory of its own verdicts. -/
theorem glCodeTh_gxPresT : Tree.Eval gxPresT (gtEncPres glCodeTh (autoPres glCodeTh)) Tree.tt :=
  gxPresT_tt.2 (by decide +kernel)

/-- The context of the reflection rule. -/
def glΓ4 : Ctx := [glPC, glJC, glDC, glIsYes (glAccT (v 0) (v 1) (v 2))]
/-- The reflection rule applied to its variables. -/
def glReflTm : Tm := .op 10 [v 0, v 1, v 2, v 3]

theorem glReflTm_check :
    check glCodeTh (.tm glΓ4 glReflTm (glHoldsS (v 0) (v 1))) (tmD glCodeTh glΓ4 glReflTm) = true := by
  decide +kernel

/-- The checker tree accepts the typing of the reflection rule. -/
theorem glReflTm_gx :
    Tree.Eval gxCheckT (gtEnc glCodeTh (.tm glΓ4 glReflTm (glHoldsS (v 0) (v 1)))
      (tmD glCodeTh glΓ4 glReflTm)) Tree.tt :=
  gxCheckT_tt.2 glReflTm_check

/-! ## Models over trees -/

/-- **The model of codes and verdicts.** `PCode`, `JCode`, `DCode`: the trees
satisfying `isP`, `isJ`, `isD`, with equality; `Bit`: all trees, with
equality; `IsYes (b)`: everything, if `b = tt`, else nothing; `Holds` and
`Good`: everything or nothing, as `holds` and `good` say; `yes` is `tt`, `acc`
is `verdict`, the other operations are `w`. -/
def glCM (isP isJ isD : Tree → Prop) (holds : Tree → Tree → Prop)
    (good : Tree → Tree → Tree → Prop) (verdict : Tree → Tree → Tree → Tree) (w : Tree) :
    Model Tree where
  rel S as x y := match S with
    | 0 => x = y ∧ isP x
    | 1 => x = y ∧ isJ x
    | 2 => x = y ∧ isD x
    | 3 => x = y
    | 6 => as.getD 0 Tree.leaf = Tree.tt
    | 8 => holds (as.getD 0 Tree.leaf) (as.getD 1 Tree.leaf)
    | 9 => good (as.getD 0 Tree.leaf) (as.getD 1 Tree.leaf) (as.getD 2 Tree.leaf)
    | _ => False
  op f as := match f with
    | 4 => Tree.tt
    | 5 => verdict (as.getD 0 Tree.leaf) (as.getD 1 Tree.leaf) (as.getD 2 Tree.leaf)
    | _ => w

/-- **Partial correctness of a verdict**: `tt` on codes only when the
judgement holds. -/
def glPartial (isP isJ isD : Tree → Prop) (holds : Tree → Tree → Prop)
    (verdict : Tree → Tree → Tree → Tree) : Prop :=
  ∀ p j d, isP p → isJ j → isD d → verdict p j d = Tree.tt → holds p j

/-- **Totality of a verdict on good codes**: `tt` on every correct derivation. -/
def glTotal (isP isJ isD : Tree → Prop) (good : Tree → Tree → Tree → Prop)
    (verdict : Tree → Tree → Tree → Tree) : Prop :=
  ∀ p j d, isP p → isJ j → isD d → good p j d → verdict p j d = Tree.tt

/-- `Q` holds of every declaration, numbered from `i`. -/
def glAllDecls (Q : Nat → Decl → Prop) : Nat → Pres → Prop
  | _, [] => True
  | i, D :: P => Q i D ∧ glAllDecls Q (i + 1) P

theorem glAllDecls_get {Q : Nat → Decl → Prop} : ∀ {i : Nat} {P : Pres}, glAllDecls Q i P →
    ∀ k D, P[k]? = some D → Q (i + k) D
  | _, [], _, k, D, hk => by simp at hk
  | i, D' :: P, h, 0, D, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simpa using h.1
  | i, D' :: P, h, k + 1, D, hk => by
    simp only [List.getElem?_cons_succ] at hk
    have := glAllDecls_get h.2 k D hk
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

theorem glAllDecls_append {Q : Nat → Decl → Prop} : ∀ {i : Nat} {P E : Pres},
    glAllDecls Q i P → glAllDecls Q (i + P.length) E → glAllDecls Q i (P ++ E)
  | i, [], E, _, hE => by simpa using hE
  | i, D :: P, E, h, hE => ⟨h.1, glAllDecls_append h.2 (by
      rw [show i + 1 + P.length = i + (D :: P).length by simp only [List.length_cons]; omega]
      exact hE)⟩

section Env

variable {M : Model Tree}

theorem glArgsRel_cons {A : Srt} {Δ : Ctx} {η xs ys : List Tree} (h : M.argsRel (A :: Δ) η xs ys) :
    ∃ x xs' y ys', xs = x :: xs' ∧ ys = y :: ys' ∧ M.srel A η x y ∧ M.argsRel Δ η xs' ys' := by
  have hl := M.argsRel_length h
  cases xs with
  | nil => simp at hl
  | cons x xs' =>
    cases ys with
    | nil => simp at hl
    | cons y ys' => exact ⟨x, xs', y, ys', rfl, rfl, (M.argsRel_cons_cons A Δ η x y xs' ys').1 h⟩

theorem glArgsRel_nil {η xs ys : List Tree} (h : M.argsRel [] η xs ys) : xs = [] ∧ ys = [] := by
  have hl := M.argsRel_length h
  exact ⟨List.eq_nil_of_length_eq_zero hl.1, List.eq_nil_of_length_eq_zero hl.2⟩

theorem glEnv1 {A0 : Srt} {ρ ρ' : List Tree} (h : M.envRel [A0] ρ ρ') :
    ∃ x0 y0, ρ = [x0] ∧ ρ' = [y0] ∧ M.srel A0 [x0] x0 y0 := by
  obtain ⟨x0, r0, y0, s0, e0, f0, h0, h⟩ := glArgsRel_cons (M := M) h
  obtain ⟨rfl, rfl⟩ := glArgsRel_nil h
  subst e0 f0
  exact ⟨x0, y0, rfl, rfl, h0⟩

theorem glEnv2 {A0 A1 : Srt} {ρ ρ' : List Tree} (h : M.envRel [A0, A1] ρ ρ') :
    ∃ x0 x1 y0 y1, ρ = [x0, x1] ∧ ρ' = [y0, y1] ∧ M.srel A0 [x0, x1] x0 y0 ∧
      M.srel A1 [x0, x1] x1 y1 := by
  obtain ⟨x0, r0, y0, s0, e0, f0, h0, h⟩ := glArgsRel_cons (M := M) h
  obtain ⟨x1, r1, y1, s1, e1, f1, h1, h⟩ := glArgsRel_cons h
  obtain ⟨rfl, rfl⟩ := glArgsRel_nil h
  subst e1 f1
  subst e0 f0
  exact ⟨x0, x1, y0, y1, rfl, rfl, h0, h1⟩

theorem glEnv3 {A0 A1 A2 : Srt} {ρ ρ' : List Tree} (h : M.envRel [A0, A1, A2] ρ ρ') :
    ∃ x0 x1 x2 y0 y1 y2, ρ = [x0, x1, x2] ∧ ρ' = [y0, y1, y2] ∧
      M.srel A0 [x0, x1, x2] x0 y0 ∧ M.srel A1 [x0, x1, x2] x1 y1 ∧
      M.srel A2 [x0, x1, x2] x2 y2 := by
  obtain ⟨x0, r0, y0, s0, e0, f0, h0, h⟩ := glArgsRel_cons (M := M) h
  obtain ⟨x1, r1, y1, s1, e1, f1, h1, h⟩ := glArgsRel_cons h
  obtain ⟨x2, r2, y2, s2, e2, f2, h2, h⟩ := glArgsRel_cons h
  obtain ⟨rfl, rfl⟩ := glArgsRel_nil h
  subst e2 f2
  subst e1 f1
  subst e0 f0
  exact ⟨x0, x1, x2, y0, y1, y2, rfl, rfl, h0, h1, h2⟩

theorem glEnv4 {A0 A1 A2 A3 : Srt} {ρ ρ' : List Tree} (h : M.envRel [A0, A1, A2, A3] ρ ρ') :
    ∃ x0 x1 x2 x3 y0 y1 y2 y3, ρ = [x0, x1, x2, x3] ∧ ρ' = [y0, y1, y2, y3] ∧
      M.srel A0 [x0, x1, x2, x3] x0 y0 ∧ M.srel A1 [x0, x1, x2, x3] x1 y1 ∧
      M.srel A2 [x0, x1, x2, x3] x2 y2 ∧ M.srel A3 [x0, x1, x2, x3] x3 y3 := by
  obtain ⟨x0, r0, y0, s0, e0, f0, h0, h⟩ := glArgsRel_cons (M := M) h
  obtain ⟨x1, r1, y1, s1, e1, f1, h1, h⟩ := glArgsRel_cons h
  obtain ⟨x2, r2, y2, s2, e2, f2, h2, h⟩ := glArgsRel_cons h
  obtain ⟨x3, r3, y3, s3, e3, f3, h3, h⟩ := glArgsRel_cons h
  obtain ⟨rfl, rfl⟩ := glArgsRel_nil h
  subst e3 f3
  subst e2 f2
  subst e1 f1
  subst e0 f0
  exact ⟨x0, x1, x2, x3, y0, y1, y2, y3, rfl, rfl, h0, h1, h2, h3⟩

end Env

section Model

variable {isP isJ isD : Tree → Prop} {holds : Tree → Tree → Prop}
  {good : Tree → Tree → Tree → Prop} {verdict : Tree → Tree → Tree → Tree} {w : Tree}

theorem glCM_symm : ∀ S as x y, (glCM isP isJ isD holds good verdict w).rel S as x y →
    (glCM isP isJ isD holds good verdict w).rel S as y x
  | 0, _, _, _, ⟨e, hp⟩ => ⟨e.symm, e ▸ hp⟩
  | 1, _, _, _, ⟨e, hp⟩ => ⟨e.symm, e ▸ hp⟩
  | 2, _, _, _, ⟨e, hp⟩ => ⟨e.symm, e ▸ hp⟩
  | 3, _, _, _, e => Eq.symm e
  | 4, _, _, _, h => False.elim h
  | 5, _, _, _, h => False.elim h
  | 6, _, _, _, h => h
  | 7, _, _, _, h => False.elim h
  | 8, _, _, _, h => h
  | 9, _, _, _, h => h
  | _ + 10, _, _, _, h => False.elim h

theorem glCM_trans : ∀ S as x y z, (glCM isP isJ isD holds good verdict w).rel S as x y →
    (glCM isP isJ isD holds good verdict w).rel S as y z →
    (glCM isP isJ isD holds good verdict w).rel S as x z
  | 0, _, _, _, _, ⟨e1, hp⟩, ⟨e2, _⟩ => ⟨e1.trans e2, hp⟩
  | 1, _, _, _, _, ⟨e1, hp⟩, ⟨e2, _⟩ => ⟨e1.trans e2, hp⟩
  | 2, _, _, _, _, ⟨e1, hp⟩, ⟨e2, _⟩ => ⟨e1.trans e2, hp⟩
  | 3, _, _, _, _, e1, e2 => Eq.trans e1 e2
  | 4, _, _, _, _, h, _ => False.elim h
  | 5, _, _, _, _, h, _ => False.elim h
  | 6, _, _, _, _, h, _ => h
  | 7, _, _, _, _, h, _ => False.elim h
  | 8, _, _, _, _, h, _ => h
  | 9, _, _, _, _, h, _ => h
  | _ + 10, _, _, _, _, h, _ => False.elim h

/-- The declarations of `glCodeTh` hold, given a partially correct verdict. -/
theorem glCM_decls (hpart : glPartial isP isJ isD holds verdict) :
    glAllDecls (glCM isP isJ isD holds good verdict w).DeclHolds 0 glCodeTh := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro _ _ _ _ _; exact Iff.rfl
  · intro _ _ _ _ _; exact Iff.rfl
  · intro _ _ _ _ _; exact Iff.rfl
  · intro _ _ _ _ _; exact Iff.rfl
  · intro _ _ _; exact rfl
  · intro ρ ρ' h
    obtain ⟨p, j, d, p', j', d', rfl, rfl, ⟨e1, -⟩, ⟨e2, -⟩, ⟨e3, -⟩⟩ := glEnv3 h
    subst e1 e2 e3
    exact rfl
  · intro ρ ρ' h x y
    obtain ⟨b, b', rfl, rfl, e⟩ := glEnv1 h
    have e' : b = b' := e
    subst e'
    exact Iff.rfl
  · intro _ _ _; exact rfl
  · intro ρ ρ' h x y
    obtain ⟨p, j, p', j', rfl, rfl, ⟨e1, -⟩, ⟨e2, -⟩⟩ := glEnv2 h
    subst e1 e2
    exact Iff.rfl
  · intro ρ ρ' h x y
    obtain ⟨p, j, d, p', j', d', rfl, rfl, ⟨e1, -⟩, ⟨e2, -⟩, ⟨e3, -⟩⟩ := glEnv3 h
    subst e1 e2 e3
    exact Iff.rfl
  · intro ρ ρ' h
    obtain ⟨p, j, d, q, p', j', d', q', rfl, rfl, ⟨_, hp⟩, ⟨_, hj⟩, ⟨_, hd⟩, hq⟩ := glEnv4 h
    exact hpart p j d hp hj hd hq

/-- The total principle holds, given a verdict that is `tt` on good codes. -/
theorem glCM_will (htot : glTotal isP isJ isD good verdict) :
    glAllDecls (glCM isP isJ isD holds good verdict w).DeclHolds (0 + glCodeTh.length)
      [glWillDecl] := by
  refine ⟨?_, trivial⟩
  intro ρ ρ' h
  obtain ⟨p, j, d, g, p', j', d', g', rfl, rfl, ⟨_, hp⟩, ⟨_, hj⟩, ⟨_, hd⟩, hg⟩ := glEnv4 h
  exact htot p j d hp hj hd hg

theorem glCM_isModel (hpart : glPartial isP isJ isD holds verdict) :
    (glCM isP isJ isD holds good verdict w).IsModel glCodeTh where
  symm := glCM_symm
  trans := glCM_trans
  decl := fun k D hk => by
    have := glAllDecls_get (glCM_decls (good := good) (w := w) hpart) k D hk
    rwa [Nat.zero_add] at this

/-- **The internal reflection rule is partial correctness**: the model is a
model of `glCodeTh` iff its verdict is partially correct. -/
theorem glCM_isModel_iff :
    (glCM isP isJ isD holds good verdict w).IsModel glCodeTh ↔ glPartial isP isJ isD holds verdict := by
  refine ⟨fun h p j d hp hj hd hv => ?_, glCM_isModel⟩
  exact h.decl 10 glReflDecl rfl [p, j, d, Tree.leaf] [p, j, d, Tree.leaf]
    ⟨⟨rfl, hp⟩, ⟨rfl, hj⟩, ⟨rfl, hd⟩, hv, trivial⟩

/-- **The total principle is totality of the verdict on good codes**, for
every interpretation `w` of the other operations. -/
theorem glCM_isModel_total_iff :
    (glCM isP isJ isD holds good verdict w).IsModel glTotalTh ↔
      glPartial isP isJ isD holds verdict ∧ glTotal isP isJ isD good verdict := by
  constructor
  · intro h
    refine ⟨glCM_isModel_iff.1 (glExt_restrict (P := glCodeTh) (E := [glWillDecl]) h),
      fun p j d hp hj hd hg => ?_⟩
    exact h.decl 11 glWillDecl rfl [p, j, d, Tree.leaf] [p, j, d, Tree.leaf]
      ⟨⟨rfl, hp⟩, ⟨rfl, hj⟩, ⟨rfl, hd⟩, hg, trivial⟩
  · rintro ⟨hpart, htot⟩
    refine ⟨glCM_symm, glCM_trans, fun k D hk => ?_⟩
    have := glAllDecls_get (glAllDecls_append (glCM_decls (good := good) (w := w) hpart)
      (glCM_will (holds := holds) htot)) k D hk
    rwa [Nat.zero_add] at this

end Model

/-! ## Verdicts given by the checker tree -/

/-- Presentation codes. -/
def glIsP (p : Tree) : Prop := ∃ P, p = gtPres P
/-- Judgement codes. -/
def glIsJ (j : Tree) : Prop := ∃ J, j = gtJ J
/-- Derivation codes. -/
def glIsD (d : Tree) : Prop := ∃ d', d = gtDeriv d'
/-- `Holds`: the coded judgement is derivable in the coded presentation. -/
def glHoldsP (p j : Tree) : Prop := ∃ P J, p = gtPres P ∧ j = gtJ J ∧ Derivable P J
/-- `Good`: the coded derivation is accepted by `check`. -/
def glGoodP (p j d : Tree) : Prop :=
  ∃ P J d', p = gtPres P ∧ j = gtJ J ∧ d = gtDeriv d' ∧ check P J d' = true

/-- **The verdict of the checker tree**: the result of `gxCheckT` on
`△ p (△ j d)` (a leaf where it has none). -/
noncomputable def glRunVerdict (p j d : Tree) : Tree :=
  open Classical in
  if h : ∃ r, Tree.Eval gxCheckT (.fork p (.fork j d)) r then Classical.choose h else Tree.leaf

/-- **The model's verdict is the run of `gxCheckT`.** -/
theorem glRunVerdict_eq {p j d r : Tree} (h : Tree.Eval gxCheckT (.fork p (.fork j d)) r) :
    glRunVerdict p j d = r := by
  unfold glRunVerdict
  split
  · rename_i h'
    exact (Classical.choose_spec h').det h
  · rename_i h'
    exact absurd ⟨r, h⟩ h'

theorem glRunVerdict_code (P : Pres) (J : Judgement) (d : Deriv) :
    glRunVerdict (gtPres P) (gtJ J) (gtDeriv d) = gtBool (check P J d) :=
  glRunVerdict_eq (gxCheckT_total P J d)

theorem glRun_partial : glPartial glIsP glIsJ glIsD glHoldsP glRunVerdict := by
  rintro p j d ⟨P, rfl⟩ ⟨J, rfl⟩ ⟨d', rfl⟩ hv
  rw [glRunVerdict_code] at hv
  exact ⟨P, J, rfl, rfl, check_sound d' (gtBool_eq_tt hv)⟩

theorem glRun_total : glTotal glIsP glIsJ glIsD glGoodP glRunVerdict := by
  rintro p j d - - - ⟨P, J, d', rfl, rfl, rfl, hc⟩
  rw [glRunVerdict_code, hc]
  rfl

/-- With no budget, the checker's verdict satisfies even the total principle:
`gxCheckT` halts on every code. -/
theorem glRun_model_total (w : Tree) :
    (glCM glIsP glIsJ glIsD glHoldsP glGoodP glRunVerdict w).IsModel glTotalTh :=
  glCM_isModel_total_iff.2 ⟨glRun_partial, glRun_total⟩

/-- **The budgeted verdict**, computed by running `gxCheckT` with fuel
`3k + 1`: `tt` iff it accepts within `k` steps (`glRunK_iff`). -/
def glBudgetVerdict (k : Nat) (p j d : Tree) : Tree := gtBool (glRunK k (.fork p (.fork j d)))

theorem glBudget_partial (k : Nat) : glPartial glIsP glIsJ glIsD glHoldsP (glBudgetVerdict k) := by
  rintro p j d ⟨P, rfl⟩ ⟨J, rfl⟩ ⟨d', rfl⟩ hv
  have hr : glRunK k (gtEnc P J d') = true := gtBool_eq_tt hv
  obtain ⟨_, _, hc⟩ := glRunK_iff.1 hr
  exact ⟨P, J, rfl, rfl, gxCheckT_sound hc.eval⟩

/-- **The internal reflection rule is sound at every budget.** -/
theorem glBudget_model (k : Nat) (w : Tree) :
    (glCM glIsP glIsJ glIsD glHoldsP glGoodP (glBudgetVerdict k) w).IsModel glCodeTh :=
  glCM_isModel (glBudget_partial k)

/-- **The total principle fails below 3,659 steps**, for every
interpretation of the other operations: `⊢ [] tele` in monoids is good and is
not accepted within budget. -/
theorem glBudget_not_total {k : Nat} (hk : k < 3659) (w : Tree) :
    ¬ (glCM glIsP glIsJ glIsD glHoldsP glGoodP (glBudgetVerdict k) w).IsModel glTotalTh := by
  intro h
  have htot := (glCM_isModel_total_iff.1 h).2
  have hv := htot (gtPres Mon.pres) (gtJ (.tele [] [])) (gtDeriv .teleNil) ⟨_, rfl⟩ ⟨_, rfl⟩
    ⟨_, rfl⟩ ⟨Mon.pres, .tele [] [], .teleNil, rfl, rfl, rfl, rfl⟩
  have hr : glRunK k (gtEnc Mon.pres (.tele [] []) .teleNil) = true := gtBool_eq_tt hv
  have := (glProv_teleNil_iff k).1 ⟨.teleNil, glRunK_iff.1 hr⟩
  omega

/-! ## From inside to outside -/

/-- **Reflection through the internal theory.** The typing of the reflection
rule is derivable in `glCodeTh` (`glReflTm_check`); soundness in the model
whose verdict is `gxCheckT` (`Model.sound_of_WF`) turns it, at the codes of
`(P, J, d)` with the hypothesis "accepted", into `Derivable P J`. -/
theorem glReflect_internal {P : Pres} {J : Judgement} {d : Deriv}
    (h : Tree.Eval gxCheckT (gtEnc P J d) Tree.tt) : Derivable P J := by
  have hM := glCM_isModel (good := glGoodP) (w := Tree.leaf) glRun_partial
  have hH := Model.sound_of_WF glCodeTh_wf hM (check_sound _ glReflTm_check)
  have hv : glRunVerdict (gtPres P) (gtJ J) (gtDeriv d) = Tree.tt := glRunVerdict_eq h
  obtain ⟨P', J', e1, e2, hd⟩ :=
    hH [gtPres P, gtJ J, gtDeriv d, Tree.leaf] [gtPres P, gtJ J, gtDeriv d, Tree.leaf]
      ⟨⟨rfl, P, rfl⟩, ⟨rfl, J, rfl⟩, ⟨rfl, d, rfl⟩, hv, trivial⟩
  obtain rfl := gtPres_eq.1 e1
  obtain rfl := gtJ_eq.1 e2
  exact hd

end Gat
end TreeCalculus

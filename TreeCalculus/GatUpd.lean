/-
# Theory updates run as trees

`GatMorph` checks a morphism of presentations `F : P → Q` with `gmCheck` and
translates derivation trees along it with `gmD` ("updating a theory keeps its
proofs", `gmD_ok`). Here both become runnable trees. The first-order program
`guProg` of `GatUpdProg` extends `GatTree`'s checker program; each of its new
functions is proved to compute its Lean counterpart on codes, and the
computable compiler of `GatRun` (`fxCompile`, `fxEntry`) turns the program into
trees:

* `guCheckT` decides `gmCheck P Q F ds` on the code of `(P, Q, F, ds)`;
* `guRegT` decides `gmRegular P ds`;
* `guJT` computes the code of the translated judgement `gmJ F J`;
* `guTransT` computes the code of the translated derivation `gmD P Q F ds J d`.

With `GatRun`'s checker tree `gxCheckT` and presentation tree `gxPresT`, the
transport of derivations is a statement about trees, plus one Lean premise
`gmArgsOK J`, automatic outside `args`/`argsEq` judgements (`gu_transport`): if
`gxPresT` accepts `P` and `Q`, `guCheckT` accepts `F` with its obligations,
`guRegT` accepts them as regular, and `gxCheckT` accepts `d` as a derivation of
`J` in `P`, then `gxCheckT` accepts, in `Q`, the derivation that `guTransT`
outputs for the judgement that `guJT` outputs. All five trees are definitions,
so they run (`GatUpdDemo`).

**The proofs.** The helper functions are proved first (`guInst_run`,
`guTm_run`, `guSrt_run`, `guCtx_run`, `guJ_run`, …), then the morphism checker,
as a loop over the declarations and their images (`gmCheck_eq_guLoop`), then
substitution in derivation trees (`guSubD_run`, by induction on the derivation,
one lemma per rule), congruence of image terms (`guCongTm_run`) and the
translation (`guD_run`, one lemma per rule). Runs are deterministic, so each
function is exact. The local tactic `gt_step` of `GatTree` does the
bookkeeping; the runs of `gtProg` are reused through `gu_lift`.

* `guInst_run`, `guTm_run`, `guSrt_run`, `guCtx_run`, `guSortImg_run`, `guOpImg_run`
                                  the action of a morphism on syntax
* **`guJ_run_iff`**               **`Run guProg [guEncJ F J] guJF r ↔ r = gtJ (gmJ F J)`**
* **`guCheck_run_iff`**           **`Run guProg [guEncM P Q F ds] guCheckF r ↔ r = gtBool (gmCheck P Q F ds)`**
* `guReg_run_iff`                 the same for `gmRegular`
* `guSubD_run`, `guCongTm_run`, `guCongArgs_run`, `guCongSrt_run`
                                  substitution and congruence on derivation trees
* `guD_run`, **`guTrans_run_iff`**
                                  **`Run guProg [guEncD P Q F ds J d] guDF r ↔ r = gtDeriv (gmD P Q F ds J d)`**
* `guProgT`, `guCheckT`, `guRegT`, `guJT`, `guTransT`   the trees, as definitions
* **`guCheckT_tt`**, `guCheckT_ff`, `guCheckT_spec`, **`gmWF_iff_guCheckT`**
                                  **`Eval guCheckT (guEncM P Q F ds) tt ↔ gmCheck P Q F ds = true`**,
                                  and `gmWF P Q F ↔ ∃ ds, Eval guCheckT (guEncM P Q F ds) tt`
* `guRegT_tt`, **`guJT_spec`**, **`guTransT_spec`**
                                  `Eval guTransT (guEncD P Q F ds J d) r ↔ r = gtDeriv (gmD P Q F ds J d)`
* **`gu_transport`**, `gu_transport_scoped`, `gu_transport_total`
                                  checking survives the update, computed by trees
* `gu_incl_unitMid`, `gu_catCwF_idId`   Mon → Grp transports `Mon.unitMid`, Cat → CwF transports
                                  `Cat.idId`, as statements about the trees

**Measurements** (not bounds), with `fxRun` in `GatUpdDemo`; tree steps are
the `EvalC` cost, times are for the Lean interpreter (`#eval` during
`lake build`, on Modal) and are aggregate stage timings: some include
neighbouring runs, printing and cross-checks, so only the step counts measure
single operations. Each of the four trees has about 2.7 million nodes.

| run                                             | result              | tree steps  | time   |
|-------------------------------------------------|---------------------|-------------|--------|
| Mon → Grp: `guCheckT` (input 2,142 nodes)       | tt                  | 2,005,454   | 1.3 s  |
| Mon → Grp: `guRegT`                             | tt                  | 41,382      |        |
| Mon → Grp: `guJT` on `(x e) y = x y`            | 55 nodes            | 99,124      |        |
| Mon → Grp: `guTransT` on `unitMid` (62 nodes)   | 62 nodes (533 code) | 1,011,291   | 0.9 s  |
| `gxCheckT`, source in Mon / output in Grp       | tt / tt             | 525,292 / 525,292 | 0.5 s / 0.3 s |
| Mon → Grp, obligations shifted by one           | ff                  | 15,076      |        |
| Cat → CwF: `guCheckT` (input 275,190 nodes)     | tt                  | 260,286,340 | 154 s  |
| Cat → CwF: `guRegT`                             | tt                  | 80,869      |        |
| Cat → CwF: `guJT` on `id ∘ (id ∘ f) = f`        | 112 nodes           | 194,219     |        |
| Cat → CwF: `guTransT` on `idId` (861 nodes)     | 861 nodes (6,874 code) | 13,788,830 | 8.4 s |
| `gxCheckT`, source in Cat / output in CwF       | tt / tt             | 6,744,804 / 6,767,124 | 4.2 s / 4.1 s |
| Cat → Cat (opposite): `guTransT` on `idId`      | 861 nodes (6,864 code) | 13,778,414 | 8.1 s |
| `gxCheckT`, output in Cat (opposite)            | tt                  | 6,736,992   | 4.1 s  |

On these inputs translating a derivation costs about twice as much as checking
it, and checking the translated derivation costs about as much as checking
the original. The morphism check is dominated by the obligation derivations:
those of Cat → CwF come from the elaborator, which repeats the context
derivation at every node (35,980 derivation nodes in all).

Not proved here. No bound on the cost of the trees. As in `GatTree`, nothing
is said about trees that are not codes. The translation is `gmD`, so it is
correct only under `gmD_ok`'s hypotheses: scoped presentations (implied by
well-formedness), a checked morphism, regular obligation derivations
(conversion-free derivations for sort and operation images), and `gmArgsOK`
for `args` judgements; `gmArgsOK` is a Lean hypothesis, not computed by a
tree (it holds for every judgement that is not an `args` or `argsEq`
judgement). Derivability transport without regularity (`gm_derivable_WF`) has
no tree. The obligation derivations are input, not searched for.
-/
import TreeCalculus.GatUpdProg

namespace TreeCalculus
namespace Gat
open Examples

/-! ## Helpers from `GatTree`, lifted to `guProg` -/

theorem guNth_run {α : Type} (f : α → Tree) (l : List α) (k : Nat) (o : Option α) (h : l[k]? = o) :
    Tree.Run guProg [.fork (Tree.num k) (Tree.encEnv (l.map f))] gtNthF (gtOpt f o) :=
  gu_lift (gtNth_run f l k o h)

theorem guNthP_run (P : Pres) (k : Nat) (o : Option Decl) (h : P[k]? = o) :
    Tree.Run guProg [.fork (Tree.num k) (gtPres P)] gtNthF (gtOpt gtDecl o) :=
  gu_lift (gtNthP_run P k o h)

theorem guApp_run {α : Type} (f : α → Tree) (l1 l2 : List α) :
    Tree.Run guProg [.fork (Tree.encEnv (l1.map f)) (Tree.encEnv (l2.map f))] gtAppF
      (Tree.encEnv ((l1 ++ l2).map f)) :=
  gu_lift (gtApp_run f l1 l2)

theorem guSubst_run (σ : List Tm) (t : Tm) :
    Tree.Run guProg [.fork (gtTms σ) (gtTm t)] gtSubstF (gtTm (t.subst σ)) :=
  gu_lift (gtSubst_run σ t)

theorem guSubstS_run (σ : List Tm) (A : Srt) :
    Tree.Run guProg [.fork (gtTms σ) (gtSrt A)] gtSubstF (gtSrt (A.subst σ)) :=
  gu_lift (gtSubstS_run σ A)

theorem guSubstM_run (σ τ : List Tm) :
    Tree.Run guProg [.fork (gtTms σ) (gtTms τ)] gtSubstLF (gtTms (τ.map (Tm.subst σ))) := by
  have h := gu_lift (gtSubstL_run σ τ)
  rwa [Tm.substL_eq_map] at h

theorem guChk_run (P : Pres) (J : Judgement) (d : Deriv) :
    Tree.Run guProg [gtEnc P J d] gtChkF (gtBool (check P J d)) :=
  gu_lift (gtChk_run P d J)

theorem guGetD_run (i : Nat) (ds : List Deriv) :
    Tree.Run guProg [.fork (Tree.num i) (gtDerivs ds)] gtGetDF (gtDeriv (ds.getD i default)) :=
  gu_lift (gtGetD_run i ds)

/-! ## The action on syntax -/

mutual
theorem guInst_run (τ : List Tm) : ∀ u : Tm,
    Tree.Run guProg [.fork (gtTms τ) (gtTm u)] guInstF (gtTm (gmInst τ u))
  | .var i => by
    have hn := guNth_run gtTm τ i τ[i]? rfl
    rw [← gtTms_encEnv] at hn
    rw [gmInst_var, List.getD_eq_getElem?_getD]
    cases h : τ[i]? with
    | none =>
      rw [h] at hn
      repeat gt_step
    | some u =>
      rw [h] at hn
      repeat gt_step
  | .op g us => by
    have ih := guInstL_run τ us
    rw [gmInst_op]
    repeat gt_step
theorem guInstL_run (τ : List Tm) : ∀ us : List Tm,
    Tree.Run guProg [.fork (gtTms τ) (gtTms us)] guInstLF (gtTms (us.map (gmInst τ)))
  | [] => by repeat gt_step
  | u :: us => by
    have ih1 := guInst_run τ u
    have ih2 := guInstL_run τ us
    repeat gt_step
end

theorem guInstS_run (τ : List Tm) (B : Srt) :
    Tree.Run guProg [.fork (gtTms τ) (gtSrt B)] guInstF (gtSrt (gmSrtInst τ B)) := by
  have h := guInst_run τ (.op B.sym B.args)
  rw [gmInst_op] at h
  exact h

theorem guImgSort_run (I : GmImg) : Tree.Run guProg [guImg I] guImgSortF (gtSrt (guImgSort I)) := by
  cases I <;> (first | ((repeat gt_step); done) | (simp only [guImgSort]; repeat gt_step; done))

theorem guImgOp_run (I : GmImg) : Tree.Run guProg [guImg I] guImgOpF (gtTm (guImgOp I)) := by
  cases I <;> (first | ((repeat gt_step); done) | (simp only [guImgOp]; repeat gt_step; done))

theorem guSortImg_run (F : GmMorph) (S : Nat) :
    Tree.Run guProg [.fork (guMorph F) (Tree.num S)] guSortImgF (gtSrt (gmSortImg F S)) := by
  cases h : F[S]? with
  | none =>
    have hn := guNth_run guImg F S _ h
    have e : gmSortImg F S = default := by simp [gmSortImg, h]
    rw [e]
    repeat gt_step
  | some I =>
    have hn := guNth_run guImg F S _ h
    have hi := guImgSort_run I
    have e : gmSortImg F S = guImgSort I := by cases I <;> simp [gmSortImg, guImgSort, h]
    rw [e]
    repeat gt_step

theorem guOpImg_run (F : GmMorph) (f : Nat) :
    Tree.Run guProg [.fork (guMorph F) (Tree.num f)] guOpImgF (gtTm (gmOpImg F f)) := by
  cases h : F[f]? with
  | none =>
    have hn := guNth_run guImg F f _ h
    have e : gmOpImg F f = gmJunk := by simp [gmOpImg, h]
    rw [e]
    repeat gt_step
  | some I =>
    have hn := guNth_run guImg F f _ h
    have hi := guImgOp_run I
    have e : gmOpImg F f = guImgOp I := by cases I <;> simp [gmOpImg, guImgOp, h]
    rw [e]
    repeat gt_step

mutual
theorem guTm_run (F : GmMorph) : ∀ t : Tm,
    Tree.Run guProg [.fork (guMorph F) (gtTm t)] guTmF (gtTm (gmTm F t))
  | .var i => by
    rw [gmTm_var]
    repeat gt_step
  | .op f ts => by
    have h1 := guTmL_run F ts
    have h2 := guOpImg_run F f
    have h3 := guInst_run (ts.map (gmTm F)) (gmOpImg F f)
    rw [gmTm_op]
    repeat gt_step
theorem guTmL_run (F : GmMorph) : ∀ ts : List Tm,
    Tree.Run guProg [.fork (guMorph F) (gtTms ts)] guTmLF (gtTms (ts.map (gmTm F)))
  | [] => by repeat gt_step
  | t :: ts => by
    have h1 := guTm_run F t
    have h2 := guTmL_run F ts
    repeat gt_step
end

theorem guSrt_run (F : GmMorph) (A : Srt) :
    Tree.Run guProg [.fork (guMorph F) (gtSrt A)] guSrtF (gtSrt (gmSrt F A)) := by
  obtain ⟨S, as⟩ := A
  have h1 := guTmL_run F as
  have h2 := guSortImg_run F S
  have h3 := guInstS_run (as.map (gmTm F)) (gmSortImg F S)
  show Tree.Run guProg [.fork (guMorph F) (gtSrt ⟨S, as⟩)] guSrtF
    (gtSrt (gmSrtInst (as.map (gmTm F)) (gmSortImg F S)))
  repeat gt_step

theorem guCtx_run (F : GmMorph) : ∀ Γ : Ctx,
    Tree.Run guProg [.fork (guMorph F) (gtCtx Γ)] guCtxF (gtCtx (gmCtx F Γ))
  | [] => by repeat gt_step
  | A :: Γ => by
    have h1 := guSrt_run F A
    have h2 := guCtx_run F Γ
    repeat gt_step

/-- **The translation of judgements, as a first-order function.** -/
theorem guJ_run (F : GmMorph) (J : Judgement) :
    Tree.Run guProg [guEncJ F J] guJF (gtJ (gmJ F J)) := by
  cases J with
  | tele Γ Δ =>
    have h1 := guCtx_run F Γ
    have h2 := guCtx_run F Δ
    repeat gt_step
  | sort Γ A =>
    have h1 := guCtx_run F Γ
    have h2 := guSrt_run F A
    repeat gt_step
  | tm Γ t A =>
    have h1 := guCtx_run F Γ
    have h2 := guTm_run F t
    have h3 := guSrt_run F A
    repeat gt_step
  | tmEq Γ t u A =>
    have h1 := guCtx_run F Γ
    have h2 := guTm_run F t
    have h3 := guTm_run F u
    have h4 := guSrt_run F A
    repeat gt_step
  | sortEq Γ A B =>
    have h1 := guCtx_run F Γ
    have h2 := guSrt_run F A
    have h3 := guSrt_run F B
    repeat gt_step
  | args Γ σ ts Δ =>
    have h1 := guCtx_run F Γ
    have h2 := guTmL_run F σ
    have h3 := guTmL_run F ts
    have h4 := guCtx_run F Δ
    repeat gt_step
  | argsEq Γ σ ss ts Δ =>
    have h1 := guCtx_run F Γ
    have h2 := guTmL_run F σ
    have h3 := guTmL_run F ss
    have h4 := guTmL_run F ts
    have h5 := guCtx_run F Δ
    repeat gt_step

/-- **Exactness of the translation of judgements.** -/
theorem guJ_run_iff (F : GmMorph) (J : Judgement) (r : Tree) :
    Tree.Run guProg [guEncJ F J] guJF r ↔ r = gtJ (gmJ F J) :=
  ⟨fun h => Tree.Run.det h (guJ_run F J), fun h => h ▸ guJ_run F J⟩

/-! ## The morphism checker -/

theorem guKind_run (D : Decl) (I : GmImg) :
    Tree.Run guProg [.fork (gtDecl D) (guImg I)] guKindF (gtBool (gmImgKind D I)) := by
  cases D <;> cases I <;> (first | ((repeat gt_step); done) | (simp only [gmImgKind]; repeat gt_step; done))

theorem guObl_run (F : GmMorph) (D : Decl) (I : GmImg) :
    Tree.Run guProg [.fork (guMorph F) (.fork (gtDecl D) (guImg I))] guOblF (gtJ (guObl F D I)) := by
  cases D with
  | sort Δ =>
    have h1 := guCtx_run F Δ
    have h2 := guImgSort_run I
    repeat gt_step
  | op Δ B =>
    have h1 := guCtx_run F Δ
    have h2 := guImgOp_run I
    have h3 := guSrt_run F B
    repeat gt_step
  | ax Δ l r A =>
    have h1 := guCtx_run F Δ
    have h2 := guTm_run F l
    have h3 := guTm_run F r
    have h4 := guSrt_run F A
    repeat gt_step
  | sortAx Δ A B =>
    have h1 := guCtx_run F Δ
    have h2 := guSrt_run F A
    have h3 := guSrt_run F B
    repeat gt_step

theorem guMLoop_run (Q : Pres) (F : GmMorph) : ∀ (Pr : Pres) (Fr : GmMorph) (ds : List Deriv),
    Tree.Run guProg
      [.fork (.fork (gtPres Q) (guMorph F)) (.fork (gtPres Pr) (.fork (guMorph Fr) (gtDerivs ds)))]
      guMLoopF (gtBool (guLoop Q F Pr Fr ds))
  | [], [], ds => by repeat gt_step
  | [], I :: Fr, ds => by repeat gt_step
  | D :: Pr, [], ds => by repeat gt_step
  | D :: Pr, I :: Fr, [] => by
    have h1 := guKind_run D I
    have h2 := guObl_run F D I
    have h3 := guChk_run Q (guObl F D I) default
    have h4 := guMLoop_run Q F Pr Fr []
    show Tree.Run guProg _ guMLoopF
      (gtBool ((gmImgKind D I && check Q (guObl F D I) default) && guLoop Q F Pr Fr []))
    repeat gt_step
  | D :: Pr, I :: Fr, d :: ds => by
    have h1 := guKind_run D I
    have h2 := guObl_run F D I
    have h3 := guChk_run Q (guObl F D I) d
    have h4 := guMLoop_run Q F Pr Fr ds
    show Tree.Run guProg _ guMLoopF
      (gtBool ((gmImgKind D I && check Q (guObl F D I) d) && guLoop Q F Pr Fr ds))
    repeat gt_step

/-- **The morphism checker, as a first-order function.** -/
theorem guCheck_run (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    Tree.Run guProg [guEncM P Q F ds] guCheckF (gtBool (gmCheck P Q F ds)) := by
  rw [gmCheck_eq_guLoop]
  have h := guMLoop_run Q F P F ds
  repeat gt_step

/-- **Exactness of the first-order morphism checker.** -/
theorem guCheck_run_iff (P Q : Pres) (F : GmMorph) (ds : List Deriv) (r : Tree) :
    Tree.Run guProg [guEncM P Q F ds] guCheckF r ↔ r = gtBool (gmCheck P Q F ds) :=
  ⟨fun h => Tree.Run.det h (guCheck_run P Q F ds), fun h => h ▸ guCheck_run P Q F ds⟩

theorem guConvFree_run (d : Deriv) :
    Tree.Run guProg [gtDeriv d] guConvFreeF (gtBool (gmConvFree d)) := by
  induction d <;> (first | ((repeat gt_step); done) | (simp only [gmConvFree]; repeat gt_step; done))

theorem guRegLoop_run : ∀ (P : Pres) (ds : List Deriv),
    Tree.Run guProg [guEncR P ds] guRegF (gtBool (guRegLoop P ds))
  | [], ds => by repeat gt_step
  | D :: P, [] => by
    have h1 := guConvFree_run default
    have h2 := guRegLoop_run P []
    cases D <;> (simp only [guRegLoop, List.headD, List.tail]; repeat gt_step)
  | D :: P, d :: ds => by
    have h1 := guConvFree_run d
    have h2 := guRegLoop_run P ds
    cases D <;> (simp only [guRegLoop, List.headD, List.tail]; repeat gt_step)

theorem guReg_run (P : Pres) (ds : List Deriv) :
    Tree.Run guProg [guEncR P ds] guRegF (gtBool (gmRegular P ds)) := by
  rw [gmRegular_eq_guRegLoop]
  exact guRegLoop_run P ds

/-- Exactness of the regularity test. -/
theorem guReg_run_iff (P : Pres) (ds : List Deriv) (r : Tree) :
    Tree.Run guProg [guEncR P ds] guRegF r ↔ r = gtBool (gmRegular P ds) :=
  ⟨fun h => Tree.Run.det h (guReg_run P ds), fun h => h ▸ guReg_run P ds⟩

/-! ## Argument derivations -/

theorem guArgsNth_run (d : Deriv) : ∀ i : Nat,
    Tree.Run guProg [.fork (gtDeriv d) (Tree.num i)] guArgsNthF (gtDeriv (gmArgsNth d i)) := by
  induction d
  case argsCons d1 ds _ ih =>
    intro i
    cases i with
    | zero => repeat gt_step
    | succ i =>
      have h := ih i
      repeat gt_step
  all_goals (intro i; cases i <;> (first | ((repeat gt_step); done) | (simp only [gmArgsNth]; repeat gt_step; done)))

theorem guArgsCtx_run (d : Deriv) :
    Tree.Run guProg [gtDeriv d] guArgsCtxF (gtDeriv (gmArgsCtx d)) := by
  induction d <;> (first | ((repeat gt_step); done) | (simp only [gmArgsCtx]; repeat gt_step; done))

theorem guArgsEqNth_run (d : Deriv) : ∀ i : Nat,
    Tree.Run guProg [.fork (gtDeriv d) (Tree.num i)] guArgsEqNthF (gtDeriv (gmArgsEqNth d i)) := by
  induction d
  case argsEqCons d1 ds _ ih =>
    intro i
    cases i with
    | zero => repeat gt_step
    | succ i =>
      have h := ih i
      repeat gt_step
  all_goals (intro i; cases i <;> (first | ((repeat gt_step); done) | (simp only [gmArgsEqNth]; repeat gt_step; done)))

theorem guArgsEqCtx_run (d : Deriv) :
    Tree.Run guProg [gtDeriv d] guArgsEqCtxF (gtDeriv (gmArgsEqCtx d)) := by
  induction d <;> (first | ((repeat gt_step); done) | (simp only [gmArgsEqCtx]; repeat gt_step; done))

/-! ## Substitution in derivation trees -/

/-- The argument of `guSubDF` and its handlers. -/
def guArgS (Q : Pres) (σ : List Tm) (dσ : Deriv) (J : Judgement) (pl : Tree) : Tree :=
  .fork (.fork (gtPres Q) (.fork (gtTms σ) (gtDeriv dσ))) (.fork (gtJ J) pl)

/-- What `guSubDF` does on a derivation `d`, for every goal. -/
def GuSIH (Q : Pres) (σ : List Tm) (dσ : Deriv) (d : Deriv) : Prop :=
  ∀ J, Tree.Run guProg [guArgS Q σ dσ J (gtDeriv d)] guSubDF (gtDeriv (gmSubD Q σ dσ J d))

section
variable (Q : Pres) (σ : List Tm) (dσ : Deriv)

theorem guSSortSym_run (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv d)] guSSortSymF
      (gtDeriv (gmSubD Q σ dσ J (.sortSym d))) := by
  cases J with
  | sort Γ A =>
    obtain ⟨S, τ⟩ := A
    cases hS : Q[S]? with
    | none =>
      have hn := guNthP_run Q S _ hS
      simp only [gmSubD, hS]
      repeat gt_step
    | some D =>
      have hn := guNthP_run Q S _ hS
      cases D with
      | sort Δ =>
        have h := ih (.args Γ τ τ Δ)
        simp only [gmSubD, hS]
        repeat gt_step
      | _ => simp only [gmSubD, hS]; repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSVar_run (dΓ : Deriv) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv dΓ)] guSVarF
      (gtDeriv (gmSubD Q σ dσ J (.var dΓ))) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | var i =>
      have h := guArgsNth_run dσ i
      simp only [gmSubD]
      repeat gt_step
    | op f τ => simp only [gmSubD]; repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSOp_run (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv d)] guSOpF (gtDeriv (gmSubD Q σ dσ J (.op d))) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | op f τ =>
      cases hf : Q[f]? with
      | none =>
        have hn := guNthP_run Q f _ hf
        simp only [gmSubD, hf]
        repeat gt_step
      | some D =>
        have hn := guNthP_run Q f _ hf
        cases D with
        | op Δ B =>
          have h := ih (.args Γ τ τ Δ)
          simp only [gmSubD, hf]
          repeat gt_step
        | _ => simp only [gmSubD, hf]; repeat gt_step
    | var i => simp only [gmSubD]; repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSConv_run (A : Srt) (dt dAB : Deriv) (iht : GuSIH Q σ dσ dt) (ihAB : GuSIH Q σ dσ dAB)
    (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (.fork (gtSrt A) (.fork (gtDeriv dt) (gtDeriv dAB)))] guSConvF
      (gtDeriv (gmSubD Q σ dσ J (.conv A dt dAB))) := by
  cases J with
  | tm Γ t B =>
    have h1 := iht (.tm Γ t A)
    have h2 := ihAB (.sortEq Γ A B)
    have h3 := guSubstS_run σ A
    simp only [gmSubD]
    repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSRefl_run (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv d)] guSReflF (gtDeriv (gmSubD Q σ dσ J (.refl d))) := by
  cases J with
  | tmEq Γ t u A =>
    have h := ih (.tm Γ t A)
    simp only [gmSubD]
    repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSSymm_run (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv d)] guSSymmF (gtDeriv (gmSubD Q σ dσ J (.symm d))) := by
  cases J with
  | tmEq Γ t u A =>
    have h := ih (.tmEq Γ u t A)
    simp only [gmSubD]
    repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSTrans_run (m : Tm) (d1 d2 : Deriv) (ih1 : GuSIH Q σ dσ d1) (ih2 : GuSIH Q σ dσ d2)
    (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (.fork (gtTm m) (.fork (gtDeriv d1) (gtDeriv d2)))] guSTransF
      (gtDeriv (gmSubD Q σ dσ J (.trans m d1 d2))) := by
  cases J with
  | tmEq Γ t u A =>
    have h1 := ih1 (.tmEq Γ t m A)
    have h2 := ih2 (.tmEq Γ m u A)
    have h3 := guSubst_run σ m
    simp only [gmSubD]
    repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSConvEq_run (A : Srt) (d1 d2 : Deriv) (ih1 : GuSIH Q σ dσ d1) (ih2 : GuSIH Q σ dσ d2)
    (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (.fork (gtSrt A) (.fork (gtDeriv d1) (gtDeriv d2)))] guSConvEqF
      (gtDeriv (gmSubD Q σ dσ J (.convEq A d1 d2))) := by
  cases J with
  | tmEq Γ t u B =>
    have h1 := ih1 (.tmEq Γ t u A)
    have h2 := ih2 (.sortEq Γ A B)
    have h3 := guSubstS_run σ A
    simp only [gmSubD]
    repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSOpCong_run (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv d)] guSOpCongF
      (gtDeriv (gmSubD Q σ dσ J (.opCong d))) := by
  cases J with
  | tmEq Γ t u A =>
    cases t with
    | op f τ =>
      cases u with
      | op g τ' =>
        cases hf : Q[f]? with
        | none =>
          have hn := guNthP_run Q f _ hf
          simp only [gmSubD, hf]
          repeat gt_step
        | some D =>
          have hn := guNthP_run Q f _ hf
          cases D with
          | op Δ B =>
            have h := ih (.argsEq Γ τ τ τ' Δ)
            simp only [gmSubD, hf]
            repeat gt_step
          | _ => simp only [gmSubD, hf]; repeat gt_step
      | var j => simp only [gmSubD]; repeat gt_step
    | var i => cases u <;> (simp only [gmSubD]; repeat gt_step)
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSAx_run (k : Nat) (τ : List Tm) (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (.fork (Tree.num k) (.fork (gtTms τ) (gtDeriv d)))] guSAxF
      (gtDeriv (gmSubD Q σ dσ J (.ax k τ d))) := by
  cases J with
  | tmEq Γ t u A =>
    cases hk : Q[k]? with
    | none =>
      have hn := guNthP_run Q k _ hk
      simp only [gmSubD, hk]
      repeat gt_step
    | some D =>
      have hn := guNthP_run Q k _ hk
      cases D with
      | ax Δ l r B =>
        have h1 := ih (.args Γ τ τ Δ)
        have h2 := guSubstM_run σ τ
        simp only [gmSubD, hk]
        repeat gt_step
      | _ => simp only [gmSubD, hk]; repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSSortRefl_run (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv d)] guSSortReflF
      (gtDeriv (gmSubD Q σ dσ J (.sortRefl d))) := by
  cases J with
  | sortEq Γ A B =>
    have h := ih (.sort Γ A)
    simp only [gmSubD]
    repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSSortSymm_run (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv d)] guSSortSymmF
      (gtDeriv (gmSubD Q σ dσ J (.sortSymm d))) := by
  cases J with
  | sortEq Γ A B =>
    have h := ih (.sortEq Γ B A)
    simp only [gmSubD]
    repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSSortTrans_run (M : Srt) (d1 d2 : Deriv) (ih1 : GuSIH Q σ dσ d1) (ih2 : GuSIH Q σ dσ d2)
    (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (.fork (gtSrt M) (.fork (gtDeriv d1) (gtDeriv d2)))]
      guSSortTransF (gtDeriv (gmSubD Q σ dσ J (.sortTrans M d1 d2))) := by
  cases J with
  | sortEq Γ A B =>
    have h1 := ih1 (.sortEq Γ A M)
    have h2 := ih2 (.sortEq Γ M B)
    have h3 := guSubstS_run σ M
    simp only [gmSubD]
    repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSSortCong_run (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv d)] guSSortCongF
      (gtDeriv (gmSubD Q σ dσ J (.sortCong d))) := by
  cases J with
  | sortEq Γ A B =>
    obtain ⟨S, τ⟩ := A
    obtain ⟨S', τ'⟩ := B
    cases hS : Q[S]? with
    | none =>
      have hn := guNthP_run Q S _ hS
      simp only [gmSubD, hS]
      repeat gt_step
    | some D =>
      have hn := guNthP_run Q S _ hS
      cases D with
      | sort Δ =>
        have h := ih (.argsEq Γ τ τ τ' Δ)
        simp only [gmSubD, hS]
        repeat gt_step
      | _ => simp only [gmSubD, hS]; repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSSortAx_run (k : Nat) (τ : List Tm) (d : Deriv) (ih : GuSIH Q σ dσ d) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (.fork (Tree.num k) (.fork (gtTms τ) (gtDeriv d)))] guSSortAxF
      (gtDeriv (gmSubD Q σ dσ J (.sortAx k τ d))) := by
  cases J with
  | sortEq Γ A B =>
    cases hk : Q[k]? with
    | none =>
      have hn := guNthP_run Q k _ hk
      simp only [gmSubD, hk]
      repeat gt_step
    | some D =>
      have hn := guNthP_run Q k _ hk
      cases D with
      | sortAx Δ A' B' =>
        have h1 := ih (.args Γ τ τ Δ)
        have h2 := guSubstM_run σ τ
        simp only [gmSubD, hk]
        repeat gt_step
      | _ => simp only [gmSubD, hk]; repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSArgsNil_run (dΓ : Deriv) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv dΓ)] guSArgsNilF
      (gtDeriv (gmSubD Q σ dσ J (.argsNil dΓ))) := by
  have h := guArgsCtx_run dσ
  simp only [gmSubD]
  repeat gt_step

theorem guSArgsCons_run (d1 d2 : Deriv) (ih1 : GuSIH Q σ dσ d1) (ih2 : GuSIH Q σ dσ d2)
    (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (.fork (gtDeriv d1) (gtDeriv d2))] guSArgsConsF
      (gtDeriv (gmSubD Q σ dσ J (.argsCons d1 d2))) := by
  cases J with
  | args Γ τ ts Δ =>
    cases ts with
    | nil => simp only [gmSubD]; repeat gt_step
    | cons t ts =>
      cases Δ with
      | nil => simp only [gmSubD]; repeat gt_step
      | cons A Δ =>
        have h1 := ih1 (.tm Γ t (A.subst τ))
        have h2 := ih2 (.args Γ τ ts Δ)
        have h3 := guSubstS_run τ A
        simp only [gmSubD]
        repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

theorem guSArgsEqNil_run (dΓ : Deriv) (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (gtDeriv dΓ)] guSArgsEqNilF
      (gtDeriv (gmSubD Q σ dσ J (.argsEqNil dΓ))) := by
  have h := guArgsCtx_run dσ
  simp only [gmSubD]
  repeat gt_step

theorem guSArgsEqCons_run (d1 d2 : Deriv) (ih1 : GuSIH Q σ dσ d1) (ih2 : GuSIH Q σ dσ d2)
    (J : Judgement) :
    Tree.Run guProg [guArgS Q σ dσ J (.fork (gtDeriv d1) (gtDeriv d2))] guSArgsEqConsF
      (gtDeriv (gmSubD Q σ dσ J (.argsEqCons d1 d2))) := by
  cases J with
  | argsEq Γ τ ss ts Δ =>
    cases ss with
    | nil => simp only [gmSubD]; repeat gt_step
    | cons s ss =>
      cases ts with
      | nil => simp only [gmSubD]; repeat gt_step
      | cons t ts =>
        cases Δ with
        | nil => simp only [gmSubD]; repeat gt_step
        | cons A Δ =>
          have h1 := ih1 (.tmEq Γ s t (A.subst τ))
          have h2 := ih2 (.argsEq Γ τ ss ts Δ)
          have h3 := guSubstS_run τ A
          simp only [gmSubD]
          repeat gt_step
  | _ => simp only [gmSubD]; repeat gt_step

/-- **Substitution in derivation trees, as a first-order function.** -/
theorem guSubD_run (d : Deriv) : GuSIH Q σ dσ d := by
  induction d with
  | teleNil => intro J; repeat gt_step
  | teleCons dA dΔ _ _ => intro J; repeat gt_step
  | sortSym d ih => intro J; have h := guSSortSym_run Q σ dσ d ih J; repeat gt_step
  | var d _ => intro J; have h := guSVar_run Q σ dσ d J; repeat gt_step
  | op d ih => intro J; have h := guSOp_run Q σ dσ d ih J; repeat gt_step
  | conv A d1 d2 ih1 ih2 => intro J; have h := guSConv_run Q σ dσ A d1 d2 ih1 ih2 J; repeat gt_step
  | refl d ih => intro J; have h := guSRefl_run Q σ dσ d ih J; repeat gt_step
  | symm d ih => intro J; have h := guSSymm_run Q σ dσ d ih J; repeat gt_step
  | trans m d1 d2 ih1 ih2 => intro J; have h := guSTrans_run Q σ dσ m d1 d2 ih1 ih2 J; repeat gt_step
  | convEq A d1 d2 ih1 ih2 =>
    intro J; have h := guSConvEq_run Q σ dσ A d1 d2 ih1 ih2 J; repeat gt_step
  | opCong d ih => intro J; have h := guSOpCong_run Q σ dσ d ih J; repeat gt_step
  | ax k τ d ih => intro J; have h := guSAx_run Q σ dσ k τ d ih J; repeat gt_step
  | sortRefl d ih => intro J; have h := guSSortRefl_run Q σ dσ d ih J; repeat gt_step
  | sortSymm d ih => intro J; have h := guSSortSymm_run Q σ dσ d ih J; repeat gt_step
  | sortTrans M d1 d2 ih1 ih2 =>
    intro J; have h := guSSortTrans_run Q σ dσ M d1 d2 ih1 ih2 J; repeat gt_step
  | sortCong d ih => intro J; have h := guSSortCong_run Q σ dσ d ih J; repeat gt_step
  | sortAx k τ d ih => intro J; have h := guSSortAx_run Q σ dσ k τ d ih J; repeat gt_step
  | argsNil d _ => intro J; have h := guSArgsNil_run Q σ dσ d J; repeat gt_step
  | argsCons d1 d2 ih1 ih2 => intro J; have h := guSArgsCons_run Q σ dσ d1 d2 ih1 ih2 J; repeat gt_step
  | argsEqNil d _ => intro J; have h := guSArgsEqNil_run Q σ dσ d J; repeat gt_step
  | argsEqCons d1 d2 ih1 ih2 =>
    intro J; have h := guSArgsEqCons_run Q σ dσ d1 d2 ih1 ih2 J; repeat gt_step

end

/-! ## Congruence of image terms -/

mutual
theorem guCongTm_run (e : Deriv) : ∀ (u : Tm) (d : Deriv),
    Tree.Run guProg [.fork (gtDeriv e) (.fork (gtTm u) (gtDeriv d))] guCongTmF
      (gtDeriv (gmCongTm e u d))
  | .var i, d => by
    have h := guArgsEqNth_run e i
    cases d <;> (first | ((repeat gt_step); done) | (simp only [gmCongTm]; repeat gt_step; done))
  | .op f ρ, d => by
    cases d with
    | op d' =>
      have h := guCongArgs_run e ρ d'
      (first | ((repeat gt_step); done) | (simp only [gmCongTm]; repeat gt_step; done))
    | _ => (first | ((repeat gt_step); done) | (simp only [gmCongTm]; repeat gt_step; done))
theorem guCongArgs_run (e : Deriv) : ∀ (ts : List Tm) (d : Deriv),
    Tree.Run guProg [.fork (gtDeriv e) (.fork (gtTms ts) (gtDeriv d))] guCongArgsF
      (gtDeriv (gmCongArgs e ts d))
  | [], d => by
    have h := guArgsEqCtx_run e
    cases d <;> (first | ((repeat gt_step); done) | (simp only [gmCongArgs]; repeat gt_step; done))
  | t :: ts, d => by
    cases d with
    | argsCons d1 d2 =>
      have h1 := guCongTm_run e t d1
      have h2 := guCongArgs_run e ts d2
      (first | ((repeat gt_step); done) | (simp only [gmCongArgs]; repeat gt_step; done))
    | _ => (first | ((repeat gt_step); done) | (simp only [gmCongArgs]; repeat gt_step; done))
end

theorem guCongSrt_run (e : Deriv) (A : Srt) (d : Deriv) :
    Tree.Run guProg [.fork (gtDeriv e) (.fork (gtSrt A) (gtDeriv d))] guCongSrtF
      (gtDeriv (gmCongSrt e A d)) := by
  obtain ⟨S, as⟩ := A
  cases d with
  | sortSym d' =>
    have h := guCongArgs_run e as d'
    (first | ((repeat gt_step); done) | (simp only [gmCongSrt]; repeat gt_step; done))
  | _ => (first | ((repeat gt_step); done) | (simp only [gmCongSrt]; repeat gt_step; done))

/-! ## Translation of derivation trees -/

/-- The argument of `guDF` and its handlers. -/
def guArgD (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (pl : Tree) : Tree :=
  .fork (guEncM P Q F ds) (.fork (gtJ J) pl)

/-- What `guDF` does on a derivation `d`, for every goal. -/
def GuDIH (P Q : Pres) (F : GmMorph) (ds : List Deriv) (d : Deriv) : Prop :=
  ∀ J, Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDF (gtDeriv (gmD P Q F ds J d))

section
variable (P Q : Pres) (F : GmMorph) (ds : List Deriv)

theorem guDTeleCons_run (dA dΔ : Deriv) (ihA : GuDIH P Q F ds dA) (ihΔ : GuDIH P Q F ds dΔ)
    (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (.fork (gtDeriv dA) (gtDeriv dΔ))] guDTeleConsF
      (gtDeriv (gmD P Q F ds J (.teleCons dA dΔ))) := by
  cases J with
  | tele Γ Δ =>
    cases Δ with
    | nil => simp only [gmD]; repeat gt_step
    | cons A Δ =>
      have h1 := ihA (.sort Γ A)
      have h2 := ihΔ (.tele (Γ ++ [A]) Δ)
      have h3 := guApp_run gtSrt Γ [A]
      simp only [gmD]
      repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDSortSym_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDSortSymF
      (gtDeriv (gmD P Q F ds J (.sortSym d))) := by
  cases J with
  | sort Γ A =>
    obtain ⟨S, τ⟩ := A
    cases hS : P[S]? with
    | none =>
      have hn := guNthP_run P S _ hS
      simp only [gmD, hS]
      repeat gt_step
    | some D =>
      have hn := guNthP_run P S _ hS
      cases D with
      | sort Δ =>
        have h1 := ih (.args Γ τ τ Δ)
        have h2 := guTmL_run F τ
        have h3 := guCtx_run F Δ
        have h4 := guSortImg_run F S
        have h5 := guGetD_run S ds
        have h6 := guSubD_run Q (τ.map (gmTm F)) (gmD P Q F ds (.args Γ τ τ Δ) d)
          (ds.getD S default) (gmObl F S (.sort Δ))
        simp only [gmD, hS]
        repeat gt_step
      | _ => simp only [gmD, hS]; repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDVar_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDVarF (gtDeriv (gmD P Q F ds J (.var d))) := by
  cases J with
  | tm Γ t A =>
    have h := ih (.ctx Γ)
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDOp_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDOpF (gtDeriv (gmD P Q F ds J (.op d))) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | op f τ =>
      cases hf : P[f]? with
      | none =>
        have hn := guNthP_run P f _ hf
        simp only [gmD, hf]
        repeat gt_step
      | some D =>
        have hn := guNthP_run P f _ hf
        cases D with
        | op Δ B =>
          have h1 := ih (.args Γ τ τ Δ)
          have h2 := guTmL_run F τ
          have h3 := guCtx_run F Δ
          have h4 := guOpImg_run F f
          have h5 := guSrt_run F B
          have h6 := guGetD_run f ds
          have h7 := guSubD_run Q (τ.map (gmTm F)) (gmD P Q F ds (.args Γ τ τ Δ) d)
            (ds.getD f default) (gmObl F f (.op Δ B))
          simp only [gmD, hf]
          repeat gt_step
        | _ => simp only [gmD, hf]; repeat gt_step
    | var i => simp only [gmD]; repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDConv_run (A : Srt) (dt dAB : Deriv) (iht : GuDIH P Q F ds dt) (ihAB : GuDIH P Q F ds dAB)
    (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (.fork (gtSrt A) (.fork (gtDeriv dt) (gtDeriv dAB)))] guDConvF
      (gtDeriv (gmD P Q F ds J (.conv A dt dAB))) := by
  cases J with
  | tm Γ t B =>
    have h1 := iht (.tm Γ t A)
    have h2 := ihAB (.sortEq Γ A B)
    have h3 := guSrt_run F A
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDRefl_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDReflF (gtDeriv (gmD P Q F ds J (.refl d))) := by
  cases J with
  | tmEq Γ t u A =>
    have h := ih (.tm Γ t A)
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDSymm_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDSymmF (gtDeriv (gmD P Q F ds J (.symm d))) := by
  cases J with
  | tmEq Γ t u A =>
    have h := ih (.tmEq Γ u t A)
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDTrans_run (m : Tm) (d1 d2 : Deriv) (ih1 : GuDIH P Q F ds d1) (ih2 : GuDIH P Q F ds d2)
    (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (.fork (gtTm m) (.fork (gtDeriv d1) (gtDeriv d2)))] guDTransF
      (gtDeriv (gmD P Q F ds J (.trans m d1 d2))) := by
  cases J with
  | tmEq Γ t u A =>
    have h1 := ih1 (.tmEq Γ t m A)
    have h2 := ih2 (.tmEq Γ m u A)
    have h3 := guTm_run F m
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDConvEq_run (A : Srt) (d1 d2 : Deriv) (ih1 : GuDIH P Q F ds d1) (ih2 : GuDIH P Q F ds d2)
    (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (.fork (gtSrt A) (.fork (gtDeriv d1) (gtDeriv d2)))] guDConvEqF
      (gtDeriv (gmD P Q F ds J (.convEq A d1 d2))) := by
  cases J with
  | tmEq Γ t u B =>
    have h1 := ih1 (.tmEq Γ t u A)
    have h2 := ih2 (.sortEq Γ A B)
    have h3 := guSrt_run F A
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDOpCong_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDOpCongF
      (gtDeriv (gmD P Q F ds J (.opCong d))) := by
  cases J with
  | tmEq Γ t u A =>
    cases t with
    | op f σ =>
      cases u with
      | op g τ =>
        cases hf : P[f]? with
        | none =>
          have hn := guNthP_run P f _ hf
          simp only [gmD, hf]
          repeat gt_step
        | some D =>
          have hn := guNthP_run P f _ hf
          cases D with
          | op Δ B =>
            have h1 := ih (.argsEq Γ σ σ τ Δ)
            have h2 := guOpImg_run F f
            have h3 := guGetD_run f ds
            have h4 := guCongTm_run (gmD P Q F ds (.argsEq Γ σ σ τ Δ) d) (gmOpImg F f)
              (ds.getD f default)
            simp only [gmD, hf]
            repeat gt_step
          | _ => simp only [gmD, hf]; repeat gt_step
      | var j => simp only [gmD]; repeat gt_step
    | var i => cases u <;> (simp only [gmD]; repeat gt_step)
  | _ => simp only [gmD]; repeat gt_step

theorem guDAx_run (k : Nat) (τ : List Tm) (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (.fork (Tree.num k) (.fork (gtTms τ) (gtDeriv d)))] guDAxF
      (gtDeriv (gmD P Q F ds J (.ax k τ d))) := by
  cases J with
  | tmEq Γ t u A =>
    cases hk : P[k]? with
    | none =>
      have hn := guNthP_run P k _ hk
      simp only [gmD, hk]
      repeat gt_step
    | some D =>
      have hn := guNthP_run P k _ hk
      cases D with
      | ax Δ l r B =>
        have h1 := ih (.args Γ τ τ Δ)
        have h2 := guTmL_run F τ
        have h3 := guCtx_run F Δ
        have h4 := guTm_run F l
        have h5 := guTm_run F r
        have h6 := guSrt_run F B
        have h7 := guGetD_run k ds
        have h8 := guSubD_run Q (τ.map (gmTm F)) (gmD P Q F ds (.args Γ τ τ Δ) d)
          (ds.getD k default) (gmObl F k (.ax Δ l r B))
        simp only [gmD, hk]
        repeat gt_step
      | _ => simp only [gmD, hk]; repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDSortRefl_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDSortReflF
      (gtDeriv (gmD P Q F ds J (.sortRefl d))) := by
  cases J with
  | sortEq Γ A B =>
    have h := ih (.sort Γ A)
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDSortSymm_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDSortSymmF
      (gtDeriv (gmD P Q F ds J (.sortSymm d))) := by
  cases J with
  | sortEq Γ A B =>
    have h := ih (.sortEq Γ B A)
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDSortTrans_run (M : Srt) (d1 d2 : Deriv) (ih1 : GuDIH P Q F ds d1)
    (ih2 : GuDIH P Q F ds d2) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (.fork (gtSrt M) (.fork (gtDeriv d1) (gtDeriv d2)))]
      guDSortTransF (gtDeriv (gmD P Q F ds J (.sortTrans M d1 d2))) := by
  cases J with
  | sortEq Γ A B =>
    have h1 := ih1 (.sortEq Γ A M)
    have h2 := ih2 (.sortEq Γ M B)
    have h3 := guSrt_run F M
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDSortCong_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDSortCongF
      (gtDeriv (gmD P Q F ds J (.sortCong d))) := by
  cases J with
  | sortEq Γ A B =>
    obtain ⟨S, σ⟩ := A
    obtain ⟨S', τ⟩ := B
    cases hS : P[S]? with
    | none =>
      have hn := guNthP_run P S _ hS
      simp only [gmD, hS]
      repeat gt_step
    | some D =>
      have hn := guNthP_run P S _ hS
      cases D with
      | sort Δ =>
        have h1 := ih (.argsEq Γ σ σ τ Δ)
        have h2 := guSortImg_run F S
        have h3 := guGetD_run S ds
        have h4 := guCongSrt_run (gmD P Q F ds (.argsEq Γ σ σ τ Δ) d) (gmSortImg F S)
          (ds.getD S default)
        simp only [gmD, hS]
        repeat gt_step
      | _ => simp only [gmD, hS]; repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDSortAx_run (k : Nat) (τ : List Tm) (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (.fork (Tree.num k) (.fork (gtTms τ) (gtDeriv d)))] guDSortAxF
      (gtDeriv (gmD P Q F ds J (.sortAx k τ d))) := by
  cases J with
  | sortEq Γ A B =>
    cases hk : P[k]? with
    | none =>
      have hn := guNthP_run P k _ hk
      simp only [gmD, hk]
      repeat gt_step
    | some D =>
      have hn := guNthP_run P k _ hk
      cases D with
      | sortAx Δ A' B' =>
        have h1 := ih (.args Γ τ τ Δ)
        have h2 := guTmL_run F τ
        have h3 := guCtx_run F Δ
        have h4 := guSrt_run F A'
        have h5 := guSrt_run F B'
        have h6 := guGetD_run k ds
        have h7 := guSubD_run Q (τ.map (gmTm F)) (gmD P Q F ds (.args Γ τ τ Δ) d)
          (ds.getD k default) (gmObl F k (.sortAx Δ A' B'))
        simp only [gmD, hk]
        repeat gt_step
      | _ => simp only [gmD, hk]; repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDArgsNil_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDArgsNilF
      (gtDeriv (gmD P Q F ds J (.argsNil d))) := by
  cases J with
  | args Γ σ ts Δ =>
    have h := ih (.ctx Γ)
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDArgsCons_run (d1 d2 : Deriv) (ih1 : GuDIH P Q F ds d1) (ih2 : GuDIH P Q F ds d2)
    (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (.fork (gtDeriv d1) (gtDeriv d2))] guDArgsConsF
      (gtDeriv (gmD P Q F ds J (.argsCons d1 d2))) := by
  cases J with
  | args Γ σ ts Δ =>
    cases ts with
    | nil => simp only [gmD]; repeat gt_step
    | cons t ts =>
      cases Δ with
      | nil => simp only [gmD]; repeat gt_step
      | cons A Δ =>
        have h1 := ih1 (.tm Γ t (A.subst σ))
        have h2 := ih2 (.args Γ σ ts Δ)
        have h3 := guSubstS_run σ A
        simp only [gmD]
        repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDArgsEqNil_run (d : Deriv) (ih : GuDIH P Q F ds d) (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (gtDeriv d)] guDArgsEqNilF
      (gtDeriv (gmD P Q F ds J (.argsEqNil d))) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    have h := ih (.ctx Γ)
    simp only [gmD]
    repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

theorem guDArgsEqCons_run (d1 d2 : Deriv) (ih1 : GuDIH P Q F ds d1) (ih2 : GuDIH P Q F ds d2)
    (J : Judgement) :
    Tree.Run guProg [guArgD P Q F ds J (.fork (gtDeriv d1) (gtDeriv d2))] guDArgsEqConsF
      (gtDeriv (gmD P Q F ds J (.argsEqCons d1 d2))) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    cases ss with
    | nil => simp only [gmD]; repeat gt_step
    | cons s ss =>
      cases ts with
      | nil => simp only [gmD]; repeat gt_step
      | cons t ts =>
        cases Δ with
        | nil => simp only [gmD]; repeat gt_step
        | cons A Δ =>
          have h1 := ih1 (.tmEq Γ s t (A.subst σ))
          have h2 := ih2 (.argsEq Γ σ ss ts Δ)
          have h3 := guSubstS_run σ A
          simp only [gmD]
          repeat gt_step
  | _ => simp only [gmD]; repeat gt_step

/-- **The translation of derivation trees, as a first-order function.** -/
theorem guD_run (d : Deriv) : GuDIH P Q F ds d := by
  induction d with
  | teleNil => intro J; repeat gt_step
  | teleCons dA dΔ ihA ihΔ =>
    intro J; have h := guDTeleCons_run P Q F ds dA dΔ ihA ihΔ J; repeat gt_step
  | sortSym d ih => intro J; have h := guDSortSym_run P Q F ds d ih J; repeat gt_step
  | var d ih => intro J; have h := guDVar_run P Q F ds d ih J; repeat gt_step
  | op d ih => intro J; have h := guDOp_run P Q F ds d ih J; repeat gt_step
  | conv A d1 d2 ih1 ih2 => intro J; have h := guDConv_run P Q F ds A d1 d2 ih1 ih2 J; repeat gt_step
  | refl d ih => intro J; have h := guDRefl_run P Q F ds d ih J; repeat gt_step
  | symm d ih => intro J; have h := guDSymm_run P Q F ds d ih J; repeat gt_step
  | trans m d1 d2 ih1 ih2 => intro J; have h := guDTrans_run P Q F ds m d1 d2 ih1 ih2 J; repeat gt_step
  | convEq A d1 d2 ih1 ih2 =>
    intro J; have h := guDConvEq_run P Q F ds A d1 d2 ih1 ih2 J; repeat gt_step
  | opCong d ih => intro J; have h := guDOpCong_run P Q F ds d ih J; repeat gt_step
  | ax k τ d ih => intro J; have h := guDAx_run P Q F ds k τ d ih J; repeat gt_step
  | sortRefl d ih => intro J; have h := guDSortRefl_run P Q F ds d ih J; repeat gt_step
  | sortSymm d ih => intro J; have h := guDSortSymm_run P Q F ds d ih J; repeat gt_step
  | sortTrans M d1 d2 ih1 ih2 =>
    intro J; have h := guDSortTrans_run P Q F ds M d1 d2 ih1 ih2 J; repeat gt_step
  | sortCong d ih => intro J; have h := guDSortCong_run P Q F ds d ih J; repeat gt_step
  | sortAx k τ d ih => intro J; have h := guDSortAx_run P Q F ds k τ d ih J; repeat gt_step
  | argsNil d ih => intro J; have h := guDArgsNil_run P Q F ds d ih J; repeat gt_step
  | argsCons d1 d2 ih1 ih2 =>
    intro J; have h := guDArgsCons_run P Q F ds d1 d2 ih1 ih2 J; repeat gt_step
  | argsEqNil d ih => intro J; have h := guDArgsEqNil_run P Q F ds d ih J; repeat gt_step
  | argsEqCons d1 d2 ih1 ih2 =>
    intro J; have h := guDArgsEqCons_run P Q F ds d1 d2 ih1 ih2 J; repeat gt_step

end

/-- **Exactness of the first-order translation of derivations.** -/
theorem guTrans_run_iff (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv)
    (r : Tree) :
    Tree.Run guProg [guEncD P Q F ds J d] guDF r ↔ r = gtDeriv (gmD P Q F ds J d) :=
  ⟨fun h => Tree.Run.det h (guD_run P Q F ds d J), fun h => h ▸ guD_run P Q F ds d J⟩

/-! ## The trees -/

/-- The compiled program: index `f` gives the closure of function `f` of `guProg`. -/
def guProgT : Tree := Tree.fxCompile guProg

/-- **The morphism checker as a runnable tree** (function 45, `guCheckF`). -/
def guCheckT : Tree := Tree.fxEntry guProg 45

/-- The regularity test as a runnable tree (function 47, `guRegF`). -/
def guRegT : Tree := Tree.fxEntry guProg 47

/-- **The translation of judgements as a runnable tree** (function 41, `guJF`). -/
def guJT : Tree := Tree.fxEntry guProg 41

/-- **The translation of derivations as a runnable tree** (function 75, `guDF`). -/
def guTransT : Tree := Tree.fxEntry guProg 75

theorem guProgT_check : Tree.Eval guProgT (Tree.num 45) guCheckT :=
  (Tree.fxCompile_exact guProg guProg_wf (f := 45) (body := guCheckF) rfl).1

theorem guProgT_trans : Tree.Eval guProgT (Tree.num 75) guTransT :=
  (Tree.fxCompile_exact guProg guProg_wf (f := 75) (body := guDF) rfl).1

theorem guCheckT_run (a r : Tree) : Tree.Run guProg [a] guCheckF r ↔ Tree.Eval guCheckT a r :=
  (Tree.fxCompile_exact guProg guProg_wf (f := 45) (body := guCheckF) rfl).2 a r

theorem guRegT_run (a r : Tree) : Tree.Run guProg [a] guRegF r ↔ Tree.Eval guRegT a r :=
  (Tree.fxCompile_exact guProg guProg_wf (f := 47) (body := guRegF) rfl).2 a r

theorem guJT_run (a r : Tree) : Tree.Run guProg [a] guJF r ↔ Tree.Eval guJT a r :=
  (Tree.fxCompile_exact guProg guProg_wf (f := 41) (body := guJF) rfl).2 a r

theorem guTransT_run (a r : Tree) : Tree.Run guProg [a] guDF r ↔ Tree.Eval guTransT a r :=
  (Tree.fxCompile_exact guProg guProg_wf (f := 75) (body := guDF) rfl).2 a r

/-- **The morphism-checker tree computes `gmCheck` exactly.** -/
theorem guCheckT_spec (P Q : Pres) (F : GmMorph) (ds : List Deriv) (r : Tree) :
    Tree.Eval guCheckT (guEncM P Q F ds) r ↔ r = gtBool (gmCheck P Q F ds) :=
  (guCheckT_run _ _).symm.trans (guCheck_run_iff P Q F ds r)

theorem guCheckT_tt {P Q : Pres} {F : GmMorph} {ds : List Deriv} :
    Tree.Eval guCheckT (guEncM P Q F ds) Tree.tt ↔ gmCheck P Q F ds = true := by
  rw [guCheckT_spec]
  cases gmCheck P Q F ds <;> simp [gtBool, Tree.tt]

theorem guCheckT_ff {P Q : Pres} {F : GmMorph} {ds : List Deriv} :
    Tree.Eval guCheckT (guEncM P Q F ds) Tree.ff ↔ gmCheck P Q F ds = false := by
  rw [guCheckT_spec]
  cases gmCheck P Q F ds <;> simp [gtBool, Tree.ff]

/-- **One runnable tree decides well-formedness of morphisms**, given the
obligation derivations: `F : P → Q` is well formed exactly when some
derivations make `guCheckT` accept. -/
theorem gmWF_iff_guCheckT {P Q : Pres} {F : GmMorph} :
    gmWF P Q F ↔ ∃ ds, Tree.Eval guCheckT (guEncM P Q F ds) Tree.tt :=
  gmWF_iff.trans ⟨fun ⟨ds, h⟩ => ⟨ds, guCheckT_tt.2 h⟩, fun ⟨ds, h⟩ => ⟨ds, guCheckT_tt.1 h⟩⟩

theorem guRegT_spec (P : Pres) (ds : List Deriv) (r : Tree) :
    Tree.Eval guRegT (guEncR P ds) r ↔ r = gtBool (gmRegular P ds) :=
  (guRegT_run _ _).symm.trans (guReg_run_iff P ds r)

theorem guRegT_tt {P : Pres} {ds : List Deriv} :
    Tree.Eval guRegT (guEncR P ds) Tree.tt ↔ gmRegular P ds = true := by
  rw [guRegT_spec]
  cases gmRegular P ds <;> simp [gtBool, Tree.tt]

/-- **The judgement tree computes `gmJ` exactly.** -/
theorem guJT_spec (F : GmMorph) (J : Judgement) (r : Tree) :
    Tree.Eval guJT (guEncJ F J) r ↔ r = gtJ (gmJ F J) :=
  (guJT_run _ _).symm.trans (guJ_run_iff F J r)

/-- **The translation tree computes `gmD` exactly.** -/
theorem guTransT_spec (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv)
    (r : Tree) :
    Tree.Eval guTransT (guEncD P Q F ds J d) r ↔ r = gtDeriv (gmD P Q F ds J d) :=
  (guTransT_run _ _).symm.trans (guTrans_run_iff P Q F ds J d r)

/-! ## Transport, computed by trees -/

/-- **Checking survives the update, with scoped presentations.** If the trees
accept the morphism and its regularity, and `gxCheckT` accepts `d` for `J` in
`P`, then `gxCheckT` accepts, in `Q`, what `guTransT` outputs for what `guJT`
outputs. -/
theorem gu_transport_scoped {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement} {d : Deriv}
    (hP : P.scoped = true) (hQ : Q.scoped = true)
    (hF : Tree.Eval guCheckT (guEncM P Q F ds) Tree.tt) (hR : Tree.Eval guRegT (guEncR P ds) Tree.tt)
    (hJ : gmArgsOK J) (hd : Tree.Eval gxCheckT (gtEnc P J d) Tree.tt) {j r : Tree}
    (hj : Tree.Eval guJT (guEncJ F J) j) (hr : Tree.Eval guTransT (guEncD P Q F ds J d) r) :
    Tree.Eval gxCheckT (.fork (gtPres Q) (.fork j r)) Tree.tt := by
  rw [guJT_spec] at hj
  rw [guTransT_spec] at hr
  subst hj hr
  exact gxCheckT_tt.2 (gmD_ok hP hQ (guCheckT_tt.1 hF) (guRegT_tt.1 hR) d (gxCheckT_tt.1 hd) hJ)

/-- **Checking survives the update, computed by trees** (assuming `gmArgsOK J`,
which holds automatically outside `args`/`argsEq` judgements). If the
presentation tree `gxPresT` accepts `P` and `Q`, the morphism tree `guCheckT`
accepts `F` with its obligations `ds`, the regularity tree `guRegT` accepts
`ds`, and the checker tree `gxCheckT` accepts `d` as a derivation of `J` in
`P`, then `gxCheckT` accepts the derivation output by `guTransT` for the
judgement output by `guJT`, in `Q`. -/
theorem gu_transport {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement} {d : Deriv}
    {dssP dssQ : List (List Deriv)}
    (hP : Tree.Eval gxPresT (gtEncPres P dssP) Tree.tt) (hQ : Tree.Eval gxPresT (gtEncPres Q dssQ) Tree.tt)
    (hF : Tree.Eval guCheckT (guEncM P Q F ds) Tree.tt) (hR : Tree.Eval guRegT (guEncR P ds) Tree.tt)
    (hJ : gmArgsOK J) (hd : Tree.Eval gxCheckT (gtEnc P J d) Tree.tt) {j r : Tree}
    (hj : Tree.Eval guJT (guEncJ F J) j) (hr : Tree.Eval guTransT (guEncD P Q F ds J d) r) :
    Tree.Eval gxCheckT (.fork (gtPres Q) (.fork j r)) Tree.tt :=
  gu_transport_scoped (Pres.scoped_of_WF (gxPresT_sound hP)) (Pres.scoped_of_WF (gxPresT_sound hQ))
    hF hR hJ hd hj hr

/-- The two translation trees halt on every code, and the checker accepts
what they output. -/
theorem gu_transport_total {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement} {d : Deriv}
    {dssP dssQ : List (List Deriv)}
    (hP : Tree.Eval gxPresT (gtEncPres P dssP) Tree.tt) (hQ : Tree.Eval gxPresT (gtEncPres Q dssQ) Tree.tt)
    (hF : Tree.Eval guCheckT (guEncM P Q F ds) Tree.tt) (hR : Tree.Eval guRegT (guEncR P ds) Tree.tt)
    (hJ : gmArgsOK J) (hd : Tree.Eval gxCheckT (gtEnc P J d) Tree.tt) :
    ∃ j r, Tree.Eval guJT (guEncJ F J) j ∧ Tree.Eval guTransT (guEncD P Q F ds J d) r ∧
      Tree.Eval gxCheckT (.fork (gtPres Q) (.fork j r)) Tree.tt :=
  have hj := (guJT_spec F J _).2 rfl
  have hr := (guTransT_spec P Q F ds J d _).2 rfl
  ⟨_, _, hj, hr, gu_transport hP hQ hF hR hJ hd hj hr⟩

/-! ## Examples, through the exactness theorems -/

/-- **Mon → Grp transports `Mon.unitMid`**: the morphism tree accepts the
inclusion of monoids into groups, and the checker accepts the output of the
translation tree. -/
theorem gu_incl_unitMid :
    Tree.Eval guCheckT (guEncM Mon.pres GmExamples.Grp.pres GmExamples.Grp.incl GmExamples.Grp.inclD)
      Tree.tt ∧
    ∀ j r, Tree.Eval guJT (guEncJ GmExamples.Grp.incl GmExamples.Grp.unitMidJ) j →
      Tree.Eval guTransT (guEncD Mon.pres GmExamples.Grp.pres GmExamples.Grp.incl
        GmExamples.Grp.inclD GmExamples.Grp.unitMidJ Mon.unitMid) r →
      Tree.Eval gxCheckT (.fork (gtPres GmExamples.Grp.pres) (.fork j r)) Tree.tt :=
  ⟨guCheckT_tt.2 GmExamples.Grp.incl_check, fun _ _ hj hr =>
    gu_transport_scoped (J := GmExamples.Grp.unitMidJ) (d := Mon.unitMid)
      Mon.pres_scoped GmExamples.Grp.pres_scoped
      (guCheckT_tt.2 GmExamples.Grp.incl_check) (guRegT_tt.2 GmExamples.Grp.incl_regular) trivial
      (gxCheckT_tt.2 Mon.unitMid_check) hj hr⟩

/-- **Cat → CwF transports `Cat.idId`** (`id ∘ (id ∘ f) = f` becomes the same
law for substitutions). -/
theorem gu_catCwF_idId :
    Tree.Eval guCheckT (guEncM Cat.pres CwF.pres GmExamples.CatCwF.F GmExamples.CatCwF.ds) Tree.tt ∧
    ∀ j r, Tree.Eval guJT (guEncJ GmExamples.CatCwF.F GmExamples.CatCwF.idIdJ) j →
      Tree.Eval guTransT (guEncD Cat.pres CwF.pres GmExamples.CatCwF.F GmExamples.CatCwF.ds
        GmExamples.CatCwF.idIdJ Cat.idId) r →
      Tree.Eval gxCheckT (.fork (gtPres CwF.pres) (.fork j r)) Tree.tt :=
  ⟨guCheckT_tt.2 GmExamples.CatCwF.check_ok, fun _ _ hj hr =>
    gu_transport_scoped (J := GmExamples.CatCwF.idIdJ) (d := Cat.idId)
      Cat.pres_scoped CwF.pres_scoped
      (guCheckT_tt.2 GmExamples.CatCwF.check_ok) (guRegT_tt.2 GmExamples.CatCwF.regular) trivial
      (gxCheckT_tt.2 Cat.idId_check) hj hr⟩

end Gat
end TreeCalculus

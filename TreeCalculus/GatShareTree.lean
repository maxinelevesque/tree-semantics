/-
# The shared-certificate checker as a tree

`GatShare` checks shared certificates (lists of lemmas, each a judgement with
the rule deriving it from earlier ones) with a Lean function `gshCheck`. Here
that checker is a first-order program of `Tree.FO`, compiled by `GatRun`'s
compiler into a closed tree `gscCheckT`, with an exact characterization and an
explicit bound on its cost in tree steps.

**Reusing the tree checker's rules.** The first-order checker `gtProg` of
`GatTree` has one handler per rule (functions 6 to 26), and each handler calls
function 5, the checker itself, on the premises of its rule with the
corresponding subderivations. The program `gscProg` keeps the helpers
(functions 0 to 4) and the 21 handlers unchanged and replaces function 5 by a
membership test (`gscMemF`): the "subderivation" a handler passes on is the
list `K` of judgements established so far, and function 5 answers whether the
premise is in `K`. So a handler, run on the goal `J` with `K` in every
subderivation slot, computes `gscChk P K J r`, which is `check` at one node
with every recursive call replaced by membership in `K`; and that is the step
`gshOK P K J r` of the certificate checker (`gscChk_eq`). A dispatcher
(`gscDispF`) builds the handler's payload from the rule's data and `K`, a loop
(`gscLoopF`) reads the certificate, appending each judgement to `K`, and
`gscCheckF` starts it from the empty list.

**Codes.** A rule is `△ (num tag) data` (`gscRule`), the tag being the
position of the rule in `Deriv` and the data the sort, term or axiom index and
substitution it records; an entry `(J, r)` is `△ (gtJ J) (gscRule r)`, a
certificate the fork-list of its entries (`gscCert`), and the input is
`gscEnc P c = △ (gtPres P) (gscCert c)`.

**Exactness.** For every presentation `P` and certificate `c`,

  `Eval gscCheckT (gscEnc P c) tt ↔ gshCheck P c = true`

(`gscCheckT_tt`); it answers `ff` otherwise (`gscCheckT_ff`), and so
derivability is acceptance of some certificate by this one tree
(`gsc_derivable_iff`).

**Cost.** Every run is built with a step bound (`gcRunLe` of `GatCostFO`):
membership in `K` costs at most 40 steps per node of the code of `K`
(`gscMem_cost`), a handler at most
`gscLoc P K J r = 600 + 40 (|J| + gcMaxDecl P + |r|) + 80 |K|`
(the handlers' own work is bounded exactly as in `GatCostFO`, sizes being
those of codes), and the loop adds the append. With `GatCostSim`'s bound of
437 tree steps per first-order step, the tree accepts or rejects within

  `437 · (N · (1300 + 40 · gcMaxDecl P + 160 · s) + 40) + 18`

steps, for `N` the number of entries and `s` the size of the code of the
certificate (`gscCheckT_upper`); since `N ≤ s`, this is quadratic in the size
of the certificate's code and linear in the largest declaration
(`gscCheckT_quadratic`). Budgeted provability for the tree, `gscProvT P k J`
(some certificate establishing `J` is accepted within `k` tree steps), is
sound and complete for derivability (`gscProvT_sound`, `gscProvT_complete`).

* `gscCallsLt`, **`gscLe_lift`**   runs of the helpers carry over from `gtProg`
* `gscEq_cost`, …, `gscNthC_cost`  the helpers of `GatCostFO`, in `gscProg`
* `gscMemF`, **`gscMem_cost`**, `gscMemK`   membership, at most `40 |K|` steps
* `gscChk`, `gscLoc`, `gscTeleNil_cost`, …, `gscArgsEqCons_cost`   one per rule
* `gscOKo`, **`gscChk_eq`**       **`gscChk P K J r = gshOK P K J r`**
* `gscRule`, `gscEntry`, `gscCert`, `gscKc`, `gscEnc`, `gscDispF`, `gscLoopF`, `gscCheckF`,
  `gscProg`, `gscProg_wf`, `gscProg_vars`
* `gscDisp_cost`, `gscLoopB`, **`gscLoop_cost`**, `gscCheck_cost`
* `gscCheckT`, `gscCheckT_cost`, **`gscCheckT_tt`**, `gscCheckT_ff`, `gscCheckT_total`
                                  **`Eval gscCheckT (gscEnc P c) tt ↔ gshCheck P c = true`**
* **`gsc_derivable_iff`**         `Derivable P J ↔ ∃ c, J ∈ gshJs c ∧ Eval gscCheckT (gscEnc P c) tt`
* `gscLoopB_le`, **`gscCheckT_upper`**, **`gscCheckT_quadratic`**
                                  **`∃ m, EvalC gscCheckT (gscEnc P c) (gtBool (gshCheck P c)) m ∧
                                  m ≤ 437 · (N · (1300 + 40 · gcMaxDecl P + 160 · s) + 40) + 18`**
* `gscProvT`, `gscProvT_mono`, **`gscProvT_sound`**, **`gscProvT_complete`**

Not proved here. Nothing is said about trees that are not codes of a
presentation and a certificate. The bound is an upper bound, with generous
constants, and is not compared with measurements (the tree is not run here).
The size `s` counts the code of the certificate, in which every entry writes
out its judgement in full; nothing here bounds `s` in terms of the number of
entries alone (for the monoid contexts it is done in `GatShareTreeMon`). The
lookup of a premise scans `K` from the start, so the bound is quadratic, not
linear; no index or hashing is modelled. The compiled tree is not optimized.
-/
import TreeCalculus.GatShare
import TreeCalculus.GatCostFO

namespace TreeCalculus
namespace Gat
open Examples

/-! ## Carrying runs of the helpers over to another program -/

/-- Every call in the expression is to a function below `n`. -/
def gscCallsLt (n : Nat) : Tree.FO → Bool
  | .var _ => true
  | .leaf => true
  | .stem e => gscCallsLt n e
  | .fork a b => gscCallsLt n a && gscCallsLt n b
  | .case e e0 e1 e2 => gscCallsLt n e && gscCallsLt n e0 && gscCallsLt n e1 && gscCallsLt n e2
  | .call f e => decide (f < n) && gscCallsLt n e

/-- **A run that only calls functions below `n`** is a run in every program
that agrees on those functions. -/
theorem gscLe_lift {P Q : List Tree.FO} {n : Nat} (hPQ : ∀ f, f < n → Q[f]? = P[f]?)
    (hP : ∀ f body, f < n → P[f]? = some body → gscCallsLt n body = true)
    {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat} (h : Tree.gcRunLe P env e r k) :
    gscCallsLt n e = true → Tree.gcRunLe Q env e r k := by
  induction h with
  | var hv => intro _; exact .var hv
  | leaf => intro _; exact .leaf
  | stem _ ih =>
    intro he
    simp only [gscCallsLt] at he
    exact .stem (ih he)
  | fork _ _ ih1 ih2 =>
    intro he
    simp only [gscCallsLt, Bool.and_eq_true] at he
    exact .fork (ih1 he.1) (ih2 he.2)
  | caseLeaf _ _ ih ih0 =>
    intro he
    simp only [gscCallsLt, Bool.and_eq_true] at he
    exact .caseLeaf (ih he.1.1.1) (ih0 he.1.1.2)
  | caseStem _ _ ih ih1 =>
    intro he
    simp only [gscCallsLt, Bool.and_eq_true] at he
    exact .caseStem (ih he.1.1.1) (ih1 he.1.2)
  | caseFork _ _ ih ih2 =>
    intro he
    simp only [gscCallsLt, Bool.and_eq_true] at he
    exact .caseFork (ih he.1.1.1) (ih2 he.2)
  | @call env f e a body r k k' _ hb _ ih ihb =>
    intro he
    simp only [gscCallsLt, Bool.and_eq_true, decide_eq_true_eq] at he
    exact .call (ih he.2) (by rw [hPQ f he.1]; exact hb) (ihb (hP f body he.1 hb))
  | weaken _ hk ih => intro he; exact .weaken (ih he) hk

/-! ## The program -/

/-- Function 5: membership. Argument `fork P (fork J K)`, with `K` a fork-list;
`tt` if `J` is an entry of `K`, else `ff`. -/
def gscMemF : Tree.FO :=
  (.case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 0 (.fork (.var 3) (.var 1)))
          (.call 5 (.fork (.var 5) (.fork (.var 3) (.var 0))))
          (.stem .leaf)
          .leaf))))

/-- Function 27: the dispatcher. Argument `fork P (fork J (fork (fork (num tag) data) K))`;
it calls the handler of rule `tag` (function `6 + tag` of `gtProg`) with
argument `fork P (fork J payload)`, where the payload is the rule's data with
`K` in the place of every subderivation. -/
def gscDispF : Tree.FO :=
  (.case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.var 1)
            (.call 6 (.fork (.var 7) (.fork (.var 5) (.var 2))))
            (.case (.var 0)
              (.call 7 (.fork (.var 8) (.fork (.var 6) (.fork (.var 3) (.var 3)))))
              (.case (.var 0)
                (.call 8 (.fork (.var 9) (.fork (.var 7) (.var 4))))
                (.case (.var 0)
                  (.call 9 (.fork (.var 10) (.fork (.var 8) (.var 5))))
                  (.case (.var 0)
                    (.call 10 (.fork (.var 11) (.fork (.var 9) (.var 6))))
                    (.case (.var 0)
                      (.call 11 (.fork (.var 12) (.fork (.var 10) (.fork (.var 5) (.fork (.var 7) (.var 7))))))
                      (.case (.var 0)
                        (.call 12 (.fork (.var 13) (.fork (.var 11) (.var 8))))
                        (.case (.var 0)
                          (.call 13 (.fork (.var 14) (.fork (.var 12) (.var 9))))
                          (.case (.var 0)
                            (.call 14 (.fork (.var 15) (.fork (.var 13) (.fork (.var 8) (.fork (.var 10) (.var 10))))))
                            (.case (.var 0)
                              (.call 15 (.fork (.var 16) (.fork (.var 14) (.fork (.var 9) (.fork (.var 11) (.var 11))))))
                              (.case (.var 0)
                                (.call 16 (.fork (.var 17) (.fork (.var 15) (.var 12))))
                                (.case (.var 0)
                                  (.call 17 (.fork (.var 18) (.fork (.var 16) (.case (.var 11) .leaf .leaf (.fork (.var 1) (.fork (.var 0) (.var 15)))))))
                                  (.case (.var 0)
                                    (.call 18 (.fork (.var 19) (.fork (.var 17) (.var 14))))
                                    (.case (.var 0)
                                      (.call 19 (.fork (.var 20) (.fork (.var 18) (.var 15))))
                                      (.case (.var 0)
                                        (.call 20 (.fork (.var 21) (.fork (.var 19) (.fork (.var 14) (.fork (.var 16) (.var 16))))))
                                        (.case (.var 0)
                                          (.call 21 (.fork (.var 22) (.fork (.var 20) (.var 17))))
                                          (.case (.var 0)
                                            (.call 22 (.fork (.var 23) (.fork (.var 21) (.case (.var 16) .leaf .leaf (.fork (.var 1) (.fork (.var 0) (.var 20)))))))
                                            (.case (.var 0)
                                              (.call 23 (.fork (.var 24) (.fork (.var 22) (.var 19))))
                                              (.case (.var 0)
                                                (.call 24 (.fork (.var 25) (.fork (.var 23) (.fork (.var 20) (.var 20)))))
                                                (.case (.var 0)
                                                  (.call 25 (.fork (.var 26) (.fork (.var 24) (.var 21))))
                                                  (.case (.var 0)
                                                    (.call 26 (.fork (.var 27) (.fork (.var 25) (.fork (.var 22) (.var 22)))))
                                                    .leaf
                                                    .leaf)
                                                  .leaf)
                                                .leaf)
                                              .leaf)
                                            .leaf)
                                          .leaf)
                                        .leaf)
                                      .leaf)
                                    .leaf)
                                  .leaf)
                                .leaf)
                              .leaf)
                            .leaf)
                          .leaf)
                        .leaf)
                      .leaf)
                    .leaf)
                  .leaf)
                .leaf)
              .leaf)
            .leaf)))))

/-- Function 28: the loop. Argument `fork P (fork K c)`: for each entry
`fork J r` of `c` in turn, the dispatcher must accept, and `J` is appended to
`K`. -/
def gscLoopF : Tree.FO :=
  (.case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) (.stem .leaf) .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.call 27 (.fork (.var 7) (.fork (.var 1) (.fork (.var 0) (.var 5)))))
            .leaf
            (.call 28 (.fork (.var 8)
              (.fork (.call 2 (.fork (.var 6) (.fork (.var 2) .leaf))) (.var 3))))
            .leaf)))))

/-- Function 29: the checker. Argument `fork P c`; the loop from the empty list. -/
def gscCheckF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.call 28 (.fork (.var 1) (.fork .leaf (.var 0)))))

/-- **The program**: the helpers and rule handlers of `gtProg` (functions 0 to 4
and 6 to 26, unchanged), membership as function 5, then the dispatcher, the
loop and the checker. -/
def gscProg : List Tree.FO :=
  [gtEqF,
   gtNthF,
   gtAppF,
   gtSubstF,
   gtSubstLF,
   gscMemF,
   gtTeleNilF,
   gtTeleConsF,
   gtSortSymF,
   gtVarF,
   gtOpF,
   gtConvF,
   gtReflF,
   gtSymmF,
   gtTransF,
   gtConvEqF,
   gtOpCongF,
   gtAxF,
   gtSortReflF,
   gtSortSymmF,
   gtSortTransF,
   gtSortCongF,
   gtSortAxF,
   gtArgsNilF,
   gtArgsConsF,
   gtArgsEqNilF,
   gtArgsEqConsF,
   gscDispF,
   gscLoopF,
   gscCheckF]

theorem gscProg_wf : Tree.WFP gscProg := by
  intro f body h
  have hall : gscProg.all (fun b => gtWfeB gscProg.length b 1) = true := by decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall body (List.mem_of_getElem? h))

/-- Every variable index in `gscProg` is at most 30. -/
theorem gscProg_vars : ∀ (f : Nat) (body : Tree.FO), gscProg[f]? = some body →
    Tree.gcVarsLe 30 body = true := by
  intro f body h
  have hall : gscProg.all (Tree.gcVarsLe 30) = true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

theorem gscProg_agree : ∀ f, f < 5 → gscProg[f]? = gtProg[f]? := by
  intro f hf
  rcases f with _ | _ | _ | _ | _ | f
  all_goals first | omega | rfl

theorem gscProg_calls : ∀ f body, f < 5 → gtProg[f]? = some body → gscCallsLt 5 body = true := by
  intro f body hf h
  rcases f with _ | _ | _ | _ | _ | f
  · have h' : some gtEqF = some body := h
    cases h'; rfl
  · have h' : some gtNthF = some body := h
    cases h'; rfl
  · have h' : some gtAppF = some body := h
    cases h'; rfl
  · have h' : some gtSubstF = some body := h
    cases h'; rfl
  · have h' : some gtSubstLF = some body := h
    cases h'; rfl
  · omega

/-- A run of a helper of `gtProg` is a run in `gscProg`. -/
theorem gscLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gtProg env e r k) (he : gscCallsLt 5 e = true) :
    Tree.gcRunLe gscProg env e r k :=
  gscLe_lift gscProg_agree gscProg_calls h he

/-! ## The helpers, with their costs -/

theorem gscEq_cost (a b : Tree) :
    Tree.gcRunLe gscProg [.fork a b] gtEqF (gtBool (decide (a = b))) (40 * Tree.gcSz b) :=
  gscLift (gcEq_cost a b) rfl

theorem gscNth_cost {α : Type} (f : α → Tree) (l : List α) (k : Nat) (o : Option α)
    (h : l[k]? = o) :
    Tree.gcRunLe gscProg [.fork (Tree.num k) (Tree.encEnv (l.map f))] gtNthF (gtOpt f o)
      (40 * Tree.gcSz (Tree.num k)) :=
  gscLift (gcNth_cost f l k o h) rfl

theorem gscApp_cost {α : Type} (f : α → Tree) (l1 l2 : List α) :
    Tree.gcRunLe gscProg [.fork (Tree.encEnv (l1.map f)) (Tree.encEnv (l2.map f))] gtAppF
      (Tree.encEnv ((l1 ++ l2).map f)) (40 * Tree.gcSz (Tree.encEnv (l1.map f))) :=
  gscLift (gcApp_cost f l1 l2) rfl

theorem gscSubst_cost (σ : List Tm) (t : Tm) :
    Tree.gcRunLe gscProg [.fork (gtTms σ) (gtTm t)] gtSubstF (gtTm (t.subst σ))
      (40 * Tree.gcSz (gtTm t)) :=
  gscLift (gcSubst_cost σ t) rfl

theorem gscSubstS_cost (σ : List Tm) (A : Srt) :
    Tree.gcRunLe gscProg [.fork (gtTms σ) (gtSrt A)] gtSubstF (gtSrt (A.subst σ))
      (40 * Tree.gcSz (gtSrt A)) :=
  gscLift (gcSubstS_cost σ A) rfl

theorem gscEqTm_cost (a b : Tm) :
    Tree.gcRunLe gscProg [.fork (gtTm a) (gtTm b)] gtEqF (gtBool (a.beq b))
      (40 * Tree.gcSz (gtTm b)) :=
  gscLift (gcEqTm_cost a b) rfl

theorem gscEqSrt_cost (A B : Srt) :
    Tree.gcRunLe gscProg [.fork (gtSrt A) (gtSrt B)] gtEqF (gtBool (A.beq B))
      (40 * Tree.gcSz (gtSrt B)) :=
  gscLift (gcEqSrt_cost A B) rfl

theorem gscEqNat_cost (m n : Nat) :
    Tree.gcRunLe gscProg [.fork (Tree.num m) (Tree.num n)] gtEqF (gtBool (m == n))
      (40 * Tree.gcSz (Tree.num n)) :=
  gscLift (gcEqNat_cost m n) rfl

theorem gscNthP_cost (P : Pres) (k : Nat) (o : Option Decl) (h : P[k]? = o) :
    Tree.gcRunLe gscProg [.fork (Tree.num k) (gtPres P)] gtNthF (gtOpt gtDecl o)
      (40 * Tree.gcSz (Tree.num k)) :=
  gscLift (gcNthP_cost P k o h) rfl

theorem gscNthC_cost (Γ : Ctx) (i : Nat) (o : Option Srt) (h : Γ[i]? = o) :
    Tree.gcRunLe gscProg [.fork (Tree.num i) (gtCtx Γ)] gtNthF (gtOpt gtSrt o)
      (40 * Tree.gcSz (Tree.num i)) :=
  gscLift (gcNthC_cost Γ i o h) rfl

/-! ## Codes, the one-step check, and the local bound -/

/-- The judgements established so far, as a fork-list of codes. -/
def gscKc (K : List Judgement) : Tree := Tree.encEnv (K.map gtJ)

/-- **A rule as a tree**, `△ (num tag) data`: the tag is the position of the
rule in `Deriv` (as in `gtDeriv`), the data what the rule records besides its
subderivations. -/
def gscRule : GshRule → Tree
  | .teleNil => .fork (Tree.num 0) .leaf
  | .teleCons => .fork (Tree.num 1) .leaf
  | .sortSym => .fork (Tree.num 2) .leaf
  | .var => .fork (Tree.num 3) .leaf
  | .op => .fork (Tree.num 4) .leaf
  | .conv A => .fork (Tree.num 5) (gtSrt A)
  | .refl => .fork (Tree.num 6) .leaf
  | .symm => .fork (Tree.num 7) .leaf
  | .trans u => .fork (Tree.num 8) (gtTm u)
  | .convEq A => .fork (Tree.num 9) (gtSrt A)
  | .opCong => .fork (Tree.num 10) .leaf
  | .ax k σ => .fork (Tree.num 11) (.fork (Tree.num k) (gtTms σ))
  | .sortRefl => .fork (Tree.num 12) .leaf
  | .sortSymm => .fork (Tree.num 13) .leaf
  | .sortTrans B => .fork (Tree.num 14) (gtSrt B)
  | .sortCong => .fork (Tree.num 15) .leaf
  | .sortAx k σ => .fork (Tree.num 16) (.fork (Tree.num k) (gtTms σ))
  | .argsNil => .fork (Tree.num 17) .leaf
  | .argsCons => .fork (Tree.num 18) .leaf
  | .argsEqNil => .fork (Tree.num 19) .leaf
  | .argsEqCons => .fork (Tree.num 20) .leaf

/-- An entry of a certificate as a tree. -/
def gscEntry : Judgement × GshRule → Tree
  | (J, r) => .fork (gtJ J) (gscRule r)

/-- **A certificate as a tree**: the fork-list of its entries. -/
def gscCert (c : GshCert) : Tree := Tree.encEnv (c.map gscEntry)

/-- **The input of the shared checker**: a presentation and a certificate. -/
def gscEnc (P : Pres) (c : GshCert) : Tree := .fork (gtPres P) (gscCert c)

/-- **One node of `check`, with every recursive call replaced by membership in
`K`**: what a rule handler of `gtProg` computes when function 5 is membership. -/
def gscChk (P : Pres) (K : List Judgement) (J : Judgement) : GshRule → Bool
  | .teleNil => match J with
    | .tele _ [] => true
    | _ => false
  | .teleCons => match J with
    | .tele Γ (A :: Δ) => gshMem (.sort Γ A) K && gshMem (.tele (Γ ++ [A]) Δ) K
    | _ => false
  | .sortSym => match J with
    | .sort Γ ⟨S, σ⟩ => match P[S]? with
      | some (.sort Δ) => gshMem (.args Γ σ σ Δ) K
      | _ => false
    | _ => false
  | .var => match J with
    | .tm Γ (.var i) A =>
      (match Γ[i]? with
        | some B => B.beq A
        | none => false) && gshMem (.ctx Γ) K
    | _ => false
  | .op => match J with
    | .tm Γ (.op f σ) A => match P[f]? with
      | some (.op Δ B) => (B.subst σ).beq A && gshMem (.args Γ σ σ Δ) K
      | _ => false
    | _ => false
  | .conv A => match J with
    | .tm Γ t B => gshMem (.tm Γ t A) K && gshMem (.sortEq Γ A B) K
    | _ => false
  | .refl => match J with
    | .tmEq Γ t u A => t.beq u && gshMem (.tm Γ t A) K
    | _ => false
  | .symm => match J with
    | .tmEq Γ t u A => gshMem (.tmEq Γ u t A) K
    | _ => false
  | .trans u => match J with
    | .tmEq Γ t v A => gshMem (.tmEq Γ t u A) K && gshMem (.tmEq Γ u v A) K
    | _ => false
  | .convEq A => match J with
    | .tmEq Γ t u B => gshMem (.tmEq Γ t u A) K && gshMem (.sortEq Γ A B) K
    | _ => false
  | .opCong => match J with
    | .tmEq Γ (.op f σ) (.op g τ) A => f == g && match P[f]? with
      | some (.op Δ B) => (B.subst σ).beq A && gshMem (.argsEq Γ σ σ τ Δ) K
      | _ => false
    | _ => false
  | .ax k σ => match J with
    | .tmEq Γ t u A => match P[k]? with
      | some (.ax Δ l r B) => (l.subst σ).beq t && (r.subst σ).beq u && (B.subst σ).beq A &&
          gshMem (.args Γ σ σ Δ) K
      | _ => false
    | _ => false
  | .sortRefl => match J with
    | .sortEq Γ A B => A.beq B && gshMem (.sort Γ A) K
    | _ => false
  | .sortSymm => match J with
    | .sortEq Γ A B => gshMem (.sortEq Γ B A) K
    | _ => false
  | .sortTrans B => match J with
    | .sortEq Γ A C => gshMem (.sortEq Γ A B) K && gshMem (.sortEq Γ B C) K
    | _ => false
  | .sortCong => match J with
    | .sortEq Γ ⟨S, σ⟩ ⟨S', τ⟩ => S == S' && match P[S]? with
      | some (.sort Δ) => gshMem (.argsEq Γ σ σ τ Δ) K
      | _ => false
    | _ => false
  | .sortAx k σ => match J with
    | .sortEq Γ A B => match P[k]? with
      | some (.sortAx Δ A' B') => (A'.subst σ).beq A && (B'.subst σ).beq B &&
          gshMem (.args Γ σ σ Δ) K
      | _ => false
    | _ => false
  | .argsNil => match J with
    | .args Γ _ [] [] => gshMem (.ctx Γ) K
    | _ => false
  | .argsCons => match J with
    | .args Γ σ (t :: ts) (A :: Δ) => gshMem (.tm Γ t (A.subst σ)) K && gshMem (.args Γ σ ts Δ) K
    | _ => false
  | .argsEqNil => match J with
    | .argsEq Γ _ [] [] [] => gshMem (.ctx Γ) K
    | _ => false
  | .argsEqCons => match J with
    | .argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ) =>
      gshMem (.tmEq Γ s t (A.subst σ)) K && gshMem (.argsEq Γ σ ss ts Δ) K
    | _ => false

/-- **The local bound of one entry**: 600 steps, 40 per node of the codes of
the judgement, of the largest declaration and of the rule, and 80 per node of
the code of `K` (at most two lookups). -/
def gscLoc (P : Pres) (K : List Judgement) (J : Judgement) (r : GshRule) : Nat :=
  600 + 40 * (Tree.gcSz (gtJ J) + gcMaxDecl P + Tree.gcSz (gscRule r)) + 80 * Tree.gcSz (gscKc K)

/-- Arithmetic closing a step bound of this module. -/
syntax "gsc_arith" : tactic
macro_rules
  | `(tactic| gsc_arith) => `(tactic| first
    | omega
    | ((simp only [gscLoc, gscRule, gtJ, gtSrt, gtCtx, gtTm, gtTms, gtDecl, Tree.gcSz,
        Tree.gcSz_num, List.map_cons, List.map_nil, Tree.encEnv] at *) <;> omega))

/-- Build a run with `gc_step`, then check its step count. -/
syntax "gsc_run" : tactic
macro_rules
  | `(tactic| gsc_run) => `(tactic| exact Tree.gcRunLe.weaken (by repeat gc_step) (by gsc_arith))

/-! ## Membership -/

/-- **Membership costs at most 40 steps per node of the list.** -/
theorem gscMem_cost (Pc a : Tree) : ∀ l : List Tree,
    Tree.gcRunLe gscProg [.fork Pc (.fork a (Tree.encEnv l))] gscMemF
      (gtBool (l.any fun x => decide (a = x))) (40 * Tree.gcSz (Tree.encEnv l))
  | [] => by gsc_run
  | x :: l => by
    have ih := gscMem_cost Pc a l
    have he := gscEq_cost a x
    rw [List.any_cons]
    cases hx : decide (a = x)
    · rw [hx] at he
      simp only [Bool.false_or]
      gsc_run
    · rw [hx] at he
      simp only [Bool.true_or]
      gsc_run

theorem gscAnyJ (J : Judgement) : ∀ K : List Judgement,
    (K.map gtJ).any (fun x => decide (gtJ J = x)) = gshMem J K
  | [] => rfl
  | y :: K => by
    have e1 : decide (gtJ J = gtJ y) = gshJEq J y := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, gshJEq_iff]
      exact gtJ_eq
    show (decide (gtJ J = gtJ y) || (K.map gtJ).any fun x => decide (gtJ J = x)) =
      (gshJEq J y || gshMem J K)
    rw [e1, gscAnyJ J K]

/-- Membership of a judgement in the list of established judgements. -/
theorem gscMemK (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [.fork (gtPres P) (.fork (gtJ J) (gscKc K))] gscMemF
      (gtBool (gshMem J K)) (40 * Tree.gcSz (gscKc K)) := by
  have h := gscMem_cost (gtPres P) (gtJ J) (K.map gtJ)
  rw [gscAnyJ] at h
  exact h

/-! ## The rules, with `K` in place of the subderivations -/

theorem gscTeleNil_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtTeleNilF (gtBool (gscChk P K J .teleNil))
      (gscLoc P K J .teleNil) := by
  cases J with
  | tele Γ Δ => cases Δ <;> (simp only [gscChk]; gsc_run)
  | _ => simp only [gscChk]; gsc_run

theorem gscTeleCons_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (.fork (gscKc K) (gscKc K))] gtTeleConsF
      (gtBool (gscChk P K J .teleCons)) (gscLoc P K J .teleCons) := by
  cases J with
  | tele Γ Δ =>
    cases Δ with
    | nil => simp only [gscChk]; gsc_run
    | cons A Δ =>
      have h1 := gscMemK P K (.sort Γ A)
      have h2 := gscMemK P K (.tele (Γ ++ [A]) Δ)
      have h3 := gscApp_cost gtSrt Γ [A]
      simp only [gscChk]
      gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscSortSym_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtSortSymF (gtBool (gscChk P K J .sortSym))
      (gscLoc P K J .sortSym) := by
  cases J with
  | sort Γ A =>
    obtain ⟨S, σ⟩ := A
    cases hS : P[S]? with
    | none =>
      have hn := gscNthP_cost P S _ hS
      simp only [gscChk, hS]
      gsc_run
    | some D =>
      have hn := gscNthP_cost P S _ hS
      cases D with
      | sort Δ =>
        have h := gscMemK P K (.args Γ σ σ Δ)
        simp only [gscChk, hS]
        gsc_run
      | _ => simp only [gscChk, hS]; gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscVar_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtVarF (gtBool (gscChk P K J .var))
      (gscLoc P K J .var) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | var i =>
      have h := gscMemK P K (.ctx Γ)
      cases hi : Γ[i]? with
      | none =>
        have hn := gscNthC_cost Γ i _ hi
        simp only [gscChk, hi]
        gsc_run
      | some B =>
        have hn := gscNthC_cost Γ i _ hi
        have he := gscEqSrt_cost B A
        simp only [gscChk, hi]
        gsc_run
    | op f σ => simp only [gscChk]; gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscOp_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtOpF (gtBool (gscChk P K J .op))
      (gscLoc P K J .op) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | op f σ =>
      cases hf : P[f]? with
      | none =>
        have hn := gscNthP_cost P f _ hf
        simp only [gscChk, hf]
        gsc_run
      | some D =>
        have hn := gscNthP_cost P f _ hf
        cases D with
        | op Δ B =>
          have hD := gcDecl_le hf
          have h1 := gscEqSrt_cost (B.subst σ) A
          have h2 := gscSubstS_cost σ B
          have h3 := gscMemK P K (.args Γ σ σ Δ)
          simp only [gscChk, hf]
          gsc_run
        | _ => simp only [gscChk, hf]; gsc_run
    | var i => simp only [gscChk]; gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscConv_cost (P : Pres) (K : List Judgement) (A : Srt) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (.fork (gtSrt A) (.fork (gscKc K) (gscKc K)))] gtConvF
      (gtBool (gscChk P K J (.conv A))) (gscLoc P K J (.conv A)) := by
  cases J with
  | tm Γ t B =>
    have h1 := gscMemK P K (.tm Γ t A)
    have h2 := gscMemK P K (.sortEq Γ A B)
    simp only [gscChk]
    gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscRefl_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtReflF (gtBool (gscChk P K J .refl))
      (gscLoc P K J .refl) := by
  cases J with
  | tmEq Γ t u A =>
    have h1 := gscEqTm_cost t u
    have h2 := gscMemK P K (.tm Γ t A)
    simp only [gscChk]
    gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscSymm_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtSymmF (gtBool (gscChk P K J .symm))
      (gscLoc P K J .symm) := by
  cases J with
  | tmEq Γ t u A =>
    have h := gscMemK P K (.tmEq Γ u t A)
    simp only [gscChk]
    gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscTrans_cost (P : Pres) (K : List Judgement) (u : Tm) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (.fork (gtTm u) (.fork (gscKc K) (gscKc K)))] gtTransF
      (gtBool (gscChk P K J (.trans u))) (gscLoc P K J (.trans u)) := by
  cases J with
  | tmEq Γ t v A =>
    have h1 := gscMemK P K (.tmEq Γ t u A)
    have h2 := gscMemK P K (.tmEq Γ u v A)
    simp only [gscChk]
    gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscConvEq_cost (P : Pres) (K : List Judgement) (A : Srt) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (.fork (gtSrt A) (.fork (gscKc K) (gscKc K)))] gtConvEqF
      (gtBool (gscChk P K J (.convEq A))) (gscLoc P K J (.convEq A)) := by
  cases J with
  | tmEq Γ t u B =>
    have h1 := gscMemK P K (.tmEq Γ t u A)
    have h2 := gscMemK P K (.sortEq Γ A B)
    simp only [gscChk]
    gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscOpCong_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtOpCongF (gtBool (gscChk P K J .opCong))
      (gscLoc P K J .opCong) := by
  cases J with
  | tmEq Γ t u A =>
    cases t with
    | op f σ =>
      cases u with
      | op g τ =>
        have he := gscEqNat_cost f g
        cases hf : P[f]? with
        | none =>
          have hn := gscNthP_cost P f _ hf
          simp only [gscChk, hf]
          gsc_run
        | some D =>
          have hn := gscNthP_cost P f _ hf
          cases D with
          | op Δ B =>
            have hD := gcDecl_le hf
            have h1 := gscEqSrt_cost (B.subst σ) A
            have h2 := gscSubstS_cost σ B
            have h3 := gscMemK P K (.argsEq Γ σ σ τ Δ)
            simp only [gscChk, hf]
            gsc_run
          | _ => simp only [gscChk, hf]; gsc_run
      | var j => simp only [gscChk]; gsc_run
    | var i => cases u <;> (simp only [gscChk]; gsc_run)
  | _ => simp only [gscChk]; gsc_run

theorem gscAx_cost (P : Pres) (K : List Judgement) (k : Nat) (σ : List Tm) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gscKc K)))] gtAxF
      (gtBool (gscChk P K J (.ax k σ))) (gscLoc P K J (.ax k σ)) := by
  cases J with
  | tmEq Γ t u A =>
    cases hk : P[k]? with
    | none =>
      have hn := gscNthP_cost P k _ hk
      simp only [gscChk, hk]
      gsc_run
    | some D =>
      have hn := gscNthP_cost P k _ hk
      cases D with
      | ax Δ l r B =>
        have hD := gcDecl_le hk
        have h1 := gscEqTm_cost (l.subst σ) t
        have h2 := gscEqTm_cost (r.subst σ) u
        have h3 := gscEqSrt_cost (B.subst σ) A
        have h4 := gscSubst_cost σ l
        have h5 := gscSubst_cost σ r
        have h6 := gscSubstS_cost σ B
        have h7 := gscMemK P K (.args Γ σ σ Δ)
        simp only [gscChk, hk]
        gsc_run
      | _ => simp only [gscChk, hk]; gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscSortRefl_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtSortReflF (gtBool (gscChk P K J .sortRefl))
      (gscLoc P K J .sortRefl) := by
  cases J with
  | sortEq Γ A B =>
    have h1 := gscEqSrt_cost A B
    have h2 := gscMemK P K (.sort Γ A)
    simp only [gscChk]
    gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscSortSymm_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtSortSymmF (gtBool (gscChk P K J .sortSymm))
      (gscLoc P K J .sortSymm) := by
  cases J with
  | sortEq Γ A B =>
    have h := gscMemK P K (.sortEq Γ B A)
    simp only [gscChk]
    gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscSortTrans_cost (P : Pres) (K : List Judgement) (B : Srt) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (.fork (gtSrt B) (.fork (gscKc K) (gscKc K)))] gtSortTransF
      (gtBool (gscChk P K J (.sortTrans B))) (gscLoc P K J (.sortTrans B)) := by
  cases J with
  | sortEq Γ A C =>
    have h1 := gscMemK P K (.sortEq Γ A B)
    have h2 := gscMemK P K (.sortEq Γ B C)
    simp only [gscChk]
    gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscSortCong_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtSortCongF (gtBool (gscChk P K J .sortCong))
      (gscLoc P K J .sortCong) := by
  cases J with
  | sortEq Γ A B =>
    obtain ⟨S, σ⟩ := A
    obtain ⟨S', τ⟩ := B
    have he := gscEqNat_cost S S'
    cases hS : P[S]? with
    | none =>
      have hn := gscNthP_cost P S _ hS
      simp only [gscChk, hS]
      gsc_run
    | some D =>
      have hn := gscNthP_cost P S _ hS
      cases D with
      | sort Δ =>
        have h := gscMemK P K (.argsEq Γ σ σ τ Δ)
        simp only [gscChk, hS]
        gsc_run
      | _ => simp only [gscChk, hS]; gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscSortAx_cost (P : Pres) (K : List Judgement) (k : Nat) (σ : List Tm) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gscKc K)))] gtSortAxF
      (gtBool (gscChk P K J (.sortAx k σ))) (gscLoc P K J (.sortAx k σ)) := by
  cases J with
  | sortEq Γ A B =>
    cases hk : P[k]? with
    | none =>
      have hn := gscNthP_cost P k _ hk
      simp only [gscChk, hk]
      gsc_run
    | some D =>
      have hn := gscNthP_cost P k _ hk
      cases D with
      | sortAx Δ A' B' =>
        have hD := gcDecl_le hk
        have h1 := gscEqSrt_cost (A'.subst σ) A
        have h2 := gscEqSrt_cost (B'.subst σ) B
        have h3 := gscSubstS_cost σ A'
        have h4 := gscSubstS_cost σ B'
        have h5 := gscMemK P K (.args Γ σ σ Δ)
        simp only [gscChk, hk]
        gsc_run
      | _ => simp only [gscChk, hk]; gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscArgsNil_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtArgsNilF (gtBool (gscChk P K J .argsNil))
      (gscLoc P K J .argsNil) := by
  cases J with
  | args Γ σ ts Δ =>
    have h := gscMemK P K (.ctx Γ)
    cases ts <;> cases Δ <;> (simp only [gscChk]; gsc_run)
  | _ => simp only [gscChk]; gsc_run

theorem gscArgsCons_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (.fork (gscKc K) (gscKc K))] gtArgsConsF
      (gtBool (gscChk P K J .argsCons)) (gscLoc P K J .argsCons) := by
  cases J with
  | args Γ σ ts Δ =>
    cases ts with
    | nil => simp only [gscChk]; gsc_run
    | cons t ts =>
      cases Δ with
      | nil => simp only [gscChk]; gsc_run
      | cons A Δ =>
        have h1 := gscMemK P K (.tm Γ t (A.subst σ))
        have h2 := gscMemK P K (.args Γ σ ts Δ)
        have h3 := gscSubstS_cost σ A
        simp only [gscChk]
        gsc_run
  | _ => simp only [gscChk]; gsc_run

theorem gscArgsEqNil_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (gscKc K)] gtArgsEqNilF (gtBool (gscChk P K J .argsEqNil))
      (gscLoc P K J .argsEqNil) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    have h := gscMemK P K (.ctx Γ)
    cases ss <;> cases ts <;> cases Δ <;> (simp only [gscChk]; gsc_run)
  | _ => simp only [gscChk]; gsc_run

theorem gscArgsEqCons_cost (P : Pres) (K : List Judgement) (J : Judgement) :
    Tree.gcRunLe gscProg [gtArg P J (.fork (gscKc K) (gscKc K))] gtArgsEqConsF
      (gtBool (gscChk P K J .argsEqCons)) (gscLoc P K J .argsEqCons) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    cases ss with
    | nil => cases ts <;> cases Δ <;> (simp only [gscChk]; gsc_run)
    | cons s ss =>
      cases ts with
      | nil => cases Δ <;> (simp only [gscChk]; gsc_run)
      | cons t ts =>
        cases Δ with
        | nil => simp only [gscChk]; gsc_run
        | cons A Δ =>
          have h1 := gscMemK P K (.tmEq Γ s t (A.subst σ))
          have h2 := gscMemK P K (.argsEq Γ σ ss ts Δ)
          have h3 := gscSubstS_cost σ A
          simp only [gscChk]
          gsc_run
  | _ => simp only [gscChk]; gsc_run

/-! ## The handlers compute one step of the certificate checker -/

/-- `gshOK`, as a function of the premises. -/
def gscOKo (K : List Judgement) : Option (List Judgement) → Bool
  | some ps => ps.all fun p => gshMem p K
  | none => false

theorem gscOK_def (P : Pres) (K : List Judgement) (J : Judgement) (r : GshRule) :
    gshOK P K J r = gscOKo K (gshPrems P r J) := by
  unfold gshOK
  cases gshPrems P r J <;> rfl

theorem gscOKo_some (K ps : List Judgement) : gscOKo K (some ps) = ps.all fun p => gshMem p K :=
  rfl

theorem gscOKo_none (K : List Judgement) : gscOKo K none = false := rfl

theorem gscOKo_ite (K : List Judgement) (c : Bool) (ps : List Judgement) :
    gscOKo K (if c then some ps else none) = (c && ps.all fun p => gshMem p K) := by
  cases c <;> rfl

/-- Unfold both sides of `gscChk_eq`. -/
syntax "gsc_eq" : tactic
macro_rules
  | `(tactic| gsc_eq) => `(tactic| simp only [gscChk, gshPrems, gscOKo_some, gscOKo_none,
      gscOKo_ite, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc, Bool.false_and,
      Bool.and_false])

/-- The same, with a lookup. -/
syntax "gsc_eqh " ident : tactic
macro_rules
  | `(tactic| gsc_eqh $h:ident) => `(tactic| simp only [gscChk, gshPrems, gscOKo_some,
      gscOKo_none, gscOKo_ite, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc,
      Bool.false_and, Bool.and_false, $h:ident])

/-- **A handler computes one step of the certificate checker**: `check` at one
node with membership in `K` for its recursive calls is `gshOK`. -/
theorem gscChk_eq (P : Pres) (K : List Judgement) (J : Judgement) (r : GshRule) :
    gscChk P K J r = gshOK P K J r := by
  rw [gscOK_def]
  cases r with
  | teleNil =>
    cases J with
    | tele Γ Δ => cases Δ <;> gsc_eq
    | _ => gsc_eq
  | teleCons =>
    cases J with
    | tele Γ Δ => cases Δ <;> gsc_eq
    | _ => gsc_eq
  | sortSym =>
    cases J with
    | sort Γ A =>
      obtain ⟨S, σ⟩ := A
      cases hS : P[S]? with
      | none => gsc_eqh hS
      | some D => cases D <;> gsc_eqh hS
    | _ => gsc_eq
  | var =>
    cases J with
    | tm Γ t A =>
      cases t with
      | var i =>
        cases hi : Γ[i]? with
        | none => gsc_eqh hi
        | some B => gsc_eqh hi
      | op f σ => gsc_eq
    | _ => gsc_eq
  | op =>
    cases J with
    | tm Γ t A =>
      cases t with
      | op f σ =>
        cases hf : P[f]? with
        | none => gsc_eqh hf
        | some D => cases D <;> gsc_eqh hf
      | var i => gsc_eq
    | _ => gsc_eq
  | conv A => cases J <;> gsc_eq
  | refl => cases J <;> gsc_eq
  | symm => cases J <;> gsc_eq
  | trans u => cases J <;> gsc_eq
  | convEq A => cases J <;> gsc_eq
  | opCong =>
    cases J with
    | tmEq Γ t u A =>
      cases t with
      | op f σ =>
        cases u with
        | op g τ =>
          cases hf : P[f]? with
          | none => gsc_eqh hf
          | some D => cases D <;> gsc_eqh hf
        | var j => gsc_eq
      | var i => cases u <;> gsc_eq
    | _ => gsc_eq
  | ax k σ =>
    cases J with
    | tmEq Γ t u A =>
      cases hk : P[k]? with
      | none => gsc_eqh hk
      | some D => cases D <;> gsc_eqh hk
    | _ => gsc_eq
  | sortRefl => cases J <;> gsc_eq
  | sortSymm => cases J <;> gsc_eq
  | sortTrans B => cases J <;> gsc_eq
  | sortCong =>
    cases J with
    | sortEq Γ A B =>
      obtain ⟨S, σ⟩ := A
      obtain ⟨S', τ⟩ := B
      cases hS : P[S]? with
      | none => gsc_eqh hS
      | some D => cases D <;> gsc_eqh hS
    | _ => gsc_eq
  | sortAx k σ =>
    cases J with
    | sortEq Γ A B =>
      cases hk : P[k]? with
      | none => gsc_eqh hk
      | some D => cases D <;> gsc_eqh hk
    | _ => gsc_eq
  | argsNil =>
    cases J with
    | args Γ σ ts Δ => cases ts <;> cases Δ <;> gsc_eq
    | _ => gsc_eq
  | argsCons =>
    cases J with
    | args Γ σ ts Δ => cases ts <;> cases Δ <;> gsc_eq
    | _ => gsc_eq
  | argsEqNil =>
    cases J with
    | argsEq Γ σ ss ts Δ => cases ss <;> cases ts <;> cases Δ <;> gsc_eq
    | _ => gsc_eq
  | argsEqCons =>
    cases J with
    | argsEq Γ σ ss ts Δ => cases ss <;> cases ts <;> cases Δ <;> gsc_eq
    | _ => gsc_eq

/-! ## The dispatcher, the loop and the checker -/

/-- **The dispatcher** runs the handler of the entry's rule, within the
handler's bound plus 300 steps. -/
theorem gscDisp_cost (P : Pres) (K : List Judgement) (J : Judgement) (r : GshRule) :
    Tree.gcRunLe gscProg [.fork (gtPres P) (.fork (gtJ J) (.fork (gscRule r) (gscKc K)))]
      gscDispF (gtBool (gscChk P K J r)) (gscLoc P K J r + 300) := by
  cases r with
  | teleNil => have h := gscTeleNil_cost P K J; gsc_run
  | teleCons => have h := gscTeleCons_cost P K J; gsc_run
  | sortSym => have h := gscSortSym_cost P K J; gsc_run
  | var => have h := gscVar_cost P K J; gsc_run
  | op => have h := gscOp_cost P K J; gsc_run
  | conv A => have h := gscConv_cost P K A J; gsc_run
  | refl => have h := gscRefl_cost P K J; gsc_run
  | symm => have h := gscSymm_cost P K J; gsc_run
  | trans u => have h := gscTrans_cost P K u J; gsc_run
  | convEq A => have h := gscConvEq_cost P K A J; gsc_run
  | opCong => have h := gscOpCong_cost P K J; gsc_run
  | ax k σ => have h := gscAx_cost P K k σ J; gsc_run
  | sortRefl => have h := gscSortRefl_cost P K J; gsc_run
  | sortSymm => have h := gscSortSymm_cost P K J; gsc_run
  | sortTrans B => have h := gscSortTrans_cost P K B J; gsc_run
  | sortCong => have h := gscSortCong_cost P K J; gsc_run
  | sortAx k σ => have h := gscSortAx_cost P K k σ J; gsc_run
  | argsNil => have h := gscArgsNil_cost P K J; gsc_run
  | argsCons => have h := gscArgsCons_cost P K J; gsc_run
  | argsEqNil => have h := gscArgsEqNil_cost P K J; gsc_run
  | argsEqCons => have h := gscArgsEqCons_cost P K J; gsc_run

/-- The step bound of the loop: per entry, the local bound, the append, and 500. -/
def gscLoopB (P : Pres) : List Judgement → GshCert → Nat
  | _, [] => 20
  | K, (J, r) :: c => gscLoc P K J r + 40 * Tree.gcSz (gscKc K) + 500 + gscLoopB P (K ++ [J]) c

/-- **The loop computes `gshCheckFrom`**, within `gscLoopB` steps. -/
theorem gscLoop_cost (P : Pres) : ∀ (c : GshCert) (K : List Judgement),
    Tree.gcRunLe gscProg [.fork (gtPres P) (.fork (gscKc K) (gscCert c))] gscLoopF
      (gtBool (gshCheckFrom P K c)) (gscLoopB P K c)
  | [], K => by simp only [gshCheckFrom, gscLoopB]; gsc_run
  | (J, r) :: c, K => by
    have h1 := gscDisp_cost P K J r
    rw [gscChk_eq] at h1
    have h2 := gscLoop_cost P c (K ++ [J])
    have h3 : Tree.gcRunLe gscProg [.fork (gscKc K) (Tree.encEnv ([J].map gtJ))] gtAppF
        (gscKc (K ++ [J])) (40 * Tree.gcSz (gscKc K)) := gscApp_cost gtJ K [J]
    simp only [gshCheckFrom, gscLoopB]
    gsc_run

theorem gscCheck_cost (P : Pres) (c : GshCert) :
    Tree.gcRunLe gscProg [gscEnc P c] gscCheckF (gtBool (gshCheck P c)) (gscLoopB P [] c + 20) := by
  have h := gscLoop_cost P c []
  unfold gshCheck
  gsc_run

/-! ## The tree -/

/-- **The shared-certificate checker as a tree**: function 29 of `gscProg`,
compiled. -/
def gscCheckT : Tree := Tree.fxEntry gscProg 29

/-- The tree answers `gshCheck` within `437 (gscLoopB P [] c + 20) + 18` steps. -/
theorem gscCheckT_cost (P : Pres) (c : GshCert) :
    ∃ m, Tree.EvalC gscCheckT (gscEnc P c) (gtBool (gshCheck P c)) m ∧
      m ≤ 437 * (gscLoopB P [] c + 20) + 18 := by
  obtain ⟨k, n, hc, hk⟩ := (gscCheck_cost P c).toRunC
  have hb := Tree.gcRunC_le (V := 30) (W := 437) (by omega) (by omega) (by decide +kernel)
    gscProg_vars hc (by decide +kernel)
  exact ⟨n + 18, gcEntry_sim (P := gscProg) (f := 29) rfl hc, by omega⟩

theorem gscCheckT_eval (P : Pres) (c : GshCert) :
    Tree.Eval gscCheckT (gscEnc P c) (gtBool (gshCheck P c)) :=
  let ⟨_, h, _⟩ := gscCheckT_cost P c
  h.eval

/-- **The tree accepts exactly the certificates `gshCheck` accepts.** -/
theorem gscCheckT_tt {P : Pres} {c : GshCert} :
    Tree.Eval gscCheckT (gscEnc P c) Tree.tt ↔ gshCheck P c = true := by
  constructor
  · intro h
    have e := Tree.Eval.det h (gscCheckT_eval P c)
    cases hb : gshCheck P c with
    | false => rw [hb] at e; cases e
    | true => rfl
  · intro h
    have := gscCheckT_eval P c
    rw [h] at this
    exact this

/-- It rejects exactly the others. -/
theorem gscCheckT_ff {P : Pres} {c : GshCert} :
    Tree.Eval gscCheckT (gscEnc P c) Tree.ff ↔ gshCheck P c = false := by
  constructor
  · intro h
    have e := Tree.Eval.det h (gscCheckT_eval P c)
    cases hb : gshCheck P c with
    | false => rfl
    | true => rw [hb] at e; cases e
  · intro h
    have := gscCheckT_eval P c
    rw [h] at this
    exact this

theorem gscCheckT_total (P : Pres) (c : GshCert) :
    Tree.Eval gscCheckT (gscEnc P c) Tree.tt ∨ Tree.Eval gscCheckT (gscEnc P c) Tree.ff := by
  cases hb : gshCheck P c
  · exact Or.inr (gscCheckT_ff.2 hb)
  · exact Or.inl (gscCheckT_tt.2 hb)

/-- **Derivability is acceptance of some certificate by the tree.** -/
theorem gsc_derivable_iff {P : Pres} {J : Judgement} :
    Derivable P J ↔ ∃ c : GshCert, J ∈ gshJs c ∧ Tree.Eval gscCheckT (gscEnc P c) Tree.tt := by
  rw [gsh_derivable_iff]
  constructor
  · rintro ⟨c, hc, hJ⟩
    exact ⟨c, hJ, gscCheckT_tt.2 hc⟩
  · rintro ⟨c, hJ, h⟩
    exact ⟨c, gscCheckT_tt.1 h, hJ⟩

/-! ## The bound in the sizes of the input -/

theorem gscKc_snoc (J : Judgement) : ∀ K : List Judgement,
    Tree.gcSz (gscKc (K ++ [J])) = Tree.gcSz (gscKc K) + Tree.gcSz (gtJ J) + 1
  | [] => by
    show Tree.gcSz (.fork (gtJ J) .leaf) = Tree.gcSz .leaf + Tree.gcSz (gtJ J) + 1
    simp only [Tree.gcSz] <;> omega
  | x :: K => by
    have ih := gscKc_snoc J K
    show Tree.gcSz (.fork (gtJ x) (gscKc (K ++ [J]))) =
      Tree.gcSz (.fork (gtJ x) (gscKc K)) + Tree.gcSz (gtJ J) + 1
    simp only [Tree.gcSz] <;> omega

theorem gscCert_cons_sz (J : Judgement) (r : GshRule) (c : GshCert) :
    Tree.gcSz (gscCert ((J, r) :: c)) =
      Tree.gcSz (gtJ J) + Tree.gcSz (gscRule r) + Tree.gcSz (gscCert c) + 2 := by
  show Tree.gcSz (.fork (.fork (gtJ J) (gscRule r)) (gscCert c)) = _
  simp only [Tree.gcSz] <;> omega

/-- A certificate has fewer entries than its code has nodes. -/
theorem gscCert_len : ∀ c : GshCert, c.length < Tree.gcSz (gscCert c)
  | [] => by
    show 0 < Tree.gcSz .leaf
    simp only [Tree.gcSz] <;> omega
  | (J, r) :: c => by
    have ih := gscCert_len c
    rw [gscCert_cons_sz]
    simp only [List.length_cons] <;> omega

/-- **The loop's bound in sizes**: per entry, linear in the size of the code of
`K` and of the certificate. -/
theorem gscLoopB_le (P : Pres) : ∀ (c : GshCert) (K : List Judgement),
    gscLoopB P K c ≤
      c.length * (1100 + 40 * gcMaxDecl P + 160 * (Tree.gcSz (gscKc K) + Tree.gcSz (gscCert c))) + 20
  | [], K => by simp [gscLoopB]
  | (J, r) :: c, K => by
    have ih := gscLoopB_le P c (K ++ [J])
    have hK := gscKc_snoc J K
    have hc := gscCert_cons_sz J r c
    have hm : c.length * (1100 + 40 * gcMaxDecl P +
          160 * (Tree.gcSz (gscKc (K ++ [J])) + Tree.gcSz (gscCert c))) ≤
        c.length * (1100 + 40 * gcMaxDecl P +
          160 * (Tree.gcSz (gscKc K) + Tree.gcSz (gscCert ((J, r) :: c)))) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [gscLoopB, gscLoc, List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

/-- **An upper bound on the cost of the shared checker tree**, for every
presentation and certificate: `N` entries, certificate code of size `s`. -/
theorem gscCheckT_upper (P : Pres) (c : GshCert) :
    ∃ m, Tree.EvalC gscCheckT (gscEnc P c) (gtBool (gshCheck P c)) m ∧
      m ≤ 437 * (c.length * (1300 + 40 * gcMaxDecl P + 160 * Tree.gcSz (gscCert c)) + 40) + 18 := by
  obtain ⟨m, hm, hle⟩ := gscCheckT_cost P c
  have hB := gscLoopB_le P c []
  have h1 : Tree.gcSz (gscKc []) = 1 := rfl
  rw [h1] at hB
  have h2 : c.length * (1100 + 40 * gcMaxDecl P + 160 * (1 + Tree.gcSz (gscCert c))) ≤
      c.length * (1300 + 40 * gcMaxDecl P + 160 * Tree.gcSz (gscCert c)) :=
    Nat.mul_le_mul_left _ (by omega)
  exact ⟨m, hm, by omega⟩

/-- **Quadratic in the size of the certificate's code** (and linear in the
largest declaration). -/
theorem gscCheckT_quadratic (P : Pres) (c : GshCert) :
    ∃ m, Tree.EvalC gscCheckT (gscEnc P c) (gtBool (gshCheck P c)) m ∧
      m ≤ 437 * (Tree.gcSz (gscCert c) *
        (1300 + 40 * gcMaxDecl P + 160 * Tree.gcSz (gscCert c)) + 40) + 18 := by
  obtain ⟨m, hm, hle⟩ := gscCheckT_upper P c
  have hl := gscCert_len c
  have h := Nat.mul_le_mul_right (1300 + 40 * gcMaxDecl P + 160 * Tree.gcSz (gscCert c))
    (Nat.le_of_lt hl)
  exact ⟨m, hm, by omega⟩

/-! ## Budgeted provability for the tree -/

/-- **Provable within `k` tree steps with sharing**: some certificate
establishing `J` is accepted by `gscCheckT` within `k` steps of `EvalC`. -/
def gscProvT (P : Pres) (k : Nat) (J : Judgement) : Prop :=
  ∃ c : GshCert, J ∈ gshJs c ∧ ∃ m, m ≤ k ∧ Tree.EvalC gscCheckT (gscEnc P c) Tree.tt m

theorem gscProvT_mono {P : Pres} {k k' : Nat} {J : Judgement} (h : gscProvT P k J)
    (hk : k ≤ k') : gscProvT P k' J :=
  let ⟨c, hJ, m, hm, he⟩ := h
  ⟨c, hJ, m, Nat.le_trans hm hk, he⟩

/-- **Sound**: what the tree accepts within any budget is derivable. -/
theorem gscProvT_sound {P : Pres} {k : Nat} {J : Judgement} (h : gscProvT P k J) :
    Derivable P J :=
  let ⟨_, hJ, _, _, he⟩ := h
  gshCheck_sound (gscCheckT_tt.1 he.eval) hJ

/-- An accepted certificate gives provability within the bound of `gscCheckT_upper`. -/
theorem gscProvT_of_check {P : Pres} {c : GshCert} {J : Judgement} (hc : gshCheck P c = true)
    (hJ : J ∈ gshJs c) :
    gscProvT P (437 * (c.length * (1300 + 40 * gcMaxDecl P + 160 * Tree.gcSz (gscCert c)) + 40) + 18)
      J := by
  obtain ⟨m, hm, hle⟩ := gscCheckT_upper P c
  rw [hc] at hm
  exact ⟨c, hJ, m, hle, hm⟩

/-- **Complete**: every derivable judgement is provable within some budget. -/
theorem gscProvT_complete {P : Pres} {J : Judgement} (h : Derivable P J) : ∃ k, gscProvT P k J := by
  obtain ⟨c, hc, hJ⟩ := gsh_derivable_iff.1 h
  exact ⟨_, gscProvT_of_check hc hJ⟩

end Gat
end TreeCalculus

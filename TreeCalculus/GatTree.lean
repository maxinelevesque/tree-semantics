/-
# The GAT checker is a tree

Phase 2a of internalizing generalized algebraic theories in tree calculus: the
derivation checker `check` of `GatCore` and the presentation checker
`checkPres` become trees. One tree `gtCheckT` checks derivations of every GAT:
applied to the code of a presentation, a judgement and a derivation tree, it
yields `tt` exactly when `check` accepts and `ff` exactly when it rejects. A
second tree `gtPresT` does the same for presentations. With `check_sound` and
`check_complete`, derivability in any GAT is acceptance by this one fixed tree
(`derivable_iff_gtCheckT`), and well-formedness of any presentation is
acceptance by `gtPresT` (`wf_iff_gtPresT`).

**Codes.** Numbers are numerals `num n`, lists are fork-lists (`Tree.encEnv`),
and each syntactic class has one shape or tag per constructor: `gtTm` codes
`var i` as `△ (num i)` and `op f ts` as `△ (num f) ts`; a sort `⟨S, ts⟩` is
coded like the operation term `op S ts` (`gtSrt`), so that one substitution
function serves both; declarations, judgements and derivations are
`△ (num tag) payload` (`gtDecl`, `gtJ`, `gtDeriv`). The codes are injective
(`gtEnc_injective`, `gtEncPres_injective`).

**The program.** `gtProg` is a first-order program in the language `Tree.FO` of
`Programs`, with 31 functions: equality of trees (which decides `Tm.beq`,
`Srt.beq` and `==` on numbers, the codes being injective), lookup, append,
simultaneous substitution in terms and lists of terms, the checker `gtChkF`,
which dispatches on the rule of the derivation, one function per rule, and the
presentation checker, which runs `checkPres` as a loop over the declarations
that carries the prefix checked so far (`presLoop`, `checkPres_eq_presLoop`).
Each function is proved to compute its Lean counterpart on codes; for the
checker this is an induction on the derivation (`gtChk_run`). Runs are
deterministic, so the program is exact (`gtChk_run_iff`, `gtPres_run_iff`), and
`fo_exact` turns its functions into trees, as in `RevInversion`.

* `gtTm`, `gtSrt`, `gtCtx`, `gtDecl`, `gtPres`, `gtJ`, `gtDeriv`, `gtEnc`, `gtEncPres`   codes
* `gtEnc_injective`, `gtEncPres_injective`   the codes are injective
* `presLoop`, `checkPres_eq_presLoop`   `checkPres` as a loop
* `gtProg`, `gtProg_wf`           the first-order program
* `gtSubst_run`, `gtSubstS_run`, `gtEqTm_run`, `gtEqSrt_run`, `gtNth_run`, `gtApp_run`
                                  the helper functions compute substitution, equality, lookup,
                                  append
* `gtChk_run`, **`gtChk_run_iff`**
                                  **`Run gtProg [gtEnc P J d] gtChkF r ↔ r = gtBool (check P J d)`**
* `gtPres_run_iff`                the same for `checkPres`
* `gtCheckT`, **`gtCheckT_tt`**, **`gtCheckT_ff`**
                                  **`Eval gtCheckT (gtEnc P J d) tt ↔ check P J d = true`**, and
                                  `ff` for `false`
* **`gtCheckT_sound`**, **`gtCheckT_complete`**, **`derivable_iff_gtCheckT`**
                                  **`Derivable P J ↔ ∃ d, Eval gtCheckT (gtEnc P J d) tt`**,
                                  every `P`
* `gtPresT`, `gtPresT_tt`, `gtPresT_ff`, `gtPresT_sound`, `gtPresT_complete`, **`wf_iff_gtPresT`**
                                  **`P.WF ↔ ∃ dss, Eval gtPresT (gtEncPres P dss) tt`**, every `P`
* `gtCheckT_idId`, `gtCheckT_unitMid`, `gtCheckT_wrong`, `gtPresT_cat`, `gtPresT_cwf`
                                  non-vacuity: the derivation of `id ∘ (id ∘ f) = f` in the
                                  theory of categories is accepted, an axiom instance offered for
                                  the wrong equation is rejected; categories and the CwF fragment
                                  are accepted as presentations, and the CwF fragment is rejected
                                  without its two conversions

Not proved here. The trees are obtained with `Classical.choose` from
`fo_exact`, so Lean does not run them: the examples go through the exactness
theorems and the kernel's evaluation of `check` and `checkPres`. Nothing is
said about trees that are not codes; no tree here decides whether a tree is a
code, and on other inputs `gtCheckT` is unspecified. No bound on the cost of
evaluation is given. The trees check supplied derivations and do not search
for them (equality in a GAT is undecidable in general). The models of
`GatModel` are not internalized: soundness of the tree is soundness of `check`,
a statement in Lean, not a tree computing anything about models.
-/
import TreeCalculus.Kleene
import TreeCalculus.GatExamples

namespace TreeCalculus
namespace Gat

/-! ## Encodings -/

/-- Booleans as trees: `true` is `△△` (`Tree.tt`), `false` is `△` (`Tree.ff`). -/
def gtBool : Bool → Tree
  | true => .stem .leaf
  | false => .leaf

theorem gtBool_true : gtBool true = Tree.tt := rfl
theorem gtBool_false : gtBool false = Tree.ff := rfl

/-- An optional value as a tree: `none` is `△`, `some a` is `△ (f a)`. -/
def gtOpt {α : Type} (f : α → Tree) : Option α → Tree
  | none => .leaf
  | some a => .stem (f a)

mutual
/-- A term as a tree: `var i` is `△ (num i)`, `op f ts` is `△ (num f) ts`. -/
def gtTm : Tm → Tree
  | .var i => .stem (Tree.num i)
  | .op f ts => .fork (Tree.num f) (gtTms ts)
/-- A list of terms as a fork-list. -/
def gtTms : List Tm → Tree
  | [] => .leaf
  | t :: ts => .fork (gtTm t) (gtTms ts)
end

/-- A sort expression as a tree, `△ (num S) args`: the shape of an operation
term, so that one substitution function serves both. -/
def gtSrt (A : Srt) : Tree := .fork (Tree.num A.sym) (gtTms A.args)

/-- A context as the fork-list of its sorts. -/
def gtCtx (Γ : Ctx) : Tree := Tree.encEnv (Γ.map gtSrt)

/-- A declaration as `△ (num tag) payload`, one tag per form. -/
def gtDecl : Decl → Tree
  | .sort Δ => .fork (Tree.num 0) (gtCtx Δ)
  | .op Δ B => .fork (Tree.num 1) (.fork (gtCtx Δ) (gtSrt B))
  | .ax Δ l r A =>
    .fork (Tree.num 2) (.fork (gtCtx Δ) (.fork (gtTm l) (.fork (gtTm r) (gtSrt A))))
  | .sortAx Δ A B => .fork (Tree.num 3) (.fork (gtCtx Δ) (.fork (gtSrt A) (gtSrt B)))

/-- A presentation as the fork-list of its declarations. -/
def gtPres (P : Pres) : Tree := Tree.encEnv (P.map gtDecl)

/-- A judgement as `△ (num tag) payload`, one tag per form. -/
def gtJ : Judgement → Tree
  | .tele Γ Δ => .fork (Tree.num 0) (.fork (gtCtx Γ) (gtCtx Δ))
  | .sort Γ A => .fork (Tree.num 1) (.fork (gtCtx Γ) (gtSrt A))
  | .tm Γ t A => .fork (Tree.num 2) (.fork (gtCtx Γ) (.fork (gtTm t) (gtSrt A)))
  | .tmEq Γ t u A =>
    .fork (Tree.num 3) (.fork (gtCtx Γ) (.fork (gtTm t) (.fork (gtTm u) (gtSrt A))))
  | .sortEq Γ A B => .fork (Tree.num 4) (.fork (gtCtx Γ) (.fork (gtSrt A) (gtSrt B)))
  | .args Γ σ ts Δ =>
    .fork (Tree.num 5) (.fork (gtCtx Γ) (.fork (gtTms σ) (.fork (gtTms ts) (gtCtx Δ))))
  | .argsEq Γ σ ss ts Δ =>
    .fork (Tree.num 6)
      (.fork (gtCtx Γ) (.fork (gtTms σ) (.fork (gtTms ss) (.fork (gtTms ts) (gtCtx Δ)))))

/-- A derivation tree as `△ (num tag) payload`: the tag is the position of the
rule in `Deriv`, the payload holds the recorded data and the subderivations. -/
def gtDeriv : Deriv → Tree
  | .teleNil => .fork (Tree.num 0) .leaf
  | .teleCons dA dΔ => .fork (Tree.num 1) (.fork (gtDeriv dA) (gtDeriv dΔ))
  | .sortSym dσ => .fork (Tree.num 2) (gtDeriv dσ)
  | .var dΓ => .fork (Tree.num 3) (gtDeriv dΓ)
  | .op dσ => .fork (Tree.num 4) (gtDeriv dσ)
  | .conv A dt dAB => .fork (Tree.num 5) (.fork (gtSrt A) (.fork (gtDeriv dt) (gtDeriv dAB)))
  | .refl dt => .fork (Tree.num 6) (gtDeriv dt)
  | .symm d => .fork (Tree.num 7) (gtDeriv d)
  | .trans u d1 d2 => .fork (Tree.num 8) (.fork (gtTm u) (.fork (gtDeriv d1) (gtDeriv d2)))
  | .convEq A d dAB => .fork (Tree.num 9) (.fork (gtSrt A) (.fork (gtDeriv d) (gtDeriv dAB)))
  | .opCong d => .fork (Tree.num 10) (gtDeriv d)
  | .ax k σ dσ => .fork (Tree.num 11) (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))
  | .sortRefl d => .fork (Tree.num 12) (gtDeriv d)
  | .sortSymm d => .fork (Tree.num 13) (gtDeriv d)
  | .sortTrans B d1 d2 => .fork (Tree.num 14) (.fork (gtSrt B) (.fork (gtDeriv d1) (gtDeriv d2)))
  | .sortCong d => .fork (Tree.num 15) (gtDeriv d)
  | .sortAx k σ dσ => .fork (Tree.num 16) (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))
  | .argsNil dΓ => .fork (Tree.num 17) (gtDeriv dΓ)
  | .argsCons d ds => .fork (Tree.num 18) (.fork (gtDeriv d) (gtDeriv ds))
  | .argsEqNil dΓ => .fork (Tree.num 19) (gtDeriv dΓ)
  | .argsEqCons d ds => .fork (Tree.num 20) (.fork (gtDeriv d) (gtDeriv ds))

/-- **The input of the checker**: a presentation, a judgement and a derivation. -/
def gtEnc (P : Pres) (J : Judgement) (d : Deriv) : Tree :=
  .fork (gtPres P) (.fork (gtJ J) (gtDeriv d))

/-- A list of derivations as a fork-list. -/
def gtDerivs (ds : List Deriv) : Tree := Tree.encEnv (ds.map gtDeriv)

/-- A list of lists of derivations as a fork-list. -/
def gtDss (dss : List (List Deriv)) : Tree := Tree.encEnv (dss.map gtDerivs)

/-- **The input of the presentation checker**: a presentation and, for each
declaration, the derivations of its conditions. -/
def gtEncPres (P : Pres) (dss : List (List Deriv)) : Tree := .fork (gtPres P) (gtDss dss)

/-! ### The encodings are injective -/

theorem gt_num_eq {a b : Nat} : Tree.num a = Tree.num b ↔ a = b :=
  ⟨Tree.num_injective a b, fun h => h ▸ rfl⟩

mutual
theorem gtTm_injective : ∀ (a b : Tm), gtTm a = gtTm b → a = b
  | .var i, .var j, h => by
    simp only [gtTm, Tree.stem.injEq, gt_num_eq] at h
    rw [h]
  | .op f ts, .op g us, h => by
    simp only [gtTm, Tree.fork.injEq, gt_num_eq] at h
    rw [h.1, gtTms_injective ts us h.2]
  | .var _, .op _ _, h => by simp [gtTm] at h
  | .op _ _, .var _, h => by simp [gtTm] at h
theorem gtTms_injective : ∀ (a b : List Tm), gtTms a = gtTms b → a = b
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
    simp only [gtTms, Tree.fork.injEq] at h
    rw [gtTm_injective t u h.1, gtTms_injective ts us h.2]
  | [], _ :: _, h => by simp [gtTms] at h
  | _ :: _, [], h => by simp [gtTms] at h
end

theorem gtTm_eq {a b : Tm} : gtTm a = gtTm b ↔ a = b :=
  ⟨gtTm_injective a b, fun h => h ▸ rfl⟩

theorem gtTms_eq {a b : List Tm} : gtTms a = gtTms b ↔ a = b :=
  ⟨gtTms_injective a b, fun h => h ▸ rfl⟩

theorem gtSrt_eq {A B : Srt} : gtSrt A = gtSrt B ↔ A = B := by
  obtain ⟨S, as⟩ := A
  obtain ⟨S', bs⟩ := B
  simp [gtSrt, gt_num_eq, gtTms_eq]

theorem gtTms_encEnv : ∀ ts : List Tm, gtTms ts = Tree.encEnv (ts.map gtTm)
  | [] => rfl
  | t :: ts => by simp only [gtTms, List.map_cons, Tree.encEnv, gtTms_encEnv ts]

theorem gt_encEnv_map_eq {α : Type} {f : α → Tree} (hf : ∀ {a b}, f a = f b ↔ a = b) :
    ∀ {l l' : List α}, Tree.encEnv (l.map f) = Tree.encEnv (l'.map f) ↔ l = l'
  | [], [] => by simp
  | a :: l, b :: l' => by
    have ih := @gt_encEnv_map_eq α f hf l l'
    simp only [List.map_cons, Tree.encEnv, Tree.fork.injEq, List.cons.injEq, hf, ih]
  | [], _ :: _ => by simp [Tree.encEnv]
  | _ :: _, [] => by simp [Tree.encEnv]

theorem gtCtx_eq {Γ Δ : Ctx} : gtCtx Γ = gtCtx Δ ↔ Γ = Δ := gt_encEnv_map_eq gtSrt_eq

theorem gtDecl_eq {D E : Decl} : gtDecl D = gtDecl E ↔ D = E := by
  cases D <;> cases E <;> simp [gtDecl, gt_num_eq, gtCtx_eq, gtSrt_eq, gtTm_eq]

/-- Presentations have distinct codes. -/
theorem gtPres_eq {P Q : Pres} : gtPres P = gtPres Q ↔ P = Q := gt_encEnv_map_eq gtDecl_eq

/-- Judgements have distinct codes. -/
theorem gtJ_eq {J K : Judgement} : gtJ J = gtJ K ↔ J = K := by
  cases J <;> cases K <;> simp [gtJ, gt_num_eq, gtCtx_eq, gtSrt_eq, gtTm_eq, gtTms_eq]

/-- Derivations have distinct codes. -/
theorem gtDeriv_eq : ∀ {d e : Deriv}, gtDeriv d = gtDeriv e ↔ d = e := by
  intro d
  induction d <;> intro e <;> cases e <;>
    simp_all [gtDeriv, gt_num_eq, gtSrt_eq, gtTm_eq, gtTms_eq]

theorem gtDerivs_eq {ds es : List Deriv} : gtDerivs ds = gtDerivs es ↔ ds = es :=
  gt_encEnv_map_eq gtDeriv_eq

theorem gtDss_eq {dss ess : List (List Deriv)} : gtDss dss = gtDss ess ↔ dss = ess :=
  gt_encEnv_map_eq gtDerivs_eq

/-- **The encoding of checker inputs is injective.** -/
theorem gtEnc_injective {P P' : Pres} {J J' : Judgement} {d d' : Deriv}
    (h : gtEnc P J d = gtEnc P' J' d') : P = P' ∧ J = J' ∧ d = d' := by
  simp only [gtEnc, Tree.fork.injEq, gtPres_eq, gtJ_eq, gtDeriv_eq] at h
  exact h

/-- The encoding of presentation-checker inputs is injective. -/
theorem gtEncPres_injective {P P' : Pres} {dss dss' : List (List Deriv)}
    (h : gtEncPres P dss = gtEncPres P' dss') : P = P' ∧ dss = dss' := by
  simp only [gtEncPres, Tree.fork.injEq, gtPres_eq, gtDss_eq] at h
  exact h

/-! ## The presentation checker as a loop -/

/-- `checkPres` as a loop over the declarations, carrying the prefix checked so
far: the form in which the first-order program computes it. -/
def presLoop (pre : Pres) : Pres → List (List Deriv) → Bool
  | [], _ => true
  | D :: rest, dss => checkDecl pre D (dss.headD []) && presLoop (pre ++ [D]) rest dss.tail

/-- The `k`-th test of `checkPres`. -/
def declAt (P : Pres) (dss : List (List Deriv)) (k : Nat) : Bool :=
  match P[k]? with
  | some D => checkDecl (P.take k) D (dss.getD k [])
  | none => false

theorem gt_headD_drop {α : Type} (d : α) :
    ∀ (n : Nat) (l : List α), (l.drop n).headD d = l.getD n d
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: l => gt_headD_drop d n l

theorem gt_tail_drop {α : Type} : ∀ (n : Nat) (l : List α), (l.drop n).tail = l.drop (n + 1)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: l => gt_tail_drop n l

theorem presLoop_eq (dss : List (List Deriv)) : ∀ (rest pre : Pres),
    presLoop pre rest (dss.drop pre.length) =
      (List.range rest.length).all (fun k => declAt (pre ++ rest) dss (pre.length + k))
  | [], pre => by simp [presLoop]
  | D :: rest, pre => by
    have ih := presLoop_eq dss rest (pre ++ [D])
    simp only [List.length_append, List.length_singleton] at ih
    have e3 : declAt (pre ++ D :: rest) dss (pre.length + 0) =
        checkDecl pre D (dss.getD pre.length []) := by
      simp [declAt]
    have e4 : (fun k => declAt (pre ++ D :: rest) dss (pre.length + k)) ∘ Nat.succ =
        fun k => declAt (pre ++ [D] ++ rest) dss (pre.length + 1 + k) := by
      funext k
      simp only [Function.comp, List.append_assoc, List.singleton_append]
      congr 1
      omega
    rw [presLoop, gt_headD_drop, gt_tail_drop, ih, List.length_cons, List.range_succ_eq_map,
      List.all_cons, List.all_map, e3, e4]

/-- `checkPres` is the loop. -/
theorem checkPres_eq_presLoop (P : Pres) (dss : List (List Deriv)) :
    checkPres P dss = presLoop [] P dss := by
  have h := presLoop_eq dss P []
  simp only [List.length_nil, List.drop_zero, List.nil_append, Nat.zero_add] at h
  rw [h]
  rfl

/-! ## The checker as a first-order program

Each function is a `case` tree over the codes above, with one argument.
Booleans are `gtBool`; `case b △ e △` is the conjunction "`b`, and then `e`",
and a lookup `P[k]` is `nth`, whose result is `△` or `△ D`. The de Bruijn terms
were produced from a version with named variables by a script outside the
repository; the proofs below check them against the Lean functions directly. -/

/-- Function 0: equality of trees. Argument `fork a b`; result `gtBool (decide (a = b))`. -/
def gtEqF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) .leaf .leaf)
      (.case (.var 1) .leaf (.call 0 (.fork (.var 1) (.var 0))) .leaf)
      (.case (.var 2)
        .leaf
        .leaf
        (.case (.call 0 (.fork (.var 3) (.var 1)))
          .leaf
          (.call 0 (.fork (.var 3) (.var 1)))
          .leaf))))

/-- Function 1: lookup in a fork-list. Argument `fork (num k) l`; `△` if there is no `k`-th entry,
`△ x` if it is `x`. -/
def gtNthF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 3) (.stem (.var 1)) (.call 1 (.fork (.var 0) (.var 1))) .leaf)))

/-- Function 2: appending fork-lists. Argument `fork l₁ l₂`. -/
def gtAppF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 1) (.var 0) .leaf (.fork (.var 1) (.call 2 (.fork (.var 0) (.var 2))))))

/-- Function 3: substitution in a coded term or sort. Argument `fork σ t`. -/
def gtSubstF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      (.case (.call 1 (.fork (.var 0) (.var 2))) (.var 1) (.var 0) .leaf)
      (.fork (.var 1) (.call 4 (.fork (.var 3) (.var 0))))))

/-- Function 4: substitution in a coded list of terms. Argument `fork σ ts`. -/
def gtSubstLF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.fork (.call 3 (.fork (.var 3) (.var 1))) (.call 4 (.fork (.var 3) (.var 0))))))

/-- Function 5: the checker. Argument `fork P (fork J d)`; it dispatches on the tag of `d`
to the handler of that rule, with argument `fork P (fork J payload)`. -/
def gtChkF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 0)
        .leaf
        .leaf
        (.case (.var 1)
          (.call 6 (.fork (.var 5) (.fork (.var 3) (.var 0))))
          (.case (.var 0)
            (.call 7 (.fork (.var 6) (.fork (.var 4) (.var 1))))
            (.case (.var 0)
              (.call 8 (.fork (.var 7) (.fork (.var 5) (.var 2))))
              (.case (.var 0)
                (.call 9 (.fork (.var 8) (.fork (.var 6) (.var 3))))
                (.case (.var 0)
                  (.call 10 (.fork (.var 9) (.fork (.var 7) (.var 4))))
                  (.case (.var 0)
                    (.call 11 (.fork (.var 10) (.fork (.var 8) (.var 5))))
                    (.case (.var 0)
                      (.call 12 (.fork (.var 11) (.fork (.var 9) (.var 6))))
                      (.case (.var 0)
                        (.call 13 (.fork (.var 12) (.fork (.var 10) (.var 7))))
                        (.case (.var 0)
                          (.call 14 (.fork (.var 13) (.fork (.var 11) (.var 8))))
                          (.case (.var 0)
                            (.call 15 (.fork (.var 14) (.fork (.var 12) (.var 9))))
                            (.case (.var 0)
                              (.call 16 (.fork (.var 15) (.fork (.var 13) (.var 10))))
                              (.case (.var 0)
                                (.call 17 (.fork (.var 16) (.fork (.var 14) (.var 11))))
                                (.case (.var 0)
                                  (.call 18 (.fork (.var 17) (.fork (.var 15) (.var 12))))
                                  (.case (.var 0)
                                    (.call 19 (.fork (.var 18) (.fork (.var 16) (.var 13))))
                                    (.case (.var 0)
                                      (.call 20 (.fork (.var 19) (.fork (.var 17) (.var 14))))
                                      (.case (.var 0)
                                        (.call 21
                                          (.fork (.var 20) (.fork (.var 18) (.var 15))))
                                        (.case (.var 0)
                                          (.call 22
                                            (.fork (.var 21) (.fork (.var 19) (.var 16))))
                                          (.case (.var 0)
                                            (.call 23
                                              (.fork (.var 22) (.fork (.var 20) (.var 17))))
                                            (.case (.var 0)
                                              (.call 24
                                                (.fork (.var 23) (.fork (.var 21) (.var 18))))
                                              (.case (.var 0)
                                                (.call 25
                                                  (.fork
                                                    (.var 24)
                                                    (.fork (.var 22) (.var 19))))
                                                (.case (.var 0)
                                                  (.call 26
                                                    (.fork
                                                      (.var 25)
                                                      (.fork (.var 23) (.var 20))))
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
          .leaf))))

/-- Function 6: the rule `teleNil`, argument `fork P (fork J payload)`.
True for `J = tele Γ []`.
Any other `J` gives false. -/
def gtTeleNilF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          (.case (.var 0) .leaf .leaf (.case (.var 0) (.stem .leaf) .leaf .leaf))
          .leaf
          .leaf))))

/-- Function 7: the rule `teleCons`, argument `fork P (fork J payload)`.
For `J = tele Γ (A :: Δ)`: check `sort Γ A` and
`tele (Γ ++ [A]) Δ`.
Any other `J` gives false. -/
def gtTeleConsF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          (.case (.var 0)
            .leaf
            .leaf
            (.case (.var 0)
              .leaf
              .leaf
              (.case (.var 6)
                .leaf
                .leaf
                (.case (.call 5
                         (.fork
                           (.var 11)
                           (.fork (.fork (.stem .leaf) (.fork (.var 5) (.var 3))) (.var 1))))
                  .leaf
                  (.call 5
                    (.fork
                      (.var 12)
                      (.fork
                        (.fork
                          .leaf
                          (.fork (.call 2 (.fork (.var 6) (.fork (.var 4) .leaf))) (.var 3)))
                        (.var 1))))
                  .leaf))))
          .leaf
          .leaf))))

/-- Function 8: the rule `sortSym`, argument `fork P (fork J payload)`.
For `J = sort Γ ⟨S, σ⟩` with `P[S] = sort Δ`: check
`args Γ σ σ Δ`.
Any other `J` gives false. -/
def gtSortSymF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            (.case (.var 1)
              .leaf
              .leaf
              (.case (.var 0)
                .leaf
                .leaf
                (.case (.call 1 (.fork (.var 1) (.var 10)))
                  .leaf
                  (.case (.var 0)
                    .leaf
                    .leaf
                    (.case (.var 1)
                      (.call 5
                        (.fork
                          (.var 13)
                          (.fork
                            (.fork
                              (.stem (.stem (.stem (.stem (.stem .leaf)))))
                              (.fork (.var 6) (.fork (.var 3) (.fork (.var 3) (.var 0)))))
                            (.var 10))))
                      .leaf
                      .leaf))
                  .leaf)))
            .leaf
            .leaf)
          .leaf))))

/-- Function 9: the rule `var`, argument `fork P (fork J payload)`.
For `J = tm Γ (var i) A`: `Γ[i] = A`, and check `ctx Γ`.
Any other `J` gives false. -/
def gtVarF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              (.case (.var 2)
                .leaf
                .leaf
                (.case (.var 0)
                  .leaf
                  .leaf
                  (.case (.var 1)
                    .leaf
                    (.case (.case (.call 1 (.fork (.var 0) (.var 4)))
                             .leaf
                             (.call 0 (.fork (.var 0) (.var 2)))
                             .leaf)
                      .leaf
                      (.call 5
                        (.fork
                          (.var 13)
                          (.fork (.fork .leaf (.fork .leaf (.var 5))) (.var 10))))
                      .leaf)
                    .leaf)))
              .leaf
              .leaf)
            .leaf)
          .leaf))))

/-- Function 10: the rule `op`, argument `fork P (fork J payload)`.
For `J = tm Γ (op f σ) A` with `P[f] = op Δ B`: `B[σ] = A`,
and check `args Γ σ σ Δ`.
Any other `J` gives false. -/
def gtOpF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              (.case (.var 2)
                .leaf
                .leaf
                (.case (.var 0)
                  .leaf
                  .leaf
                  (.case (.var 1)
                    .leaf
                    .leaf
                    (.case (.call 1 (.fork (.var 1) (.var 13)))
                      .leaf
                      (.case (.var 0)
                        .leaf
                        .leaf
                        (.case (.var 1)
                          .leaf
                          (.case (.var 0)
                            (.case (.var 1)
                              .leaf
                              .leaf
                              (.case (.call 0
                                       (.fork (.call 3 (.fork (.var 6) (.var 0))) (.var 8)))
                                .leaf
                                (.call 5
                                  (.fork
                                    (.var 20)
                                    (.fork
                                      (.fork
                                        (.stem (.stem (.stem (.stem (.stem .leaf)))))
                                        (.fork
                                          (.var 12)
                                          (.fork (.var 7) (.fork (.var 7) (.var 2)))))
                                      (.var 17))))
                                .leaf))
                            .leaf
                            .leaf)
                          .leaf))
                      .leaf))))
              .leaf
              .leaf)
            .leaf)
          .leaf))))

/-- Function 11: the rule `conv`, argument `fork P (fork J payload)`.
For `J = tm Γ t B` and payload `A`: check `tm Γ t A` and
`sortEq Γ A B`.
Any other `J` gives false. -/
def gtConvF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              (.case (.var 2)
                .leaf
                .leaf
                (.case (.var 0)
                  .leaf
                  .leaf
                  (.case (.var 8)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.call 5
                               (.fork
                                 (.var 15)
                                 (.fork
                                   (.fork
                                     (.stem (.stem .leaf))
                                     (.fork (.var 7) (.fork (.var 5) (.var 3))))
                                   (.var 1))))
                        .leaf
                        (.call 5
                          (.fork
                            (.var 16)
                            (.fork
                              (.fork
                                (.stem (.stem (.stem (.stem .leaf))))
                                (.fork (.var 8) (.fork (.var 4) (.var 5))))
                              (.var 1))))
                        .leaf)))))
              .leaf
              .leaf)
            .leaf)
          .leaf))))

/-- Function 12: the rule `refl`, argument `fork P (fork J payload)`.
For `J = tmEq Γ t u A`: `t = u`, and check `tm Γ t A`.
Any other `J` gives false. -/
def gtReflF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                (.case (.var 3)
                  .leaf
                  .leaf
                  (.case (.var 0)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.call 0 (.fork (.var 3) (.var 1)))
                        .leaf
                        (.call 5
                          (.fork
                            (.var 15)
                            (.fork
                              (.fork
                                (.stem (.stem .leaf))
                                (.fork (.var 6) (.fork (.var 4) (.var 1))))
                              (.var 12))))
                        .leaf))))
                .leaf
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 13: the rule `symm`, argument `fork P (fork J payload)`.
For `J = tmEq Γ t u A`: check `tmEq Γ u t A`.
Any other `J` gives false. -/
def gtSymmF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                (.case (.var 3)
                  .leaf
                  .leaf
                  (.case (.var 0)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.call 5
                        (.fork
                          (.var 14)
                          (.fork
                            (.fork
                              (.stem (.stem (.stem .leaf)))
                              (.fork (.var 5) (.fork (.var 1) (.fork (.var 3) (.var 0)))))
                            (.var 11)))))))
                .leaf
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 14: the rule `trans`, argument `fork P (fork J payload)`.
For `J = tmEq Γ t v A` and payload `u`: check `tmEq Γ t u A`
and `tmEq Γ u v A`.
Any other `J` gives false. -/
def gtTransF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                (.case (.var 3)
                  .leaf
                  .leaf
                  (.case (.var 0)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.var 11)
                        .leaf
                        .leaf
                        (.case (.var 0)
                          .leaf
                          .leaf
                          (.case (.call 5
                                   (.fork
                                     (.var 18)
                                     (.fork
                                       (.fork
                                         (.stem (.stem (.stem .leaf)))
                                         (.fork
                                           (.var 9)
                                           (.fork (.var 7) (.fork (.var 3) (.var 4)))))
                                       (.var 1))))
                            .leaf
                            (.call 5
                              (.fork
                                (.var 19)
                                (.fork
                                  (.fork
                                    (.stem (.stem (.stem .leaf)))
                                    (.fork
                                      (.var 10)
                                      (.fork (.var 4) (.fork (.var 6) (.var 5)))))
                                  (.var 1))))
                            .leaf))))))
                .leaf
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 15: the rule `convEq`, argument `fork P (fork J payload)`.
For `J = tmEq Γ t u B` and payload `A`: check
`tmEq Γ t u A` and `sortEq Γ A B`.
Any other `J` gives false. -/
def gtConvEqF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                (.case (.var 3)
                  .leaf
                  .leaf
                  (.case (.var 0)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.var 11)
                        .leaf
                        .leaf
                        (.case (.var 0)
                          .leaf
                          .leaf
                          (.case (.call 5
                                   (.fork
                                     (.var 18)
                                     (.fork
                                       (.fork
                                         (.stem (.stem (.stem .leaf)))
                                         (.fork
                                           (.var 9)
                                           (.fork (.var 7) (.fork (.var 5) (.var 3)))))
                                       (.var 1))))
                            .leaf
                            (.call 5
                              (.fork
                                (.var 19)
                                (.fork
                                  (.fork
                                    (.stem (.stem (.stem (.stem .leaf))))
                                    (.fork (.var 10) (.fork (.var 4) (.var 5))))
                                  (.var 1))))
                            .leaf))))))
                .leaf
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 16: the rule `opCong`, argument `fork P (fork J payload)`.
For `J = tmEq Γ (op f σ) (op g τ) A` with `P[f] = op Δ B`:
`f = g`, `B[σ] = A`, and check `argsEq Γ σ σ τ Δ`.
Any other `J` gives false. -/
def gtOpCongF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                (.case (.var 3)
                  .leaf
                  .leaf
                  (.case (.var 0)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.var 3)
                        .leaf
                        .leaf
                        (.case (.var 3)
                          .leaf
                          .leaf
                          (.case (.call 0 (.fork (.var 3) (.var 1)))
                            .leaf
                            (.case (.call 1 (.fork (.var 4) (.var 19)))
                              .leaf
                              (.case (.var 0)
                                .leaf
                                .leaf
                                (.case (.var 1)
                                  .leaf
                                  (.case (.var 0)
                                    (.case (.var 1)
                                      .leaf
                                      .leaf
                                      (.case (.call 0
                                               (.fork
                                                 (.call 3 (.fork (.var 9) (.var 0)))
                                                 (.var 11)))
                                        .leaf
                                        (.call 5
                                          (.fork
                                            (.var 26)
                                            (.fork
                                              (.fork
                                                (.stem
                                                  (.stem
                                                    (.stem (.stem (.stem (.stem .leaf))))))
                                                (.fork
                                                  (.var 17)
                                                  (.fork
                                                    (.var 10)
                                                    (.fork
                                                      (.var 10)
                                                      (.fork (.var 8) (.var 2))))))
                                              (.var 23))))
                                        .leaf))
                                    .leaf
                                    .leaf)
                                  .leaf))
                              .leaf)
                            .leaf))))))
                .leaf
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 17: the rule `ax`, argument `fork P (fork J payload)`.
For `J = tmEq Γ t u A` and payload `k`, `σ` with
`P[k] = ax Δ l r B`: `l[σ] = t`, `r[σ] = u`, `B[σ] = A`, and check `args Γ σ σ Δ`.
Any other `J` gives false. -/
def gtAxF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                (.case (.var 3)
                  .leaf
                  .leaf
                  (.case (.var 0)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.var 11)
                        .leaf
                        .leaf
                        (.case (.var 0)
                          .leaf
                          .leaf
                          (.case (.call 1 (.fork (.var 3) (.var 18)))
                            .leaf
                            (.case (.var 0)
                              .leaf
                              .leaf
                              (.case (.var 1)
                                .leaf
                                (.case (.var 0)
                                  .leaf
                                  (.case (.var 0)
                                    (.case (.var 2)
                                      .leaf
                                      .leaf
                                      (.case (.var 0)
                                        .leaf
                                        .leaf
                                        (.case (.var 0)
                                          .leaf
                                          .leaf
                                          (.case (.case (.case (.call 0
                                                                 (.fork
                                                                   (.call 3
                                                                     (.fork
                                                                       (.var 12)
                                                                       (.var 3)))
                                                                   (.var 18)))
                                                          .leaf
                                                          (.call 0
                                                            (.fork
                                                              (.call 3
                                                                (.fork (.var 13) (.var 2)))
                                                              (.var 17)))
                                                          .leaf)
                                                   .leaf
                                                   (.call 0
                                                     (.fork
                                                       (.call 3 (.fork (.var 13) (.var 1)))
                                                       (.var 16)))
                                                   .leaf)
                                            .leaf
                                            (.call 5
                                              (.fork
                                                (.var 30)
                                                (.fork
                                                  (.fork
                                                    (.stem
                                                      (.stem (.stem (.stem (.stem .leaf)))))
                                                    (.fork
                                                      (.var 21)
                                                      (.fork
                                                        (.var 13)
                                                        (.fork (.var 13) (.var 6)))))
                                                  (.var 12))))
                                            .leaf))))
                                    .leaf
                                    .leaf)
                                  .leaf)
                                .leaf))
                            .leaf))))))
                .leaf
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 18: the rule `sortRefl`, argument `fork P (fork J payload)`.
For `J = sortEq Γ A B`: `A = B`, and check `sort Γ A`.
Any other `J` gives false. -/
def gtSortReflF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  (.case (.var 4)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.call 0 (.fork (.var 1) (.var 0)))
                        .leaf
                        (.call 5
                          (.fork
                            (.var 14)
                            (.fork (.fork (.stem .leaf) (.fork (.var 4) (.var 2))) (.var 11))))
                        .leaf)))
                  .leaf
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 19: the rule `sortSymm`, argument `fork P (fork J payload)`.
For `J = sortEq Γ A B`: check `sortEq Γ B A`.
Any other `J` gives false. -/
def gtSortSymmF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  (.case (.var 4)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.call 5
                        (.fork
                          (.var 13)
                          (.fork
                            (.fork
                              (.stem (.stem (.stem (.stem .leaf))))
                              (.fork (.var 3) (.fork (.var 0) (.var 1))))
                            (.var 10))))))
                  .leaf
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 20: the rule `sortTrans`, argument `fork P (fork J payload)`.
For `J = sortEq Γ A C` and payload `B`: check
`sortEq Γ A B` and `sortEq Γ B C`.
Any other `J` gives false. -/
def gtSortTransF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  (.case (.var 4)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.var 10)
                        .leaf
                        .leaf
                        (.case (.var 0)
                          .leaf
                          .leaf
                          (.case (.call 5
                                   (.fork
                                     (.var 17)
                                     (.fork
                                       (.fork
                                         (.stem (.stem (.stem (.stem .leaf))))
                                         (.fork (.var 7) (.fork (.var 5) (.var 3))))
                                       (.var 1))))
                            .leaf
                            (.call 5
                              (.fork
                                (.var 18)
                                (.fork
                                  (.fork
                                    (.stem (.stem (.stem (.stem .leaf))))
                                    (.fork (.var 8) (.fork (.var 4) (.var 5))))
                                  (.var 1))))
                            .leaf)))))
                  .leaf
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 21: the rule `sortCong`, argument `fork P (fork J payload)`.
For `J = sortEq Γ ⟨S, σ⟩ ⟨S', τ⟩` with `P[S] = sort Δ`:
`S = S'`, and check `argsEq Γ σ σ τ Δ`.
Any other `J` gives false. -/
def gtSortCongF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  (.case (.var 4)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.var 1)
                        .leaf
                        .leaf
                        (.case (.var 2)
                          .leaf
                          .leaf
                          (.case (.call 0 (.fork (.var 3) (.var 1)))
                            .leaf
                            (.case (.call 1 (.fork (.var 4) (.var 18)))
                              .leaf
                              (.case (.var 0)
                                .leaf
                                .leaf
                                (.case (.var 1)
                                  (.call 5
                                    (.fork
                                      (.var 21)
                                      (.fork
                                        (.fork
                                          (.stem
                                            (.stem (.stem (.stem (.stem (.stem .leaf))))))
                                          (.fork
                                            (.var 11)
                                            (.fork
                                              (.var 6)
                                              (.fork (.var 6) (.fork (.var 4) (.var 0))))))
                                        (.var 18))))
                                  .leaf
                                  .leaf))
                              .leaf)
                            .leaf)))))
                  .leaf
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 22: the rule `sortAx`, argument `fork P (fork J payload)`.
For `J = sortEq Γ A B` and payload `k`, `σ` with
`P[k] = sortAx Δ A' B'`: `A'[σ] = A`, `B'[σ] = B`, and check `args Γ σ σ Δ`.
Any other `J` gives false. -/
def gtSortAxF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  (.case (.var 4)
                    .leaf
                    .leaf
                    (.case (.var 0)
                      .leaf
                      .leaf
                      (.case (.var 10)
                        .leaf
                        .leaf
                        (.case (.var 0)
                          .leaf
                          .leaf
                          (.case (.call 1 (.fork (.var 3) (.var 17)))
                            .leaf
                            (.case (.var 0)
                              .leaf
                              .leaf
                              (.case (.var 1)
                                .leaf
                                (.case (.var 0)
                                  .leaf
                                  (.case (.var 0)
                                    .leaf
                                    (.case (.var 0)
                                      (.case (.var 3)
                                        .leaf
                                        .leaf
                                        (.case (.var 0)
                                          .leaf
                                          .leaf
                                          (.case (.case (.call 0
                                                          (.fork
                                                            (.call 3
                                                              (.fork (.var 11) (.var 1)))
                                                            (.var 15)))
                                                   .leaf
                                                   (.call 0
                                                     (.fork
                                                       (.call 3 (.fork (.var 12) (.var 1)))
                                                       (.var 15)))
                                                   .leaf)
                                            .leaf
                                            (.call 5
                                              (.fork
                                                (.var 28)
                                                (.fork
                                                  (.fork
                                                    (.stem
                                                      (.stem (.stem (.stem (.stem .leaf)))))
                                                    (.fork
                                                      (.var 18)
                                                      (.fork
                                                        (.var 12)
                                                        (.fork (.var 12) (.var 4)))))
                                                  (.var 11))))
                                            .leaf)))
                                      .leaf
                                      .leaf)
                                    .leaf)
                                  .leaf)
                                .leaf))
                            .leaf)))))
                  .leaf
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 23: the rule `argsNil`, argument `fork P (fork J payload)`.
For `J = args Γ σ [] []`: check `ctx Γ`.
Any other `J` gives false. -/
def gtArgsNilF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  .leaf
                  (.case (.var 0)
                    (.case (.var 5)
                      .leaf
                      .leaf
                      (.case (.var 0)
                        .leaf
                        .leaf
                        (.case (.var 0)
                          .leaf
                          .leaf
                          (.case (.var 1)
                            (.case (.var 0)
                              (.call 5
                                (.fork
                                  (.var 16)
                                  (.fork (.fork .leaf (.fork .leaf (.var 5))) (.var 13))))
                              .leaf
                              .leaf)
                            .leaf
                            .leaf))))
                    .leaf
                    .leaf)
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 24: the rule `argsCons`, argument `fork P (fork J payload)`.
For `J = args Γ σ (t :: ts) (A :: Δ)`: check `tm Γ t A[σ]`
and `args Γ σ ts Δ`.
Any other `J` gives false. -/
def gtArgsConsF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  .leaf
                  (.case (.var 0)
                    (.case (.var 5)
                      .leaf
                      .leaf
                      (.case (.var 0)
                        .leaf
                        .leaf
                        (.case (.var 0)
                          .leaf
                          .leaf
                          (.case (.var 1)
                            .leaf
                            .leaf
                            (.case (.var 2)
                              .leaf
                              .leaf
                              (.case (.var 17)
                                .leaf
                                .leaf
                                (.case (.call 5
                                         (.fork
                                           (.var 22)
                                           (.fork
                                             (.fork
                                               (.stem (.stem .leaf))
                                               (.fork
                                                 (.var 11)
                                                 (.fork
                                                   (.var 5)
                                                   (.call 3 (.fork (.var 9) (.var 3))))))
                                             (.var 1))))
                                  .leaf
                                  (.call 5
                                    (.fork
                                      (.var 23)
                                      (.fork
                                        (.fork
                                          (.stem (.stem (.stem (.stem (.stem .leaf)))))
                                          (.fork
                                            (.var 12)
                                            (.fork (.var 10) (.fork (.var 5) (.var 3)))))
                                        (.var 1))))
                                  .leaf)))))))
                    .leaf
                    .leaf)
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 25: the rule `argsEqNil`, argument `fork P (fork J payload)`.
For `J = argsEq Γ σ [] [] []`: check `ctx Γ`.
Any other `J` gives false. -/
def gtArgsEqNilF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  .leaf
                  (.case (.var 0)
                    .leaf
                    (.case (.var 0)
                      (.case (.var 6)
                        .leaf
                        .leaf
                        (.case (.var 0)
                          .leaf
                          .leaf
                          (.case (.var 0)
                            .leaf
                            .leaf
                            (.case (.var 0)
                              .leaf
                              .leaf
                              (.case (.var 3)
                                (.case (.var 1)
                                  (.case (.var 0)
                                    (.call 5
                                      (.fork
                                        (.var 19)
                                        (.fork (.fork .leaf (.fork .leaf (.var 7))) (.var 16))))
                                    .leaf
                                    .leaf)
                                  .leaf
                                  .leaf)
                                .leaf
                                .leaf)))))
                      .leaf
                      .leaf)
                    .leaf)
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 26: the rule `argsEqCons`, argument `fork P (fork J payload)`.
For `J = argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ)`: check
`tmEq Γ s t A[σ]` and `argsEq Γ σ ss ts Δ`.
Any other `J` gives false. -/
def gtArgsEqConsF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          .leaf
          (.case (.var 0)
            .leaf
            (.case (.var 0)
              .leaf
              (.case (.var 0)
                .leaf
                (.case (.var 0)
                  .leaf
                  (.case (.var 0)
                    .leaf
                    (.case (.var 0)
                      (.case (.var 6)
                        .leaf
                        .leaf
                        (.case (.var 0)
                          .leaf
                          .leaf
                          (.case (.var 0)
                            .leaf
                            .leaf
                            (.case (.var 0)
                              .leaf
                              .leaf
                              (.case (.var 3)
                                .leaf
                                .leaf
                                (.case (.var 3)
                                  .leaf
                                  .leaf
                                  (.case (.var 4)
                                    .leaf
                                    .leaf
                                    (.case (.var 22)
                                      .leaf
                                      .leaf
                                      (.case (.call 5
                                               (.fork
                                                 (.var 27)
                                                 (.fork
                                                   (.fork
                                                     (.stem (.stem (.stem .leaf)))
                                                     (.fork
                                                       (.var 15)
                                                       (.fork
                                                         (.var 7)
                                                         (.fork
                                                           (.var 5)
                                                           (.call 3
                                                             (.fork (.var 13) (.var 3)))))))
                                                   (.var 1))))
                                        .leaf
                                        (.call 5
                                          (.fork
                                            (.var 28)
                                            (.fork
                                              (.fork
                                                (.stem
                                                  (.stem
                                                    (.stem (.stem (.stem (.stem .leaf))))))
                                                (.fork
                                                  (.var 16)
                                                  (.fork
                                                    (.var 14)
                                                    (.fork (.var 7) (.fork (.var 5) (.var 3))))))
                                              (.var 1))))
                                        .leaf)))))))))
                      .leaf
                      .leaf)
                    .leaf)
                  .leaf)
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 27: `ds.getD i default` on a coded list of derivations. Argument `fork (num i) ds`. -/
def gtGetDF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.call 1 (.fork (.var 1) (.var 0))) (.fork .leaf .leaf) (.var 0) .leaf))

/-- Function 28: `checkDecl`. Argument `fork Q (fork D ds)`. -/
def gtDeclF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        .leaf
        .leaf
        (.case (.var 1)
          (.call 5
            (.fork
              (.var 5)
              (.fork (.fork .leaf (.fork .leaf (.var 0))) (.call 27 (.fork .leaf (.var 2))))))
          (.case (.var 0)
            (.case (.var 1)
              .leaf
              .leaf
              (.case (.call 5
                       (.fork
                         (.var 8)
                         (.fork
                           (.fork .leaf (.fork .leaf (.var 1)))
                           (.call 27 (.fork .leaf (.var 5))))))
                .leaf
                (.call 5
                  (.fork
                    (.var 9)
                    (.fork
                      (.fork (.stem .leaf) (.fork (.var 2) (.var 1)))
                      (.call 27 (.fork (.stem .leaf) (.var 6))))))
                .leaf))
            (.case (.var 0)
              (.case (.var 2)
                .leaf
                .leaf
                (.case (.var 0)
                  .leaf
                  .leaf
                  (.case (.var 0)
                    .leaf
                    .leaf
                    (.case (.case (.case (.call 5
                                           (.fork
                                             (.var 13)
                                             (.fork
                                               (.fork .leaf (.fork .leaf (.var 5)))
                                               (.call 27 (.fork .leaf (.var 10))))))
                                    .leaf
                                    (.call 5
                                      (.fork
                                        (.var 14)
                                        (.fork
                                          (.fork (.stem .leaf) (.fork (.var 6) (.var 1)))
                                          (.call 27 (.fork (.stem .leaf) (.var 11))))))
                                    .leaf)
                             .leaf
                             (.call 5
                               (.fork
                                 (.var 14)
                                 (.fork
                                   (.fork
                                     (.stem (.stem .leaf))
                                     (.fork (.var 6) (.fork (.var 4) (.var 1))))
                                   (.call 27 (.fork (.stem (.stem .leaf)) (.var 11))))))
                             .leaf)
                      .leaf
                      (.call 5
                        (.fork
                          (.var 14)
                          (.fork
                            (.fork
                              (.stem (.stem .leaf))
                              (.fork (.var 6) (.fork (.var 2) (.var 1))))
                            (.call 27 (.fork (.stem (.stem (.stem .leaf))) (.var 11))))))
                      .leaf))))
              (.case (.var 0)
                (.case (.var 3)
                  .leaf
                  .leaf
                  (.case (.var 0)
                    .leaf
                    .leaf
                    (.case (.case (.call 5
                                    (.fork
                                      (.var 12)
                                      (.fork
                                        (.fork .leaf (.fork .leaf (.var 3)))
                                        (.call 27 (.fork .leaf (.var 9))))))
                             .leaf
                             (.call 5
                               (.fork
                                 (.var 13)
                                 (.fork
                                   (.fork (.stem .leaf) (.fork (.var 4) (.var 2)))
                                   (.call 27 (.fork (.stem .leaf) (.var 10))))))
                             .leaf)
                      .leaf
                      (.call 5
                        (.fork
                          (.var 13)
                          (.fork
                            (.fork (.stem .leaf) (.fork (.var 4) (.var 1)))
                            (.call 27 (.fork (.stem (.stem .leaf)) (.var 10))))))
                      .leaf)))
                .leaf
                .leaf)
              .leaf)
            .leaf)
          .leaf))))

/-- Function 29: `presLoop`. Argument `fork pre (fork rest dss)`. -/
def gtLoopF : Tree.FO :=
  (.case (.var 0)
    .leaf
    .leaf
    (.case (.var 0)
      .leaf
      .leaf
      (.case (.var 1)
        (.stem .leaf)
        .leaf
        (.case (.call 28
                 (.fork (.var 5) (.fork (.var 1) (.case (.var 2) .leaf .leaf (.var 1)))))
          .leaf
          (.call 29
            (.fork
              (.call 2 (.fork (.var 6) (.fork (.var 2) .leaf)))
              (.fork (.var 1) (.case (.var 3) .leaf .leaf (.var 0)))))
          .leaf))))

/-- Function 30: `checkPres`. Argument `fork P dss`. -/
def gtPresF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.call 29 (.fork .leaf (.fork (.var 1) (.var 0)))))

def gtProg : List Tree.FO :=
  [gtEqF,
   gtNthF,
   gtAppF,
   gtSubstF,
   gtSubstLF,
   gtChkF,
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
   gtGetDF,
   gtDeclF,
   gtLoopF,
   gtPresF]

/-! ### The program is well formed -/

/-- `Tree.WFE` as a Boolean function. -/
def gtWfeB (L : Nat) : Tree.FO → Nat → Bool
  | .var i, k => decide (i < k)
  | .leaf, _ => true
  | .stem e, k => gtWfeB L e k
  | .fork a b, k => gtWfeB L a k && gtWfeB L b k
  | .case e e0 e1 e2, k =>
    gtWfeB L e k && gtWfeB L e0 k && gtWfeB L e1 (k + 1) && gtWfeB L e2 (k + 2)
  | .call f e, k => decide (f < L) && gtWfeB L e k

theorem gtWfeB_sound (L : Nat) : ∀ (e : Tree.FO) (k : Nat), gtWfeB L e k = true → Tree.WFE L e k
  | .var i, k, h => by simpa [gtWfeB, Tree.WFE] using h
  | .leaf, _, _ => by simp [Tree.WFE]
  | .stem e, k, h => by
    simp only [gtWfeB] at h
    simp only [Tree.WFE]
    exact gtWfeB_sound L e k h
  | .fork a b, k, h => by
    simp only [gtWfeB, Bool.and_eq_true] at h
    simp only [Tree.WFE]
    exact ⟨gtWfeB_sound L a k h.1, gtWfeB_sound L b k h.2⟩
  | .case e e0 e1 e2, k, h => by
    simp only [gtWfeB, Bool.and_eq_true] at h
    simp only [Tree.WFE]
    exact ⟨gtWfeB_sound L e k h.1.1.1, gtWfeB_sound L e0 k h.1.1.2, gtWfeB_sound L e1 _ h.1.2,
      gtWfeB_sound L e2 _ h.2⟩
  | .call f e, k, h => by
    simp only [gtWfeB, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Tree.WFE]
    exact ⟨h.1, gtWfeB_sound L e k h.2⟩

theorem gtProg_wf : Tree.WFP gtProg := by
  intro f body h
  have hall : gtProg.all (fun b => gtWfeB gtProg.length b 1) = true := by decide +kernel
  exact gtWfeB_sound _ _ _ (List.all_eq_true.1 hall body (List.mem_of_getElem? h))

/-! ## Runs of the program -/

/-- Conjunction: run `e1`, and if it is true, `e2`. -/
theorem gt_and {Q : List Tree.FO} {env : List Tree} {e1 e2 : Tree.FO} {b1 b2 : Bool}
    (h1 : Tree.Run Q env e1 (gtBool b1))
    (h2 : b1 = true → Tree.Run Q (.leaf :: env) e2 (gtBool b2)) :
    Tree.Run Q env (.case e1 .leaf e2 .leaf) (gtBool (b1 && b2)) := by
  cases b1
  · exact Tree.Run.caseLeaf h1 Tree.Run.leaf
  · exact Tree.Run.caseStem h1 (h2 rfl)

theorem gt_and_false {Q : List Tree.FO} {env : List Tree} {e1 e2 : Tree.FO}
    (h1 : Tree.Run Q env e1 (gtBool false)) :
    Tree.Run Q env (.case e1 .leaf e2 .leaf) (gtBool false) :=
  Tree.Run.caseLeaf h1 Tree.Run.leaf

/-- One step of a run: a variable, a constructor, a `case` on a variable, a
call whose run is a hypothesis, a `case` on such a call, or a conjunction. -/
syntax "gt_step" : tactic
macro_rules
  | `(tactic| gt_step) => `(tactic| first
    | exact Tree.Run.var rfl
    | exact Tree.Run.leaf
    | refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    | refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    | refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    | refine Tree.Run.stem ?_
    | refine Tree.Run.fork ?_ ?_
    | refine Tree.Run.caseLeaf (Tree.Run.call ?_ rfl (by assumption)) ?_
    | refine Tree.Run.caseStem (Tree.Run.call ?_ rfl (by assumption)) ?_
    | refine Tree.Run.caseFork (Tree.Run.call ?_ rfl (by assumption)) ?_
    | refine gt_and ?_ ?_
    | refine gt_and_false ?_
    | refine Tree.Run.call ?_ rfl (by assumption)
    | intro _)

/-! ### Helpers -/

theorem gtEq_run : ∀ a b : Tree, Tree.Run gtProg [.fork a b] gtEqF (gtBool (decide (a = b)))
  | .leaf, .leaf => by repeat gt_step
  | .leaf, .stem _ => by repeat gt_step
  | .leaf, .fork _ _ => by repeat gt_step
  | .stem _, .leaf => by repeat gt_step
  | .stem a, .stem b => by
    have ih := gtEq_run a b
    simp only [Tree.stem.injEq]
    repeat gt_step
  | .stem _, .fork _ _ => by repeat gt_step
  | .fork _ _, .leaf => by repeat gt_step
  | .fork _ _, .stem _ => by repeat gt_step
  | .fork a1 a2, .fork b1 b2 => by
    have ih1 := gtEq_run a1 b1
    have ih2 := gtEq_run a2 b2
    have e : decide (Tree.fork a1 a2 = Tree.fork b1 b2) =
        (decide (a1 = b1) && decide (a2 = b2)) := by
      simp only [Tree.fork.injEq, Bool.decide_and]
    rw [e]
    repeat gt_step

theorem gtNth_run {α : Type} (f : α → Tree) :
    ∀ (l : List α) (k : Nat) (o : Option α), l[k]? = o →
    Tree.Run gtProg [.fork (Tree.num k) (Tree.encEnv (l.map f))] gtNthF (gtOpt f o)
  | [], k, o, h => by
    simp only [List.getElem?_nil] at h
    subst h
    repeat gt_step
  | x :: l, 0, o, h => by
    simp only [List.getElem?_cons_zero] at h
    subst h
    repeat gt_step
  | x :: l, k + 1, o, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := gtNth_run f l k o h
    repeat gt_step

theorem gtApp_run {α : Type} (f : α → Tree) : ∀ (l1 l2 : List α),
    Tree.Run gtProg [.fork (Tree.encEnv (l1.map f)) (Tree.encEnv (l2.map f))] gtAppF
      (Tree.encEnv ((l1 ++ l2).map f))
  | [], l2 => by repeat gt_step
  | x :: l1, l2 => by
    have ih := gtApp_run f l1 l2
    repeat gt_step

mutual
theorem gtSubst_run (σ : List Tm) : ∀ t : Tm,
    Tree.Run gtProg [.fork (gtTms σ) (gtTm t)] gtSubstF (gtTm (t.subst σ))
  | .var i => by
    have hn := gtNth_run gtTm σ i σ[i]? rfl
    rw [← gtTms_encEnv] at hn
    cases h : σ[i]? with
    | none =>
      rw [h] at hn
      have e : (Tm.var i).subst σ = .var i := by simp [List.getD_eq_getElem?_getD, h]
      rw [e]
      repeat gt_step
    | some u =>
      rw [h] at hn
      have e : (Tm.var i).subst σ = u := by simp [List.getD_eq_getElem?_getD, h]
      rw [e]
      repeat gt_step
  | .op f ts => by
    have ih := gtSubstL_run σ ts
    have e : (Tm.op f ts).subst σ = .op f (Tm.substL σ ts) := by simp only [Tm.subst]
    rw [e]
    repeat gt_step
theorem gtSubstL_run (σ : List Tm) : ∀ ts : List Tm,
    Tree.Run gtProg [.fork (gtTms σ) (gtTms ts)] gtSubstLF (gtTms (Tm.substL σ ts))
  | [] => by
    have e : Tm.substL σ [] = [] := by simp only [Tm.substL]
    rw [e]
    repeat gt_step
  | t :: ts => by
    have ih1 := gtSubst_run σ t
    have ih2 := gtSubstL_run σ ts
    have e : Tm.substL σ (t :: ts) = t.subst σ :: Tm.substL σ ts := by simp only [Tm.substL]
    rw [e]
    repeat gt_step
end

theorem gtSubstS_run (σ : List Tm) (A : Srt) :
    Tree.Run gtProg [.fork (gtTms σ) (gtSrt A)] gtSubstF (gtSrt (A.subst σ)) := by
  have h := gtSubst_run σ (.op A.sym A.args)
  have e : (Tm.op A.sym A.args).subst σ = .op A.sym (Tm.substL σ A.args) := by
    simp only [Tm.subst]
  rw [e] at h
  exact h

theorem gtEqTm_run (a b : Tm) :
    Tree.Run gtProg [.fork (gtTm a) (gtTm b)] gtEqF (gtBool (a.beq b)) := by
  have h := gtEq_run (gtTm a) (gtTm b)
  have e : decide (gtTm a = gtTm b) = a.beq b := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Tm.beq_iff, gtTm_eq]
  rwa [e] at h

theorem gtEqSrt_run (A B : Srt) :
    Tree.Run gtProg [.fork (gtSrt A) (gtSrt B)] gtEqF (gtBool (A.beq B)) := by
  have h := gtEq_run (gtSrt A) (gtSrt B)
  have e : decide (gtSrt A = gtSrt B) = A.beq B := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Srt.beq_iff, gtSrt_eq]
  rwa [e] at h

theorem gtEqNat_run (m n : Nat) :
    Tree.Run gtProg [.fork (Tree.num m) (Tree.num n)] gtEqF (gtBool (m == n)) := by
  have h := gtEq_run (Tree.num m) (Tree.num n)
  have e : decide (Tree.num m = Tree.num n) = (m == n) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, gt_num_eq]
  rwa [e] at h

theorem gtNthP_run (P : Pres) (k : Nat) (o : Option Decl) (h : P[k]? = o) :
    Tree.Run gtProg [.fork (Tree.num k) (gtPres P)] gtNthF (gtOpt gtDecl o) :=
  gtNth_run gtDecl P k o h

theorem gtNthC_run (Γ : Ctx) (i : Nat) (o : Option Srt) (h : Γ[i]? = o) :
    Tree.Run gtProg [.fork (Tree.num i) (gtCtx Γ)] gtNthF (gtOpt gtSrt o) :=
  gtNth_run gtSrt Γ i o h

/-! ### The rules -/

/-- What the checker does on a derivation `d`, for every goal. -/
def GtIH (P : Pres) (d : Deriv) : Prop :=
  ∀ J, Tree.Run gtProg [gtEnc P J d] gtChkF (gtBool (check P J d))

/-- The argument of a rule handler. -/
def gtArg (P : Pres) (J : Judgement) (pl : Tree) : Tree := .fork (gtPres P) (.fork (gtJ J) pl)

theorem gtTeleNil_run (P : Pres) (J : Judgement) :
    Tree.Run gtProg [gtArg P J .leaf] gtTeleNilF (gtBool (check P J .teleNil)) := by
  cases J with
  | tele Γ Δ => cases Δ <;> (simp only [check]; repeat gt_step)
  | _ => simp only [check]; repeat gt_step

theorem gtTeleCons_run (P : Pres) (dA dΔ : Deriv) (ihA : GtIH P dA) (ihΔ : GtIH P dΔ)
    (J : Judgement) :
    Tree.Run gtProg [gtArg P J (.fork (gtDeriv dA) (gtDeriv dΔ))] gtTeleConsF
      (gtBool (check P J (.teleCons dA dΔ))) := by
  cases J with
  | tele Γ Δ =>
    cases Δ with
    | nil => simp only [check]; repeat gt_step
    | cons A Δ =>
      have h1 := ihA (.sort Γ A)
      have h2 := ihΔ (.tele (Γ ++ [A]) Δ)
      have h3 := gtApp_run gtSrt Γ [A]
      simp only [check]
      repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtSortSym_run (P : Pres) (dσ : Deriv) (ih : GtIH P dσ) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv dσ)] gtSortSymF (gtBool (check P J (.sortSym dσ))) := by
  cases J with
  | sort Γ A =>
    obtain ⟨S, σ⟩ := A
    cases hS : P[S]? with
    | none =>
      have hn := gtNthP_run P S _ hS
      simp only [check, hS]
      repeat gt_step
    | some D =>
      have hn := gtNthP_run P S _ hS
      cases D with
      | sort Δ =>
        have h := ih (.args Γ σ σ Δ)
        simp only [check, hS]
        repeat gt_step
      | _ => simp only [check, hS]; repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtVar_run (P : Pres) (dΓ : Deriv) (ih : GtIH P dΓ) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv dΓ)] gtVarF (gtBool (check P J (.var dΓ))) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | var i =>
      have h := ih (.ctx Γ)
      cases hi : Γ[i]? with
      | none =>
        have hn := gtNthC_run Γ i _ hi
        simp only [check, hi]
        repeat gt_step
      | some B =>
        have hn := gtNthC_run Γ i _ hi
        have he := gtEqSrt_run B A
        simp only [check, hi]
        repeat gt_step
    | op f σ => simp only [check]; repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtOp_run (P : Pres) (dσ : Deriv) (ih : GtIH P dσ) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv dσ)] gtOpF (gtBool (check P J (.op dσ))) := by
  cases J with
  | tm Γ t A =>
    cases t with
    | op f σ =>
      cases hf : P[f]? with
      | none =>
        have hn := gtNthP_run P f _ hf
        simp only [check, hf]
        repeat gt_step
      | some D =>
        have hn := gtNthP_run P f _ hf
        cases D with
        | op Δ B =>
          have h1 := gtEqSrt_run (B.subst σ) A
          have h2 := gtSubstS_run σ B
          have h3 := ih (.args Γ σ σ Δ)
          simp only [check, hf]
          repeat gt_step
        | _ => simp only [check, hf]; repeat gt_step
    | var i => simp only [check]; repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtConv_run (P : Pres) (A : Srt) (dt dAB : Deriv) (iht : GtIH P dt) (ihAB : GtIH P dAB)
    (J : Judgement) :
    Tree.Run gtProg [gtArg P J (.fork (gtSrt A) (.fork (gtDeriv dt) (gtDeriv dAB)))] gtConvF
      (gtBool (check P J (.conv A dt dAB))) := by
  cases J with
  | tm Γ t B =>
    have h1 := iht (.tm Γ t A)
    have h2 := ihAB (.sortEq Γ A B)
    simp only [check]
    repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtRefl_run (P : Pres) (dt : Deriv) (ih : GtIH P dt) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv dt)] gtReflF (gtBool (check P J (.refl dt))) := by
  cases J with
  | tmEq Γ t u A =>
    have h1 := gtEqTm_run t u
    have h2 := ih (.tm Γ t A)
    simp only [check]
    repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtSymm_run (P : Pres) (d : Deriv) (ih : GtIH P d) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv d)] gtSymmF (gtBool (check P J (.symm d))) := by
  cases J with
  | tmEq Γ t u A =>
    have h := ih (.tmEq Γ u t A)
    simp only [check]
    repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtTrans_run (P : Pres) (u : Tm) (d1 d2 : Deriv) (ih1 : GtIH P d1) (ih2 : GtIH P d2)
    (J : Judgement) :
    Tree.Run gtProg [gtArg P J (.fork (gtTm u) (.fork (gtDeriv d1) (gtDeriv d2)))] gtTransF
      (gtBool (check P J (.trans u d1 d2))) := by
  cases J with
  | tmEq Γ t v A =>
    have h1 := ih1 (.tmEq Γ t u A)
    have h2 := ih2 (.tmEq Γ u v A)
    simp only [check]
    repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtConvEq_run (P : Pres) (A : Srt) (d dAB : Deriv) (ih : GtIH P d) (ihAB : GtIH P dAB)
    (J : Judgement) :
    Tree.Run gtProg [gtArg P J (.fork (gtSrt A) (.fork (gtDeriv d) (gtDeriv dAB)))] gtConvEqF
      (gtBool (check P J (.convEq A d dAB))) := by
  cases J with
  | tmEq Γ t u B =>
    have h1 := ih (.tmEq Γ t u A)
    have h2 := ihAB (.sortEq Γ A B)
    simp only [check]
    repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtOpCong_run (P : Pres) (d : Deriv) (ih : GtIH P d) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv d)] gtOpCongF (gtBool (check P J (.opCong d))) := by
  cases J with
  | tmEq Γ t u A =>
    cases t with
    | op f σ =>
      cases u with
      | op g τ =>
        have he := gtEqNat_run f g
        cases hf : P[f]? with
        | none =>
          have hn := gtNthP_run P f _ hf
          simp only [check, hf]
          repeat gt_step
        | some D =>
          have hn := gtNthP_run P f _ hf
          cases D with
          | op Δ B =>
            have h1 := gtEqSrt_run (B.subst σ) A
            have h2 := gtSubstS_run σ B
            have h3 := ih (.argsEq Γ σ σ τ Δ)
            simp only [check, hf]
            repeat gt_step
          | _ => simp only [check, hf]; repeat gt_step
      | var j => simp only [check]; repeat gt_step
    | var i => cases u <;> (simp only [check]; repeat gt_step)
  | _ => simp only [check]; repeat gt_step

theorem gtAx_run (P : Pres) (k : Nat) (σ : List Tm) (dσ : Deriv) (ih : GtIH P dσ)
    (J : Judgement) :
    Tree.Run gtProg [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))] gtAxF
      (gtBool (check P J (.ax k σ dσ))) := by
  cases J with
  | tmEq Γ t u A =>
    cases hk : P[k]? with
    | none =>
      have hn := gtNthP_run P k _ hk
      simp only [check, hk]
      repeat gt_step
    | some D =>
      have hn := gtNthP_run P k _ hk
      cases D with
      | ax Δ l r B =>
        have h1 := gtEqTm_run (l.subst σ) t
        have h2 := gtEqTm_run (r.subst σ) u
        have h3 := gtEqSrt_run (B.subst σ) A
        have h4 := gtSubst_run σ l
        have h5 := gtSubst_run σ r
        have h6 := gtSubstS_run σ B
        have h7 := ih (.args Γ σ σ Δ)
        simp only [check, hk]
        repeat gt_step
      | _ => simp only [check, hk]; repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtSortRefl_run (P : Pres) (d : Deriv) (ih : GtIH P d) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv d)] gtSortReflF (gtBool (check P J (.sortRefl d))) := by
  cases J with
  | sortEq Γ A B =>
    have h1 := gtEqSrt_run A B
    have h2 := ih (.sort Γ A)
    simp only [check]
    repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtSortSymm_run (P : Pres) (d : Deriv) (ih : GtIH P d) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv d)] gtSortSymmF (gtBool (check P J (.sortSymm d))) := by
  cases J with
  | sortEq Γ A B =>
    have h := ih (.sortEq Γ B A)
    simp only [check]
    repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtSortTrans_run (P : Pres) (B : Srt) (d1 d2 : Deriv) (ih1 : GtIH P d1) (ih2 : GtIH P d2)
    (J : Judgement) :
    Tree.Run gtProg [gtArg P J (.fork (gtSrt B) (.fork (gtDeriv d1) (gtDeriv d2)))] gtSortTransF
      (gtBool (check P J (.sortTrans B d1 d2))) := by
  cases J with
  | sortEq Γ A C =>
    have h1 := ih1 (.sortEq Γ A B)
    have h2 := ih2 (.sortEq Γ B C)
    simp only [check]
    repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtSortCong_run (P : Pres) (d : Deriv) (ih : GtIH P d) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv d)] gtSortCongF (gtBool (check P J (.sortCong d))) := by
  cases J with
  | sortEq Γ A B =>
    obtain ⟨S, σ⟩ := A
    obtain ⟨S', τ⟩ := B
    have he := gtEqNat_run S S'
    cases hS : P[S]? with
    | none =>
      have hn := gtNthP_run P S _ hS
      simp only [check, hS]
      repeat gt_step
    | some D =>
      have hn := gtNthP_run P S _ hS
      cases D with
      | sort Δ =>
        have h := ih (.argsEq Γ σ σ τ Δ)
        simp only [check, hS]
        repeat gt_step
      | _ => simp only [check, hS]; repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtSortAx_run (P : Pres) (k : Nat) (σ : List Tm) (dσ : Deriv) (ih : GtIH P dσ)
    (J : Judgement) :
    Tree.Run gtProg [gtArg P J (.fork (Tree.num k) (.fork (gtTms σ) (gtDeriv dσ)))] gtSortAxF
      (gtBool (check P J (.sortAx k σ dσ))) := by
  cases J with
  | sortEq Γ A B =>
    cases hk : P[k]? with
    | none =>
      have hn := gtNthP_run P k _ hk
      simp only [check, hk]
      repeat gt_step
    | some D =>
      have hn := gtNthP_run P k _ hk
      cases D with
      | sortAx Δ A' B' =>
        have h1 := gtEqSrt_run (A'.subst σ) A
        have h2 := gtEqSrt_run (B'.subst σ) B
        have h3 := gtSubstS_run σ A'
        have h4 := gtSubstS_run σ B'
        have h5 := ih (.args Γ σ σ Δ)
        simp only [check, hk]
        repeat gt_step
      | _ => simp only [check, hk]; repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtArgsNil_run (P : Pres) (dΓ : Deriv) (ih : GtIH P dΓ) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv dΓ)] gtArgsNilF (gtBool (check P J (.argsNil dΓ))) := by
  cases J with
  | args Γ σ ts Δ =>
    have h := ih (.ctx Γ)
    cases ts <;> cases Δ <;> (simp only [check]; repeat gt_step)
  | _ => simp only [check]; repeat gt_step

theorem gtArgsCons_run (P : Pres) (d ds : Deriv) (ih1 : GtIH P d) (ih2 : GtIH P ds)
    (J : Judgement) :
    Tree.Run gtProg [gtArg P J (.fork (gtDeriv d) (gtDeriv ds))] gtArgsConsF
      (gtBool (check P J (.argsCons d ds))) := by
  cases J with
  | args Γ σ ts Δ =>
    cases ts with
    | nil => simp only [check]; repeat gt_step
    | cons t ts =>
      cases Δ with
      | nil => simp only [check]; repeat gt_step
      | cons A Δ =>
        have h1 := ih1 (.tm Γ t (A.subst σ))
        have h2 := ih2 (.args Γ σ ts Δ)
        have h3 := gtSubstS_run σ A
        simp only [check]
        repeat gt_step
  | _ => simp only [check]; repeat gt_step

theorem gtArgsEqNil_run (P : Pres) (dΓ : Deriv) (ih : GtIH P dΓ) (J : Judgement) :
    Tree.Run gtProg [gtArg P J (gtDeriv dΓ)] gtArgsEqNilF
      (gtBool (check P J (.argsEqNil dΓ))) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    have h := ih (.ctx Γ)
    cases ss <;> cases ts <;> cases Δ <;> (simp only [check]; repeat gt_step)
  | _ => simp only [check]; repeat gt_step

theorem gtArgsEqCons_run (P : Pres) (d ds : Deriv) (ih1 : GtIH P d) (ih2 : GtIH P ds)
    (J : Judgement) :
    Tree.Run gtProg [gtArg P J (.fork (gtDeriv d) (gtDeriv ds))] gtArgsEqConsF
      (gtBool (check P J (.argsEqCons d ds))) := by
  cases J with
  | argsEq Γ σ ss ts Δ =>
    cases ss with
    | nil => cases ts <;> cases Δ <;> (simp only [check]; repeat gt_step)
    | cons s ss =>
      cases ts with
      | nil => cases Δ <;> (simp only [check]; repeat gt_step)
      | cons t ts =>
        cases Δ with
        | nil => simp only [check]; repeat gt_step
        | cons A Δ =>
          have h1 := ih1 (.tmEq Γ s t (A.subst σ))
          have h2 := ih2 (.argsEq Γ σ ss ts Δ)
          have h3 := gtSubstS_run σ A
          simp only [check]
          repeat gt_step
  | _ => simp only [check]; repeat gt_step

/-! ### The checker -/

/-- **The first-order checker computes `check`**, on every input. -/
theorem gtChk_run (P : Pres) (d : Deriv) : GtIH P d := by
  induction d with
  | teleNil => intro J; have h := gtTeleNil_run P J; repeat gt_step
  | teleCons dA dΔ ihA ihΔ =>
    intro J; have h := gtTeleCons_run P dA dΔ ihA ihΔ J; repeat gt_step
  | sortSym d ih => intro J; have h := gtSortSym_run P d ih J; repeat gt_step
  | var d ih => intro J; have h := gtVar_run P d ih J; repeat gt_step
  | op d ih => intro J; have h := gtOp_run P d ih J; repeat gt_step
  | conv A d1 d2 ih1 ih2 => intro J; have h := gtConv_run P A d1 d2 ih1 ih2 J; repeat gt_step
  | refl d ih => intro J; have h := gtRefl_run P d ih J; repeat gt_step
  | symm d ih => intro J; have h := gtSymm_run P d ih J; repeat gt_step
  | trans u d1 d2 ih1 ih2 => intro J; have h := gtTrans_run P u d1 d2 ih1 ih2 J; repeat gt_step
  | convEq A d1 d2 ih1 ih2 => intro J; have h := gtConvEq_run P A d1 d2 ih1 ih2 J; repeat gt_step
  | opCong d ih => intro J; have h := gtOpCong_run P d ih J; repeat gt_step
  | ax k σ d ih => intro J; have h := gtAx_run P k σ d ih J; repeat gt_step
  | sortRefl d ih => intro J; have h := gtSortRefl_run P d ih J; repeat gt_step
  | sortSymm d ih => intro J; have h := gtSortSymm_run P d ih J; repeat gt_step
  | sortTrans B d1 d2 ih1 ih2 =>
    intro J; have h := gtSortTrans_run P B d1 d2 ih1 ih2 J; repeat gt_step
  | sortCong d ih => intro J; have h := gtSortCong_run P d ih J; repeat gt_step
  | sortAx k σ d ih => intro J; have h := gtSortAx_run P k σ d ih J; repeat gt_step
  | argsNil d ih => intro J; have h := gtArgsNil_run P d ih J; repeat gt_step
  | argsCons d1 d2 ih1 ih2 => intro J; have h := gtArgsCons_run P d1 d2 ih1 ih2 J; repeat gt_step
  | argsEqNil d ih => intro J; have h := gtArgsEqNil_run P d ih J; repeat gt_step
  | argsEqCons d1 d2 ih1 ih2 =>
    intro J; have h := gtArgsEqCons_run P d1 d2 ih1 ih2 J; repeat gt_step

/-- **Exactness of the first-order checker**: on the code of `(P, J, d)` it
returns `gtBool (check P J d)` and nothing else. -/
theorem gtChk_run_iff (P : Pres) (J : Judgement) (d : Deriv) (r : Tree) :
    Tree.Run gtProg [gtEnc P J d] gtChkF r ↔ r = gtBool (check P J d) :=
  ⟨fun h => Tree.Run.det h (gtChk_run P d J), fun h => h ▸ gtChk_run P d J⟩

/-! ### The presentation checker -/

theorem gtGetD_run (i : Nat) (ds : List Deriv) :
    Tree.Run gtProg [.fork (Tree.num i) (gtDerivs ds)] gtGetDF (gtDeriv (ds.getD i default)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ds[i]? with
  | none =>
    have hn := gtNth_run gtDeriv ds i _ h
    repeat gt_step
  | some d =>
    have hn := gtNth_run gtDeriv ds i _ h
    repeat gt_step

theorem gtDecl_run (Q : Pres) (D : Decl) (ds : List Deriv) :
    Tree.Run gtProg [.fork (gtPres Q) (.fork (gtDecl D) (gtDerivs ds))] gtDeclF
      (gtBool (checkDecl Q D ds)) := by
  have g0 := gtGetD_run 0 ds
  have g1 := gtGetD_run 1 ds
  have g2 := gtGetD_run 2 ds
  have g3 := gtGetD_run 3 ds
  cases D with
  | sort Δ =>
    have c0 := gtChk_run Q (ds.getD 0 default) (.ctx Δ)
    simp only [checkDecl]
    repeat gt_step
  | op Δ B =>
    have c0 := gtChk_run Q (ds.getD 0 default) (.ctx Δ)
    have c1 := gtChk_run Q (ds.getD 1 default) (.sort Δ B)
    simp only [checkDecl]
    repeat gt_step
  | ax Δ l r A =>
    have c0 := gtChk_run Q (ds.getD 0 default) (.ctx Δ)
    have c1 := gtChk_run Q (ds.getD 1 default) (.sort Δ A)
    have c2 := gtChk_run Q (ds.getD 2 default) (.tm Δ l A)
    have c3 := gtChk_run Q (ds.getD 3 default) (.tm Δ r A)
    simp only [checkDecl]
    repeat gt_step
  | sortAx Δ A B =>
    have c0 := gtChk_run Q (ds.getD 0 default) (.ctx Δ)
    have c1 := gtChk_run Q (ds.getD 1 default) (.sort Δ A)
    have c2 := gtChk_run Q (ds.getD 2 default) (.sort Δ B)
    simp only [checkDecl]
    repeat gt_step

theorem gtLoop_run : ∀ (rest pre : Pres) (dss : List (List Deriv)),
    Tree.Run gtProg [.fork (gtPres pre) (.fork (gtPres rest) (gtDss dss))] gtLoopF
      (gtBool (presLoop pre rest dss))
  | [], pre, dss => by
    simp only [presLoop]
    repeat gt_step
  | D :: rest, pre, [] => by
    have h1 := gtDecl_run pre D []
    have h2 := gtLoop_run rest (pre ++ [D]) []
    have h3 := gtApp_run gtDecl pre [D]
    simp only [presLoop, List.headD, List.tail]
    repeat gt_step
  | D :: rest, pre, ds :: dss => by
    have h1 := gtDecl_run pre D ds
    have h2 := gtLoop_run rest (pre ++ [D]) dss
    have h3 := gtApp_run gtDecl pre [D]
    simp only [presLoop, List.headD, List.tail]
    repeat gt_step

theorem gtPres_run (P : Pres) (dss : List (List Deriv)) :
    Tree.Run gtProg [gtEncPres P dss] gtPresF (gtBool (checkPres P dss)) := by
  rw [checkPres_eq_presLoop]
  have h := gtLoop_run P [] dss
  repeat gt_step

/-- **Exactness of the first-order presentation checker.** -/
theorem gtPres_run_iff (P : Pres) (dss : List (List Deriv)) (r : Tree) :
    Tree.Run gtProg [gtEncPres P dss] gtPresF r ↔ r = gtBool (checkPres P dss) :=
  ⟨fun h => Tree.Run.det h (gtPres_run P dss), fun h => h ▸ gtPres_run P dss⟩

/-! ## The trees -/

theorem gt_exists_fn {f : Nat} {body : Tree.FO} (h : gtProg[f]? = some body) :
    ∃ C : Tree, ∀ a r, Tree.Run gtProg [a] body r ↔ Tree.Eval C a r := by
  obtain ⟨x, hx⟩ := Tree.fo_exact gtProg gtProg_wf
  obtain ⟨C, _, hC⟩ := hx f body h
  exact ⟨C, hC⟩

/-- **The GAT checker as a tree**: applied to `gtEnc P J d` it decides whether
`d` derives `J` in `P`. -/
noncomputable def gtCheckT : Tree := Classical.choose (gt_exists_fn (f := 5) (body := gtChkF) rfl)

theorem gtCheckT_run (a r : Tree) : Tree.Run gtProg [a] gtChkF r ↔ Tree.Eval gtCheckT a r :=
  Classical.choose_spec (gt_exists_fn (f := 5) (body := gtChkF) rfl) a r

/-- **The presentation checker as a tree.** -/
noncomputable def gtPresT : Tree := Classical.choose (gt_exists_fn (f := 30) (body := gtPresF) rfl)

theorem gtPresT_run (a r : Tree) : Tree.Run gtProg [a] gtPresF r ↔ Tree.Eval gtPresT a r :=
  Classical.choose_spec (gt_exists_fn (f := 30) (body := gtPresF) rfl) a r

/-- **The tree computes the checker exactly**: its only value on the code of
`(P, J, d)` is the Boolean `check P J d`. -/
theorem gtCheckT_spec (P : Pres) (J : Judgement) (d : Deriv) (r : Tree) :
    Tree.Eval gtCheckT (gtEnc P J d) r ↔ r = gtBool (check P J d) :=
  (gtCheckT_run _ _).symm.trans (gtChk_run_iff P J d r)

/-- **The tree accepts exactly the derivations the checker accepts.** -/
theorem gtCheckT_tt {P : Pres} {J : Judgement} {d : Deriv} :
    Tree.Eval gtCheckT (gtEnc P J d) Tree.tt ↔ check P J d = true := by
  rw [gtCheckT_spec]
  cases check P J d <;> simp [gtBool, Tree.tt]

/-- **The tree rejects exactly the derivations the checker rejects.** -/
theorem gtCheckT_ff {P : Pres} {J : Judgement} {d : Deriv} :
    Tree.Eval gtCheckT (gtEnc P J d) Tree.ff ↔ check P J d = false := by
  rw [gtCheckT_spec]
  cases check P J d <;> simp [gtBool, Tree.ff]

/-- On every input of the right shape the tree halts with `tt` or `ff`. -/
theorem gtCheckT_total (P : Pres) (J : Judgement) (d : Deriv) :
    Tree.Eval gtCheckT (gtEnc P J d) (gtBool (check P J d)) :=
  (gtCheckT_spec P J d _).2 rfl

/-- **Soundness of the tree**: what it accepts is derivable. -/
theorem gtCheckT_sound {P : Pres} {J : Judgement} {d : Deriv}
    (h : Tree.Eval gtCheckT (gtEnc P J d) Tree.tt) : Derivable P J :=
  check_sound d (gtCheckT_tt.1 h)

/-- **Completeness of the tree**: every derivable judgement has a derivation
that it accepts. -/
theorem gtCheckT_complete {P : Pres} {J : Judgement} (h : Derivable P J) :
    ∃ d, Tree.Eval gtCheckT (gtEnc P J d) Tree.tt :=
  let ⟨d, hd⟩ := check_complete h
  ⟨d, gtCheckT_tt.2 hd⟩

/-- **One tree checks derivations of every GAT**: derivability in `P` is the
existence of a derivation that `gtCheckT` accepts. -/
theorem derivable_iff_gtCheckT {P : Pres} {J : Judgement} :
    Derivable P J ↔ ∃ d, Tree.Eval gtCheckT (gtEnc P J d) Tree.tt :=
  ⟨gtCheckT_complete, fun ⟨_, h⟩ => gtCheckT_sound h⟩

theorem gtPresT_spec (P : Pres) (dss : List (List Deriv)) (r : Tree) :
    Tree.Eval gtPresT (gtEncPres P dss) r ↔ r = gtBool (checkPres P dss) :=
  (gtPresT_run _ _).symm.trans (gtPres_run_iff P dss r)

theorem gtPresT_tt {P : Pres} {dss : List (List Deriv)} :
    Tree.Eval gtPresT (gtEncPres P dss) Tree.tt ↔ checkPres P dss = true := by
  rw [gtPresT_spec]
  cases checkPres P dss <;> simp [gtBool, Tree.tt]

theorem gtPresT_ff {P : Pres} {dss : List (List Deriv)} :
    Tree.Eval gtPresT (gtEncPres P dss) Tree.ff ↔ checkPres P dss = false := by
  rw [gtPresT_spec]
  cases checkPres P dss <;> simp [gtBool, Tree.ff]

theorem gtPresT_total (P : Pres) (dss : List (List Deriv)) :
    Tree.Eval gtPresT (gtEncPres P dss) (gtBool (checkPres P dss)) :=
  (gtPresT_spec P dss _).2 rfl

/-- **Soundness of the presentation tree.** -/
theorem gtPresT_sound {P : Pres} {dss : List (List Deriv)}
    (h : Tree.Eval gtPresT (gtEncPres P dss) Tree.tt) : P.WF :=
  checkPres_sound (gtPresT_tt.1 h)

/-- **Completeness of the presentation tree.** -/
theorem gtPresT_complete {P : Pres} (h : P.WF) :
    ∃ dss, Tree.Eval gtPresT (gtEncPres P dss) Tree.tt :=
  let ⟨dss, hd⟩ := checkPres_complete h
  ⟨dss, gtPresT_tt.2 hd⟩

/-- **One tree checks presentations of every GAT.** -/
theorem wf_iff_gtPresT {P : Pres} : P.WF ↔ ∃ dss, Tree.Eval gtPresT (gtEncPres P dss) Tree.tt :=
  ⟨gtPresT_complete, fun ⟨_, h⟩ => gtPresT_sound h⟩

/-! ## Non-vacuity

The trees are obtained with `Classical.choose`, so Lean does not run them; the
examples go through the exactness theorems and the kernel evaluation of
`check` and `checkPres`. -/

open Examples

/-- **The tree accepts the derivation of `id ∘ (id ∘ f) = f`** in the theory of
categories (`Cat.idId_check`). -/
theorem gtCheckT_idId :
    Tree.Eval gtCheckT (gtEnc Cat.pres (.tmEq Cat.Γf Cat.lhs (v 2) (Cat.Hom (v 0) (v 1))) Cat.idId)
      Tree.tt :=
  gtCheckT_tt.2 Cat.idId_check

/-- The tree accepts the hand-written monoid derivation `Mon.unitMid`. -/
theorem gtCheckT_unitMid :
    Tree.Eval gtCheckT
      (gtEnc Mon.pres
        (.tmEq [Mon.M, Mon.M] (Mon.mul (Mon.mul (v 0) Mon.e) (v 1)) (Mon.mul (v 0) (v 1)) Mon.M)
        Mon.unitMid) Tree.tt :=
  gtCheckT_tt.2 Mon.unitMid_check

/-- The tree rejects the left unit law offered for `e x = e` (`Mon.wrong_rejected`). -/
theorem gtCheckT_wrong :
    Tree.Eval gtCheckT
      (gtEnc Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M)
        (axD Mon.pres [Mon.M] 3 [v 0]))
      Tree.ff :=
  gtCheckT_ff.2 Mon.wrong_rejected

/-- The presentation tree accepts the theory of categories with the
elaborator's derivations. -/
theorem gtPresT_cat : Tree.Eval gtPresT (gtEncPres Cat.pres (autoPres Cat.pres)) Tree.tt :=
  gtPresT_tt.2 (by decide +kernel)

/-- The presentation tree accepts the CwF fragment with its two conversions
(`CwF.dss`), and rejects it without them (`CwF.auto_fails`). -/
theorem gtPresT_cwf : Tree.Eval gtPresT (gtEncPres CwF.pres CwF.dss) Tree.tt ∧
    Tree.Eval gtPresT (gtEncPres CwF.pres (autoPres CwF.pres)) Tree.ff :=
  ⟨gtPresT_tt.2 (by decide +kernel), gtPresT_ff.2 CwF.auto_fails⟩

end Gat
end TreeCalculus

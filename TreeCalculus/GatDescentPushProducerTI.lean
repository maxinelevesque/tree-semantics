/-
# N3, image extension of the multi-variable producer: term images built at runtime

`GatDescentPushProducerMV` produces obligations for the one-sort unary/binary
family, but its operation branch never reads the morphism's images: it always
emits the identity-argument derivation `op (A_k)`. That is correct only for
images of the form `g (var 0, …, var (k-1))`. This file adds a new executed
producer whose operation branch reads the actual image term from the actual
encoded morphism and builds its typing derivation by recursion on that term.
All 18 earlier push files, the MV table `n3pMVProg` and the MV producer are
unchanged; the new table extends `n3pMVProg` by four functions.

**The executed builder** (function 103, with 104 for argument lists). On
argument `fork (fork Qt (fork Gt C)) t`, where `Qt = gtPres Q`,
`Gt = gtCtx Γ`, `C = gtDeriv c` and `t = gtTm u`:
- `var i`: looks up position `i` of the actual encoded context `Gt` (the
  accepted list lookup, function 1). In range (`i < |Γ|`) it returns
  `var C`; out of range it fails (`leaf`).
- `op g ts`: looks up `Q[g]` in the actual encoded `Qt` (function 1). If it
  is an operation declaration `op Δ B`, it recurses through the argument list
  against `Δ` (function 104), which fails unless `|ts| = |Δ|` and every
  argument builds; the result is `op (argsCons … (argsNil C))`. A missing
  index or a sort, axiom or sort-axiom declaration fails.
- The Lean specification is `n3pTITm`/`n3pTIArgs`. The builder never compares
  sorts: it is sound only where every operation declaration of `Q` it meets is
  of the one-sort form `op [s]^m s` (`n3pTITm_check`).

**The producer** (`n3pTIProg`, compiled entry `n3pTIProdT`, index 106) walks
the declarations of `P` and the images of `F` in lockstep (function 105).
- sort: the constant `sortSym (argsNil teleNil)`, as before;
- operation `op Δ B` with image `op t`: the translated context `gmCtx F Δ` is
  computed by the accepted program (function 36), its context derivation by
  the MV builder (function 100), and the builder 103 is run on `t`. A sort or
  `none` image fails;
- axiom: exactly the MV branch (translation by 36/33/33/35 and the unchanged
  search, function 97);
- `sortAx`, or fewer images than declarations: fail.
On success the output is `stem (n3pIReq Q F ds)`, the same request shape as
the MV producer.

**Proved.**
- `n3pTIProd_run`: a Run on every encoded input, output given by the Lean
  specification `n3pTILoopS`. `n3pTITm_run`/`n3pTIArgs_run`: the builder
  agrees with its specification on every encoded term.
- `n3pTITm_isSome`: the builder succeeds exactly on terms that are
  well-scoped and well-arity-typed over `Q` (`n3pTIWT`, a native decidable
  predicate: variables below `|Γ|`, heads that are operation declarations of
  `Q`, argument lists of the declared length).
- `n3pTITm_check`, `n3pTI_accepted`: in a one-sort setting, everything
  produced passes the original `check`, `gmCheck` and `gmRegular`.
- Family: `n3pTIMorph τu τb E` maps unary symbols to arbitrary terms `τu o`
  and binary symbols to arbitrary terms `τb b`. It contains every
  `n3pBMorph` (`n3pTIMorph_extends`, by `rfl`); the valid `f ↦ f ∘ f` is in
  it but in no `n3pBMorph` (`n3pTIFo_eq`, `n3pTIFo_notB`).
  `n3pTIFamily_iff`: production succeeds iff `n3pTIFamOK`, which says that
  every unary image is `n3pTIWT` in context length 1, every binary image in
  context length 2, and every translated source axiom declaration occurs, as
  an encoded tree, in `Q`. The image condition and the axiom-presence
  condition are separate conjuncts. `n3pTIFamOK` is decidable
  (`n3pTIFamDec`).
- `n3pTIFamily_accepted`: on the family, the produced list passes the
  original `gmCheck` and `gmRegular`.
- `n3pTIFlow_family_use`: production, the original checks, installation
  (target acceptance derived by `gmD_ok` inside `n3pInst_ok`) and use with the
  stored code `n3pUseT`, in one unique EvalC derivation, on the same
  request, state, code and counter as the MV flow. `n3pTIFlow_family_none`:
  if `n3pTIFamOK` fails, a unique `fork ff state`.

**Controls.**
- `f ↦ f ∘ f` (`n3pMVPo`, `n3pMVFo` of the MV file, where the MV producer's
  obligations were refused, `n3pMVFlow_outside`): now produced
  (`n3pTIo_prod`, also kernel-evaluated by `n3pTIGc_eq`), accepted by the
  original `gmCheck`/`gmRegular`, installed and used. The installed state
  carries the translated evidence `f (f x)` (`n3pTIo_carriedJ`), checked by
  `gmD_ok` (`n3pTIo_carried_check`). The later task `f (f (f x))` is answered
  `tt` with a builder-produced derivation; the identity-argument derivation is
  rejected for it (`n3pTIJ3_wrong`). Here `Q = P`, so the later task does not
  depend on the migration.
- An ill-scoped image `f ↦ f (var 1)`: `n3pTIWT` is false and production
  fails (`n3pTIbad_none`).
- Outside the family, another dimension: a presentation with a `sortAx`
  declaration and a valid morphism (`n3pTIx_valid`, `n3pTIx_regular`, a
  hand-written derivation). The producer has no `sortAx` branch, so it
  refuses (`n3pTIx_none`), and the composite returns a unique `fork ff state`
  (`n3pTIFlow_sortAx`). This is producer incompleteness, not an invalid
  morphism.

**Cost.** The producer's count is exactly its weight + 18, unique and linear
in FO steps (`n3pTIProdT_exec`). This is a relation on the producer's EvalC
only. It is not output size, serialized size or the receiver's checking
cost. The produced derivations are expanded trees: every `var` node carries a
full copy of the context derivation, which itself embeds the derivations of
all its prefixes. No bound is proved on derivation size, producer work or
input size.

**Not claimed.**
- No arbitrary GAT: dependent sorts, several sorts, sort-context images and
  `sortAx` are not supported. The family has one sort and source operation
  contexts of length 1 and 2.
- No raw-input totality: everything is on encoded inputs.
- `Q` and `F` are host-chosen, and encoding is unpriced.
- The stored code is fixed and copied; the counter is per lineage and
  forgeable; uses are unmetered; copies can be replayed. No authentication or
  physical bounds.
- This is an image-support extension only: no chain of two migrations, no
  family classification of the flow and no new priced layer.

For current scope, see the N3 page
(`docs/research/N3.md`).
-/
import TreeCalculus.GatDescentPushProducerMV

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Specification of the builder -/

mutual
/-- The typing derivation of `t` in context `Γ` over the context derivation
`c`, by recursion on `t`; one sort, no sort comparison. -/
def n3pTITm (Q : Pres) (Γ : Ctx) (c : Deriv) : Tm → Option Deriv
  | .var i => match Γ[i]? with
    | some _ => some (.var c)
    | none => none
  | .op f ts => match Q[f]? with
    | some (.op Δ _) => (n3pTIArgs Q Γ c ts Δ).map .op
    | some (.sort _) => none
    | some (.ax _ _ _ _) => none
    | some (.sortAx _ _ _) => none
    | none => none
/-- The argument derivation of `ts` against the declared context `Δ`. -/
def n3pTIArgs (Q : Pres) (Γ : Ctx) (c : Deriv) : List Tm → Ctx → Option Deriv
  | [], [] => some (.argsNil c)
  | [], _ :: _ => none
  | _ :: _, [] => none
  | t :: ts, _ :: Δ => match n3pTITm Q Γ c t, n3pTIArgs Q Γ c ts Δ with
    | some d, some ds => some (.argsCons d ds)
    | some _, none => none
    | none, _ => none
end

mutual
/-- **Native image condition**: well-scoped below `k` and well-arity-typed
over the operation declarations of `Q`. -/
def n3pTIWT (Q : Pres) (k : Nat) : Tm → Bool
  | .var i => decide (i < k)
  | .op f ts => match Q[f]? with
    | some (.op Δ _) => n3pTIWTL Q k ts Δ
    | some (.sort _) => false
    | some (.ax _ _ _ _) => false
    | some (.sortAx _ _ _) => false
    | none => false
def n3pTIWTL (Q : Pres) (k : Nat) : List Tm → Ctx → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | t :: ts, _ :: Δ => n3pTIWT Q k t && n3pTIWTL Q k ts Δ
end

def n3pTIOpCase : Option Deriv → Option (List Deriv) → Option (List Deriv)
  | some d, o => o.map (d :: ·)
  | none, _ => none

/-- What the executed producer computes: declarations of `P` and images in
lockstep; `F` is the whole morphism (used for translations). -/
def n3pTILoopS (Q : Pres) (F : GmMorph) : List Decl → List GmImg → Option (List Deriv)
  | [], _ => some []
  | _ :: _, [] => none
  | .sort _ :: rest, _ :: fs => (n3pTILoopS Q F rest fs).map (n3pPSortD :: ·)
  | .op Δ _ :: rest, .op t :: fs =>
    n3pTIOpCase (n3pTITm Q (gmCtx F Δ) (n3pMVCtxD (gmCtx F Δ).length) t) (n3pTILoopS Q F rest fs)
  | .op _ _ :: _, .sort _ :: _ => none
  | .op _ _ :: _, .none :: _ => none
  | .ax Γ l r A :: rest, _ :: fs =>
    n3pMVAxCase (n3pPFindT (n3pPKey F Γ l r A) 0 (Q.map gtDecl)) Γ.length (n3pTILoopS Q F rest fs)
  | .sortAx _ _ _ :: _, _ :: _ => none

/-! ## The executed builder and producer -/

/-- Function 103: the term builder; argument `fork (fork Qt (fork Gt C)) t`. -/
def n3pTITmF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 4) .leaf
          (.case (.call 1 (.fork (.var 0) (.var 2))) .leaf
            (.stem (.fork (Tree.quoteFO (Tree.num 3)) (.var 2)))
            .leaf)
          (.case (.call 1 (.fork (.var 1) (.var 5))) .leaf
            (.case (.var 0) .leaf .leaf
              (.case (.var 1) .leaf
                (.case (.var 0)
                  (.case (.var 1) .leaf .leaf
                    (.case (.call 104 (.fork (.var 13) (.fork (.var 6) (.var 1)))) .leaf
                      (.stem (.fork (Tree.quoteFO (Tree.num 4)) (.var 0)))
                      .leaf))
                  .leaf .leaf)
                .leaf))
            .leaf))))

/-- Function 104: the argument builder; argument `fork (fork Qt (fork Gt C)) (fork ts Δ)`. -/
def n3pTIArgsF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 4) .leaf .leaf
          (.case (.var 1)
            (.case (.var 0) (.stem (.fork (Tree.quoteFO (Tree.num 17)) (.var 2))) .leaf .leaf)
            .leaf
            (.case (.var 2) .leaf .leaf
              (.case (.call 103 (.fork (.var 11) (.var 3))) .leaf
                (.case (.call 104 (.fork (.var 12) (.fork (.var 3) (.var 1)))) .leaf
                  (.stem (.fork (Tree.quoteFO (Tree.num 18)) (.fork (.var 1) (.var 0))))
                  .leaf)
                .leaf))))))

/-- Recurse on `fork c (fork rest frest)` (function 105). -/
def n3pTIRec (ci ri fi : Nat) : Tree.FO := .call 105 (.fork (.var ci) (.fork (.var ri) (.var fi)))

/-- The search key at the axiom environment
`[A, r, b2, l, b1, Γ, u', u, body, tag, frest, g, rest, d, fl, pl, Fm, Qt, pfl, cfg, x]`. -/
def n3pTIKeyF : Tree.FO :=
  .fork (Tree.quoteFO (Tree.num 2))
    (.fork (.call 36 (.fork (.var 16) (.var 5)))
      (.fork (.call 33 (.fork (.var 16) (.var 3)))
        (.fork (.call 33 (.fork (.var 16) (.var 1)))
          (.call 35 (.fork (.var 16) (.var 0))))))

/-- Axiom branch, at `[u', u, body, tag, frest, g, rest, d, fl, pl, Fm, Qt, pfl, cfg, x]`. -/
def n3pTIAxF : Tree.FO :=
  .case (.var 2) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 97 (.fork n3pTIKeyF (.fork .leaf (.var 17))))
          .leaf
          (.case (n3pTIRec 20 13 11)
            .leaf
            (.stem (.fork
              (.fork (Tree.quoteFO (Tree.num 11))
                (.fork (.var 1) (.fork (n3pMVIdsE 7) (n3pMVArgsE 7))))
              (.var 0)))
            .leaf)
          .leaf)))

/-- Operation branch with an operation image, at
`[w, pay, gk, B, Δ, u, body, tag, frest, g, rest, d, fl, pl, Fm, Qt, pfl, cfg, x]`:
translate the context, build its derivation, run the builder on the image. -/
def n3pTIOpKF : Tree.FO :=
  .case (.fork (.call 36 (.fork (.var 14) (.var 4))) .leaf) .leaf .leaf
    (.case (.call 103 (.fork (.fork (.var 17) (.fork (.var 1) (n3pMVCtxE 1))) (.var 3)))
      .leaf
      (.case (n3pTIRec 20 13 11) .leaf (.stem (.fork (.var 1) (.var 0))) .leaf)
      .leaf)

/-- Operation branch, at `[u, body, tag, frest, g, rest, d, fl, pl, Fm, Qt, pfl, cfg, x]`:
the image must have tag 1 (`op`). -/
def n3pTIOpF : Tree.FO :=
  .case (.var 1) .leaf .leaf
    (.case (.var 6) .leaf .leaf
      (.case (.var 1) .leaf
        (.case (.var 0) n3pTIOpKF .leaf .leaf)
        .leaf))

/-- Function 105: the lockstep loop; argument `fork (fork Qt Fm) (fork pl fl)`. -/
def n3pTILoopF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.var 1) (.stem .leaf) .leaf
          (.case (.var 2) .leaf .leaf
            (.case (.var 3) .leaf .leaf
              (.case (.var 1)
                (.case (n3pTIRec 11 4 2) .leaf
                  (.stem (.fork (Tree.quoteFO (gtDeriv n3pPSortD)) (.var 0))) .leaf)
                (.case (.var 0) n3pTIOpF (.case (.var 0) n3pTIAxF .leaf .leaf) .leaf)
                .leaf))))))

/-- Function 106: the producer entry; argument `fork state (fork Qt Fm)`. -/
def n3pTIProdF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 4) .leaf .leaf
          (.case (.call 105 (.fork (.var 6) (.fork (.var 3) (.var 0)))) .leaf
            (.stem (.fork (.var 2) (.fork (.var 1) (.var 0))))
            .leaf))))

/-- The program: the unchanged MV table, then the builders at 103–104, the
loop at 105 and the entry at 106. -/
def n3pTIProg : List Tree.FO := n3pMVProg ++ [n3pTITmF, n3pTIArgsF, n3pTILoopF, n3pTIProdF]

def n3pTIProdT : Tree := Tree.fxEntry n3pTIProg 106

theorem n3pTIMVLen : n3pMVProg.length = 103 := by decide +kernel

theorem n3pTIProd_index : n3pTIProg[106]? = some n3pTIProdF := by
  unfold n3pTIProg
  rw [List.getElem?_append_right (by rw [n3pTIMVLen]; omega), n3pTIMVLen]
  rfl

theorem n3pTILift {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run n3pMVProg env e r) :
    Tree.Run n3pTIProg env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.Run.call ia _ ib
    unfold n3pTIProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

/-! ## The builder on every encoded term -/

/-- The builder's configuration `fork Qt (fork Gt C)`. -/
def n3pTIB (Q : Pres) (Γ : Ctx) (c : Deriv) : Tree := .fork (gtPres Q) (.fork (gtCtx Γ) (gtDeriv c))

mutual
theorem n3pTITm_run (Q : Pres) (Γ : Ctx) (c : Deriv) : ∀ t : Tm,
    Tree.Run n3pTIProg [.fork (n3pTIB Q Γ c) (gtTm t)] n3pTITmF (gtOpt gtDeriv (n3pTITm Q Γ c t))
  | .var i => by
    unfold n3pTITmF n3pTIB
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    cases hg : Γ[i]? with
    | none =>
      have hn := n3pTILift (n3pMVLift (gu_lift (gtNth_run gtSrt Γ i none hg)))
      rw [show n3pTITm Q Γ c (.var i) = none by simp [n3pTITm, hg]]
      exact Tree.Run.caseLeaf
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hn) Tree.Run.leaf
    | some B =>
      have hn := n3pTILift (n3pMVLift (gu_lift (gtNth_run gtSrt Γ i (some B) hg)))
      rw [show n3pTITm Q Γ c (.var i) = some (.var c) by simp [n3pTITm, hg]]
      exact Tree.Run.caseStem
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hn)
        (Tree.Run.stem (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)))
  | .op f ts => by
    unfold n3pTITmF n3pTIB
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    cases hQ : Q[f]? with
    | none =>
      have hn := n3pTILift (n3pMVLift (gu_lift (gtNth_run gtDecl Q f none hQ)))
      rw [show n3pTITm Q Γ c (.op f ts) = none by simp [n3pTITm, hQ]]
      exact Tree.Run.caseLeaf
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hn) Tree.Run.leaf
    | some D =>
      have hn := n3pTILift (n3pMVLift (gu_lift (gtNth_run gtDecl Q f (some D) hQ)))
      refine Tree.Run.caseStem
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hn) ?_
      cases D with
      | sort _ =>
        rw [show n3pTITm Q Γ c (.op f ts) = none by simp [n3pTITm, hQ]]
        refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
        exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf
      | op Δ _ =>
        have ha := n3pTIArgs_run Q Γ c ts Δ
        rw [show n3pTITm Q Γ c (.op f ts) = (n3pTIArgs Q Γ c ts Δ).map .op by simp [n3pTITm, hQ]]
        refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
        refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
        refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
        refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
        cases hA : n3pTIArgs Q Γ c ts Δ with
        | none =>
          rw [hA] at ha
          exact Tree.Run.caseLeaf
            (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
              (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ha) Tree.Run.leaf
        | some a =>
          rw [hA] at ha
          exact Tree.Run.caseStem
            (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
              (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ha)
            (Tree.Run.stem (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)))
      | ax _ _ _ _ =>
        rw [show n3pTITm Q Γ c (.op f ts) = none by simp [n3pTITm, hQ]]
        refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
        refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
        exact Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf
      | sortAx _ _ _ =>
        rw [show n3pTITm Q Γ c (.op f ts) = none by simp [n3pTITm, hQ]]
        refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
        refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
        exact Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf
theorem n3pTIArgs_run (Q : Pres) (Γ : Ctx) (c : Deriv) : ∀ (ts : List Tm) (Δ : Ctx),
    Tree.Run n3pTIProg [.fork (n3pTIB Q Γ c) (.fork (gtTms ts) (gtCtx Δ))] n3pTIArgsF
      (gtOpt gtDeriv (n3pTIArgs Q Γ c ts Δ))
  | [], [] => by
    rw [show n3pTIArgs Q Γ c [] [] = some (.argsNil c) by simp [n3pTIArgs]]
    unfold n3pTIArgsF n3pTIB
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.stem (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)))
  | [], A :: Δ => by
    rw [show n3pTIArgs Q Γ c [] (A :: Δ) = none by simp [n3pTIArgs]]
    unfold n3pTIArgsF n3pTIB
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    exact Tree.Run.caseFork (Tree.Run.var rfl) Tree.Run.leaf
  | t :: ts, [] => by
    rw [show n3pTIArgs Q Γ c (t :: ts) [] = none by simp [n3pTIArgs]]
    unfold n3pTIArgsF n3pTIB
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf
  | t :: ts, A :: Δ => by
    have ht := n3pTITm_run Q Γ c t
    have hr := n3pTIArgs_run Q Γ c ts Δ
    unfold n3pTIArgsF n3pTIB
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    cases h1 : n3pTITm Q Γ c t with
    | none =>
      rw [h1] at ht
      rw [show n3pTIArgs Q Γ c (t :: ts) (A :: Δ) = none by simp [n3pTIArgs, h1]]
      exact Tree.Run.caseLeaf
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ht) Tree.Run.leaf
    | some d =>
      rw [h1] at ht
      refine Tree.Run.caseStem
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ht) ?_
      cases h2 : n3pTIArgs Q Γ c ts Δ with
      | none =>
        rw [h2] at hr
        rw [show n3pTIArgs Q Γ c (t :: ts) (A :: Δ) = none by simp [n3pTIArgs, h1, h2]]
        exact Tree.Run.caseLeaf
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
            (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hr) Tree.Run.leaf
      | some ds =>
        rw [h2] at hr
        rw [show n3pTIArgs Q Γ c (t :: ts) (A :: Δ) = some (.argsCons d ds) by
          simp [n3pTIArgs, h1, h2]]
        exact Tree.Run.caseStem
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
            (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hr)
          (Tree.Run.stem (Tree.Run.fork (Tree.quoteFO_run _ _ _)
            (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))))
end

/-! ## Exact success condition of the builder -/

mutual
theorem n3pTITm_isSome (Q : Pres) (Γ : Ctx) (c : Deriv) :
    ∀ t : Tm, (n3pTITm Q Γ c t).isSome = n3pTIWT Q Γ.length t
  | .var i => by
    cases hg : Γ[i]? with
    | none =>
      have hi : ¬ i < Γ.length := Nat.not_lt.2 (List.getElem?_eq_none_iff.1 hg)
      simp [n3pTITm, n3pTIWT, hg, hi]
    | some _ =>
      have hi : i < Γ.length := (List.getElem?_eq_some_iff.1 hg).1
      simp [n3pTITm, n3pTIWT, hg, hi]
  | .op f ts => by
    cases hQ : Q[f]? with
    | none => simp [n3pTITm, n3pTIWT, hQ]
    | some D =>
      cases D with
      | op Δ _ =>
        have ih := n3pTIArgs_isSome Q Γ c ts Δ
        simp [n3pTITm, n3pTIWT, hQ, ih]
      | sort _ => simp [n3pTITm, n3pTIWT, hQ]
      | ax _ _ _ _ => simp [n3pTITm, n3pTIWT, hQ]
      | sortAx _ _ _ => simp [n3pTITm, n3pTIWT, hQ]
theorem n3pTIArgs_isSome (Q : Pres) (Γ : Ctx) (c : Deriv) :
    ∀ (ts : List Tm) (Δ : Ctx), (n3pTIArgs Q Γ c ts Δ).isSome = n3pTIWTL Q Γ.length ts Δ
  | [], [] => by simp [n3pTIArgs, n3pTIWTL]
  | [], _ :: _ => by simp [n3pTIArgs, n3pTIWTL]
  | _ :: _, [] => by simp [n3pTIArgs, n3pTIWTL]
  | t :: ts, _ :: Δ => by
    have ih1 := n3pTITm_isSome Q Γ c t
    have ih2 := n3pTIArgs_isSome Q Γ c ts Δ
    simp only [n3pTIWTL]
    rw [← ih1, ← ih2]
    cases h1 : n3pTITm Q Γ c t <;> cases h2 : n3pTIArgs Q Γ c ts Δ <;> simp [n3pTIArgs, h1, h2]
end

/-! ## Conversion-freeness and soundness of the builder -/

mutual
theorem n3pTITm_convFree {Q : Pres} {Γ : Ctx} {c : Deriv} :
    ∀ (t : Tm) (d : Deriv), n3pTITm Q Γ c t = some d → gmConvFree d = true
  | .var i, d, h => by
    cases hg : Γ[i]? with
    | none => simp [n3pTITm, hg] at h
    | some _ =>
      simp only [n3pTITm, hg, Option.some.injEq] at h
      subst h
      rfl
  | .op f ts, d, h => by
    cases hQ : Q[f]? with
    | none => simp [n3pTITm, hQ] at h
    | some D =>
      cases D with
      | op Δ _ =>
        cases ha : n3pTIArgs Q Γ c ts Δ with
        | none => simp [n3pTITm, hQ, ha] at h
        | some a =>
          simp [n3pTITm, hQ, ha] at h
          subst h
          exact n3pTIArgs_convFree ts Δ a ha
      | sort _ => simp [n3pTITm, hQ] at h
      | ax _ _ _ _ => simp [n3pTITm, hQ] at h
      | sortAx _ _ _ => simp [n3pTITm, hQ] at h
theorem n3pTIArgs_convFree {Q : Pres} {Γ : Ctx} {c : Deriv} :
    ∀ (ts : List Tm) (Δ : Ctx) (d : Deriv), n3pTIArgs Q Γ c ts Δ = some d → gmConvFree d = true
  | [], [], d, h => by
    simp only [n3pTIArgs, Option.some.injEq] at h
    subst h
    rfl
  | [], _ :: _, _, h => by simp [n3pTIArgs] at h
  | _ :: _, [], _, h => by simp [n3pTIArgs] at h
  | t :: ts, _ :: Δ, d, h => by
    cases h1 : n3pTITm Q Γ c t with
    | none => simp [n3pTIArgs, h1] at h
    | some d1 =>
      cases h2 : n3pTIArgs Q Γ c ts Δ with
      | none => simp [n3pTIArgs, h1, h2] at h
      | some d2 =>
        simp only [n3pTIArgs, h1, h2, Option.some.injEq] at h
        subst h
        show (gmConvFree d1 && gmConvFree d2) = true
        simp [n3pTITm_convFree t d1 h1, n3pTIArgs_convFree ts Δ d2 h2]
end

theorem n3pTISubst (σ : List Tm) : r15DescSort.subst σ = r15DescSort := rfl

mutual
/-- **Soundness of the builder**: in a one-sort setting (every operation
declaration of `Q` is `op [s]^m s`), what it builds passes the original `check`. -/
theorem n3pTITm_check {Q : Pres} {k : Nat} {c : Deriv} (hc : check Q (.ctx (n3pBCtx k)) c = true)
    (hQop : ∀ (f : Nat) (Δ : Ctx) (B : Srt), Q[f]? = some (.op Δ B) →
      Δ = n3pBCtx Δ.length ∧ B = r15DescSort) :
    ∀ (t : Tm) (d : Deriv), n3pTITm Q (n3pBCtx k) c t = some d →
      check Q (.tm (n3pBCtx k) t r15DescSort) d = true
  | .var i, d, h => by
    cases hg : (n3pBCtx k)[i]? with
    | none => simp [n3pTITm, hg] at h
    | some _ =>
      simp only [n3pTITm, hg, Option.some.injEq] at h
      subst h
      have hik : i < k := by
        have hl := (List.getElem?_eq_some_iff.1 hg).1
        simpa [n3pBCtx] using hl
      have hget : (n3pBCtx k)[i]? = some r15DescSort := n3pBCtx_get hik
      simp [check, hget, hc]
  | .op f ts, d, h => by
    cases hQ : Q[f]? with
    | none => simp [n3pTITm, hQ] at h
    | some D =>
      cases D with
      | op Δ B =>
        obtain ⟨hΔ, hB⟩ := hQop f Δ B hQ
        cases ha : n3pTIArgs Q (n3pBCtx k) c ts Δ with
        | none => simp [n3pTITm, hQ, ha] at h
        | some a =>
          simp [n3pTITm, hQ, ha] at h
          subst h
          have hargs := n3pTIArgs_check hc hQop ts Δ ts a ha hΔ
          subst hB
          simp only [check, hQ, Bool.and_eq_true]
          exact ⟨by simp [Srt.subst, r15DescSort, Tm.substL], hargs⟩
      | sort _ => simp [n3pTITm, hQ] at h
      | ax _ _ _ _ => simp [n3pTITm, hQ] at h
      | sortAx _ _ _ => simp [n3pTITm, hQ] at h
theorem n3pTIArgs_check {Q : Pres} {k : Nat} {c : Deriv} (hc : check Q (.ctx (n3pBCtx k)) c = true)
    (hQop : ∀ (f : Nat) (Δ : Ctx) (B : Srt), Q[f]? = some (.op Δ B) →
      Δ = n3pBCtx Δ.length ∧ B = r15DescSort) :
    ∀ (ts : List Tm) (Δ : Ctx) (σ : List Tm) (d : Deriv), n3pTIArgs Q (n3pBCtx k) c ts Δ = some d →
      Δ = n3pBCtx Δ.length → check Q (.args (n3pBCtx k) σ ts Δ) d = true
  | [], [], _, d, h, _ => by
    simp only [n3pTIArgs, Option.some.injEq] at h
    subst h
    exact hc
  | [], _ :: _, _, _, h, _ => by simp [n3pTIArgs] at h
  | _ :: _, [], _, _, h, _ => by simp [n3pTIArgs] at h
  | t :: ts, A :: Δ, σ, d, h, hΔ => by
    have hΔ' : A :: Δ = r15DescSort :: n3pBCtx Δ.length := hΔ
    obtain ⟨hA, hΔ2⟩ := List.cons.inj hΔ'
    subst hA
    cases h1 : n3pTITm Q (n3pBCtx k) c t with
    | none => simp [n3pTIArgs, h1] at h
    | some d1 =>
      cases h2 : n3pTIArgs Q (n3pBCtx k) c ts Δ with
      | none => simp [n3pTIArgs, h1, h2] at h
      | some d2 =>
        simp only [n3pTIArgs, h1, h2, Option.some.injEq] at h
        subst h
        have c1 := n3pTITm_check hc hQop t d1 h1
        have c2 := n3pTIArgs_check hc hQop ts Δ σ d2 h2 hΔ2
        show (check Q (.tm (n3pBCtx k) t (r15DescSort.subst σ)) d1 &&
          check Q (.args (n3pBCtx k) σ ts Δ) d2) = true
        rw [n3pTISubst σ]
        simp [c1, c2]
end

/-! ## The loop and the producer, on every encoded input -/

theorem n3pTILoop_run (Q : Pres) (F : GmMorph) : ∀ (P : List Decl) (G : List GmImg),
    Tree.Run n3pTIProg
      [.fork (.fork (gtPres Q) (guMorph F)) (.fork (gtPres P) (Tree.encEnv (G.map guImg)))]
      n3pTILoopF (gtOpt gtDerivs (n3pTILoopS Q F P G))
  | [], G => by
    rw [show n3pTILoopS Q F [] G = some [] from rfl]
    unfold n3pTILoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.stem Tree.Run.leaf)
  | D :: P, [] => by
    rw [show n3pTILoopS Q F (D :: P) [] = none by cases D <;> rfl]
    unfold n3pTILoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf
  | .sort Δ :: P, g :: G => by
    have ih := n3pTILoop_run Q F P G
    rw [show n3pTILoopS Q F (.sort Δ :: P) (g :: G) =
      (n3pTILoopS Q F P G).map (n3pPSortD :: ·) from rfl]
    unfold n3pTILoopF n3pTIRec
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    cases hS : n3pTILoopS Q F P G with
    | none =>
      rw [hS] at ih
      exact Tree.Run.caseLeaf
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ih) Tree.Run.leaf
    | some ds =>
      rw [hS] at ih
      exact Tree.Run.caseStem
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ih)
        (Tree.Run.stem (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)))
  | .op Δ B :: P, .sort A :: G => by
    rw [show n3pTILoopS Q F (.op Δ B :: P) (.sort A :: G) = none from rfl]
    unfold n3pTILoopF n3pTIOpF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf
  | .op Δ B :: P, .none :: G => by
    rw [show n3pTILoopS Q F (.op Δ B :: P) (.none :: G) = none from rfl]
    unfold n3pTILoopF n3pTIOpF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    exact Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf
  | .op Δ B :: P, .op t :: G => by
    have ih := n3pTILoop_run Q F P G
    have hΓ := n3pTILift (n3pMVLift (guCtx_run F Δ))
    have hc := n3pTILift (n3pMVCtx_run ((gmCtx F Δ).map gtSrt) 0)
    rw [List.length_map, Nat.zero_add] at hc
    have hb := n3pTITm_run Q (gmCtx F Δ) (n3pMVCtxD (gmCtx F Δ).length) t
    unfold n3pTIB at hb
    rw [show n3pTILoopS Q F (.op Δ B :: P) (.op t :: G) =
      n3pTIOpCase (n3pTITm Q (gmCtx F Δ) (n3pMVCtxD (gmCtx F Δ).length) t)
        (n3pTILoopS Q F P G) from rfl]
    unfold n3pTILoopF n3pTIOpF n3pTIOpKF n3pTIRec n3pMVCtxE
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.fork
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hΓ) Tree.Run.leaf) ?_
    cases hT : n3pTITm Q (gmCtx F Δ) (n3pMVCtxD (gmCtx F Δ).length) t with
    | none =>
      rw [hT] at hb
      exact Tree.Run.caseLeaf
        (Tree.Run.call (Tree.Run.fork
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl)
            (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)) rfl hc)))
          (Tree.Run.var rfl)) rfl hb)
        Tree.Run.leaf
    | some d0 =>
      rw [hT] at hb
      refine Tree.Run.caseStem
        (Tree.Run.call (Tree.Run.fork
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.fork (Tree.Run.var rfl)
            (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)) rfl hc)))
          (Tree.Run.var rfl)) rfl hb) ?_
      cases hS : n3pTILoopS Q F P G with
      | none =>
        rw [hS] at ih
        exact Tree.Run.caseLeaf
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
            (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ih) Tree.Run.leaf
      | some ds =>
        rw [hS] at ih
        exact Tree.Run.caseStem
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
            (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ih)
          (Tree.Run.stem (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)))
  | .ax Γ l r A :: P, g :: G => by
    have ih := n3pTILoop_run Q F P G
    have hs := n3pTILift (n3pMVSearch_run (n3pPKey F Γ l r A) (Q.map gtDecl) 0)
    have hΓ := n3pTILift (n3pMVLift (guCtx_run F Γ))
    have hl := n3pTILift (n3pMVLift (guTm_run F l))
    have hr := n3pTILift (n3pMVLift (guTm_run F r))
    have hA := n3pTILift (n3pMVLift (guSrt_run F A))
    have hI := n3pTILift (n3pMVIds_run (Γ.map gtSrt) 0)
    have hc := n3pTILift (n3pMVCtx_run (Γ.map gtSrt) 0)
    have ha := n3pTILift (n3pMVArgs_run (n3pMVCtxD Γ.length) (Γ.map gtSrt))
    rw [List.length_map] at hI ha
    rw [List.length_map, Nat.zero_add] at hc
    rw [show n3pTILoopS Q F (.ax Γ l r A :: P) (g :: G) =
      n3pMVAxCase (n3pPFindT (n3pPKey F Γ l r A) 0 (Q.map gtDecl)) Γ.length
        (n3pTILoopS Q F P G) from rfl]
    unfold n3pTILoopF n3pTIAxF n3pTIKeyF n3pTIRec n3pMVIdsE n3pMVArgsE n3pMVCtxE
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    cases hf : n3pPFindT (n3pPKey F Γ l r A) 0 (Q.map gtDecl) with
    | none =>
      rw [hf] at hs
      exact Tree.Run.caseLeaf
        (Tree.Run.call (Tree.Run.fork
          (Tree.Run.fork (Tree.quoteFO_run n3pTIProg _ (Tree.num 2))
          (Tree.Run.fork
            (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hΓ)
            (Tree.Run.fork
              (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hl)
              (Tree.Run.fork
                (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hr)
                (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hA)))))
          (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl))) rfl hs)
        Tree.Run.leaf
    | some j =>
      rw [hf] at hs
      refine Tree.Run.caseStem
        (Tree.Run.call (Tree.Run.fork
          (Tree.Run.fork (Tree.quoteFO_run n3pTIProg _ (Tree.num 2))
          (Tree.Run.fork
            (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hΓ)
            (Tree.Run.fork
              (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hl)
              (Tree.Run.fork
                (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hr)
                (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hA)))))
          (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl))) rfl hs) ?_
      cases hS : n3pTILoopS Q F P G with
      | none =>
        rw [hS] at ih
        exact Tree.Run.caseLeaf
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
            (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ih) Tree.Run.leaf
      | some ds =>
        rw [hS] at ih
        exact Tree.Run.caseStem
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
            (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl ih)
          (Tree.Run.stem (Tree.Run.fork
            (Tree.Run.fork (Tree.quoteFO_run _ _ _)
              (Tree.Run.fork (Tree.Run.var rfl)
                (Tree.Run.fork
                  (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl hI)
                  (Tree.Run.call (Tree.Run.fork
                    (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)) rfl hc)
                    (Tree.Run.var rfl)) rfl ha))))
            (Tree.Run.var rfl)))
  | .sortAx Δ A B :: P, g :: G => by
    rw [show n3pTILoopS Q F (.sortAx Δ A B :: P) (g :: G) = none from rfl]
    unfold n3pTILoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    exact Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf

/-- **The producer, on any encoded state and partial request.** -/
theorem n3pTIProd_run (code : Tree) (P : Pres) (al : Tree) (J : Judgement) (d : Deriv)
    (Q : Pres) (F : GmMorph) :
    Tree.Run n3pTIProg [.fork (n3pIState code P al J d) (n3pPReq Q F)] n3pTIProdF
      (gtOpt (fun ds => n3pIReq Q F ds) (n3pTILoopS Q F P F)) := by
  have hl := n3pTILoop_run Q F P F
  unfold n3pTIProdF n3pIState n3pPReq
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  cases hS : n3pTILoopS Q F P F with
  | none =>
    rw [hS] at hl
    exact Tree.Run.caseLeaf
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hl) Tree.Run.leaf
  | some ds =>
    rw [hS] at hl
    exact Tree.Run.caseStem
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hl)
      (Tree.Run.stem (Tree.Run.fork (Tree.Run.var rfl)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))))

/-! ## Compiled producer: count, uniqueness, linear bound -/

theorem n3pTITmF_vars : Tree.gcVarsLe n3pCV n3pTITmF = true := by decide +kernel
theorem n3pTIArgsF_vars : Tree.gcVarsLe n3pCV n3pTIArgsF = true := by decide +kernel
theorem n3pTILoopF_vars : Tree.gcVarsLe n3pCV n3pTILoopF = true := by decide +kernel
theorem n3pTIProdF_vars : Tree.gcVarsLe n3pCV n3pTIProdF = true := by decide +kernel

theorem n3pTIProg_vars : ∀ (f : Nat) (body : Tree.FO), n3pTIProg[f]? = some body →
    Tree.gcVarsLe n3pCV body = true := by
  intro f body hf
  have hm := List.mem_of_getElem? hf
  unfold n3pTIProg at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hm
    exact n3pMVProg_vars g body hg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact n3pTITmF_vars
    · exact n3pTIArgsF_vars
    · exact n3pTILoopF_vars
    · exact n3pTIProdF_vars

theorem n3pTIProg_length : n3pTIProg.length + 162 ≤ n3pCW := by decide +kernel

theorem n3pTIProdT_exec {x r : Tree} (h : Tree.Run n3pTIProg [x] n3pTIProdF r) :
    ∃ k w, Tree.gcRunC n3pTIProg [x] n3pTIProdF r k w ∧
      Tree.EvalC n3pTIProdT x r (w + 18) ∧ k ≤ w ∧ w ≤ n3pCW * k ∧
      ∀ r' m, Tree.EvalC n3pTIProdT x r' m → r' = r ∧ m = w + 18 := by
  obtain ⟨k, w, hw⟩ := Tree.gcRunC_of_run h
  have he : Tree.EvalC n3pTIProdT x r (w + 18) := gcEntry_sim n3pTIProd_index hw
  have hb := Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    n3pTIProg_length n3pTIProg_vars hw n3pTIProdF_vars
  refine ⟨k, w, hw, he, hb.1, hb.2, ?_⟩
  intro r' m hm
  exact hm.det he

/-! ## Positional reading of the specification -/

/-- What the producer emitted at one position, given the declaration and image there. -/
def n3pTIAt (Q : Pres) (F : GmMorph) : Decl → Option GmImg → Option Deriv → Prop
  | .sort _, gi, o => gi.isSome = true ∧ o = some n3pPSortD
  | .op Δ _, gi, o => ∃ t d, gi = some (.op t) ∧
      n3pTITm Q (gmCtx F Δ) (n3pMVCtxD (gmCtx F Δ).length) t = some d ∧ o = some d
  | .ax Γ l r A, gi, o => gi.isSome = true ∧
      ∃ j, n3pPFindT (n3pPKey F Γ l r A) 0 (Q.map gtDecl) = some j ∧ o = some (n3pMVAxD j Γ.length)
  | .sortAx _ _ _, _, _ => False

/-- The positional success condition. -/
def n3pTIGood (Q : Pres) (F : GmMorph) : Decl → Option GmImg → Prop
  | .sort _, gi => gi.isSome = true
  | .op Δ _, gi => ∃ t, gi = some (.op t) ∧
      (n3pTITm Q (gmCtx F Δ) (n3pMVCtxD (gmCtx F Δ).length) t).isSome = true
  | .ax Γ l r A, gi => gi.isSome = true ∧
      (n3pPFindT (n3pPKey F Γ l r A) 0 (Q.map gtDecl)).isSome = true
  | .sortAx _ _ _, _ => False

theorem n3pTILoopS_get (Q : Pres) (F : GmMorph) : ∀ (P : List Decl) (G : List GmImg) (ds : List Deriv),
    n3pTILoopS Q F P G = some ds → ∀ (k : Nat) (D : Decl), P[k]? = some D → n3pTIAt Q F D G[k]? ds[k]?
  | [], _, _, _, _, _, hk => by simp at hk
  | _ :: _, [], _, h, _, _, _ => by simp [n3pTILoopS] at h
  | .sort _ :: P, _ :: G, ds, h, k, D, hk => by
    cases hr : n3pTILoopS Q F P G with
    | none => simp [n3pTILoopS, hr] at h
    | some ds' =>
      have hds : ds = n3pPSortD :: ds' := by
        simp [n3pTILoopS, hr] at h
        first | exact h.symm | exact h
      subst hds
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact And.intro (by simp) (by simp)
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk ⊢
        exact n3pTILoopS_get Q F P G ds' hr k D hk
  | .op _ _ :: _, .sort _ :: _, _, h, _, _, _ => by simp [n3pTILoopS] at h
  | .op _ _ :: _, .none :: _, _, h, _, _, _ => by simp [n3pTILoopS] at h
  | .op Δ0 _ :: P, .op t0 :: G, ds, h, k, D, hk => by
    cases ht : n3pTITm Q (gmCtx F Δ0) (n3pMVCtxD (gmCtx F Δ0).length) t0 with
    | none => simp [n3pTILoopS, n3pTIOpCase, ht] at h
    | some d0 =>
      cases hr : n3pTILoopS Q F P G with
      | none => simp [n3pTILoopS, n3pTIOpCase, ht, hr] at h
      | some ds' =>
        have hds : ds = d0 :: ds' := by
          simp [n3pTILoopS, n3pTIOpCase, ht, hr] at h
          first | exact h.symm | exact h
        subst hds
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact Exists.intro t0 (Exists.intro d0 ⟨by simp, ht, by simp⟩)
        | succ k =>
          simp only [List.getElem?_cons_succ] at hk ⊢
          exact n3pTILoopS_get Q F P G ds' hr k D hk
  | .ax Γ0 l0 r0 A0 :: P, _ :: G, ds, h, k, D, hk => by
    cases hf : n3pPFindT (n3pPKey F Γ0 l0 r0 A0) 0 (Q.map gtDecl) with
    | none => simp [n3pTILoopS, n3pMVAxCase, hf] at h
    | some j =>
      cases hr : n3pTILoopS Q F P G with
      | none => simp [n3pTILoopS, n3pMVAxCase, hf, hr] at h
      | some ds' =>
        have hds : ds = n3pMVAxD j Γ0.length :: ds' := by
          simp [n3pTILoopS, n3pMVAxCase, hf, hr] at h
          first | exact h.symm | exact h
        subst hds
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact And.intro (by simp) (Exists.intro j ⟨hf, by simp⟩)
        | succ k =>
          simp only [List.getElem?_cons_succ] at hk ⊢
          exact n3pTILoopS_get Q F P G ds' hr k D hk
  | .sortAx _ _ _ :: _, _ :: _, _, h, _, _, _ => by simp [n3pTILoopS] at h

theorem n3pTIAt_good {Q : Pres} {F : GmMorph} :
    ∀ (D : Decl) (gi : Option GmImg) (o : Option Deriv), n3pTIAt Q F D gi o → n3pTIGood Q F D gi
  | .sort _, _, _, h => And.left h
  | .op _ _, _, _, h => by
    obtain ⟨t, d, hg, hT, -⟩ := h
    exact Exists.intro t ⟨hg, by simp [hT]⟩
  | .ax _ _ _ _, _, _, h => by
    obtain ⟨hg, j, hj, -⟩ := h
    exact And.intro hg (by simp [hj])
  | .sortAx _ _ _, _, _, h => False.elim h

theorem n3pTILoopS_some (Q : Pres) (F : GmMorph) : ∀ (P : List Decl) (G : List GmImg),
    (∀ (k : Nat) (D : Decl), P[k]? = some D → n3pTIGood Q F D G[k]?) →
      (n3pTILoopS Q F P G).isSome = true
  | [], _, _ => rfl
  | D0 :: P, [], h => by
    have h0 := h 0 D0 (by simp)
    cases D0 <;> simp [n3pTIGood] at h0
  | D0 :: P, g :: G, h => by
    have ih := n3pTILoopS_some Q F P G (fun k D hk => by
      have h1 := h (k + 1) D (by simpa using hk)
      simpa using h1)
    have h0 := h 0 D0 (by simp)
    simp only [List.getElem?_cons_zero] at h0
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 ih
    cases D0 with
    | sort _ => simp [n3pTILoopS, hds]
    | op Δ _ =>
      cases g with
      | op t =>
        obtain ⟨t', ht', hT⟩ := h0
        simp only [Option.some.injEq, GmImg.op.injEq] at ht'
        subst ht'
        obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 hT
        simp [n3pTILoopS, n3pTIOpCase, hd0, hds]
      | sort _ =>
        obtain ⟨t', ht', -⟩ := h0
        simp at ht'
      | none =>
        obtain ⟨t', ht', -⟩ := h0
        simp at ht'
    | ax _ _ _ _ =>
      obtain ⟨-, hf⟩ := h0
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hf
      simp [n3pTILoopS, n3pMVAxCase, hj, hds]
    | sortAx _ _ _ => exact False.elim h0

/-- **Exact positional success condition**, for every `Q`, `F`, `P` and image list. -/
theorem n3pTILoopS_iff (Q : Pres) (F : GmMorph) (P : List Decl) (G : List GmImg) :
    (n3pTILoopS Q F P G).isSome = true ↔
      ∀ (k : Nat) (D : Decl), P[k]? = some D → n3pTIGood Q F D G[k]? := by
  constructor
  · intro h k D hk
    obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 h
    exact n3pTIAt_good D _ _ (n3pTILoopS_get Q F P G ds hds k D hk)
  · exact n3pTILoopS_some Q F P G

/-! ## Acceptance by the original checker, one-sort setting -/

theorem n3pTISortImg {F : GmMorph} (hF0 : F[0]? = some (.sort r15DescSort)) :
    gmSortImg F 0 = r15DescSort := by
  simp [gmSortImg, hF0]

theorem n3pTISrt {F : GmMorph} (hF0 : F[0]? = some (.sort r15DescSort)) :
    gmSrt F r15DescSort = r15DescSort := by
  show gmSrtInst (r15DescSort.args.map (gmTm F)) (gmSortImg F 0) = r15DescSort
  rw [n3pTISortImg hF0]
  all_goals rfl

theorem n3pTICtx {F : GmMorph} (hF0 : F[0]? = some (.sort r15DescSort)) (m : Nat) :
    gmCtx F (n3pBCtx m) = n3pBCtx m := by
  unfold gmCtx n3pBCtx
  rw [List.map_replicate, n3pTISrt hF0]

theorem n3pTIBLen (m : Nat) : (n3pBCtx m).length = m := by simp [n3pBCtx]

theorem n3pTIKey {F : GmMorph} (hF0 : F[0]? = some (.sort r15DescSort)) (m : Nat) (l r : Tm) :
    n3pPKey F (n3pBCtx m) l r r15DescSort =
      gtDecl (.ax (n3pBCtx m) (gmTm F l) (gmTm F r) r15DescSort) := by
  unfold n3pPKey
  rw [n3pTICtx hF0 m, n3pTISrt hF0]

theorem n3pTIFind_get (key : Tree) : ∀ (l : List Tree) (p j : Nat),
    n3pPFindT key p l = some j → p ≤ j ∧ l[j - p]? = some key
  | [], _, _, h => by simp [n3pPFindT] at h
  | a :: l, p, j, h => by
    by_cases ha : a = key
    · rw [show n3pPFindT key p (a :: l) = some p from ite_eq_left ha] at h
      have hj : p = j := Option.some.inj h
      subst hj
      exact ⟨Nat.le_refl _, by simp [ha]⟩
    · rw [n3pPFind_cons_ne _ _ _ _ ha] at h
      obtain ⟨h1, h2⟩ := n3pTIFind_get key l (p + 1) j h
      refine ⟨by omega, ?_⟩
      rw [show j - p = (j - (p + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact h2

theorem n3pTIFind_decl (Q : Pres) {Γ : Ctx} {l r : Tm} {A : Srt} {j : Nat}
    (h : n3pPFindT (gtDecl (.ax Γ l r A)) 0 (Q.map gtDecl) = some j) :
    Q[j]? = some (.ax Γ l r A) := by
  obtain ⟨-, h2⟩ := n3pTIFind_get _ _ 0 j h
  rw [Nat.sub_zero, List.getElem?_map] at h2
  cases hQ : Q[j]? with
  | none =>
    rw [hQ] at h2
    simp at h2
  | some D =>
    rw [hQ] at h2
    simp at h2
    rw [n3pMVDecl_ax_inj Γ l r A D h2]

theorem n3pTISortD_check {Q : Pres} (hQs : Q[0]? = some (.sort [])) :
    check Q (.sort [] r15DescSort) n3pPSortD = true := by
  first
  | (have h1 : (check Q (.sort [] r15DescSort) n3pPSortD &&
        check Q (.tele [r15DescSort] []) .teleNil) = true := n3pMVCtx_check hQs 1
     rw [Bool.and_eq_true] at h1
     exact h1.1)
  | simp [check, hQs, r15DescSort, n3pPSortD]

/-- **Generic acceptance.** For one-sort `P` and `Q` (sort at position 0;
operations `op [s]^m s`; axioms in `[s]^m` at sort `s`), a scoped `Q`, a
shaped `F` whose first image is the sort, anything produced passes the
original `gmCheck` and `gmRegular`. -/
theorem n3pTI_accepted {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    (hQs : Q[0]? = some (.sort []))
    (hQop : ∀ (f : Nat) (Δ : Ctx) (B : Srt), Q[f]? = some (.op Δ B) →
      Δ = n3pBCtx Δ.length ∧ B = r15DescSort)
    (hQsc : Q.scoped = true)
    (hF0 : F[0]? = some (.sort r15DescSort))
    (hP : ∀ (k : Nat) (D : Decl), P[k]? = some D →
      (k = 0 ∧ D = .sort []) ∨ (∃ m, D = .op (n3pBCtx m) r15DescSort) ∨
        (∃ m l r, D = .ax (n3pBCtx m) l r r15DescSort))
    (hsh : gmShape P F = true)
    (h : n3pTILoopS Q F P F = some ds) :
    gmCheck P Q F ds = true ∧ gmRegular P ds = true := by
  have hat := n3pTILoopS_get Q F P F ds h
  have hget : ∀ (i : Nat) (d : Deriv), ds[i]? = some d → ds.getD i default = d :=
    fun i d hd => by simp [List.getD_eq_getElem?_getD, hd]
  refine ⟨?_, ?_⟩
  · simp only [gmCheck, Bool.and_eq_true]
    refine ⟨hsh, ?_⟩
    apply List.all_eq_true.2
    intro k hk
    have hlt := List.mem_range.1 hk
    obtain ⟨D, hDk⟩ : ∃ D, P[k]? = some D := ⟨_, List.getElem?_eq_getElem hlt⟩
    simp only [hDk]
    have hA := hat k D hDk
    rcases hP k D hDk with ⟨rfl, rfl⟩ | ⟨m, rfl⟩ | ⟨m, l, r, rfl⟩
    · have hd : ds[0]? = some n3pPSortD := And.right hA
      rw [hget 0 _ hd]
      show check Q (.sort (gmCtx F []) (gmSortImg F 0)) n3pPSortD = true
      rw [n3pTISortImg hF0]
      exact n3pTISortD_check hQs
    · obtain ⟨t, d, hFt, hT, hd⟩ := hA
      rw [hget k d hd]
      have himg : gmOpImg F k = t := by simp [gmOpImg, hFt]
      show check Q (.tm (gmCtx F (n3pBCtx m)) (gmOpImg F k) (gmSrt F r15DescSort)) d = true
      rw [himg, n3pTICtx hF0 m, n3pTISrt hF0]
      rw [n3pTICtx hF0 m, n3pTIBLen] at hT
      exact n3pTITm_check (n3pMVCtx_check hQs m) hQop t d hT
    · obtain ⟨-, j, hj, hd⟩ := hA
      rw [hget k _ hd]
      rw [n3pTIKey hF0] at hj
      have hQj := n3pTIFind_decl Q hj
      have hsc := Pres.scoped_get hQsc hQj
      simp only [Decl.scoped, Bool.and_eq_true] at hsc
      obtain ⟨⟨⟨-, hl⟩, hr⟩, -⟩ := hsc
      rw [n3pTIBLen] at hl hr
      show check Q (.tmEq (gmCtx F (n3pBCtx m)) (gmTm F l) (gmTm F r) (gmSrt F r15DescSort))
        (n3pMVAxD j (n3pBCtx m).length) = true
      rw [n3pTICtx hF0 m, n3pTISrt hF0, n3pTIBLen]
      exact n3pMVAxD_check hQs hQj hl hr
  · simp only [gmRegular]
    apply List.all_eq_true.2
    intro k hk
    have hlt := List.mem_range.1 hk
    obtain ⟨D, hDk⟩ : ∃ D, P[k]? = some D := ⟨_, List.getElem?_eq_getElem hlt⟩
    simp only [hDk]
    have hA := hat k D hDk
    rcases hP k D hDk with ⟨rfl, rfl⟩ | ⟨m, rfl⟩ | ⟨m, l, r, rfl⟩
    · have hd : ds[0]? = some n3pPSortD := And.right hA
      show gmConvFree (ds.getD 0 default) = true
      rw [hget 0 _ hd]
      all_goals rfl
    · obtain ⟨t, d, -, hT, hd⟩ := hA
      show gmConvFree (ds.getD k default) = true
      rw [hget k d hd]
      exact n3pTITm_convFree t d hT
    · rfl

/-! ## The family: arbitrary term images over the one-sort unary/binary signature -/

section family

variable {nu nb mu mb n : Nat}

def n3pTIUImg (τu : Fin nu → Tm) (o : Fin nu) : GmImg := .op (τu o)

def n3pTIBImg (τb : Fin nb → Tm) (b : Fin nb) : GmImg := .op (τb b)

/-- Unary symbol `o` maps to the term `τu o` (in context `[s]`), binary
symbol `b` to `τb b` (in context `[s, s]`); axioms have no image. -/
def n3pTIMorph (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    GmMorph :=
  .sort r15DescSort :: (List.ofFn (n3pTIUImg τu) ++
    (List.ofFn (n3pTIBImg τb) ++ E.map (fun _ => GmImg.none)))

/-- Every symbol-map morphism of the MV family is in this family. -/
theorem n3pTIMorph_extends (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    n3pBMorph σu σb E =
      n3pTIMorph (fun o => .op ((σu o).val + 1) [.var 0])
        (fun b => .op (mu + (σb b).val + 1) [.var 0, .var 1]) E := rfl

/-- The translated source axiom declaration. -/
def n3pTIAx (F : GmMorph)
    (q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n) : Decl :=
  .ax (n3pBCtx n) (gmTm F (n3pBEnc q.1)) (gmTm F (n3pBEnc q.2)) r15DescSort

theorem n3pTIAx_mem_iff (Q : Pres) (F : GmMorph)
    (q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n) :
    gtDecl (n3pTIAx F q) ∈ Q.map gtDecl ↔ n3pTIAx F q ∈ Q := by
  constructor
  · intro hm
    obtain ⟨D, hD, hDe⟩ := List.mem_map.1 hm
    have e : D = n3pTIAx F q := n3pMVDecl_ax_inj _ _ _ _ D hDe
    rw [← e]
    exact hD
  · intro hm
    exact List.mem_map.2 ⟨_, hm, rfl⟩

/-- **The exact success condition on the family.** Image scoping and arity
(first two conjuncts) are separate from translated-axiom presence (third),
which is decided on encoded trees. -/
def n3pTIFamOK (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n)) :
    Prop :=
  (∀ o : Fin nu, n3pTIWT (n3pBPres mu mb n E') 1 (τu o) = true) ∧
    (∀ b : Fin nb, n3pTIWT (n3pBPres mu mb n E') 2 (τb b) = true) ∧
      (∀ q ∈ E, gtDecl (n3pTIAx (n3pTIMorph τu τb E) q) ∈ (n3pBPres mu mb n E').map gtDecl)

def n3pTIFamDec (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n)) :
    Decidable (n3pTIFamOK τu τb E E') := by
  unfold n3pTIFamOK
  infer_instance

theorem n3pTIMorph_get_un (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (o : Fin nu) : (n3pTIMorph τu τb E)[o.val + 1]? = some (n3pTIUImg τu o) := by
  have hlt : o.val < (List.ofFn (n3pTIUImg τu)).length := by
    rw [List.length_ofFn]; exact o.isLt
  show (List.ofFn (n3pTIUImg τu) ++
    (List.ofFn (n3pTIBImg τb) ++ E.map (fun _ => GmImg.none)))[o.val]? = _
  rw [List.getElem?_append_left hlt, List.getElem?_ofFn, dite_eq_left o.isLt]
  all_goals rfl

theorem n3pTIMorph_get_bin (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (b : Fin nb) : (n3pTIMorph τu τb E)[nu + b.val + 1]? = some (n3pTIBImg τb b) := by
  have hge : (List.ofFn (n3pTIUImg τu)).length ≤ nu + b.val := by
    rw [List.length_ofFn]; exact Nat.le_add_right nu b.val
  have hlt : b.val < (List.ofFn (n3pTIBImg τb)).length := by
    rw [List.length_ofFn]; exact b.isLt
  show (List.ofFn (n3pTIUImg τu) ++
    (List.ofFn (n3pTIBImg τb) ++ E.map (fun _ => GmImg.none)))[nu + b.val]? = _
  rw [List.getElem?_append_right hge, List.length_ofFn, Nat.add_sub_cancel_left,
    List.getElem?_append_left hlt, List.getElem?_ofFn, dite_eq_left b.isLt]
  all_goals rfl

theorem n3pTIMorph_length (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    (n3pTIMorph τu τb E).length = (n3pBPres nu nb n E).length := by
  simp [n3pTIMorph, n3pBPres]

theorem n3pTIMorph_shape (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    gmShape (n3pBPres nu nb n E) (n3pTIMorph τu τb E) = true := by
  apply n3pBShape_of (n3pTIMorph_length τu τb E)
  intro k D hk
  rcases k with _ | k
  · simp only [n3pBPres, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst D
    exact ⟨_, rfl, rfl⟩
  · rcases n3pBPres_lookup E hk with ⟨o, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨hnk, _, _, rfl⟩
    · exact ⟨_, n3pTIMorph_get_un τu τb E o, rfl⟩
    · exact ⟨_, n3pTIMorph_get_bin τu τb E c, rfl⟩
    · obtain ⟨j, hj⟩ : ∃ j, k = nu + nb + j := ⟨k - (nu + nb), by omega⟩
      subst hj
      have hjE : j < E.length := by
        have hk' := lt_of_getElem?_some hk
        have hlen : (n3pBPres nu nb n E).length = nu + (nb + E.length) + 1 := by
          simp [n3pBPres] <;> omega
        omega
      have hge : (List.ofFn (n3pTIUImg τu)).length ≤ nu + nb + j := by
        rw [List.length_ofFn]; omega
      have hge' : (List.ofFn (n3pTIBImg τb)).length ≤
          nu + nb + j - (List.ofFn (n3pTIUImg τu)).length := by
        rw [List.length_ofFn, List.length_ofFn]; omega
      refine ⟨GmImg.none, ?_, rfl⟩
      show (List.ofFn (n3pTIUImg τu) ++ (List.ofFn (n3pTIBImg τb) ++
        E.map (fun _ => GmImg.none)))[nu + nb + j]? = some GmImg.none
      rw [List.getElem?_append_right hge, List.getElem?_append_right hge', List.getElem?_map]
      have hidx : nu + nb + j - (List.ofFn (n3pTIUImg τu)).length -
          (List.ofFn (n3pTIBImg τb)).length = j := by
        rw [List.length_ofFn, List.length_ofFn]; omega
      rw [hidx, List.getElem?_eq_getElem hjE]
      all_goals rfl

/-- The target is one-sort: its operation declarations are `op [s]^m s`. -/
theorem n3pTIPres_op
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n)) :
    ∀ (f : Nat) (Δ : Ctx) (B : Srt), (n3pBPres mu mb n E')[f]? = some (.op Δ B) →
      Δ = n3pBCtx Δ.length ∧ B = r15DescSort := by
  intro f Δ B h
  rcases f with _ | f
  · rw [n3pBPres_sort] at h
    simp at h
  · rcases n3pBPres_lookup E' h with ⟨_, _, hD⟩ | ⟨_, _, hD⟩ | ⟨_, _, _, hD⟩
    · obtain ⟨rfl, rfl⟩ := Decl.op.inj hD
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Decl.op.inj hD
      exact ⟨rfl, rfl⟩
    · simp [n3pBAx] at hD

/-- The source is one-sort. -/
theorem n3pTIPres_one
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)) :
    ∀ (k : Nat) (D : Decl), (n3pBPres nu nb n E)[k]? = some D →
      (k = 0 ∧ D = .sort []) ∨ (∃ m, D = .op (n3pBCtx m) r15DescSort) ∨
        (∃ m l r, D = .ax (n3pBCtx m) l r r15DescSort) := by
  intro k D h
  rcases k with _ | k
  · rw [n3pBPres_sort] at h
    exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  · rcases n3pBPres_lookup E h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, q, _, rfl⟩
    · exact Or.inr (Or.inl ⟨1, rfl⟩)
    · exact Or.inr (Or.inl ⟨2, rfl⟩)
    · exact Or.inr (Or.inr ⟨n, n3pBEnc q.1, n3pBEnc q.2, rfl⟩)

theorem n3pTIOpGood {Q : Pres} {F : GmMorph} (hF0 : F[0]? = some (.sort r15DescSort)) (m : Nat)
    (t : Tm) :
    (n3pTITm Q (gmCtx F (n3pBCtx m)) (n3pMVCtxD (gmCtx F (n3pBCtx m)).length) t).isSome =
      n3pTIWT Q m t := by
  rw [n3pTICtx hF0 m, n3pTITm_isSome, n3pTIBLen]

/-- **Exact production condition on the family.** -/
theorem n3pTIFamily_iff (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n)) :
    (n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E)
      (n3pTIMorph τu τb E)).isSome = true ↔ n3pTIFamOK τu τb E E' := by
  have hF0 : (n3pTIMorph τu τb E)[0]? = some (.sort r15DescSort) := rfl
  rw [n3pTILoopS_iff]
  unfold n3pTIFamOK
  constructor
  · intro hg
    refine ⟨fun o => ?_, fun b => ?_, fun q hq => ?_⟩
    · obtain ⟨t, ht, hT⟩ := hg (o.val + 1) _ (n3pBPres_un E o)
      rw [n3pTIMorph_get_un] at ht
      have e : τu o = t := by simpa [n3pTIUImg] using ht
      subst e
      have hT' : (n3pTITm (n3pBPres mu mb n E') (gmCtx (n3pTIMorph τu τb E) (n3pBCtx 1))
          (n3pMVCtxD (gmCtx (n3pTIMorph τu τb E) (n3pBCtx 1)).length) (τu o)).isSome = true := hT
      rwa [n3pTIOpGood hF0] at hT'
    · obtain ⟨t, ht, hT⟩ := hg (nu + b.val + 1) _ (n3pBPres_bin E b)
      rw [n3pTIMorph_get_bin] at ht
      have e : τb b = t := by simpa [n3pTIBImg] using ht
      subst e
      have hT' : (n3pTITm (n3pBPres mu mb n E') (gmCtx (n3pTIMorph τu τb E) (n3pBCtx 2))
          (n3pMVCtxD (gmCtx (n3pTIMorph τu τb E) (n3pBCtx 2)).length) (τb b)).isSome = true := hT
      rwa [n3pTIOpGood hF0] at hT'
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hq
      obtain ⟨-, hf⟩ := hg _ _ (n3pMVPres_ax E hj)
      rw [n3pTIKey hF0] at hf
      refine Decidable.byContradiction fun hn => ?_
      have hn' : gtDecl (.ax (n3pBCtx n) (gmTm (n3pTIMorph τu τb E) (n3pBEnc q.1))
          (gmTm (n3pTIMorph τu τb E) (n3pBEnc q.2)) r15DescSort) ∉
          (n3pBPres mu mb n E').map gtDecl := hn
      rw [n3pMVFind_none _ _ 0 hn'] at hf
      simp at hf
  · rintro ⟨hu, hb, hax⟩ k D hk
    rcases k with _ | k
    · rw [n3pBPres_sort] at hk
      obtain rfl : Decl.sort [] = D := Option.some.inj hk
      exact rfl
    · rcases n3pBPres_lookup E hk with ⟨o, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨_, q, hq, rfl⟩
      · refine Exists.intro (τu o) ⟨n3pTIMorph_get_un τu τb E o, ?_⟩
        have h1 := hu o
        rw [← n3pTIOpGood hF0 1] at h1
        exact h1
      · refine Exists.intro (τb b) ⟨n3pTIMorph_get_bin τu τb E b, ?_⟩
        have h1 := hb b
        rw [← n3pTIOpGood hF0 2] at h1
        exact h1
      · refine And.intro ?_ ?_
        · obtain ⟨I, hI, -⟩ := gmShape_get (n3pTIMorph_shape τu τb E) hk
          simp [hI]
        · have hk' : n3pPKey (n3pTIMorph τu τb E) (n3pBCtx n) (n3pBEnc q.1) (n3pBEnc q.2)
              r15DescSort = gtDecl (n3pTIAx (n3pTIMorph τu τb E) q) := n3pTIKey hF0 n _ _
          rw [hk', n3pMVFind_mem _ _ 0 (hax q hq)]
          all_goals rfl

/-- **On the family, everything produced passes the original `gmCheck` and
`gmRegular`.** -/
theorem n3pTIFamily_accepted (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    {ds : List Deriv}
    (h : n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E)
      (n3pTIMorph τu τb E) = some ds) :
    gmCheck (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds = true ∧
      gmRegular (n3pBPres nu nb n E) ds = true :=
  n3pTI_accepted (n3pBPres_sort E') (n3pTIPres_op E') (Pres.scoped_of_WF (n3pBPres_WF mu mb n E'))
    (show (n3pTIMorph τu τb E)[0]? = some (.sort r15DescSort) from rfl) (n3pTIPres_one E)
    (n3pTIMorph_shape τu τb E) h

/-- The producer at EvalC level on the family: a unique `stem` of the request. -/
theorem n3pTIProd_family_exec (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hok : n3pTIFamOK τu τb E E') (code al : Tree) (J : Judgement) (d : Deriv) :
    ∃ ds, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E)
        (n3pTIMorph τu τb E) = some ds ∧
      ∃ m, Tree.EvalC n3pTIProdT
          (.fork (n3pIState code (n3pBPres nu nb n E) al J d)
            (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E)))
          (.stem (n3pIReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds)) m ∧
        ∀ r m', Tree.EvalC n3pTIProdT
            (.fork (n3pIState code (n3pBPres nu nb n E) al J d)
              (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) r m' →
          r = .stem (n3pIReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds) ∧ m' = m := by
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 ((n3pTIFamily_iff τu τb E E').2 hok)
  have hrun := n3pTIProd_run code (n3pBPres nu nb n E) al J d (n3pBPres mu mb n E')
    (n3pTIMorph τu τb E)
  rw [hds] at hrun
  obtain ⟨_, w, _, he, _, _, hu⟩ := n3pTIProdT_exec hrun
  exact ⟨ds, hds, w + 18, he, hu⟩

end family

/-! ## Composition before the gated flow (same shape as the MV flow) -/

def n3pTIStage : Tree := n3pIPair (gfbComp n3pTIProdT Tree.fstT) gtiI

theorem n3pTIStage_exec {s pr pay o : Tree} {np : Nat}
    (hp : Tree.EvalC n3pTIProdT (.fork s pr) o np) :
    Tree.EvalC n3pTIStage (.fork (.fork s pr) pay) (.fork o (.fork (.fork s pr) pay)) (np + 14) :=
  (n3pIPair_exec (r15NetCompose_cost (Tree.gcFst _ _) hp) (gtiI_run _)).cast (by omega)

/-- Produce with the image-inspecting producer, then the gated flow. -/
def n3pTIFlow : Tree := gfbComp (n3pPGate n3pPOkBr n3pPFailBr) n3pTIStage

theorem n3pTIFlow_produced {s pr pay q vout : Tree} {np nv : Nat}
    (hp : Tree.EvalC n3pTIProdT (.fork s pr) (.stem q) np)
    (hv : Tree.EvalC n3pVFlow (.fork (.fork s q) pay) vout nv) :
    Tree.EvalC n3pTIFlow (.fork (.fork s pr) pay) (.fork (gtBool true) vout) (np + nv + 86) :=
  (r15NetCompose_cost (n3pTIStage_exec hp) (n3pPGate_stem (n3pPOkBr_exec hv))).cast (by omega)

theorem n3pTIFlow_failed {s pr pay : Tree} {np : Nat}
    (hp : Tree.EvalC n3pTIProdT (.fork s pr) .leaf np) :
    Tree.EvalC n3pTIFlow (.fork (.fork s pr) pay) (.fork (gtBool false) s) (np + 49) :=
  (r15NetCompose_cost (n3pTIStage_exec hp) (n3pPGate_leaf (n3pPFailBr_exec s pr pay))).cast
    (by omega)

/-- **Family, end to end, with the stored code `n3pUseT`.** Production of
`ds`, the original `gmCheck`/`gmRegular` (by `n3pTIFamily_accepted`),
checked installation (target check by `gmD_ok`) and use, in one unique EvalC
derivation. Premises: `n3pTIFamOK`, source acceptance `hc`, `gmArgsOK J`. -/
theorem n3pTIFlow_family_use {nu nb mu mb n : Nat} (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hok : n3pTIFamOK τu τb E E') (a : Tree)
    {J : Judgement} {d : Deriv} (hc : check (n3pBPres nu nb n E) J d = true) (hJ : gmArgsOK J)
    (J2 : Judgement) (d2 : Deriv) :
    ∃ ds, n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E)
        (n3pTIMorph τu τb E) = some ds ∧
      ∃ N, Tree.EvalC n3pTIFlow
          (.fork (.fork (n3pIState n3pUseT (n3pBPres nu nb n E) (.stem a) J d)
            (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (r15NetProofPair J2 d2))
          (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT (n3pBPres mu mb n E') a
            (gmJ (n3pTIMorph τu τb E) J)
            (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))
            (gtBool (check (n3pBPres mu mb n E') J2 d2))))) N ∧
        ∀ r k, Tree.EvalC n3pTIFlow
            (.fork (.fork (n3pIState n3pUseT (n3pBPres nu nb n E) (.stem a) J d)
              (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) (r15NetProofPair J2 d2)) r k →
          r = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT (n3pBPres mu mb n E') a
            (gmJ (n3pTIMorph τu τb E) J)
            (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))
            (gtBool (check (n3pBPres mu mb n E') J2 d2)))) ∧ k = N := by
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 ((n3pTIFamily_iff τu τb E E').2 hok)
  refine ⟨ds, hds, ?_⟩
  have hrun := n3pTIProd_run n3pUseT (n3pBPres nu nb n E) (.stem a) J d (n3pBPres mu mb n E')
    (n3pTIMorph τu τb E)
  rw [hds] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pTIProdT_exec hrun
  have hacc := n3pTIFamily_accepted τu τb E E' hds
  have hi := n3pInst_ok n3pUseT a (Pres.scoped_of_WF (n3pBPres_WF nu nb n E))
    (Pres.scoped_of_WF (n3pBPres_WF mu mb n E')) hc hacc.1 hacc.2 hJ
  obtain ⟨_, _, _, hie, _⟩ := n3pInstT_exec hi
  have hrunU := n3pUse_run n3pUseT
    (.fork a (.fork (gtJ (gmJ (n3pTIMorph τu τb E) J))
      (gtDeriv (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pTIMorph τu τb E) ds J d))))
    (n3pBPres mu mb n E') J2 d2
  obtain ⟨_, _, _, hu, _⟩ := n3pUseT_exec hrunU
  have hf := n3pTIFlow_produced hp (n3pVFlow_ok hie hu)
  exact ⟨_, hf, fun r k hm => hm.det hf⟩

/-- On the family, if the success condition fails, production fails:
`fork ff state`, unique, for any code, allowance, evidence and payload. -/
theorem n3pTIFlow_family_none {nu nb mu mb n : Nat} (τu : Fin nu → Tm) (τb : Fin nb → Tm)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hn : ¬ n3pTIFamOK τu τb E E') (code al : Tree) (J : Judgement) (d : Deriv) (pay : Tree) :
    ∃ N, Tree.EvalC n3pTIFlow
        (.fork (.fork (n3pIState code (n3pBPres nu nb n E) al J d)
          (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) pay)
        (.fork (gtBool false) (n3pIState code (n3pBPres nu nb n E) al J d)) N ∧
      ∀ r k, Tree.EvalC n3pTIFlow
          (.fork (.fork (n3pIState code (n3pBPres nu nb n E) al J d)
            (n3pPReq (n3pBPres mu mb n E') (n3pTIMorph τu τb E))) pay) r k →
        r = .fork (gtBool false) (n3pIState code (n3pBPres nu nb n E) al J d) ∧ k = N := by
  have hnone : n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E)
      (n3pTIMorph τu τb E) = none := by
    cases h : n3pTILoopS (n3pBPres mu mb n E') (n3pTIMorph τu τb E) (n3pBPres nu nb n E)
        (n3pTIMorph τu τb E) with
    | none => rfl
    | some ds => exact absurd ((n3pTIFamily_iff τu τb E E').1 (by simp [h])) hn
  have hrun := n3pTIProd_run code (n3pBPres nu nb n E) al J d (n3pBPres mu mb n E')
    (n3pTIMorph τu τb E)
  rw [hnone] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pTIProdT_exec hrun
  have hf := n3pTIFlow_failed (pay := pay) hp
  exact ⟨_, hf, fun r k hm => hm.det hf⟩

/-! ## Concrete: `f ↦ f ∘ f`, now produced, installed and used -/

def n3pTIff : Fin 1 → Tm := fun _ => .op 1 [.op 1 [.var 0]]
def n3pTI0 : Fin 0 → Tm := fun b => b.elim0

/-- The MV file's outside-family morphism is in the new family. -/
theorem n3pTIFo_eq : n3pTIMorph (n := 1) n3pTIff n3pTI0 [] = n3pMVFo := rfl

/-- It is in no symbol-map morphism of the MV family. -/
theorem n3pTIFo_notB {mu mb : Nat} (σu : Fin 1 → Fin mu) (σb : Fin 0 → Fin mb) :
    n3pBMorph (n := 1) σu σb [] ≠ n3pMVFo := by
  intro h
  have h2 := n3pBMorph_get_un (n := 1) σu σb [] 0
  rw [h] at h2
  simp [n3pMVFo, n3pBUImg] at h2

/-- The produced obligations. -/
def n3pTIoDs : List Deriv := [n3pPSortD, .op (.argsCons (n3pMVOpD 1) (.argsNil (n3pMVCtxD 1)))]

theorem n3pTIo_prod : n3pTILoopS n3pMVPo n3pMVFo n3pMVPo n3pMVFo = some n3pTIoDs := rfl

/-- Accepted by the original checker, via the family theorem. -/
theorem n3pTIo_accepted :
    gmCheck n3pMVPo n3pMVPo n3pMVFo n3pTIoDs = true ∧ gmRegular n3pMVPo n3pTIoDs = true :=
  n3pTIFamily_accepted (nu := 1) (nb := 0) (mu := 1) (mb := 0) (n := 1) n3pTIff n3pTI0 [] []
    n3pTIo_prod

/-- The same list is the MV file's hand derivation (`n3pMVo_valid`). -/
theorem n3pTIo_valid : gmCheck n3pMVPo n3pMVPo n3pMVFo n3pTIoDs = true := n3pMVo_valid

/-- The carried evidence: `f x` translates to `f (f x)`. -/
theorem n3pTIo_carriedJ :
    gmJ n3pMVFo n3pMVJo = .tm (n3pBCtx 1) (.op 1 [.op 1 [.var 0]]) r15DescSort := rfl

theorem n3pTIo_carried_check :
    check n3pMVPo (gmJ n3pMVFo n3pMVJo)
      (gmD n3pMVPo n3pMVPo n3pMVFo n3pTIoDs n3pMVJo (n3pMVOpD 1)) = true :=
  gmD_ok (Pres.scoped_of_WF (n3pBPres_WF 1 0 1 [])) (Pres.scoped_of_WF (n3pBPres_WF 1 0 1 []))
    n3pTIo_accepted.1 n3pTIo_accepted.2 (n3pMVOpD 1) n3pMVJo_checked trivial

/-- A later task: `f (f (f x))`, with the builder's derivation. -/
def n3pTIJ3 : Judgement := .tm (n3pBCtx 1) (.op 1 [.op 1 [.op 1 [.var 0]]]) r15DescSort
def n3pTID3 : Deriv :=
  .op (.argsCons (.op (.argsCons (n3pMVOpD 1) (.argsNil (n3pMVCtxD 1)))) (.argsNil (n3pMVCtxD 1)))

theorem n3pTID3_built :
    n3pTITm n3pMVPo (n3pBCtx 1) (n3pMVCtxD 1) (.op 1 [.op 1 [.op 1 [.var 0]]]) = some n3pTID3 :=
  rfl

theorem n3pTIJ3_checked : check n3pMVPo n3pTIJ3 n3pTID3 = true :=
  n3pTITm_check (n3pMVCtx_check (n3pBPres_sort _) 1) (n3pTIPres_op (mu := 1) (mb := 0) (n := 1) [])
    _ _ n3pTID3_built

/-- Control: the identity-argument derivation does not prove the later task. -/
theorem n3pTIJ3_wrong : check n3pMVPo n3pTIJ3 (n3pMVOpD 1) = false := by decide +kernel

/-- **`f ↦ f ∘ f` end to end**: produced, accepted, installed (state carrying
`f (f x)` and its `gmD` derivation), and the later task answered `tt`, unique.
The MV producer's composite refused this input (`n3pMVFlow_outside`). -/
theorem n3pTIFlow_ff :
    ∃ N, Tree.EvalC n3pTIFlow
        (.fork (.fork n3pMVSo (n3pPReq n3pMVPo n3pMVFo)) (r15NetProofPair n3pTIJ3 n3pTID3))
        (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT n3pMVPo (Tree.num 0)
          (gmJ n3pMVFo n3pMVJo) (gmD n3pMVPo n3pMVPo n3pMVFo n3pTIoDs n3pMVJo (n3pMVOpD 1)))
          (gtBool true)))) N ∧
      ∀ r m, Tree.EvalC n3pTIFlow
          (.fork (.fork n3pMVSo (n3pPReq n3pMVPo n3pMVFo)) (r15NetProofPair n3pTIJ3 n3pTID3)) r m →
        r = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT n3pMVPo (Tree.num 0)
          (gmJ n3pMVFo n3pMVJo) (gmD n3pMVPo n3pMVPo n3pMVFo n3pTIoDs n3pMVJo (n3pMVOpD 1)))
          (gtBool true))) ∧ m = N := by
  obtain ⟨ds, hds, N, hN, huniq⟩ := n3pTIFlow_family_use (nu := 1) (nb := 0) (mu := 1) (mb := 0)
    (n := 1) n3pTIff n3pTI0 [] []
    (And.intro (fun _ => rfl) (And.intro (fun b => b.elim0) (fun _ hq => absurd hq List.not_mem_nil)))
    (Tree.num 0) n3pMVJo_checked trivial n3pTIJ3 n3pTID3
  have e : ds = n3pTIoDs := Option.some.inj (hds.symm.trans n3pTIo_prod)
  subst e
  rw [show check (n3pBPres 1 0 1 []) n3pTIJ3 n3pTID3 = true from n3pTIJ3_checked] at hN huniq
  exact ⟨N, hN, huniq⟩

/-- Kernel-evaluated producer run on the same input: an independent check of
the production, and its exact price. -/
def n3pTIGc : Option (Tree × Nat × Nat) :=
  Tree.gcFOW n3pTIProg n3pCFuel [.fork n3pMVSo (n3pPReq n3pMVPo n3pMVFo)] n3pTIProdF

theorem n3pTIGc_eq :
    n3pTIGc = some (.stem (n3pIReq n3pMVPo n3pMVFo n3pTIoDs), n3pIK n3pTIGc, n3pIW n3pTIGc) := by
  decide +kernel

theorem n3pTIHp :
    Tree.EvalC n3pTIProdT (.fork n3pMVSo (n3pPReq n3pMVPo n3pMVFo))
      (.stem (n3pIReq n3pMVPo n3pMVFo n3pTIoDs)) (n3pIW n3pTIGc + 18) :=
  gcEntry_sim n3pTIProd_index (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pTIGc_eq)

/-! ## In-family image refusal: an ill-scoped image -/

/-- `f ↦ f (var 1)` in context `[s]`: the variable is out of range. -/
def n3pTIFbad : GmMorph := [.sort r15DescSort, .op (.op 1 [.var 1])]

theorem n3pTIbad_WT : n3pTIWT n3pMVPo 1 (.op 1 [.var 1]) = false := rfl

theorem n3pTIbad_none : n3pTILoopS n3pMVPo n3pTIFbad n3pMVPo n3pTIFbad = none := rfl

/-! ## Outside the family, another dimension: a sort axiom -/

/-- One sort and one sort axiom `s = s`. -/
def n3pTIPx : Pres := [.sort [], .sortAx [] r15DescSort r15DescSort]

def n3pTIFx : GmMorph := [.sort r15DescSort, .none]

/-- The exact reason: the producer has no `sortAx` branch. -/
theorem n3pTIx_none : n3pTILoopS n3pTIPx n3pTIFx n3pTIPx n3pTIFx = none := rfl

/-- The identity morphism is valid and regular, by a hand-written derivation. -/
theorem n3pTIx_valid :
    gmCheck n3pTIPx n3pTIPx n3pTIFx [n3pPSortD, .sortAx 1 [] (.argsNil .teleNil)] = true := by
  decide +kernel

theorem n3pTIx_regular : gmRegular n3pTIPx [n3pPSortD, .sortAx 1 [] (.argsNil .teleNil)] = true := by
  decide +kernel

/-- **Outside control through the composite**: production refuses, the flow
returns `fork ff state`, unique, for any code, allowance, evidence and payload. -/
theorem n3pTIFlow_sortAx (code al : Tree) (J : Judgement) (d : Deriv) (pay : Tree) :
    ∃ N, Tree.EvalC n3pTIFlow
        (.fork (.fork (n3pIState code n3pTIPx al J d) (n3pPReq n3pTIPx n3pTIFx)) pay)
        (.fork (gtBool false) (n3pIState code n3pTIPx al J d)) N ∧
      ∀ r k, Tree.EvalC n3pTIFlow
          (.fork (.fork (n3pIState code n3pTIPx al J d) (n3pPReq n3pTIPx n3pTIFx)) pay) r k →
        r = .fork (gtBool false) (n3pIState code n3pTIPx al J d) ∧ k = N := by
  have hrun := n3pTIProd_run code n3pTIPx al J d n3pTIPx n3pTIFx
  rw [n3pTIx_none] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pTIProdT_exec hrun
  have hf := n3pTIFlow_failed (pay := pay) hp
  exact ⟨_, hf, fun r k hm => hm.det hf⟩

end TreeCalculus.Gat

/-
# N3, substantive E step: an executed obligation producer for multi-variable binary laws

The Producer layer (`GatDescentPushProducer`) produces obligations only for
unary word presentations, where every law has one variable and every
operation one argument. This file adds a new executed producer for the
binary family of `GatDescentPushBinary`. All 17 earlier push files are
unchanged.

**Supported family (exact).**
- Source `n3pBPres nu nb n E`: one sort, `nu` unary and `nb` binary
  operations, and laws `E` in the context of `n` variables. Any `n`, any
  terms.
- Target `n3pBPres mu mb n E'`.
- Morphism `n3pBMorph σu σb E`, from symbol maps `σu`, `σb`.

**The executed producer** (`n3pMVProg`, compiled entry `n3pMVProdT`, index
98) reads `gtPres P` from the actual state and `gtPres Q`, `guMorph F` from
the actual partial request. For each declaration of `P` it emits a
derivation built by executed tree programs:
- sort: the constant `sortSym (argsNil teleNil)`;
- operation with context `Δ`: `op (A_k)`, where `k = |Δ|` is read from the
  encoded context, `A_k` is the identity-substitution argument derivation
  over the context derivation `C_k`, and `C_k` is built by repeated snoc
  (functions 99 and 100) and the argument chain by function 102;
- axiom `ax Γ l r A`: the translated declaration is built by the accepted
  `gmCtx`/`gmTm`/`gmSrt` programs and found in `gtPres Q` by linear tree
  comparison. The output is `ax j σ A_k`, where `j` is the first position,
  `σ = [var 0, …, var (k-1)]` is the identity substitution built from
  `k = |Γ|` (function 101), and `A_k` as above. The original checker then
  applies the substitution (`l.subst σ`);
- a `sortAx` declaration, a malformed encoding, or a translated axiom
  declaration absent from `Q` makes production fail with output `leaf`.
  Operation images in `F` are never inspected by the producer.

On success the output is `stem (n3pIReq Q F ds)`. With `n = 1` and no
binary symbols the derivations coincide with the unary producer's. This
coincidence is checked only in the Python model; it is not a Lean theorem.

**Proved.**
- `n3pMVProd_run`: a Run on every encoded input, with output given by the
  Lean specification `n3pMVLoopS`.
- `n3pMVLoopS_family`: on the family, the output equals the explicit
  `n3pMVOblD`, provided every translated source axiom occurs as a
  declaration of `Q`.
- `n3pMVLoopS_family_none` and `n3pMVLoopS_family_iff`: production fails
  exactly when some translated source axiom declaration is absent from `Q`.
  This is the exact algorithmic condition: syntactic presence of the
  translated declaration. It is not semantic derivability or closure.
- `n3pMVOblD_accepted`: the produced obligations pass the original
  `gmCheck` and `gmRegular`, proved here against `check` for every `n`.
  The context derivation, the identity substitution (`gm_subst_ids`) and
  the argument derivations are checked generically.
- `n3pMVFlow_family_use`: production, the original checks, installation
  with `gmD_ok` and use run in one EvalC derivation, with the stored code
  `n3pUseT`.

**Controls.**
- A two-variable implication law migrated into a larger target, where the
  law sits at a nonzero search position. The producer's output equals
  `n3pMVOblD`. The installed state answers a distinct target task `tt`.
  Under the old presentation the same single certificate is rejected at Run
  level, because its axiom index is out of range there. That is not
  non-derivability, and the task itself does not depend on the migration.
- A missing-image converse: production fails.
- An outside-family control: a morphism mapping `f ↦ f ∘ f`. Production
  succeeds, the original `gmCheck` rejects the produced obligations, and a
  different hand-written derivation shows the morphism itself is valid. So
  the producer is not complete outside the family.

**Cost.** The producer's count is exactly its weight + 18, unique and
linear in FO steps (`n3pMVProdT_exec`). For the concrete example it is the
kernel-evaluated `n3pMVGc` (not quoted). The produced derivations are
expanded trees: each context derivation embeds the derivations of all its
prefixes, so their size can grow exponentially in `n`. No bound is proved on
derivation size, shared-subterm size, producer work or input size. The
search makes at most `|Q|` tree comparisons per axiom, and each comparison
itself costs time in the size of the compared trees.

**Not claimed.**
- No arbitrary GAT: dependent sorts, multiple sorts, non-variable images and
  `sortAx` are not supported.
- No raw-input totality.
- `Q` and `F` are host-chosen, and encoding is unpriced.
- No code generation, authentication, replay protection or physical bounds.

For current scope, see the N3 page
(`docs/research/N3.md`).
-/
import TreeCalculus.GatDescentPushProducer
import TreeCalculus.GatDescentPushBinary

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Specification of the derivations -/

/-- The sort derivations of the context `[s]^k`, built by snoc. -/
def n3pMVL : Nat → List Deriv
  | 0 => []
  | k + 1 => n3pMVL k ++ [.sortSym (.argsNil (teleD (n3pMVL k)))]

/-- The derivation of `ctx [s]^k`. -/
def n3pMVCtxD (k : Nat) : Deriv := teleD (n3pMVL k)

/-- The argument derivation of `k` variables over a context derivation `d`. -/
def n3pMVArgs (d : Deriv) : Nat → Deriv
  | 0 => .argsNil d
  | k + 1 => .argsCons (.var d) (n3pMVArgs d k)

/-- `[var i, …, var (i+k-1)]`. -/
def n3pMVIds (i : Nat) : Nat → List Tm
  | 0 => []
  | k + 1 => .var i :: n3pMVIds (i + 1) k

def n3pMVOpD (k : Nat) : Deriv := .op (n3pMVArgs (n3pMVCtxD k) k)

def n3pMVAxD (j k : Nat) : Deriv := .ax j (n3pMVIds 0 k) (n3pMVArgs (n3pMVCtxD k) k)

def n3pMVAxCase : Option Nat → Nat → Option (List Deriv) → Option (List Deriv)
  | some j, k, o => o.map (n3pMVAxD j k :: ·)
  | none, _, _ => none

/-- What the executed producer computes. -/
def n3pMVLoopS (Q : Pres) (F : GmMorph) : List Decl → Option (List Deriv)
  | [] => some []
  | .sort _ :: rest => (n3pMVLoopS Q F rest).map (n3pPSortD :: ·)
  | .op Δ _ :: rest => (n3pMVLoopS Q F rest).map (n3pMVOpD Δ.length :: ·)
  | .ax Γ l r A :: rest =>
    n3pMVAxCase (n3pPFindT (n3pPKey F Γ l r A) 0 (Q.map gtDecl)) Γ.length (n3pMVLoopS Q F rest)
  | .sortAx _ _ _ :: _ => none

/-! ## The executed producer -/

/-- Function 99: snoc onto an encoded telescope derivation; argument `fork D y`. -/
def n3pMVSnocF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1)
        (.fork (Tree.quoteFO (Tree.num 1)) (.fork (.var 2) (Tree.quoteFO (gtDeriv .teleNil))))
        (.case (.var 1) .leaf .leaf
          (.fork (Tree.quoteFO (Tree.num 1)) (.fork (.var 1) (.call 99 (.fork (.var 0) (.var 5))))))
        .leaf))

/-- Function 100: the context derivation; argument `fork D list`. -/
def n3pMVCtxF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.var 1) .leaf
      (.call 100 (.fork
        (.call 99 (.fork (.var 3)
          (.fork (Tree.quoteFO (Tree.num 2)) (.fork (Tree.quoteFO (Tree.num 17)) (.var 3)))))
        (.var 0))))

/-- Function 101: the identity substitution; argument `fork (num i) list`. -/
def n3pMVIdsF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.fork (.stem (.var 3)) (.call 101 (.fork (.stem (.var 3)) (.var 0)))))

/-- Function 102: the argument derivation; argument `fork dΓ list`. -/
def n3pMVArgsF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.fork (Tree.quoteFO (Tree.num 17)) (.var 1)) .leaf
      (.fork (Tree.quoteFO (Tree.num 18))
        (.fork (.fork (Tree.quoteFO (Tree.num 3)) (.var 3)) (.call 102 (.fork (.var 3) (.var 0))))))

def n3pMVCtxE (ei : Nat) : Tree.FO := .call 100 (.fork (Tree.quoteFO (gtDeriv .teleNil)) (.var ei))
def n3pMVArgsE (ei : Nat) : Tree.FO := .call 102 (.fork (n3pMVCtxE ei) (.var ei))
def n3pMVIdsE (ei : Nat) : Tree.FO := .call 101 (.fork .leaf (.var ei))

/-- Operation branch, at `[B, Δ, u, body, tag, rest, d, Fm, Qt, pl, c, x]`. -/
def n3pMVOpComb : Tree.FO :=
  .case (.call 96 (.fork (.var 10) (.var 5))) .leaf
    (.stem (.fork (.fork (Tree.quoteFO (Tree.num 4)) (n3pMVArgsE 2)) (.var 0)))
    .leaf

/-- Axiom branch, at `[u', u, body, tag, rest, d, Fm, Qt, pl, c, x]`. -/
def n3pMVAxF : Tree.FO :=
  .case (.var 2) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 97 (.fork n3pPKeyF (.fork .leaf (.var 13))))
          .leaf
          (.case (.call 96 (.fork (.var 16) (.var 11)))
            .leaf
            (.stem (.fork
              (.fork (Tree.quoteFO (Tree.num 11))
                (.fork (.var 1) (.fork (n3pMVIdsE 7) (n3pMVArgsE 7))))
              (.var 0)))
            .leaf)
          .leaf)))

/-- Function 96: the loop over `P`'s declarations. -/
def n3pMVLoopF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) (.stem .leaf) .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.var 1)
            (n3pPComb 7 2 (Tree.quoteFO (gtDeriv n3pPSortD)))
            (.case (.var 0)
              (.case (.var 1) .leaf .leaf n3pMVOpComb)
              (.case (.var 0) n3pMVAxF .leaf .leaf)
              .leaf)
            .leaf))))

/-- The program: the loop at 96, the unchanged search at 97 and entry at 98,
and the builders at 99–102. -/
def n3pMVProg : List Tree.FO :=
  guProg ++ [n3pMVLoopF, n3pPSearchF, n3pPProdF, n3pMVSnocF, n3pMVCtxF, n3pMVIdsF, n3pMVArgsF]

def n3pMVProdT : Tree := Tree.fxEntry n3pMVProg 98

theorem n3pMVProd_index : n3pMVProg[98]? = some n3pPProdF := by
  unfold n3pMVProg
  rw [List.getElem?_append_right (by rw [n3pPGuLen]; omega), n3pPGuLen]
  rfl

theorem n3pMVLift {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run guProg env e r) :
    Tree.Run n3pMVProg env e r := by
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
    unfold n3pMVProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

/-! ## Runs of the builders -/

theorem n3pMVSnoc_run (y : Deriv) : ∀ ds : List Deriv,
    Tree.Run n3pMVProg [.fork (gtDeriv (teleD ds)) (gtDeriv y)] n3pMVSnocF
      (gtDeriv (teleD (ds ++ [y])))
  | [] => by
    unfold n3pMVSnocF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)))
  | a :: ds => by
    have ih := n3pMVSnoc_run y ds
    unfold n3pMVSnocF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.fork (Tree.Run.var rfl)
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih))

theorem n3pMVCtx_run : ∀ (l : List Tree) (i : Nat),
    Tree.Run n3pMVProg [.fork (gtDeriv (n3pMVCtxD i)) (Tree.encEnv l)] n3pMVCtxF
      (gtDeriv (n3pMVCtxD (i + l.length)))
  | [], i => by
    unfold n3pMVCtxF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.var rfl)
  | h :: l, i => by
    have hs := n3pMVSnoc_run (.sortSym (.argsNil (n3pMVCtxD i))) (n3pMVL i)
    have ih := n3pMVCtx_run l (i + 1)
    rw [show i + (h :: l).length = i + 1 + l.length by rw [List.length_cons]; omega]
    unfold n3pMVCtxF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.call (Tree.Run.fork
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
        (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl))))
        rfl hs)
      (Tree.Run.var rfl)) rfl ih

theorem n3pMVIds_run : ∀ (l : List Tree) (i : Nat),
    Tree.Run n3pMVProg [.fork (Tree.num i) (Tree.encEnv l)] n3pMVIdsF (gtTms (n3pMVIds i l.length))
  | [], i => by
    unfold n3pMVIdsF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf
  | h :: l, i => by
    have ih := n3pMVIds_run l (i + 1)
    unfold n3pMVIdsF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.fork (Tree.Run.stem (Tree.Run.var rfl))
      (Tree.Run.call (Tree.Run.fork (Tree.Run.stem (Tree.Run.var rfl)) (Tree.Run.var rfl)) rfl ih)

theorem n3pMVArgs_run (d : Deriv) : ∀ l : List Tree,
    Tree.Run n3pMVProg [.fork (gtDeriv d) (Tree.encEnv l)] n3pMVArgsF (gtDeriv (n3pMVArgs d l.length))
  | [] => by
    unfold n3pMVArgsF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl))
  | h :: l => by
    have ih := n3pMVArgs_run d l
    unfold n3pMVArgsF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.fork (Tree.quoteFO_run _ _ _)
      (Tree.Run.fork (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl))
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih))

theorem n3pMVSearch_run (key : Tree) : ∀ (l : List Tree) (p : Nat),
    Tree.Run n3pMVProg [.fork key (.fork (Tree.num p) (Tree.encEnv l))] n3pPSearchF
      (gtOpt Tree.num (n3pPFindT key p l))
  | [], p => by
    unfold n3pPSearchF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf
  | a :: l, p => by
    have he := n3pMVLift (gu_lift (gtEq_run a key))
    have ih := n3pMVSearch_run key l (p + 1)
    unfold n3pPSearchF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    by_cases h : a = key
    · rw [decide_eq_true h] at he
      rw [show n3pPFindT key p (a :: l) = some p from ite_eq_left h]
      exact Tree.Run.caseStem
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl he)
        (Tree.Run.stem (Tree.Run.var rfl))
    · rw [decide_eq_false h] at he
      rw [show n3pPFindT key p (a :: l) = n3pPFindT key (p + 1) l from ite_eq_right h]
      exact Tree.Run.caseLeaf
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl he)
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
          (Tree.Run.fork (Tree.Run.stem (Tree.Run.var rfl)) (Tree.Run.var rfl))) rfl ih)

theorem n3pMVComb_run {env : List Tree} {ci ri : Nat} {c rest : Tree} {d : Deriv}
    {o : Option (List Deriv)} (hc : env[ci]? = some c) (hr : env[ri]? = some rest)
    (hrec : Tree.Run n3pMVProg [.fork c rest] n3pMVLoopF (gtOpt gtDerivs o)) :
    Tree.Run n3pMVProg env (n3pPComb ci ri (Tree.quoteFO (gtDeriv d)))
      (gtOpt gtDerivs (o.map (d :: ·))) := by
  unfold n3pPComb
  cases o with
  | none =>
    exact Tree.Run.caseLeaf
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var hc) (Tree.Run.var hr)) rfl hrec) Tree.Run.leaf
  | some ds =>
    exact Tree.Run.caseStem
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var hc) (Tree.Run.var hr)) rfl hrec)
      (Tree.Run.stem (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)))

/-! ## The loop and the producer, on every encoded input -/

theorem n3pMVLoop_run (Q : Pres) (F : GmMorph) : ∀ P : List Decl,
    Tree.Run n3pMVProg [.fork (.fork (gtPres Q) (guMorph F)) (gtPres P)] n3pMVLoopF
      (gtOpt gtDerivs (n3pMVLoopS Q F P))
  | [] => by
    unfold n3pMVLoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.stem Tree.Run.leaf)
  | .sort _ :: P => by
    have ih := n3pMVLoop_run Q F P
    unfold n3pMVLoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    exact n3pMVComb_run rfl rfl ih
  | .op Δ _ :: P => by
    have ih := n3pMVLoop_run Q F P
    have hc := n3pMVCtx_run (Δ.map gtSrt) 0
    have ha := n3pMVArgs_run (n3pMVCtxD Δ.length) (Δ.map gtSrt)
    rw [List.length_map, Nat.zero_add] at hc
    rw [List.length_map] at ha
    show Tree.Run _ _ _ (gtOpt gtDerivs ((n3pMVLoopS Q F P).map (n3pMVOpD Δ.length :: ·)))
    unfold n3pMVLoopF n3pMVOpComb n3pMVArgsE n3pMVCtxE
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    cases hS : n3pMVLoopS Q F P with
    | none =>
      rw [hS] at ih
      exact Tree.Run.caseLeaf
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih) Tree.Run.leaf
    | some ds =>
      rw [hS] at ih
      exact Tree.Run.caseStem
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih)
        (Tree.Run.stem (Tree.Run.fork
          (Tree.Run.fork (Tree.quoteFO_run _ _ _)
            (Tree.Run.call (Tree.Run.fork
              (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)) rfl hc)
              (Tree.Run.var rfl)) rfl ha))
          (Tree.Run.var rfl)))
  | .ax Γ l r A :: P => by
    have ih := n3pMVLoop_run Q F P
    have hs := n3pMVSearch_run (n3pPKey F Γ l r A) (Q.map gtDecl) 0
    have hΓ := n3pMVLift (guCtx_run F Γ)
    have hl := n3pMVLift (guTm_run F l)
    have hr := n3pMVLift (guTm_run F r)
    have hA := n3pMVLift (guSrt_run F A)
    have hI := n3pMVIds_run (Γ.map gtSrt) 0
    have hc := n3pMVCtx_run (Γ.map gtSrt) 0
    have ha := n3pMVArgs_run (n3pMVCtxD Γ.length) (Γ.map gtSrt)
    rw [List.length_map] at hI ha
    rw [List.length_map, Nat.zero_add] at hc
    show Tree.Run _ _ _
      (gtOpt gtDerivs (n3pMVAxCase (n3pPFindT (n3pPKey F Γ l r A) 0 (Q.map gtDecl)) Γ.length
        (n3pMVLoopS Q F P)))
    unfold n3pMVLoopF n3pMVAxF n3pPKeyF n3pMVIdsE n3pMVArgsE n3pMVCtxE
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
          (Tree.Run.fork (Tree.quoteFO_run n3pMVProg _ (Tree.num 2))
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
          (Tree.Run.fork (Tree.quoteFO_run n3pMVProg _ (Tree.num 2))
          (Tree.Run.fork
            (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hΓ)
            (Tree.Run.fork
              (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hl)
              (Tree.Run.fork
                (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hr)
                (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hA)))))
          (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl))) rfl hs) ?_
      cases hS : n3pMVLoopS Q F P with
      | none =>
        rw [hS] at ih
        exact Tree.Run.caseLeaf
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih) Tree.Run.leaf
      | some ds =>
        rw [hS] at ih
        exact Tree.Run.caseStem
          (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl ih)
          (Tree.Run.stem (Tree.Run.fork
            (Tree.Run.fork (Tree.quoteFO_run _ _ _)
              (Tree.Run.fork (Tree.Run.var rfl)
                (Tree.Run.fork
                  (Tree.Run.call (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) rfl hI)
                  (Tree.Run.call (Tree.Run.fork
                    (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)) rfl hc)
                    (Tree.Run.var rfl)) rfl ha))))
            (Tree.Run.var rfl)))
  | .sortAx _ _ _ :: _ => by
    unfold n3pMVLoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    exact Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf

/-- **The producer, on any encoded state and partial request.** -/
theorem n3pMVProd_run (code : Tree) (P : Pres) (al : Tree) (J : Judgement) (d : Deriv)
    (Q : Pres) (F : GmMorph) :
    Tree.Run n3pMVProg [.fork (n3pIState code P al J d) (n3pPReq Q F)] n3pPProdF
      (gtOpt (fun ds => n3pIReq Q F ds) (n3pMVLoopS Q F P)) := by
  have hl := n3pMVLoop_run Q F P
  unfold n3pPProdF n3pIState n3pPReq
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  cases hS : n3pMVLoopS Q F P with
  | none =>
    rw [hS] at hl
    exact Tree.Run.caseLeaf
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hl) Tree.Run.leaf
  | some ds =>
    rw [hS] at hl
    exact Tree.Run.caseStem
      (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hl)
      (Tree.Run.stem (Tree.Run.fork (Tree.Run.var rfl)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))))

/-! ## Compiled producer: count, uniqueness, linear bound -/

theorem n3pMVLoopF_vars : Tree.gcVarsLe n3pCV n3pMVLoopF = true := by decide +kernel
theorem n3pMVSnocF_vars : Tree.gcVarsLe n3pCV n3pMVSnocF = true := by decide +kernel
theorem n3pMVCtxF_vars : Tree.gcVarsLe n3pCV n3pMVCtxF = true := by decide +kernel
theorem n3pMVIdsF_vars : Tree.gcVarsLe n3pCV n3pMVIdsF = true := by decide +kernel
theorem n3pMVArgsF_vars : Tree.gcVarsLe n3pCV n3pMVArgsF = true := by decide +kernel

theorem n3pMVProg_vars : ∀ (f : Nat) (body : Tree.FO), n3pMVProg[f]? = some body →
    Tree.gcVarsLe n3pCV body = true := by
  intro f body hf
  have hm := List.mem_of_getElem? hf
  unfold n3pMVProg at hm
  rcases List.mem_append.1 hm with hm | hm
  · exact List.all_eq_true.1 n3pGuProg_vars body hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n3pMVLoopF_vars
    · exact n3pPSearchF_vars
    · exact n3pPProdF_vars
    · exact n3pMVSnocF_vars
    · exact n3pMVCtxF_vars
    · exact n3pMVIdsF_vars
    · exact n3pMVArgsF_vars

theorem n3pMVProg_length : n3pMVProg.length + 162 ≤ n3pCW := by decide +kernel

theorem n3pMVProdT_exec {x r : Tree} (h : Tree.Run n3pMVProg [x] n3pPProdF r) :
    ∃ k w, Tree.gcRunC n3pMVProg [x] n3pPProdF r k w ∧
      Tree.EvalC n3pMVProdT x r (w + 18) ∧ k ≤ w ∧ w ≤ n3pCW * k ∧
      ∀ r' m, Tree.EvalC n3pMVProdT x r' m → r' = r ∧ m = w + 18 := by
  obtain ⟨k, w, hw⟩ := Tree.gcRunC_of_run h
  have he : Tree.EvalC n3pMVProdT x r (w + 18) := gcEntry_sim n3pMVProd_index hw
  have hb := Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    n3pMVProg_length n3pMVProg_vars hw n3pPProdF_vars
  refine ⟨k, w, hw, he, hb.1, hb.2, ?_⟩
  intro r' m hm
  exact hm.det he

/-! ## Search lemmas and declaration injectivity -/

theorem n3pMVFind_mem (key : Tree) : ∀ (l : List Tree) (p : Nat), key ∈ l →
    n3pPFindT key p l = some (p + n3pIdx key l)
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, p, h => by
    by_cases ha : a = key
    · subst ha
      simp [n3pPFindT, n3pIdx]
    · have hl : key ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have e : n3pIdx key (a :: l) = n3pIdx key l + 1 := by simp [n3pIdx, ha]
      rw [n3pPFind_cons_ne _ _ _ _ ha, n3pMVFind_mem key l (p + 1) hl, e]
      congr 1
      omega

theorem n3pMVFind_none (key : Tree) : ∀ (l : List Tree) (p : Nat), key ∉ l →
    n3pPFindT key p l = none
  | [], _, _ => rfl
  | a :: l, p, h => by
    have ha : a ≠ key := fun e => h (List.mem_cons.2 (Or.inl e.symm))
    rw [n3pPFind_cons_ne _ _ _ _ ha]
    exact n3pMVFind_none key l (p + 1) (fun hl => h (List.mem_cons.2 (Or.inr hl)))

theorem n3pMVSrt_inj : ∀ A B : Srt, gtSrt A = gtSrt B → A = B
  | ⟨S, a⟩, ⟨T, b⟩, h => by
    injection h with h1 h2
    have e1 : S = T := Tree.num_injective _ _ h1
    have e2 : a = b := gtTms_injective _ _ h2
    rw [e1, e2]

theorem n3pMVCtx_inj : ∀ Γ Δ : Ctx, gtCtx Γ = gtCtx Δ → Γ = Δ
  | [], [], _ => rfl
  | [], _ :: _, h => by injection h
  | _ :: _, [], h => by injection h
  | A :: Γ, B :: Δ, h => by
    injection h with h1 h2
    rw [n3pMVSrt_inj A B h1, n3pMVCtx_inj Γ Δ h2]

/-- A declaration encoded like a given axiom is that axiom. -/
theorem n3pMVDecl_ax_inj (Γ : Ctx) (l r : Tm) (A : Srt) :
    ∀ D : Decl, gtDecl D = gtDecl (.ax Γ l r A) → D = .ax Γ l r A
  | .sort _, h => by
    injection h with h1 h2
    exact absurd (Tree.num_injective 0 2 h1) (by decide)
  | .op _ _, h => by
    injection h with h1 h2
    exact absurd (Tree.num_injective 1 2 h1) (by decide)
  | .ax Δ l' r' A', h => by
    injection h with h1 h2
    injection h2 with h3 h4
    injection h4 with h5 h6
    injection h6 with h7 h8
    rw [n3pMVCtx_inj _ _ h3, gtTm_injective _ _ h5, gtTm_injective _ _ h7, n3pMVSrt_inj _ _ h8]
  | .sortAx _ _ _, h => by
    injection h with h1 h2
    exact absurd (Tree.num_injective 3 2 h1) (by decide)

/-- The first encoded position of an axiom declaration holds that declaration. -/
theorem n3pMVIdx_get (Q : Pres) (Γ : Ctx) (l r : Tm) (A : Srt)
    (h : gtDecl (.ax Γ l r A) ∈ Q.map gtDecl) :
    Q[n3pIdx (gtDecl (.ax Γ l r A)) (Q.map gtDecl)]? = some (.ax Γ l r A) := by
  have h1 := n3pIdx_get _ _ h
  rw [List.getElem?_map] at h1
  cases hQ : Q[n3pIdx (gtDecl (.ax Γ l r A)) (Q.map gtDecl)]? with
  | none =>
    rw [hQ] at h1
    simp at h1
  | some D =>
    rw [hQ] at h1
    simp at h1
    rw [n3pMVDecl_ax_inj Γ l r A D h1]

/-! ## The original checker on the produced derivations -/

theorem n3pMVTeleSnoc (P : Pres) : ∀ (Γ Δ : Ctx) (ds : List Deriv) (A : Srt) (d : Deriv),
    ds.length = Δ.length →
    check P (.tele Γ (Δ ++ [A])) (teleD (ds ++ [d])) =
      (check P (.tele Γ Δ) (teleD ds) && check P (.sort (Γ ++ Δ) A) d)
  | Γ, [], [], A, d, _ => by simp [teleD, check]
  | Γ, B :: Δ, e :: ds, A, d, h => by
    have ih := n3pMVTeleSnoc P (Γ ++ [B]) Δ ds A d (by simpa using h)
    show (check P (.sort Γ B) e && check P (.tele (Γ ++ [B]) (Δ ++ [A])) (teleD (ds ++ [d]))) =
      ((check P (.sort Γ B) e && check P (.tele (Γ ++ [B]) Δ) (teleD ds)) &&
        check P (.sort (Γ ++ B :: Δ) A) d)
    rw [ih, List.append_assoc, List.singleton_append, Bool.and_assoc]
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h

theorem n3pMVL_length : ∀ k, (n3pMVL k).length = k
  | 0 => rfl
  | k + 1 => by simp [n3pMVL, n3pMVL_length k]

/-- The built context derivation checks for `[s]^k`, in any presentation
whose first declaration is the sort. -/
theorem n3pMVCtx_check {P : Pres} (hs : P[0]? = some (.sort [])) :
    ∀ k, check P (.ctx (n3pBCtx k)) (n3pMVCtxD k) = true
  | 0 => rfl
  | k + 1 => by
    have ih := n3pMVCtx_check hs k
    have e1 : n3pBCtx (k + 1) = n3pBCtx k ++ [r15DescSort] := by
      unfold n3pBCtx
      exact List.replicate_succ'
    show check P (.tele [] (n3pBCtx (k + 1)))
      (teleD (n3pMVL k ++ [.sortSym (.argsNil (teleD (n3pMVL k)))])) = true
    rw [e1, n3pMVTeleSnoc P [] (n3pBCtx k) (n3pMVL k) r15DescSort _
      (by rw [n3pMVL_length]; simp [n3pBCtx]), Bool.and_eq_true]
    refine ⟨ih, ?_⟩
    simpa [check, hs, r15DescSort, n3pMVCtxD] using ih

theorem n3pMVIds_range : ∀ (k i : Nat), n3pMVIds i k = (List.range' i k).map Tm.var
  | 0, _ => rfl
  | k + 1, i => by
    show Tm.var i :: n3pMVIds (i + 1) k = (List.range' i (k + 1)).map Tm.var
    rw [n3pMVIds_range k (i + 1)]
    rfl

theorem n3pMVIds_gm (n : Nat) : n3pMVIds 0 n = gmIds n := by
  rw [n3pMVIds_range, gmIds, List.range_eq_range']

theorem n3pMVArgs_check {P : Pres} {n : Nat} {dΓ : Deriv}
    (hΓ : check P (.ctx (n3pBCtx n)) dΓ = true) (σ : List Tm) :
    ∀ (k i : Nat), i + k ≤ n →
      check P (.args (n3pBCtx n) σ (n3pMVIds i k) (List.replicate k r15DescSort))
        (n3pMVArgs dΓ k) = true
  | 0, _, _ => by simpa [n3pMVIds, n3pMVArgs, check] using hΓ
  | k + 1, i, h => by
    have ih := n3pMVArgs_check hΓ σ k (i + 1) (by omega)
    have hget : (n3pBCtx n)[i]? = some r15DescSort := n3pBCtx_get (by omega)
    show (check P (.tm (n3pBCtx n) (.var i) (r15DescSort.subst σ)) (.var dΓ) &&
      check P (.args (n3pBCtx n) σ (n3pMVIds (i + 1) k) (List.replicate k r15DescSort))
        (n3pMVArgs dΓ k)) = true
    rw [ih, Bool.and_true]
    simp [check, hget, hΓ, Srt.subst, r15DescSort, Tm.substL]

/-- The produced operation derivation for an operation of arity `k` applied
to the identity substitution. -/
theorem n3pMVOpD_check {P : Pres} {k f : Nat} (hs : P[0]? = some (.sort []))
    (hf : P[f]? = some (.op (n3pBCtx k) r15DescSort)) :
    check P (.tm (n3pBCtx k) (.op f (n3pMVIds 0 k)) r15DescSort) (n3pMVOpD k) = true := by
  have ha := n3pMVArgs_check (n3pMVCtx_check hs k) (n3pMVIds 0 k) k 0 (by omega)
  simp only [n3pMVOpD, check, hf, Bool.and_eq_true]
  exact ⟨by simp [Srt.subst, r15DescSort, Tm.substL], ha⟩

/-- The produced axiom instance at the identity substitution: the original
checker substitutes and compares. -/
theorem n3pMVAxD_check {P : Pres} {n j : Nat} {l r : Tm} (hs : P[0]? = some (.sort []))
    (hj : P[j]? = some (.ax (n3pBCtx n) l r r15DescSort)) (hl : l.scoped n = true)
    (hr : r.scoped n = true) :
    check P (.tmEq (n3pBCtx n) l r r15DescSort) (n3pMVAxD j n) = true := by
  have ha := n3pMVArgs_check (n3pMVCtx_check hs n) (n3pMVIds 0 n) n 0 (by omega)
  have hid : n3pMVIds 0 n = gmIds n := n3pMVIds_gm n
  simp only [n3pMVAxD, check, hj, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ha⟩
  · rw [hid, gm_subst_ids l hl]
    exact Tm.beq_self l
  · rw [hid, gm_subst_ids r hr]
    exact Tm.beq_self r
  · simp [Srt.subst, r15DescSort, Tm.substL]

/-! ## The binary family -/

section family

variable {nu nb mu mb n : Nat}

def n3pMVMapEq (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n) :
    r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n :=
  (n3pBMap σu σb q.1, n3pBMap σu σb q.2)

/-- The obligations for the family, with the axiom positions found in `Q`. -/
def n3pMVOblD (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n)) :
    List Deriv :=
  n3pPSortD :: (List.replicate nu (n3pMVOpD 1) ++ (List.replicate nb (n3pMVOpD 2) ++
    E.map (fun q => n3pMVAxD
      (n3pIdx (gtDecl (n3pBAx (n3pMVMapEq σu σb q))) ((n3pBPres mu mb n E').map gtDecl)) n)))

theorem n3pMVMorph_ctx (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (k : Nat) : gmCtx (n3pBMorph σu σb E) (n3pBCtx k) = n3pBCtx k := by
  unfold gmCtx n3pBCtx
  rw [List.map_replicate]
  all_goals rfl

theorem n3pMVKey (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n) :
    n3pPKey (n3pBMorph σu σb E) (n3pBCtx n) (n3pBEnc q.1) (n3pBEnc q.2) r15DescSort =
      gtDecl (n3pBAx (n3pMVMapEq σu σb q)) := by
  unfold n3pPKey
  rw [n3pMVMorph_ctx σu σb E n, n3pBMorph_enc, n3pBMorph_enc]
  rfl

theorem n3pMVLoopS_rep (Q : Pres) (F : GmMorph) (L : List Decl) (Δ : Ctx) (B : Srt) :
    ∀ k : Nat, n3pMVLoopS Q F (List.replicate k (.op Δ B) ++ L) =
      (n3pMVLoopS Q F L).map (List.replicate k (n3pMVOpD Δ.length) ++ ·)
  | 0 => by
    cases h : n3pMVLoopS Q F L <;> simp [h]
  | k + 1 => by
    show Option.map (n3pMVOpD Δ.length :: ·)
      (n3pMVLoopS Q F (List.replicate k (.op Δ B) ++ L)) = _
    rw [n3pMVLoopS_rep Q F L Δ B k]
    cases h : n3pMVLoopS Q F L <;> simp [h, List.replicate_succ]

theorem n3pMVLoopS_axs (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n)) :
    ∀ E0 : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n),
      (∀ q ∈ E0, n3pBAx (n3pMVMapEq σu σb q) ∈ n3pBPres mu mb n E') →
      n3pMVLoopS (n3pBPres mu mb n E') (n3pBMorph σu σb E) (E0.map n3pBAx) =
        some (E0.map (fun q => n3pMVAxD
          (n3pIdx (gtDecl (n3pBAx (n3pMVMapEq σu σb q))) ((n3pBPres mu mb n E').map gtDecl)) n))
  | [], _ => rfl
  | q :: E0, h => by
    have ih := n3pMVLoopS_axs σu σb E E' E0 (fun q' hq' => h q' (List.mem_cons.2 (Or.inr hq')))
    have hmem : gtDecl (n3pBAx (n3pMVMapEq σu σb q)) ∈ (n3pBPres mu mb n E').map gtDecl :=
      List.mem_map.2 ⟨_, h q (List.mem_cons.2 (Or.inl rfl)), rfl⟩
    have hfind := n3pMVFind_mem _ _ 0 hmem
    rw [Nat.zero_add] at hfind
    have hlen : (n3pBCtx n).length = n := by simp [n3pBCtx]
    show n3pMVAxCase (n3pPFindT (n3pPKey (n3pBMorph σu σb E) (n3pBCtx n) (n3pBEnc q.1)
      (n3pBEnc q.2) r15DescSort) 0 ((n3pBPres mu mb n E').map gtDecl)) (n3pBCtx n).length
        (n3pMVLoopS (n3pBPres mu mb n E') (n3pBMorph σu σb E) (E0.map n3pBAx)) = _
    rw [n3pMVKey σu σb E q, hfind, ih, hlen]
    rfl

theorem n3pMVLoopS_axs_none (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n)) :
    ∀ E0 : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n),
      (∃ q ∈ E0, n3pBAx (n3pMVMapEq σu σb q) ∉ n3pBPres mu mb n E') →
      n3pMVLoopS (n3pBPres mu mb n E') (n3pBMorph σu σb E) (E0.map n3pBAx) = none
  | [], ⟨_, hq, _⟩ => absurd hq List.not_mem_nil
  | q :: E0, ⟨q0, hq0, hn⟩ => by
    show n3pMVAxCase (n3pPFindT (n3pPKey (n3pBMorph σu σb E) (n3pBCtx n) (n3pBEnc q.1)
      (n3pBEnc q.2) r15DescSort) 0 ((n3pBPres mu mb n E').map gtDecl)) (n3pBCtx n).length
        (n3pMVLoopS (n3pBPres mu mb n E') (n3pBMorph σu σb E) (E0.map n3pBAx)) = none
    rw [n3pMVKey σu σb E q]
    by_cases hm : n3pBAx (n3pMVMapEq σu σb q) ∈ n3pBPres mu mb n E'
    · have hrest : ∃ q' ∈ E0, n3pBAx (n3pMVMapEq σu σb q') ∉ n3pBPres mu mb n E' := by
        rcases List.mem_cons.1 hq0 with rfl | h
        · exact absurd hm hn
        · exact ⟨q0, h, hn⟩
      rw [n3pMVLoopS_axs_none σu σb E E' E0 hrest]
      cases n3pPFindT (gtDecl (n3pBAx (n3pMVMapEq σu σb q))) 0 ((n3pBPres mu mb n E').map gtDecl) <;>
        rfl
    · have hnot : gtDecl (n3pBAx (n3pMVMapEq σu σb q)) ∉ (n3pBPres mu mb n E').map gtDecl := by
        intro hmm
        obtain ⟨D, hD, hDe⟩ := List.mem_map.1 hmm
        obtain rfl := n3pMVDecl_ax_inj (n3pBCtx n) (n3pBEnc (n3pBMap σu σb q.1))
          (n3pBEnc (n3pBMap σu σb q.2)) r15DescSort D hDe
        exact hm hD
      rw [n3pMVFind_none _ _ 0 hnot]
      rfl

/-- **On the family the producer computes `n3pMVOblD`**, whenever every
translated source axiom occurs as a declaration of the target. -/
theorem n3pMVLoopS_family (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hD : ∀ q ∈ E, n3pBAx (n3pMVMapEq σu σb q) ∈ n3pBPres mu mb n E') :
    n3pMVLoopS (n3pBPres mu mb n E') (n3pBMorph σu σb E) (n3pBPres nu nb n E) =
      some (n3pMVOblD σu σb E E') := by
  show Option.map (n3pPSortD :: ·) (n3pMVLoopS (n3pBPres mu mb n E') (n3pBMorph σu σb E)
    (List.replicate nu (Decl.op [r15DescSort] r15DescSort) ++
      (List.replicate nb (Decl.op [r15DescSort, r15DescSort] r15DescSort) ++ E.map n3pBAx))) = _
  rw [n3pMVLoopS_rep, n3pMVLoopS_rep, n3pMVLoopS_axs σu σb E E' E hD]
  rfl

/-- **Converse on the family**: if some translated source axiom is not a
declaration of the target, production fails. -/
theorem n3pMVLoopS_family_none (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)
    (hq : q ∈ E) (hn : n3pBAx (n3pMVMapEq σu σb q) ∉ n3pBPres mu mb n E') :
    n3pMVLoopS (n3pBPres mu mb n E') (n3pBMorph σu σb E) (n3pBPres nu nb n E) = none := by
  show Option.map (n3pPSortD :: ·) (n3pMVLoopS (n3pBPres mu mb n E') (n3pBMorph σu σb E)
    (List.replicate nu (Decl.op [r15DescSort] r15DescSort) ++
      (List.replicate nb (Decl.op [r15DescSort, r15DescSort] r15DescSort) ++ E.map n3pBAx))) = _
  rw [n3pMVLoopS_rep, n3pMVLoopS_rep, n3pMVLoopS_axs_none σu σb E E' E ⟨q, hq, hn⟩]
  rfl

/-- **Exact production condition on the family.** -/
theorem n3pMVLoopS_family_iff (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n)) :
    (n3pMVLoopS (n3pBPres mu mb n E') (n3pBMorph σu σb E) (n3pBPres nu nb n E)).isSome = true ↔
      ∀ q ∈ E, n3pBAx (n3pMVMapEq σu σb q) ∈ n3pBPres mu mb n E' := by
  constructor
  · intro h q hq
    refine Classical.byContradiction fun hn => ?_
    rw [n3pMVLoopS_family_none σu σb E E' q hq hn] at h
    simp at h
  · intro hD
    rw [n3pMVLoopS_family σu σb E E' hD]
    rfl

/-- Containment of laws gives the declaration condition. -/
theorem n3pMVCont_decl (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hE : ∀ q ∈ E, n3pMVMapEq σu σb q ∈ E') :
    ∀ q ∈ E, n3pBAx (n3pMVMapEq σu σb q) ∈ n3pBPres mu mb n E' := fun q hq =>
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.2 ⟨_, hE q hq, rfl⟩)))

/-! ### Acceptance by the original `gmCheck` and `gmRegular` -/

theorem n3pMVPres_ax
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    {j : Nat} {q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n}
    (hq : E[j]? = some q) : (n3pBPres nu nb n E)[nu + nb + j + 1]? = some (n3pBAx q) := by
  have hge : (List.replicate nu n3pBUDecl).length ≤ nu + nb + j := by
    rw [List.length_replicate]; omega
  have hge' : (List.replicate nb n3pBBDecl).length ≤
      nu + nb + j - (List.replicate nu n3pBUDecl).length := by
    rw [List.length_replicate, List.length_replicate]; omega
  have hidx : nu + nb + j - (List.replicate nu n3pBUDecl).length -
      (List.replicate nb n3pBBDecl).length = j := by
    rw [List.length_replicate, List.length_replicate]; omega
  show (List.replicate nu n3pBUDecl ++
    (List.replicate nb n3pBBDecl ++ E.map n3pBAx))[nu + nb + j]? = some (n3pBAx q)
  rw [List.getElem?_append_right hge, List.getElem?_append_right hge', List.getElem?_map, hidx, hq]
  rfl

theorem n3pMVPres_ax_index
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    {k : Nat} {D : Decl} (hk : (n3pBPres nu nb n E)[k + 1]? = some D) (hnk : nu + nb ≤ k) :
    ∃ q, E[k - (nu + nb)]? = some q ∧ D = n3pBAx q := by
  have hk' : (List.replicate nu n3pBUDecl ++
      (List.replicate nb n3pBBDecl ++ E.map n3pBAx))[k]? = some D := hk
  have hge : (List.replicate nu n3pBUDecl).length ≤ k := by rw [List.length_replicate]; omega
  rw [List.getElem?_append_right hge, List.length_replicate] at hk'
  have hge' : (List.replicate nb n3pBBDecl).length ≤ k - nu := by
    rw [List.length_replicate]; omega
  rw [List.getElem?_append_right hge', List.length_replicate, List.getElem?_map,
    show k - nu - nb = k - (nu + nb) by omega] at hk'
  cases hq : E[k - (nu + nb)]? with
  | none =>
    rw [hq] at hk'
    simp at hk'
  | some q =>
    rw [hq] at hk'
    exact ⟨q, rfl, (Option.some.inj hk').symm⟩

theorem n3pMVOblD_get_sort (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n)) :
    (n3pMVOblD σu σb E E').getD 0 default = n3pPSortD := rfl

theorem n3pMVOblD_get_un (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (o : Fin nu) : (n3pMVOblD σu σb E E').getD (o.val + 1) default = n3pMVOpD 1 := by
  have hlt : o.val < (List.replicate nu (n3pMVOpD 1)).length := by
    rw [List.length_replicate]; exact o.isLt
  rw [n3pMVOblD, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    List.getElem?_replicate, ite_eq_left o.isLt]
  all_goals rfl

theorem n3pMVOblD_get_bin (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (c : Fin nb) : (n3pMVOblD σu σb E E').getD (nu + c.val + 1) default = n3pMVOpD 2 := by
  have hge : (List.replicate nu (n3pMVOpD 1)).length ≤ nu + c.val := by
    rw [List.length_replicate]; omega
  have hlt : c.val < (List.replicate nb (n3pMVOpD 2)).length := by
    rw [List.length_replicate]; exact c.isLt
  rw [n3pMVOblD, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
    List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_append_left hlt,
    List.getElem?_replicate, ite_eq_left c.isLt]
  all_goals rfl

theorem n3pMVOblD_get_ax (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    {j : Nat} {q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n}
    (hq : E[j]? = some q) :
    (n3pMVOblD σu σb E E').getD (nu + nb + j + 1) default =
      n3pMVAxD (n3pIdx (gtDecl (n3pBAx (n3pMVMapEq σu σb q))) ((n3pBPres mu mb n E').map gtDecl)) n := by
  have hge : (List.replicate nu (n3pMVOpD 1)).length ≤ nu + nb + j := by
    rw [List.length_replicate]; omega
  have hge' : (List.replicate nb (n3pMVOpD 2)).length ≤
      nu + nb + j - (List.replicate nu (n3pMVOpD 1)).length := by
    rw [List.length_replicate, List.length_replicate]; omega
  have hidx : nu + nb + j - (List.replicate nu (n3pMVOpD 1)).length -
      (List.replicate nb (n3pMVOpD 2)).length = j := by
    rw [List.length_replicate, List.length_replicate]; omega
  rw [n3pMVOblD, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
    List.getElem?_append_right hge', List.getElem?_map, hidx, hq]
  all_goals rfl

/-- **The produced obligations pass the original morphism checker and
regularity test**, for every `n` and every law list, under the declaration
condition. -/
theorem n3pMVOblD_accepted (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hD : ∀ q ∈ E, n3pBAx (n3pMVMapEq σu σb q) ∈ n3pBPres mu mb n E') :
    gmCheck (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pBMorph σu σb E)
        (n3pMVOblD σu σb E E') = true ∧
      gmRegular (n3pBPres nu nb n E) (n3pMVOblD σu σb E E') = true := by
  constructor
  · simp only [gmCheck, Bool.and_eq_true]
    refine ⟨n3pBMorph_shape σu σb E, ?_⟩
    apply List.all_eq_true.2
    intro k hk
    have hlt := List.mem_range.1 hk
    obtain ⟨D, hDk⟩ : ∃ D, (n3pBPres nu nb n E)[k]? = some D := ⟨_, List.getElem?_eq_getElem hlt⟩
    simp only [hDk]
    rcases k with _ | k
    · simp only [n3pBPres, List.getElem?_cons_zero, Option.some.injEq] at hDk
      subst D
      rw [n3pMVOblD_get_sort]
      all_goals rfl
    · rcases n3pBPres_lookup E hDk with ⟨o, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨hnk, -, -, -⟩
      · rw [n3pMVOblD_get_un]
        show check (n3pBPres mu mb n E')
          (.tm (gmCtx (n3pBMorph σu σb E) [r15DescSort]) (gmOpImg (n3pBMorph σu σb E) (o.val + 1))
            (gmSrt (n3pBMorph σu σb E) r15DescSort)) (n3pMVOpD 1) = true
        rw [n3pBMorph_image_un]
        exact n3pMVOpD_check (k := 1) (n3pBPres_sort E') (n3pBPres_un E' (σu o))
      · rw [n3pMVOblD_get_bin]
        show check (n3pBPres mu mb n E')
          (.tm (gmCtx (n3pBMorph σu σb E) [r15DescSort, r15DescSort])
            (gmOpImg (n3pBMorph σu σb E) (nu + c.val + 1)) (gmSrt (n3pBMorph σu σb E) r15DescSort))
          (n3pMVOpD 2) = true
        rw [n3pBMorph_image_bin]
        exact n3pMVOpD_check (k := 2) (n3pBPres_sort E') (n3pBPres_bin E' (σb c))
      · obtain ⟨q, hq, rfl⟩ := n3pMVPres_ax_index E hDk hnk
        obtain ⟨j, rfl⟩ : ∃ j, k = nu + nb + j := ⟨k - (nu + nb), by omega⟩
        rw [show nu + nb + j - (nu + nb) = j by omega] at hq
        rw [n3pMVOblD_get_ax σu σb E E' hq]
        have hpos := n3pMVIdx_get (n3pBPres mu mb n E') (n3pBCtx n)
          (n3pBEnc (n3pBMap σu σb q.1)) (n3pBEnc (n3pBMap σu σb q.2)) r15DescSort
          (List.mem_map.2 ⟨_, hD q (List.mem_of_getElem? hq), rfl⟩)
        show check (n3pBPres mu mb n E')
          (.tmEq (gmCtx (n3pBMorph σu σb E) (n3pBCtx n)) (gmTm (n3pBMorph σu σb E) (n3pBEnc q.1))
            (gmTm (n3pBMorph σu σb E) (n3pBEnc q.2)) (gmSrt (n3pBMorph σu σb E) r15DescSort))
          (n3pMVAxD (n3pIdx (gtDecl (n3pBAx (n3pMVMapEq σu σb q)))
            ((n3pBPres mu mb n E').map gtDecl)) n) = true
        rw [n3pMVMorph_ctx σu σb E n, n3pBMorph_enc, n3pBMorph_enc]
        exact n3pMVAxD_check (n3pBPres_sort E') hpos (n3pBEnc_scoped _) (n3pBEnc_scoped _)
  · simp only [gmRegular]
    apply List.all_eq_true.2
    intro k hk
    have hlt := List.mem_range.1 hk
    obtain ⟨D, hDk⟩ : ∃ D, (n3pBPres nu nb n E)[k]? = some D := ⟨_, List.getElem?_eq_getElem hlt⟩
    simp only [hDk]
    rcases k with _ | k
    · simp only [n3pBPres, List.getElem?_cons_zero, Option.some.injEq] at hDk
      subst D
      rfl
    · rcases n3pBPres_lookup E hDk with ⟨o, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨_, q, _, rfl⟩
      · rw [n3pMVOblD_get_un]
        all_goals rfl
      · rw [n3pMVOblD_get_bin]
        all_goals rfl
      · rfl

end family

/-! ## Composition before the gated flow -/

def n3pMVStage : Tree := n3pIPair (gfbComp n3pMVProdT Tree.fstT) gtiI

theorem n3pMVStage_exec {s pr pay o : Tree} {np : Nat}
    (hp : Tree.EvalC n3pMVProdT (.fork s pr) o np) :
    Tree.EvalC n3pMVStage (.fork (.fork s pr) pay) (.fork o (.fork (.fork s pr) pay)) (np + 14) :=
  (n3pIPair_exec (r15NetCompose_cost (Tree.gcFst _ _) hp) (gtiI_run _)).cast (by omega)

/-- Produce with the multi-variable producer, then the gated flow. -/
def n3pMVFlow : Tree := gfbComp (n3pPGate n3pPOkBr n3pPFailBr) n3pMVStage

theorem n3pMVFlow_produced {s pr pay q vout : Tree} {np nv : Nat}
    (hp : Tree.EvalC n3pMVProdT (.fork s pr) (.stem q) np)
    (hv : Tree.EvalC n3pVFlow (.fork (.fork s q) pay) vout nv) :
    Tree.EvalC n3pMVFlow (.fork (.fork s pr) pay) (.fork (gtBool true) vout) (np + nv + 86) :=
  (r15NetCompose_cost (n3pMVStage_exec hp) (n3pPGate_stem (n3pPOkBr_exec hv))).cast (by omega)

theorem n3pMVFlow_failed {s pr pay : Tree} {np : Nat}
    (hp : Tree.EvalC n3pMVProdT (.fork s pr) .leaf np) :
    Tree.EvalC n3pMVFlow (.fork (.fork s pr) pay) (.fork (gtBool false) s) (np + 49) :=
  (r15NetCompose_cost (n3pMVStage_exec hp) (n3pPGate_leaf (n3pPFailBr_exec s pr pay))).cast
    (by omega)

/-- Produced, then refused by any refusing installer Run: unique, no code premise. -/
theorem n3pMVFlow_instRefused {s pr pay q s' : Tree} {np : Nat}
    (hp : Tree.EvalC n3pMVProdT (.fork s pr) (.stem q) np)
    (h : Tree.Run n3pIProg [.fork s q] n3pInstF (.fork (gtBool false) s')) :
    ∃ n, Tree.EvalC n3pMVFlow (.fork (.fork s pr) pay)
        (.fork (gtBool true) (.fork (gtBool false) s')) n ∧
      ∀ r m, Tree.EvalC n3pMVFlow (.fork (.fork s pr) pay) r m →
        r = .fork (gtBool true) (.fork (gtBool false) s') ∧ m = n := by
  obtain ⟨_, _, _, hv, _⟩ := n3pVFlow_refuse_run (pay := pay) h
  have hf := n3pMVFlow_produced hp hv
  exact ⟨_, hf, fun r m hm => hm.det hf⟩

/-- **Family, end to end, with the stored code `n3pUseT`.** Production, the
original `gmCheck`/`gmRegular` (derived by `n3pMVOblD_accepted`), checked
installation (target check by `gmD_ok`) and use, in one EvalC derivation.
Premises: the declaration condition `hD`, source acceptance `hc`, and
`gmArgsOK J`. -/
theorem n3pMVFlow_family_use {nu nb mu mb n : Nat} (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (hD : ∀ q ∈ E, n3pBAx (n3pMVMapEq σu σb q) ∈ n3pBPres mu mb n E') (a : Tree)
    {J : Judgement} {d : Deriv} (hc : check (n3pBPres nu nb n E) J d = true) (hJ : gmArgsOK J)
    (J2 : Judgement) (d2 : Deriv) :
    ∃ N, Tree.EvalC n3pMVFlow
        (.fork (.fork (n3pIState n3pUseT (n3pBPres nu nb n E) (.stem a) J d)
          (n3pPReq (n3pBPres mu mb n E') (n3pBMorph σu σb E))) (r15NetProofPair J2 d2))
        (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT (n3pBPres mu mb n E') a
          (gmJ (n3pBMorph σu σb E) J)
          (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pBMorph σu σb E)
            (n3pMVOblD σu σb E E') J d))
          (gtBool (check (n3pBPres mu mb n E') J2 d2))))) N ∧
      ∀ r k, Tree.EvalC n3pMVFlow
          (.fork (.fork (n3pIState n3pUseT (n3pBPres nu nb n E) (.stem a) J d)
            (n3pPReq (n3pBPres mu mb n E') (n3pBMorph σu σb E))) (r15NetProofPair J2 d2)) r k →
        r = .fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT (n3pBPres mu mb n E') a
          (gmJ (n3pBMorph σu σb E) J)
          (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pBMorph σu σb E)
            (n3pMVOblD σu σb E E') J d))
          (gtBool (check (n3pBPres mu mb n E') J2 d2)))) ∧ k = N := by
  have hrun := n3pMVProd_run n3pUseT (n3pBPres nu nb n E) (.stem a) J d (n3pBPres mu mb n E')
    (n3pBMorph σu σb E)
  rw [n3pMVLoopS_family σu σb E E' hD] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pMVProdT_exec hrun
  have hacc := n3pMVOblD_accepted σu σb E E' hD
  have hi := n3pInst_ok n3pUseT a (Pres.scoped_of_WF (n3pBPres_WF nu nb n E))
    (Pres.scoped_of_WF (n3pBPres_WF mu mb n E')) hc hacc.1 hacc.2 hJ
  obtain ⟨_, _, _, hie, _⟩ := n3pInstT_exec hi
  have hrunU := n3pUse_run n3pUseT
    (.fork a (.fork (gtJ (gmJ (n3pBMorph σu σb E) J))
      (gtDeriv (gmD (n3pBPres nu nb n E) (n3pBPres mu mb n E') (n3pBMorph σu σb E)
        (n3pMVOblD σu σb E E') J d))))
    (n3pBPres mu mb n E') J2 d2
  obtain ⟨_, _, _, hu, _⟩ := n3pUseT_exec hrunU
  have hf := n3pMVFlow_produced hp (n3pVFlow_ok hie hu)
  exact ⟨_, hf, fun r k hm => hm.det hf⟩

/-- On the family, a missing translated axiom declaration makes production
fail: `fork ff state`, unique, for any code and payload. -/
theorem n3pMVFlow_family_none {nu nb mu mb n : Nat} (σu : Fin nu → Fin mu) (σb : Fin nb → Fin mb)
    (E : List (r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n))
    (E' : List (r15DescBinaryTerm (Fin mu) (Fin mb) n × r15DescBinaryTerm (Fin mu) (Fin mb) n))
    (q : r15DescBinaryTerm (Fin nu) (Fin nb) n × r15DescBinaryTerm (Fin nu) (Fin nb) n)
    (hq : q ∈ E) (hn : n3pBAx (n3pMVMapEq σu σb q) ∉ n3pBPres mu mb n E')
    (code al : Tree) (J : Judgement) (d : Deriv) (pay : Tree) :
    ∃ N, Tree.EvalC n3pMVFlow
        (.fork (.fork (n3pIState code (n3pBPres nu nb n E) al J d)
          (n3pPReq (n3pBPres mu mb n E') (n3pBMorph σu σb E))) pay)
        (.fork (gtBool false) (n3pIState code (n3pBPres nu nb n E) al J d)) N ∧
      ∀ r k, Tree.EvalC n3pMVFlow
          (.fork (.fork (n3pIState code (n3pBPres nu nb n E) al J d)
            (n3pPReq (n3pBPres mu mb n E') (n3pBMorph σu σb E))) pay) r k →
        r = .fork (gtBool false) (n3pIState code (n3pBPres nu nb n E) al J d) ∧ k = N := by
  have hrun := n3pMVProd_run code (n3pBPres nu nb n E) al J d (n3pBPres mu mb n E')
    (n3pBMorph σu σb E)
  rw [n3pMVLoopS_family_none σu σb E E' q hq hn] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pMVProdT_exec hrun
  have hf := n3pMVFlow_failed (pay := pay) hp
  exact ⟨_, hf, fun r k hm => hm.det hf⟩

/-! ## Concrete: a two-variable binary law migrated into a larger target -/

/-- The implication law of `GatDescentPushBinary`: `x → (y → x) = y → (y → y)`. -/
def n3pMVLaw : r15DescBinaryTerm (Fin 1) (Fin 1) 2 × r15DescBinaryTerm (Fin 1) (Fin 1) 2 :=
  (n3pImp n3pX (n3pImp n3pY n3pX), n3pImp n3pY (n3pImp n3pY n3pY))

theorem n3pMVLaws_eq : n3pImpLaws = [n3pMVLaw] := rfl

def n3pMVSu : Fin 1 → Fin 2 := fun _ => 1
def n3pMVSb : Fin 1 → Fin 1 := fun i => i

/-- An extra target law, placed before the image, so the search position is
not the first axiom. -/
def n3pMVExtra : r15DescBinaryTerm (Fin 2) (Fin 1) 2 × r15DescBinaryTerm (Fin 2) (Fin 1) 2 :=
  (.binary 0 (.var 1) (.var 0), .unary 0 (.var 0))

def n3pMVE' : List (r15DescBinaryTerm (Fin 2) (Fin 1) 2 × r15DescBinaryTerm (Fin 2) (Fin 1) 2) :=
  n3pMVExtra :: n3pImpLaws.map (n3pMVMapEq n3pMVSu n3pMVSb)

def n3pMVQ : Pres := n3pBPres 2 1 2 n3pMVE'
def n3pMVF : GmMorph := n3pBMorph n3pMVSu n3pMVSb n3pImpLaws

theorem n3pMVCont : ∀ q ∈ n3pImpLaws, n3pBAx (n3pMVMapEq n3pMVSu n3pMVSb q) ∈ n3pMVQ :=
  fun q hq => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩)))

/-- The source evidence: the law itself, by the produced-style axiom instance. -/
def n3pMVJ0 : Judgement :=
  .tmEq (n3pBCtx 2) (n3pBEnc n3pMVLaw.1) (n3pBEnc n3pMVLaw.2) r15DescSort
def n3pMVD0 : Deriv := n3pMVAxD 3 2

theorem n3pMVD0_checked : check n3pImpPres n3pMVJ0 n3pMVD0 = true :=
  n3pMVAxD_check (n3pBPres_sort _) (n3pMVPres_ax n3pImpLaws (j := 0) (q := n3pMVLaw) rfl)
    (n3pBEnc_scoped _) (n3pBEnc_scoped _)

/-- A distinct task in the target: the extra law. -/
def n3pMVJ2 : Judgement :=
  .tmEq (n3pBCtx 2) (n3pBEnc n3pMVExtra.1) (n3pBEnc n3pMVExtra.2) r15DescSort
def n3pMVD2 : Deriv := n3pMVAxD 4 2

theorem n3pMVTask_Q : check n3pMVQ n3pMVJ2 n3pMVD2 = true :=
  n3pMVAxD_check (n3pBPres_sort _) (n3pMVPres_ax n3pMVE' (j := 0) (q := n3pMVExtra) rfl)
    (n3pBEnc_scoped _) (n3pBEnc_scoped _)

theorem n3pMVTask_P : check n3pImpPres n3pMVJ2 n3pMVD2 = false := by decide +kernel

def n3pMVS0 : Tree := n3pIState n3pUseT n3pImpPres (Tree.num 2) n3pMVJ0 n3pMVD0
def n3pMVPR : Tree := n3pPReq n3pMVQ n3pMVF

/-- The produced obligations for this migration (generic theorem, not evaluated). -/
theorem n3pMVProd_example :
    Tree.Run n3pMVProg [.fork n3pMVS0 n3pMVPR] n3pPProdF
      (.stem (n3pIReq n3pMVQ n3pMVF (n3pMVOblD n3pMVSu n3pMVSb n3pImpLaws n3pMVE'))) := by
  have h := n3pMVProd_run n3pUseT (n3pBPres 1 1 2 n3pImpLaws) (Tree.num 2) n3pMVJ0 n3pMVD0
    (n3pBPres 2 1 2 n3pMVE') (n3pBMorph n3pMVSu n3pMVSb n3pImpLaws)
  rw [n3pMVLoopS_family n3pMVSu n3pMVSb n3pImpLaws n3pMVE' n3pMVCont] at h
  exact h

/-- **Concrete end to end**: produce, check, install and use, with the
distinct target task answered `tt` on the installed state. -/
theorem n3pMVFlow_example :
    ∃ N, Tree.EvalC n3pMVFlow (.fork (.fork n3pMVS0 n3pMVPR) (r15NetProofPair n3pMVJ2 n3pMVD2))
      (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState n3pUseT n3pMVQ (Tree.num 1)
        (gmJ n3pMVF n3pMVJ0)
        (gmD n3pImpPres n3pMVQ n3pMVF (n3pMVOblD n3pMVSu n3pMVSb n3pImpLaws n3pMVE') n3pMVJ0 n3pMVD0))
        (gtBool true)))) N := by
  obtain ⟨N, hN, _⟩ := n3pMVFlow_family_use n3pMVSu n3pMVSb n3pImpLaws n3pMVE' n3pMVCont
    (Tree.num 1) n3pMVD0_checked trivial n3pMVJ2 n3pMVD2
  rw [show check (n3pBPres 2 1 2 n3pMVE') n3pMVJ2 n3pMVD2 = true from n3pMVTask_Q] at hN
  exact ⟨N, hN⟩

/-- The same task is rejected under the old presentation (Run level). -/
theorem n3pMVTask_underP :
    Tree.Run n3pIProg [.fork n3pMVS0 (r15NetProofPair n3pMVJ2 n3pMVD2)] n3pUseF (gtBool false) := by
  have h := n3pUse_run n3pUseT (.fork (Tree.num 2) (.fork (gtJ n3pMVJ0) (gtDeriv n3pMVD0)))
    n3pImpPres n3pMVJ2 n3pMVD2
  rw [n3pMVTask_P] at h
  exact h

/-- Kernel-evaluated producer run on the same input: its exact price. -/
def n3pMVGc : Option (Tree × Nat × Nat) :=
  Tree.gcFOW n3pMVProg n3pCFuel [.fork n3pMVS0 n3pMVPR] n3pPProdF

theorem n3pMVGc_eq :
    n3pMVGc = some (.stem (n3pIReq n3pMVQ n3pMVF (n3pMVOblD n3pMVSu n3pMVSb n3pImpLaws n3pMVE')),
      n3pIK n3pMVGc, n3pIW n3pMVGc) := by decide +kernel

theorem n3pMVHp :
    Tree.EvalC n3pMVProdT (.fork n3pMVS0 n3pMVPR)
      (.stem (n3pIReq n3pMVQ n3pMVF (n3pMVOblD n3pMVSu n3pMVSb n3pImpLaws n3pMVE')))
      (n3pIW n3pMVGc + 18) :=
  gcEntry_sim n3pMVProd_index (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pMVGc_eq)

/-! ## Concrete: missing image (converse) -/

/-- A target without the image of the law. -/
def n3pMVQmiss : Pres := n3pBPres 2 1 2 [n3pMVExtra]

/-- Decided on encoded trees (`Decl` has no decidable equality). -/
theorem n3pMVMiss_notMemT :
    gtDecl (n3pBAx (n3pMVMapEq n3pMVSu n3pMVSb n3pMVLaw)) ∉ n3pMVQmiss.map gtDecl := by
  decide +kernel

theorem n3pMVMiss_notMem :
    n3pBAx (n3pMVMapEq n3pMVSu n3pMVSb n3pMVLaw) ∉ n3pMVQmiss :=
  fun hm => n3pMVMiss_notMemT (List.mem_map.2 ⟨_, hm, rfl⟩)

theorem n3pMVFlow_missing (pay : Tree) :
    ∃ N, Tree.EvalC n3pMVFlow (.fork (.fork n3pMVS0 (n3pPReq n3pMVQmiss n3pMVF)) pay)
      (.fork (gtBool false) n3pMVS0) N := by
  obtain ⟨N, hN, _⟩ := n3pMVFlow_family_none n3pMVSu n3pMVSb n3pImpLaws [n3pMVExtra] n3pMVLaw
    (List.mem_singleton.2 rfl) n3pMVMiss_notMem n3pUseT (Tree.num 2) n3pMVJ0 n3pMVD0 pay
  exact ⟨N, hN⟩

/-! ## Outside-family control: production succeeds, the original checker refuses -/

/-- One sort and one unary operation, no laws. -/
def n3pMVPo : Pres := n3pBPres 1 0 1 []

/-- `f ↦ f ∘ f`: a valid morphism whose image is not an identity-argument application. -/
def n3pMVFo : GmMorph := [.sort r15DescSort, .op (.op 1 [.op 1 [.var 0]])]

theorem n3pMVo_prod : n3pMVLoopS n3pMVPo n3pMVFo n3pMVPo = some [n3pPSortD, n3pMVOpD 1] := rfl

/-- The produced obligations are rejected by the unchanged checker. -/
theorem n3pMVo_refused : gmCheck n3pMVPo n3pMVPo n3pMVFo [n3pPSortD, n3pMVOpD 1] = false := by
  decide +kernel

/-- The morphism itself is valid: a different hand-written derivation passes.
The producer is incomplete outside its family. -/
theorem n3pMVo_valid :
    gmCheck n3pMVPo n3pMVPo n3pMVFo
      [n3pPSortD, .op (.argsCons (n3pMVOpD 1) (.argsNil (n3pMVCtxD 1)))] = true := by
  decide +kernel

def n3pMVJo : Judgement := .tm (n3pBCtx 1) (.op 1 (n3pMVIds 0 1)) r15DescSort

theorem n3pMVJo_checked : check n3pMVPo n3pMVJo (n3pMVOpD 1) = true :=
  n3pMVOpD_check (k := 1) (n3pBPres_sort _) (n3pBPres_un (nu := 1) (nb := 0) (n := 1) [] 0)

def n3pMVSo : Tree := n3pIState n3pUseT n3pMVPo (Tree.num 1) n3pMVJo (n3pMVOpD 1)

/-- **Outside-family control in the composite**: produced (outer `tt`), then
refused by the installer's executed `gmCheck` (inner `ff`), the whole state
kept, unique. -/
theorem n3pMVFlow_outside (pay : Tree) :
    ∃ N, Tree.EvalC n3pMVFlow (.fork (.fork n3pMVSo (n3pPReq n3pMVPo n3pMVFo)) pay)
        (.fork (gtBool true) (.fork (gtBool false) n3pMVSo)) N ∧
      ∀ r m, Tree.EvalC n3pMVFlow (.fork (.fork n3pMVSo (n3pPReq n3pMVPo n3pMVFo)) pay) r m →
        r = .fork (gtBool true) (.fork (gtBool false) n3pMVSo) ∧ m = N := by
  have hrun := n3pMVProd_run n3pUseT n3pMVPo (Tree.num 1) n3pMVJo (n3pMVOpD 1) n3pMVPo n3pMVFo
  rw [n3pMVo_prod] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pMVProdT_exec hrun
  exact n3pMVFlow_instRefused (pay := pay) hp
    (n3pInst_missingLaw n3pUseT (Tree.num 0) n3pMVJo_checked n3pMVo_refused)

end TreeCalculus.Gat

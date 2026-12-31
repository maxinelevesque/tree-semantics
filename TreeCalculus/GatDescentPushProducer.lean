/-
# N3: an executed obligation producer (E → F), composed before the gated flow

The installer's request carries the morphism obligations `ds`. Up to now they
were hand-written (`n3pKD1`, `n3pKD2`), and Cert's producer `n3pOblD` is a
host function. This file adds a first-order program that computes `ds` from
the same encoded presentation `P` (in the state) and target `Q` and morphism
`F` (in a partial request) that the installer reads. It also composes the
program, compiled, before the gated flow `n3pVFlow`.

**Producer** (`n3pPProg = guProg ++ [loop, search, entry]`, compiled `n3pProdT`).
On `fork state (fork (gtPres Q) (guMorph F))` it reads `gtPres P` from the
state and walks `P`'s declarations in order:
- a sort declaration gives the constant derivation `n3pPSortD`;
- an operation declaration gives the constant `n3pPOpD = n3pWordD 1`;
- an axiom declaration `ax Γ l r A` is translated by the accepted `gmCtx`,
  `gmTm` and `gmSrt` programs (functions 36, 33, 35) into the encoded
  declaration `ax (gmCtx F Γ) (gmTm F l) (gmTm F r) (gmSrt F A)`. That
  declaration is searched for in `gtPres Q` by linear tree comparison
  (function 0, `gtEqF`). At the first position `j` it gives `r15DescAxD j`;
- anything else (a `sortAx` declaration, a missing image, a malformed list)
  makes the whole production fail.

On success the producer returns `stem (n3pIReq Q F ds)`, the full installer
request. On failure it returns `leaf`. The search and construction are part
of the executed program and are counted in its EvalC count.

**Supported family.** The producer runs, and has a Run, on every encoded
state and partial request (`n3pPProd_run`, against the Lean specification
`n3pPLoopS`). Its output is *proved correct* only for unary word
presentations `n3pPres n E → n3pPres m E'` along `n3pMorph σ E` with law
containment: there it equals Cert's `n3pOblD`
(`n3pPLoopS_unary`). The constant sort and operation derivations, and the
one-variable axiom instance `r15DescAxD j`, are only right for that family.
For other GATs nothing is claimed: whatever the producer returns, the
installer runs the original `gmCheck`/`gmRegular` on it. Arbitrary GATs are
not supported.

**Composite** `n3pPFlow` on `fork (fork state partialRequest) pay`:
- production succeeds with request `q`: the gated flow `n3pVFlow` runs on
  `fork (fork state q) pay` and the output is `fork tt vflowOutput`;
- production fails: the output is `fork ff state`.

The failure branch `n3pPFailBr` is a constant paired with projections; it
contains neither the installer nor the gated flow (branch construction, not
a trace claim). `n3pPFlow_failed` has no premise about the installer or the
stored code.

**Exact EvalC overheads** (tree-calculus rule applications; FO steps,
weights, sizes and physical cost are separate):
- produced: `np + nv + 86`, where `np` is the producer's count and `nv` the
  gated flow's;
- production failed: `np + 49`.

**Derived, not assumed.** For the unary family, the produced obligations
pass the original `gmCheck` and `gmRegular`, by Cert's `n3pOblD_accepted`.
The target check is derived by `gmD_ok` inside `n3pInst_ok`.
`n3pPFlow_unary_ok` composes production, checked installation and use in one
EvalC derivation.

**Concrete.**
- The produced requests equal the hand-written `n3pIR1`/`n3pIR2`
  (`n3pPKD1_eq`, `n3pPKD2_eq`).
- `n3pPFlow1` and `n3pPFlow2` run produced migrations S0 → S1 and S1 → S2
  with exact counts, using kernel-evaluated weights; no numerals are quoted.
- A missing target law makes production fail, which is observable as
  `fork ff S1`; the original checker rejects the hand-written obligations
  there too (`n3pK_changedLaw`).

**Separate and not claimed.**
- The host supplies the encoded inputs (`gtPres`, `guMorph`, the state); the
  cost of encoding or generating them is not counted.
- No code generation, authentication, replay protection, input-size bound,
  physical cost or axiom audit.
- No non-regular witness: the produced obligations for the supported family
  are always regular.

Status: source draft, not compiled.
-/
import TreeCalculus.GatDescentPushVerdict
import TreeCalculus.GatDescentPushCert

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Specification -/

def n3pPSortD : Deriv := .sortSym (.argsNil .teleNil)
def n3pPOpD : Deriv := n3pWordD 1
def n3pPAxD (j : Nat) : Deriv := r15DescAxD j

/-- The encoded translation of an axiom declaration: the search key. -/
def n3pPKey (F : GmMorph) (Γ : Ctx) (l r : Tm) (A : Srt) : Tree :=
  gtDecl (.ax (gmCtx F Γ) (gmTm F l) (gmTm F r) (gmSrt F A))

/-- First position `≥ p` of `key` in a list of trees (tree equality). -/
def n3pPFindT (key : Tree) : Nat → List Tree → Option Nat
  | _, [] => none
  | p, a :: l => if a = key then some p else n3pPFindT key (p + 1) l

def n3pPAxCase : Option Nat → Option (List Deriv) → Option (List Deriv)
  | some j, o => o.map (n3pPAxD j :: ·)
  | none, _ => none

/-- What the executed producer computes from `Q`, `F` and the declarations of `P`. -/
def n3pPLoopS (Q : Pres) (F : GmMorph) : List Decl → Option (List Deriv)
  | [] => some []
  | .sort _ :: rest => (n3pPLoopS Q F rest).map (n3pPSortD :: ·)
  | .op _ _ :: rest => (n3pPLoopS Q F rest).map (n3pPOpD :: ·)
  | .ax Γ l r A :: rest =>
    n3pPAxCase (n3pPFindT (n3pPKey F Γ l r A) 0 (Q.map gtDecl)) (n3pPLoopS Q F rest)
  | .sortAx _ _ _ :: _ => none

/-- The partial request: target presentation and morphism, no obligations. -/
def n3pPReq (Q : Pres) (F : GmMorph) : Tree := .fork (gtPres Q) (guMorph F)

/-! ## The executed producer -/

/-- Recurse on `fork c rest` (function 96) and prepend a constant derivation. -/
def n3pPComb (ci ri : Nat) (obl : Tree.FO) : Tree.FO :=
  .case (.call 96 (.fork (.var ci) (.var ri))) .leaf (.stem (.fork obl (.var 0))) .leaf

/-- The search key at the axiom environment
`[A, r, b2, l, b1, Γ, u', u, body, tag, rest, d, Fm, Qt, pl, c, x]`. -/
def n3pPKeyF : Tree.FO :=
  .fork (Tree.quoteFO (Tree.num 2))
    (.fork (.call 36 (.fork (.var 12) (.var 5)))
      (.fork (.call 33 (.fork (.var 12) (.var 3)))
        (.fork (.call 33 (.fork (.var 12) (.var 1)))
          (.call 35 (.fork (.var 12) (.var 0))))))

/-- The fixed part of `gtDeriv (r15DescAxD j)` after the index. -/
def n3pPAxTail : Tree :=
  .fork (gtTms [.var 0]) (gtDeriv (.argsCons (.var r15DescCtxD) (.argsNil r15DescCtxD)))

/-- Axiom branch, at `[u', u, body, tag, rest, d, Fm, Qt, pl, c, x]`. -/
def n3pPAxF : Tree.FO :=
  .case (.var 2) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 97 (.fork n3pPKeyF (.fork .leaf (.var 13))))
          .leaf
          (.case (.call 96 (.fork (.var 16) (.var 11)))
            .leaf
            (.stem (.fork
              (.fork (Tree.quoteFO (Tree.num 11)) (.fork (.var 1) (Tree.quoteFO n3pPAxTail)))
              (.var 0)))
            .leaf)
          .leaf)))

/-- Function 96: the loop over `P`'s declarations; argument `fork (fork Qt Fm) Pt`. -/
def n3pPLoopF : Tree.FO :=
  .case (.var 0) .leaf .leaf                           -- x = fork c pl
    (.case (.var 1) .leaf .leaf                        -- c = fork Qt Fm
      (.case (.var 2) (.stem .leaf) .leaf              -- pl = [] ↦ some []
        (.case (.var 1) .leaf .leaf                    -- d = fork tag body
          (.case (.var 1)
            (n3pPComb 7 2 (Tree.quoteFO (gtDeriv n3pPSortD)))       -- tag 0: sort
            (.case (.var 0)
              (n3pPComb 8 3 (Tree.quoteFO (gtDeriv n3pPOpD)))       -- tag 1: op
              (.case (.var 0) n3pPAxF .leaf .leaf)                  -- tag 2: ax; else fail
              .leaf)
            .leaf))))

/-- Function 97: linear search; argument `fork key (fork (num p) list)`. -/
def n3pPSearchF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 0 (.fork (.var 1) (.var 5)))
          (.call 97 (.fork (.var 5) (.fork (.stem (.var 3)) (.var 0))))
          (.stem (.var 4))
          .leaf)))

/-- Function 98: the producer entry; argument `fork state (fork Qt Fm)`. -/
def n3pPProdF : Tree.FO :=
  .case (.var 0) .leaf .leaf                           -- x = fork s pr
    (.case (.var 1) .leaf .leaf                        -- s = fork code r1
      (.case (.var 0) .leaf .leaf                      -- r1 = fork Pt r2
        (.case (.var 4) .leaf .leaf                    -- pr = fork Qt Fm
          (.case (.call 96 (.fork (.var 6) (.var 3))) .leaf
            (.stem (.fork (.var 2) (.fork (.var 1) (.var 0))))
            .leaf))))

def n3pPProg : List Tree.FO := guProg ++ [n3pPLoopF, n3pPSearchF, n3pPProdF]

def n3pProdT : Tree := Tree.fxEntry n3pPProg 98

theorem n3pPGuLen : guProg.length = 96 := by decide +kernel

theorem n3pPProd_index : n3pPProg[98]? = some n3pPProdF := by
  unfold n3pPProg
  rw [List.getElem?_append_right (by rw [n3pPGuLen]; omega), n3pPGuLen]
  rfl

theorem n3pPLift {env : List Tree} {e : Tree.FO} {r : Tree} (h : Tree.Run guProg env e r) :
    Tree.Run n3pPProg env e r := by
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
    unfold n3pPProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

/-! ## Runs of the producer, on every encoded input -/

theorem n3pPSearch_run (key : Tree) : ∀ (l : List Tree) (p : Nat),
    Tree.Run n3pPProg [.fork key (.fork (Tree.num p) (Tree.encEnv l))] n3pPSearchF
      (gtOpt Tree.num (n3pPFindT key p l))
  | [], p => by
    unfold n3pPSearchF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf
  | a :: l, p => by
    have he := n3pPLift (gu_lift (gtEq_run a key))
    have ih := n3pPSearch_run key l (p + 1)
    unfold n3pPSearchF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    by_cases h : a = key
    · rw [decide_eq_true h] at he
      rw [show n3pPFindT key p (a :: l) = some p from if_pos h]
      exact Tree.Run.caseStem
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl he)
        (Tree.Run.stem (Tree.Run.var rfl))
    · rw [decide_eq_false h] at he
      rw [show n3pPFindT key p (a :: l) = n3pPFindT key (p + 1) l from if_neg h]
      exact Tree.Run.caseLeaf
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl he)
        (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl)
          (Tree.Run.fork (Tree.Run.stem (Tree.Run.var rfl)) (Tree.Run.var rfl))) rfl ih)

theorem n3pPComb_run {env : List Tree} {ci ri : Nat} {c rest : Tree} {d : Deriv}
    {o : Option (List Deriv)} (hc : env[ci]? = some c) (hr : env[ri]? = some rest)
    (hrec : Tree.Run n3pPProg [.fork c rest] n3pPLoopF (gtOpt gtDerivs o)) :
    Tree.Run n3pPProg env (n3pPComb ci ri (Tree.quoteFO (gtDeriv d)))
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

/-- **The loop computes `n3pPLoopS` on every encoded presentation, target and
morphism** (a Run exists, with exactly this output). -/
theorem n3pPLoop_run (Q : Pres) (F : GmMorph) : ∀ P : List Decl,
    Tree.Run n3pPProg [.fork (.fork (gtPres Q) (guMorph F)) (gtPres P)] n3pPLoopF
      (gtOpt gtDerivs (n3pPLoopS Q F P))
  | [] => by
    unfold n3pPLoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.stem Tree.Run.leaf)
  | .sort _ :: P => by
    have ih := n3pPLoop_run Q F P
    unfold n3pPLoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    exact n3pPComb_run rfl rfl ih
  | .op _ _ :: P => by
    have ih := n3pPLoop_run Q F P
    unfold n3pPLoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseLeaf (Tree.Run.var rfl) ?_
    exact n3pPComb_run rfl rfl ih
  | .ax Γ l r A :: P => by
    have ih := n3pPLoop_run Q F P
    have hs := n3pPSearch_run (n3pPKey F Γ l r A) (Q.map gtDecl) 0
    have hΓ := n3pPLift (guCtx_run F Γ)
    have hl := n3pPLift (guTm_run F l)
    have hr := n3pPLift (guTm_run F r)
    have hA := n3pPLift (guSrt_run F A)
    show Tree.Run _ _ _
      (gtOpt gtDerivs (n3pPAxCase (n3pPFindT (n3pPKey F Γ l r A) 0 (Q.map gtDecl))
        (n3pPLoopS Q F P)))
    unfold n3pPLoopF n3pPAxF n3pPKeyF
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
          (Tree.Run.fork (Tree.quoteFO_run n3pPProg _ (Tree.num 2))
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
          (Tree.Run.fork (Tree.quoteFO_run n3pPProg _ (Tree.num 2))
          (Tree.Run.fork
            (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hΓ)
            (Tree.Run.fork
              (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hl)
              (Tree.Run.fork
                (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hr)
                (Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) rfl hA)))))
          (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl))) rfl hs) ?_
      cases hS : n3pPLoopS Q F P with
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
              (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)))
            (Tree.Run.var rfl)))
  | .sortAx _ _ _ :: _ => by
    unfold n3pPLoopF
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    refine Tree.Run.caseStem (Tree.Run.var rfl) ?_
    exact Tree.Run.caseStem (Tree.Run.var rfl) Tree.Run.leaf

/-- **The producer, on any encoded state and partial request**: it returns the
full request with the produced obligations, or `leaf`. -/
theorem n3pPProd_run (code : Tree) (P : Pres) (al : Tree) (J : Judgement) (d : Deriv)
    (Q : Pres) (F : GmMorph) :
    Tree.Run n3pPProg [.fork (n3pIState code P al J d) (n3pPReq Q F)] n3pPProdF
      (gtOpt (fun ds => n3pIReq Q F ds) (n3pPLoopS Q F P)) := by
  have hl := n3pPLoop_run Q F P
  unfold n3pPProdF n3pIState n3pPReq
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  refine Tree.Run.caseFork (Tree.Run.var rfl) ?_
  cases hS : n3pPLoopS Q F P with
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

/-! ## Correctness on the unary word family -/

theorem n3pPWord_inj {n : Nat} : ∀ a b : List (Fin n), n3pWord a = n3pWord b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [n3pWord] at h
  | _ :: _, [], h => by simp [n3pWord] at h
  | o :: os, p :: ps, h => by
    injection h with h1 h2
    injection h2 with h3 h4
    have e1 : os = ps := n3pPWord_inj os ps h3
    have e2 : o = p := Fin.ext (by omega)
    rw [e1, e2]

theorem n3pPAx_inj {m : Nat} (a b : List (Fin m) × List (Fin m))
    (h : gtDecl (n3pAx a) = gtDecl (n3pAx b)) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have h' : Tree.fork (Tree.num 2) (Tree.fork (gtCtx [r15DescSort])
        (Tree.fork (gtTm (n3pWord a1)) (Tree.fork (gtTm (n3pWord a2)) (gtSrt r15DescSort)))) =
      Tree.fork (Tree.num 2) (Tree.fork (gtCtx [r15DescSort])
        (Tree.fork (gtTm (n3pWord b1)) (Tree.fork (gtTm (n3pWord b2)) (gtSrt r15DescSort)))) := h
  injection h' with x1 x2
  injection x2 with x3 x4
  injection x4 with x5 x6
  injection x6 with x7 x8
  have e1 : a1 = b1 := n3pPWord_inj _ _ (gtTm_injective _ _ x5)
  have e2 : a2 = b2 := n3pPWord_inj _ _ (gtTm_injective _ _ x7)
  rw [e1, e2]

theorem n3pPSort_ne {m : Nat} (e : List (Fin m) × List (Fin m)) :
    gtDecl (.sort []) ≠ gtDecl (n3pAx e) := by
  intro h
  have h' : Tree.fork (Tree.num 0) (gtCtx []) = Tree.fork (Tree.num 2) (Tree.fork (gtCtx [r15DescSort])
      (Tree.fork (gtTm (n3pWord e.1)) (Tree.fork (gtTm (n3pWord e.2)) (gtSrt r15DescSort)))) := h
  injection h' with x1 x2
  exact absurd (Tree.num_injective 0 2 x1) (by decide)

theorem n3pPOp_ne {m : Nat} (e : List (Fin m) × List (Fin m)) :
    gtDecl n3pOpDecl ≠ gtDecl (n3pAx e) := by
  intro h
  have h' : Tree.fork (Tree.num 1) (Tree.fork (gtCtx [r15DescSort]) (gtSrt r15DescSort)) =
      Tree.fork (Tree.num 2) (Tree.fork (gtCtx [r15DescSort])
        (Tree.fork (gtTm (n3pWord e.1)) (Tree.fork (gtTm (n3pWord e.2)) (gtSrt r15DescSort)))) := h
  injection h' with x1 x2
  exact absurd (Tree.num_injective 1 2 x1) (by decide)

theorem n3pPFind_cons_ne (key a : Tree) (l : List Tree) (p : Nat) (h : a ≠ key) :
    n3pPFindT key p (a :: l) = n3pPFindT key (p + 1) l := if_neg h

theorem n3pPFind_rep (key x : Tree) (h : x ≠ key) (L : List Tree) :
    ∀ (k p : Nat), n3pPFindT key p (List.replicate k x ++ L) = n3pPFindT key (p + k) L
  | 0, p => rfl
  | k + 1, p => by
    show n3pPFindT key p (x :: (List.replicate k x ++ L)) = _
    rw [n3pPFind_cons_ne _ _ _ _ h, n3pPFind_rep key x h L k (p + 1)]
    rw [show p + 1 + k = p + (k + 1) by omega]

theorem n3pPFind_map {α : Type} [DecidableEq α] (f : α → Tree)
    (hf : ∀ a b, f a = f b → a = b) (a : α) :
    ∀ (l : List α) (p : Nat), a ∈ l → n3pPFindT (f a) p (l.map f) = some (p + n3pIdx a l)
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, p, h => by
    by_cases hb : b = a
    · subst hb
      simp [n3pPFindT, n3pIdx]
    · have hne : f b ≠ f a := fun e => hb (hf b a e)
      have hl : a ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hb
        · exact h
      rw [List.map_cons, n3pPFind_cons_ne _ _ _ _ hne, n3pPFind_map f hf a l (p + 1) hl,
        show n3pIdx a (b :: l) = n3pIdx a l + 1 from if_neg hb]
      congr 1
      omega

/-- In the target `n3pPres m E'`, an axiom is found at `m + n3pIdx + 1`. -/
theorem n3pPFind_ax {m : Nat} (E' : List (List (Fin m) × List (Fin m)))
    (e : List (Fin m) × List (Fin m)) (he : e ∈ E') :
    n3pPFindT (gtDecl (n3pAx e)) 0 ((n3pPres m E').map gtDecl) = some (m + n3pIdx e E' + 1) := by
  have hl : (n3pPres m E').map gtDecl = gtDecl (.sort []) ::
      (List.replicate m (gtDecl n3pOpDecl) ++ E'.map (fun e => gtDecl (n3pAx e))) := by
    simp only [n3pPres, List.map_cons, List.map_append, List.map_replicate, List.map_map] <;> rfl
  have hm : n3pPFindT (gtDecl (n3pAx e)) (0 + 1 + m) (E'.map (fun e => gtDecl (n3pAx e))) =
      some (0 + 1 + m + n3pIdx e E') :=
    n3pPFind_map (fun e => gtDecl (n3pAx e)) n3pPAx_inj e E' (0 + 1 + m) he
  rw [hl, n3pPFind_cons_ne _ _ _ _ (n3pPSort_ne e), n3pPFind_rep _ _ (n3pPOp_ne e), hm]
  congr 1
  omega

theorem n3pPLoopS_rep (Q : Pres) (F : GmMorph) (L : List Decl) :
    ∀ k : Nat, n3pPLoopS Q F (List.replicate k n3pOpDecl ++ L) =
      (n3pPLoopS Q F L).map (List.replicate k n3pPOpD ++ ·)
  | 0 => by
    cases h : n3pPLoopS Q F L <;> simp [h]
  | k + 1 => by
    show Option.map (n3pPOpD :: ·) (n3pPLoopS Q F (List.replicate k n3pOpDecl ++ L)) = _
    rw [n3pPLoopS_rep Q F L k]
    cases h : n3pPLoopS Q F L <;> simp [h, List.replicate_succ]

theorem n3pPLoopS_axs {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n)))
    (E' : List (List (Fin m) × List (Fin m))) :
    ∀ E0 : List (List (Fin n) × List (Fin n)), (∀ q ∈ E0, r15DescMapEq σ q ∈ E') →
      n3pPLoopS (n3pPres m E') (n3pMorph σ E) (E0.map n3pAx) =
        some (E0.map (fun q => n3pPAxD (m + n3pIdx (r15DescMapEq σ q) E' + 1)))
  | [], _ => rfl
  | q :: E0, h => by
    have ih := n3pPLoopS_axs σ E E' E0 (fun q' hq' => h q' (List.mem_cons.2 (Or.inr hq')))
    have hkey : n3pPKey (n3pMorph σ E) [r15DescSort] (n3pWord q.1) (n3pWord q.2) r15DescSort =
        gtDecl (n3pAx (r15DescMapEq σ q)) := by
      unfold n3pPKey
      rw [n3pMorph_word, n3pMorph_word]
      rfl
    have hfind := n3pPFind_ax E' (r15DescMapEq σ q) (h q (List.mem_cons.2 (Or.inl rfl)))
    show n3pPAxCase (n3pPFindT (n3pPKey (n3pMorph σ E) [r15DescSort] (n3pWord q.1) (n3pWord q.2)
      r15DescSort) 0 ((n3pPres m E').map gtDecl))
        (n3pPLoopS (n3pPres m E') (n3pMorph σ E) (E0.map n3pAx)) = _
    rw [hkey, hfind, ih]
    rfl

/-- **On the unary word family the producer computes Cert's `n3pOblD`.** -/
theorem n3pPLoopS_unary {n m : Nat} (σ : Fin n → Fin m) (E : List (List (Fin n) × List (Fin n)))
    (E' : List (List (Fin m) × List (Fin m))) (hE : ∀ q ∈ E, r15DescMapEq σ q ∈ E') :
    n3pPLoopS (n3pPres m E') (n3pMorph σ E) (n3pPres n E) = some (n3pOblD n m σ E E') := by
  show Option.map (n3pPSortD :: ·)
    (n3pPLoopS (n3pPres m E') (n3pMorph σ E) (List.replicate n n3pOpDecl ++ E.map n3pAx)) = _
  rw [n3pPLoopS_rep, n3pPLoopS_axs σ E E' E hE]
  rfl

/-! ## Compiled producer: existence, exact count, uniqueness, linear bound -/

theorem n3pPLoopF_vars : Tree.gcVarsLe n3pCV n3pPLoopF = true := by decide +kernel
theorem n3pPSearchF_vars : Tree.gcVarsLe n3pCV n3pPSearchF = true := by decide +kernel
theorem n3pPProdF_vars : Tree.gcVarsLe n3pCV n3pPProdF = true := by decide +kernel

theorem n3pPProg_vars : ∀ (f : Nat) (body : Tree.FO), n3pPProg[f]? = some body →
    Tree.gcVarsLe n3pCV body = true := by
  intro f body hf
  have hm := List.mem_of_getElem? hf
  unfold n3pPProg at hm
  rcases List.mem_append.1 hm with hm | hm
  · exact List.all_eq_true.1 n3pGuProg_vars body hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact n3pPLoopF_vars
    · exact n3pPSearchF_vars
    · exact n3pPProdF_vars

theorem n3pPProg_length : n3pPProg.length + 162 ≤ n3pCW := by decide +kernel

theorem n3pProdT_exec {x r : Tree} (h : Tree.Run n3pPProg [x] n3pPProdF r) :
    ∃ k w, Tree.gcRunC n3pPProg [x] n3pPProdF r k w ∧
      Tree.EvalC n3pProdT x r (w + 18) ∧ k ≤ w ∧ w ≤ n3pCW * k ∧
      ∀ r' m, Tree.EvalC n3pProdT x r' m → r' = r ∧ m = w + 18 := by
  obtain ⟨k, w, hw⟩ := Tree.gcRunC_of_run h
  have he : Tree.EvalC n3pProdT x r (w + 18) := gcEntry_sim n3pPProd_index hw
  have hb := Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    n3pPProg_length n3pPProg_vars hw n3pPProdF_vars
  refine ⟨k, w, hw, he, hb.1, hb.2, ?_⟩
  intro r' m hm
  exact hm.det he

/-! ## Composition: produce, then the gated flow -/

/-- `fork (fork s pr) pay ↦ fork (producer output) (fork (fork s pr) pay)`. -/
def n3pPStage : Tree := n3pIPair (gfbComp n3pProdT Tree.fstT) gtiI

theorem n3pPStage_exec {s pr pay o : Tree} {np : Nat}
    (hp : Tree.EvalC n3pProdT (.fork s pr) o np) :
    Tree.EvalC n3pPStage (.fork (.fork s pr) pay) (.fork o (.fork (.fork s pr) pay)) (np + 14) :=
  (n3pIPair_exec (r15NetCompose_cost (Tree.gcFst _ _) hp) (gtiI_run _)).cast (by omega)

/-- Gate on `fst m`: a stem (produced) selects `onTT`, a leaf `onFF`. -/
def n3pPGate (onTT onFF : Tree) : Tree := .fork (.stem (gfbComp (n3pVSel onTT onFF) Tree.fstT)) gtiI

theorem n3pPSel_stem (onTT onFF u : Tree) : Tree.EvalC (n3pVSel onTT onFF) (.stem u) onTT 2 :=
  (Tree.EvalC.tstem (Tree.EvalC.k onTT u)).cast (by omega)

theorem n3pPGate_stem {onTT onFF u z r : Tree} {n : Nat}
    (h : Tree.EvalC onTT (.fork (.stem u) z) r n) :
    Tree.EvalC (n3pPGate onTT onFF) (.fork (.stem u) z) r (n + 12) :=
  (Tree.EvalC.s (r15NetCompose_cost (Tree.gcFst _ _) (n3pPSel_stem onTT onFF u)) (gtiI_run _) h).cast
    (by omega)

theorem n3pPGate_leaf {onTT onFF z r : Tree} {n : Nat}
    (h : Tree.EvalC onFF (.fork .leaf z) r n) :
    Tree.EvalC (n3pPGate onTT onFF) (.fork .leaf z) r (n + 11) :=
  (Tree.EvalC.s (r15NetCompose_cost (Tree.gcFst _ _) (n3pVSel_ff onTT onFF)) (gtiI_run _) h).cast
    (by omega)

/-- `fork h (fork (fork s pr) pay) ↦ s`. -/
def n3pPSGet : Tree := gfbComp Tree.fstT (gfbComp Tree.fstT Tree.sndT)

theorem n3pPSGet_exec (h s pr pay : Tree) :
    Tree.EvalC n3pPSGet (.fork h (.fork (.fork s pr) pay)) s 16 :=
  (r15NetCompose_cost (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcFst _ _)) (Tree.gcFst _ _)).cast
    (by omega)

/-- Production failed: `ff` and the state. Neither the installer nor the
gated flow occurs in this tree. -/
def n3pPFailBr : Tree := n3pIPair (.fork .leaf .leaf) n3pPSGet

theorem n3pPFailBr_exec (s pr pay : Tree) :
    Tree.EvalC n3pPFailBr (.fork .leaf (.fork (.fork s pr) pay)) (.fork (gtBool false) s) 22 :=
  (n3pIPair_exec (Tree.EvalC.k Tree.leaf _) (n3pPSGet_exec _ s pr pay)).cast (by omega)

/-- `fork (stem q) (fork (fork s pr) pay) ↦ fork (fork s q) pay`. -/
def n3pPBuild : Tree :=
  n3pIPair (n3pIPair n3pPSGet (gfbComp gnpRouteUnwrap Tree.fstT)) (gfbComp Tree.sndT Tree.sndT)

theorem n3pPBuild_exec (q s pr pay : Tree) :
    Tree.EvalC n3pPBuild (.fork (.stem q) (.fork (.fork s pr) pay)) (.fork (.fork s q) pay) 50 :=
  (n3pIPair_exec
    (n3pIPair_exec (n3pPSGet_exec _ s pr pay)
      (r15NetCompose_cost (Tree.gcFst _ _) (gnpRoute_unwrap q)))
    (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _))).cast (by omega)

/-- Produced: `tt` and the gated flow's output on the produced request. -/
def n3pPOkBr : Tree := n3pIPair (.fork .leaf (gtBool true)) (gfbComp n3pVFlow n3pPBuild)

theorem n3pPOkBr_exec {q s pr pay vout : Tree} {nv : Nat}
    (hv : Tree.EvalC n3pVFlow (.fork (.fork s q) pay) vout nv) :
    Tree.EvalC n3pPOkBr (.fork (.stem q) (.fork (.fork s pr) pay)) (.fork (gtBool true) vout)
      (nv + 58) :=
  (n3pIPair_exec (Tree.EvalC.k (gtBool true) _)
    (r15NetCompose_cost (n3pPBuild_exec q s pr pay) hv)).cast (by omega)

/-- **Produce, then the gated flow.** -/
def n3pPFlow : Tree := gfbComp (n3pPGate n3pPOkBr n3pPFailBr) n3pPStage

/-- Produced: the request returned by the actual producer run `hp` is the one
the gated flow `hv` runs on. -/
theorem n3pPFlow_produced {s pr pay q vout : Tree} {np nv : Nat}
    (hp : Tree.EvalC n3pProdT (.fork s pr) (.stem q) np)
    (hv : Tree.EvalC n3pVFlow (.fork (.fork s q) pay) vout nv) :
    Tree.EvalC n3pPFlow (.fork (.fork s pr) pay) (.fork (gtBool true) vout) (np + nv + 86) :=
  (r15NetCompose_cost (n3pPStage_exec hp) (n3pPGate_stem (n3pPOkBr_exec hv))).cast (by omega)

/-- **Production failed.** The only premise is the producer's own failing
run: no installer run and nothing about the stored code. -/
theorem n3pPFlow_failed {s pr pay : Tree} {np : Nat}
    (hp : Tree.EvalC n3pProdT (.fork s pr) .leaf np) :
    Tree.EvalC n3pPFlow (.fork (.fork s pr) pay) (.fork (gtBool false) s) (np + 49) :=
  (r15NetCompose_cost (n3pPStage_exec hp) (n3pPGate_leaf (n3pPFailBr_exec s pr pay))).cast
    (by omega)

/-- Whenever the specification says production fails, the composite returns
`fork ff state`, uniquely, for any code and payload. -/
theorem n3pPFlow_none (code : Tree) (P : Pres) (al : Tree) (J : Judgement) (d : Deriv) (Q : Pres)
    (F : GmMorph) (pay : Tree) (h : n3pPLoopS Q F P = none) :
    ∃ n, Tree.EvalC n3pPFlow (.fork (.fork (n3pIState code P al J d) (n3pPReq Q F)) pay)
        (.fork (gtBool false) (n3pIState code P al J d)) n ∧
      ∀ r m, Tree.EvalC n3pPFlow (.fork (.fork (n3pIState code P al J d) (n3pPReq Q F)) pay) r m →
        r = .fork (gtBool false) (n3pIState code P al J d) ∧ m = n := by
  have hrun := n3pPProd_run code P al J d Q F
  rw [h] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pProdT_exec hrun
  have hf := n3pPFlow_failed (pay := pay) hp
  exact ⟨_, hf, fun r m hm => hm.det hf⟩

/-- **Unary family, end to end.** Under containment, a source-accepted
evidence pair and `gmArgsOK J`, the composite produces Cert's obligations,
installs, and runs the stored code on the returned state, all in one EvalC
derivation. `gmCheck` and `gmRegular` hold by `n3pOblD_accepted`, the target
check by `gmD_ok`; none of them is assumed. -/
theorem n3pPFlow_unary_ok {n m : Nat} (σ : Fin n → Fin m)
    (E : List (List (Fin n) × List (Fin n))) (E' : List (List (Fin m) × List (Fin m)))
    (hE : ∀ q ∈ E, r15DescMapEq σ q ∈ E') (code a : Tree) {J : Judgement} {d : Deriv}
    (hc : check (n3pPres n E) J d = true) (hJ : gmArgsOK J) {pay r : Tree} {nu : Nat}
    (hu : Tree.EvalC code (.fork (n3pIState code (n3pPres m E') a (gmJ (n3pMorph σ E) J)
      (gmD (n3pPres n E) (n3pPres m E') (n3pMorph σ E) (n3pOblD n m σ E E') J d)) pay) r nu) :
    ∃ N, Tree.EvalC n3pPFlow
      (.fork (.fork (n3pIState code (n3pPres n E) (.stem a) J d)
        (n3pPReq (n3pPres m E') (n3pMorph σ E))) pay)
      (.fork (gtBool true) (.fork (gtBool true) (.fork (n3pIState code (n3pPres m E') a
        (gmJ (n3pMorph σ E) J)
        (gmD (n3pPres n E) (n3pPres m E') (n3pMorph σ E) (n3pOblD n m σ E E') J d)) r))) N := by
  have hrun := n3pPProd_run code (n3pPres n E) (.stem a) J d (n3pPres m E') (n3pMorph σ E)
  rw [n3pPLoopS_unary σ E E' hE] at hrun
  obtain ⟨_, _, _, hp, _⟩ := n3pProdT_exec hrun
  have hacc := n3pOblD_accepted σ E E' hE
  have hi := n3pInst_ok code a (Pres.scoped_of_WF (n3pPres_WF n E))
    (Pres.scoped_of_WF (n3pPres_WF m E')) hc hacc.1 hacc.2 hJ
  obtain ⟨_, _, _, hie, _⟩ := n3pInstT_exec hi
  exact ⟨_, n3pPFlow_produced hp (n3pVFlow_ok hie hu)⟩

/-! ## Concrete: produced requests equal the hand-written ones -/

def n3pPR1 : Tree := n3pPReq n3pKP1 n3pKF1
def n3pPR2 : Tree := n3pPReq n3pKP2 n3pKF2

theorem n3pPKD1_eq : n3pOblD 1 2 n3pKSig1 n3pKLaws0 n3pKLaws1 = n3pKD1 := by rfl
theorem n3pPKD2_eq : n3pOblD 2 2 n3pKSig2 n3pKLaws1 n3pKLaws2 = n3pKD2 := by rfl

theorem n3pPCont1 : ∀ q ∈ n3pKLaws0, r15DescMapEq n3pKSig1 q ∈ n3pKLaws1 := by decide
theorem n3pPCont2 : ∀ q ∈ n3pKLaws1, r15DescMapEq n3pKSig2 q ∈ n3pKLaws2 := by decide

/-- The producer, from `S0` and the partial request, returns exactly the
hand-written first request `n3pIR1` (derived generically, not evaluated). -/
theorem n3pPProd1 : Tree.Run n3pPProg [.fork n3pIS0 n3pPR1] n3pPProdF (.stem n3pIR1) := by
  have h := n3pPProd_run n3pUseT (n3pPres 1 n3pKLaws0) (Tree.num 2) n3pKJ0 n3pKC0
    (n3pPres 2 n3pKLaws1) (n3pMorph n3pKSig1 n3pKLaws0)
  rw [n3pPLoopS_unary n3pKSig1 n3pKLaws0 n3pKLaws1 n3pPCont1, n3pPKD1_eq] at h
  exact h

theorem n3pPProd2 : Tree.Run n3pPProg [.fork n3pIS1 n3pPR2] n3pPProdF (.stem n3pIR2) := by
  have h := n3pPProd_run n3pUseT (n3pPres 2 n3pKLaws1) (Tree.num 1) n3pKJ1 n3pKC1
    (n3pPres 2 n3pKLaws2) (n3pMorph n3pKSig2 n3pKLaws1)
  rw [n3pPLoopS_unary n3pKSig2 n3pKLaws1 n3pKLaws2 n3pPCont2, n3pPKD2_eq] at h
  exact h

/-- Kernel-evaluated producer runs on the same inputs (counts not quoted). -/
def n3pPGc1 : Option (Tree × Nat × Nat) :=
  Tree.gcFOW n3pPProg n3pCFuel [.fork n3pIS0 n3pPR1] n3pPProdF
def n3pPGc2 : Option (Tree × Nat × Nat) :=
  Tree.gcFOW n3pPProg n3pCFuel [.fork n3pIS1 n3pPR2] n3pPProdF

theorem n3pPGc1_eq : n3pPGc1 = some (.stem n3pIR1, n3pIK n3pPGc1, n3pIW n3pPGc1) := by
  decide +kernel
theorem n3pPGc2_eq : n3pPGc2 = some (.stem n3pIR2, n3pIK n3pPGc2, n3pIW n3pPGc2) := by
  decide +kernel

theorem n3pPHp1 : Tree.EvalC n3pProdT (.fork n3pIS0 n3pPR1) (.stem n3pIR1) (n3pIW n3pPGc1 + 18) :=
  gcEntry_sim n3pPProd_index (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pPGc1_eq)
theorem n3pPHp2 : Tree.EvalC n3pProdT (.fork n3pIS1 n3pPR2) (.stem n3pIR2) (n3pIW n3pPGc2 + 18) :=
  gcEntry_sim n3pPProd_index (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pPGc2_eq)

/-- **First produced migration**, with the later `P1` task, in one derivation. -/
theorem n3pPFlow1 :
    Tree.EvalC n3pPFlow (.fork (.fork n3pIS0 n3pPR1) n3pIPayA)
      (.fork (gtBool true) (.fork (gtBool true) (.fork n3pIS1 (gtBool true))))
      (n3pIW n3pPGc1 + 18 + (n3pIC1 + (1629 + n3pIW n3pIUa + 18) + 86) + 86) :=
  n3pPFlow_produced n3pPHp1 n3pVFlow1

/-- **Second produced migration**, from `S1`, with the distinct `P2` task. -/
theorem n3pPFlow2 :
    Tree.EvalC n3pPFlow (.fork (.fork n3pIS1 n3pPR2) n3pVPay2a)
      (.fork (gtBool true) (.fork (gtBool true) (.fork n3pIS2 (gtBool true))))
      (n3pIW n3pPGc2 + 18 + (n3pIC2 + (1629 + n3pIW n3pVU2a + 18) + 86) + 86) :=
  n3pPFlow_produced n3pPHp2 n3pVFlow2.1

/-! ## Concrete: a missing target law makes production fail -/

def n3pPRMissing : Tree := n3pPReq (n3pPres 2 [([0, 0], [])]) n3pKF2

theorem n3pPMissing_isNone :
    (n3pPLoopS (n3pPres 2 [([0, 0], [])]) n3pKF2 n3pKP1).isNone = true := by decide +kernel

/-- Production fails (the image of `P1`'s second law is absent from the
target), and the original checker also rejects the hand-written obligations
for that target. The checker is unchanged. -/
theorem n3pPMissing_control :
    n3pPLoopS (n3pPres 2 [([0, 0], [])]) n3pKF2 n3pKP1 = none ∧
      gmCheck n3pKP1 (n3pPres 2 [([0, 0], [])]) n3pKF2 n3pKD2 = false :=
  ⟨Option.isNone_iff_eq_none.mp n3pPMissing_isNone, n3pK_changedLaw⟩

/-- The failed production is observable as `fork ff S1`; no installer runs. -/
theorem n3pPFlow_missing (pay : Tree) :
    ∃ n, Tree.EvalC n3pPFlow (.fork (.fork n3pIS1 n3pPRMissing) pay)
        (.fork (gtBool false) n3pIS1) n ∧
      ∀ r m, Tree.EvalC n3pPFlow (.fork (.fork n3pIS1 n3pPRMissing) pay) r m →
        r = .fork (gtBool false) n3pIS1 ∧ m = n :=
  n3pPFlow_none n3pUseT n3pKP1 (Tree.num 1) n3pKJ1 n3pKC1 (n3pPres 2 [([0, 0], [])]) n3pKF2 pay
    n3pPMissing_control.1

/-! ## Companion (Verdict review V-5) -/

theorem n3pPTask2_P1 : check n3pKP1 n3pVTask2J (r15DescAxD 4) = false := by decide +kernel

/-- The distinct `P2` task, under the earlier state `S1` (presentation `P1`),
is rejected: the second flow's `tt` depends on the installed `P2`. -/
theorem n3pPTask2_underS1 :
    Tree.Run n3pIProg [.fork n3pIS1 n3pVPay2a] n3pUseF (gtBool false) := by
  have h := n3pUse_run n3pUseT (.fork (Tree.num 1) (.fork (gtJ n3pKJ1) (gtDeriv n3pKC1)))
    n3pKP1 n3pVTask2J (r15DescAxD 4)
  rw [n3pPTask2_P1] at h
  exact h

end TreeCalculus.Gat

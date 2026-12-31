/-
# The checker as a term, stage 1: `check` on Cantor codes, with fuel

The plan of this round is to write the whole checker `check` of `GatCore` as a
term of the type theory `giPres` (`GatSelf`: `TT.pres` with ℕ and identity
types). A term of `giPres` computes with `natrec`, pairs and `if` on numbers,
so the checker is first written here, in Lean, as a function on natural
numbers built from exactly the operations that the theory has: Cantor
unpairing, equality of numbers, `isZero`, lookup in coded lists, parity and
halving, all of them recursion-free except through `Nat.rec`. Here it is
proved that this function **is** `check` on codes. `GatSelfKernelSyn` writes the
same function as a term, `GatSelfKernelTyped` types it in `giPres`, and
`GatSelfKernelModel` shows that the term denotes this function in the set model.

**Codes.** Terms, lists of terms, sorts and contexts keep the Cantor codes of
`GatSelfCheckCode` (`var i ↦ 2i`, `op f ts ↦ 2⟨f, ⌜ts⌝⟩ + 1`, lists
`[] ↦ 0`, `x :: xs ↦ ⟨⌜x⌝, ⌜xs⌝⟩ + 1`, sorts `⟨S, ⌜args⌝⟩`). Declarations,
judgements and derivations are coded as tagged tuples `⟨tag, ⟨a, ⟨b, …⟩⟩⟩`,
with the constructor's position as the tag (`gskCodeDecl`, `gskCodeJ`,
`gskCodeD`), presentations as lists of declarations (`gskCodePres`), and a
checking problem `(J, d)` as `⟨⌜J⌝, ⌜d⌝⟩` (`gskProb`).

**Operations, abstracted.** Every function here is written over a record of
primitive operations `GskOps` (equality, `isZero`, the two halves of unpairing,
pairing, head, tail, `drop`, lookup, parity, halving, doubling). Two
instances matter: `gskNice`, Lean's own operations, used in the proofs here, and
the record of what the theory's terms denote (`GatSelfKernelModel`), which is
equal to it (`gskOpsM_eq`). The definitions are then literally the same
expression over either record.

* **substitution on codes** `gskSubLG o s k l`: the code of `ts.map (subst σ)` from the
  code `l` of `ts` and `s` of `σ`, by `Nat.rec` on a fuel `k`; on codes with fuel `l + 1`
  it is substitution (**`gskSubL_code`**, `gskSubT_code`, `gskSubS_code`); the code is its own
  fuel because the codes of the parts are smaller (`gskPair_ge_left`, `gskPair_ge_right`);
* **appending one entry** `gskAppG`, exact with the same fuel (`gskApp_code`);
* **the step** `gskStepG o p r x`: on `x = ⟨⌜J⌝, ⌜d⌝⟩` and the code `p` of a presentation,
  the case of `check` named by the tag of `d`, with the recursive calls made through `r`;
  21 cases, one per rule;
* **the checker with fuel** `gskChkG o p k = Nat.rec (λ x. false) (λ _ r. gskStepG o p r) k`.

**`gskChk_code`**: for every presentation `P`, judgement `J`, derivation `d`
and fuel `k > gskHt d` (the height of `d`),

  `gskChkG gskNice ⌜P⌝ k ⟨⌜J⌝, ⌜d⌝⟩ = check P J d`,

so both directions hold: it accepts exactly the derivations `check` accepts.
`gskChk_derivable`: `Derivable P J ↔ ∃ d, gskChkG gskNice ⌜P⌝ (gskHt d + 1) ⟨⌜J⌝, ⌜d⌝⟩ = true`.

Also: `GskAlg`, `gskAlgOf`, `gskStepA` (the step over any algebra), and `GskRel`,
**`gskDispatch_rel`**, `gskStepA_rel`: a relation between two algebras that every
operation preserves relates the two steps. Typing and denotation are both proved
through this one lemma.

Not proved here. Nothing about numbers that are not codes of problems: there the
function answers something, not specified. Fuel at or below the height is not
studied (fuel `0` rejects everything, `gskChkG_zero`); on codes the answer is stable
for every fuel above the height (`gskChk_code`); monotonicity in fuel below
the height is not proved. Everything here is Lean;
the theory enters in `GatSelfKernelSyn`.
-/
import TreeCalculus.GatSelfCheckCode

namespace TreeCalculus
namespace Gat

/-! ## Codes of declarations, judgements and derivations -/

/-- **Declarations**: `sort Δ ↦ ⟨0, ⌜Δ⌝⟩`, `op Δ B ↦ ⟨1, ⟨⌜Δ⌝, ⌜B⌝⟩⟩`,
`ax Δ l r A ↦ ⟨2, ⟨⌜Δ⌝, ⟨⌜l⌝, ⟨⌜r⌝, ⌜A⌝⟩⟩⟩⟩`, `sortAx Δ A B ↦ ⟨3, ⟨⌜Δ⌝, ⟨⌜A⌝, ⌜B⌝⟩⟩⟩`. -/
def gskCodeDecl : Decl → Nat
  | .sort Δ => ginPair 0 (ginCodeCtx Δ)
  | .op Δ B => ginPair 1 (ginPair (ginCodeCtx Δ) (ginCodeSrt B))
  | .ax Δ l r A => ginPair 2 (ginPair (ginCodeCtx Δ)
      (ginPair (ginCodeTm l) (ginPair (ginCodeTm r) (ginCodeSrt A))))
  | .sortAx Δ A B => ginPair 3 (ginPair (ginCodeCtx Δ) (ginPair (ginCodeSrt A) (ginCodeSrt B)))

/-- **Presentations**: the list of the codes of their declarations. -/
def gskCodePres (P : Pres) : Nat := ginCodeList gskCodeDecl P

/-- **Judgements**, tagged by the position of their constructor. -/
def gskCodeJ : Judgement → Nat
  | .tele Γ Δ => ginPair 0 (ginPair (ginCodeCtx Γ) (ginCodeCtx Δ))
  | .sort Γ A => ginPair 1 (ginPair (ginCodeCtx Γ) (ginCodeSrt A))
  | .tm Γ t A => ginPair 2 (ginPair (ginCodeCtx Γ) (ginPair (ginCodeTm t) (ginCodeSrt A)))
  | .tmEq Γ t u A => ginPair 3 (ginPair (ginCodeCtx Γ)
      (ginPair (ginCodeTm t) (ginPair (ginCodeTm u) (ginCodeSrt A))))
  | .sortEq Γ A B => ginPair 4 (ginPair (ginCodeCtx Γ) (ginPair (ginCodeSrt A) (ginCodeSrt B)))
  | .args Γ σ ts Δ => ginPair 5 (ginPair (ginCodeCtx Γ)
      (ginPair (ginCodeL σ) (ginPair (ginCodeL ts) (ginCodeCtx Δ))))
  | .argsEq Γ σ ss ts Δ => ginPair 6 (ginPair (ginCodeCtx Γ)
      (ginPair (ginCodeL σ) (ginPair (ginCodeL ss) (ginPair (ginCodeL ts) (ginCodeCtx Δ)))))

/-- **Derivations**, tagged by the position of their constructor (0 to 20). -/
def gskCodeD : Deriv → Nat
  | .teleNil => ginPair 0 0
  | .teleCons dA dΔ => ginPair 1 (ginPair (gskCodeD dA) (gskCodeD dΔ))
  | .sortSym d => ginPair 2 (gskCodeD d)
  | .var d => ginPair 3 (gskCodeD d)
  | .op d => ginPair 4 (gskCodeD d)
  | .conv A d1 d2 => ginPair 5 (ginPair (ginCodeSrt A) (ginPair (gskCodeD d1) (gskCodeD d2)))
  | .refl d => ginPair 6 (gskCodeD d)
  | .symm d => ginPair 7 (gskCodeD d)
  | .trans u d1 d2 => ginPair 8 (ginPair (ginCodeTm u) (ginPair (gskCodeD d1) (gskCodeD d2)))
  | .convEq A d1 d2 => ginPair 9 (ginPair (ginCodeSrt A) (ginPair (gskCodeD d1) (gskCodeD d2)))
  | .opCong d => ginPair 10 (gskCodeD d)
  | .ax k σ d => ginPair 11 (ginPair k (ginPair (ginCodeL σ) (gskCodeD d)))
  | .sortRefl d => ginPair 12 (gskCodeD d)
  | .sortSymm d => ginPair 13 (gskCodeD d)
  | .sortTrans B d1 d2 => ginPair 14 (ginPair (ginCodeSrt B) (ginPair (gskCodeD d1) (gskCodeD d2)))
  | .sortCong d => ginPair 15 (gskCodeD d)
  | .sortAx k σ d => ginPair 16 (ginPair k (ginPair (ginCodeL σ) (gskCodeD d)))
  | .argsNil d => ginPair 17 (gskCodeD d)
  | .argsCons d ds => ginPair 18 (ginPair (gskCodeD d) (gskCodeD ds))
  | .argsEqNil d => ginPair 19 (gskCodeD d)
  | .argsEqCons d ds => ginPair 20 (ginPair (gskCodeD d) (gskCodeD ds))

/-- A checking problem `(J, d)`. -/
def gskProb (J : Judgement) (d : Deriv) : Nat := ginPair (gskCodeJ J) (gskCodeD d)

/-- The height of a derivation: the fuel the checker needs is one more. -/
def gskHt : Deriv → Nat
  | .teleNil => 0
  | .teleCons a b => max (gskHt a) (gskHt b) + 1
  | .sortSym d => gskHt d + 1
  | .var d => gskHt d + 1
  | .op d => gskHt d + 1
  | .conv _ a b => max (gskHt a) (gskHt b) + 1
  | .refl d => gskHt d + 1
  | .symm d => gskHt d + 1
  | .trans _ a b => max (gskHt a) (gskHt b) + 1
  | .convEq _ a b => max (gskHt a) (gskHt b) + 1
  | .opCong d => gskHt d + 1
  | .ax _ _ d => gskHt d + 1
  | .sortRefl d => gskHt d + 1
  | .sortSymm d => gskHt d + 1
  | .sortTrans _ a b => max (gskHt a) (gskHt b) + 1
  | .sortCong d => gskHt d + 1
  | .sortAx _ _ d => gskHt d + 1
  | .argsNil d => gskHt d + 1
  | .argsCons a b => max (gskHt a) (gskHt b) + 1
  | .argsEqNil d => gskHt d + 1
  | .argsEqCons a b => max (gskHt a) (gskHt b) + 1

/-! ## The primitive operations -/

/-- The primitive operations the checker is written with. -/
structure GskOps where
  eq : Nat → Nat → Bool
  isZ : Nat → Bool
  l : Nat → Nat
  r : Nat → Nat
  pair : Nat → Nat → Nat
  hd : Nat → Nat
  tl : Nat → Nat
  drop : Nat → Nat → Nat
  nth : Nat → Nat → Nat
  odd : Nat → Bool
  half : Nat → Nat
  dbl : Nat → Nat

/-- **Lean's operations.** -/
def gskNice : GskOps where
  eq a b := decide (a = b)
  isZ n := decide (n = 0)
  l n := (ginUnpair n).1
  r n := (ginUnpair n).2
  pair := ginPair
  hd := ginHd
  tl := ginTl
  drop := ginDrop
  nth := ginNth
  odd n := decide (n % 2 = 1)
  half n := n / 2
  dbl n := 2 * n

/-! ## Substitution and appending on codes -/

/-- The code of the head term of a list after substitution by `s`, given the
recursion `rr` for the argument list of an operation. -/
def gskSubHd (o : GskOps) (s : Nat) (rr : Nat → Nat) (t : Nat) : Nat :=
  cond (o.odd t) (o.dbl (o.pair (o.l (o.half t)) (rr (o.r (o.half t)))) + 1)
    (cond (o.isZ (o.drop s (o.half t))) (o.dbl (o.half t)) (o.nth s (o.half t)))

/-- **Substitution in a coded list of terms**, by recursion on a fuel `k`. -/
noncomputable def gskSubLG (o : GskOps) (s : Nat) (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ rr l => cond (o.isZ l) 0 (o.pair (gskSubHd o s rr (o.hd l)) (rr (o.tl l)) + 1)) k

/-- Substitution in a coded list, with the list's code plus one as fuel. -/
noncomputable def gskSubLc (o : GskOps) (s l : Nat) : Nat := gskSubLG o s (l + 1) l
/-- Substitution in a coded term (as the head of a one-entry list). -/
noncomputable def gskSubT (o : GskOps) (s t : Nat) : Nat := o.hd (gskSubLc o s (o.pair t 0 + 1))
/-- Substitution in a coded sort `⟨S, ⌜args⌝⟩`. -/
noncomputable def gskSubS (o : GskOps) (s a : Nat) : Nat := o.pair (o.l a) (gskSubLc o s (o.r a))

/-- **Appending one entry** `a` to a coded list, by recursion on a fuel. -/
noncomputable def gskAppG (o : GskOps) (a : Nat) (k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ rr l => cond (o.isZ l) (o.pair a 0 + 1) (o.pair (o.hd l) (rr (o.tl l)) + 1)) k

noncomputable def gskAppc (o : GskOps) (l a : Nat) : Nat := gskAppG o a (l + 1) l

/-! ## The step of the checker, over an algebra of operations -/

/-- **What the step is written with**: numbers `N`, booleans `B`, the primitive
operations, substitution and appending on codes, numerals, and `if`. The step
is one expression over such an algebra; its instances are Lean's operations
(`gskAlgOf gskNice`), what the theory's terms denote (`GatSelfKernelModel`), and
the terms themselves (`GatSelfKernelSyn`). -/
structure GskAlg where
  N : Type
  B : Type
  eq : N → N → B
  isZ : N → B
  l : N → N
  r : N → N
  pair : N → N → N
  hd : N → N
  tl : N → N
  drop : N → N → N
  nth : N → N → N
  odd : N → B
  half : N → N
  num : Nat → N
  subS : N → N → N
  subT : N → N → N
  app : N → N → N
  ite : B → B → B → B
  ff : B

/-- The algebra of a record of operations on numbers. -/
noncomputable def gskAlgOf (o : GskOps) : GskAlg where
  N := Nat
  B := Bool
  eq := o.eq
  isZ := o.isZ
  l := o.l
  r := o.r
  pair := o.pair
  hd := o.hd
  tl := o.tl
  drop := o.drop
  nth := o.nth
  odd := o.odd
  half := o.half
  num k := k
  subS := gskSubS o
  subT := gskSubT o
  app := gskAppc o
  ite := cond
  ff := false

/-- Codes of judgements from the codes of their parts. -/
def gskJTele (G : GskAlg) (Γ Δ : G.N) : G.N := G.pair (G.num 0) (G.pair Γ Δ)
def gskJSort (G : GskAlg) (Γ A : G.N) : G.N := G.pair (G.num 1) (G.pair Γ A)
def gskJTm (G : GskAlg) (Γ t A : G.N) : G.N := G.pair (G.num 2) (G.pair Γ (G.pair t A))
def gskJTmEq (G : GskAlg) (Γ t u A : G.N) : G.N := G.pair (G.num 3) (G.pair Γ (G.pair t (G.pair u A)))
def gskJSortEq (G : GskAlg) (Γ A B : G.N) : G.N := G.pair (G.num 4) (G.pair Γ (G.pair A B))
def gskJArgs (G : GskAlg) (Γ σ ts Δ : G.N) : G.N := G.pair (G.num 5) (G.pair Γ (G.pair σ (G.pair ts Δ)))
def gskJArgsEq (G : GskAlg) (Γ σ ss ts Δ : G.N) : G.N :=
  G.pair (G.num 6) (G.pair Γ (G.pair σ (G.pair ss (G.pair ts Δ))))

/-- Fields of a coded tuple `⟨a₁, ⟨a₂, ⟨a₃, …⟩⟩⟩`: `gskF k` is `aₖ`, `gskT k` the rest. -/
def gskF2 (G : GskAlg) (n : G.N) : G.N := G.l (G.r n)
def gskT2 (G : GskAlg) (n : G.N) : G.N := G.r (G.r n)
def gskF3 (G : GskAlg) (n : G.N) : G.N := G.l (gskT2 G n)
def gskT3 (G : GskAlg) (n : G.N) : G.N := G.r (gskT2 G n)
def gskF4 (G : GskAlg) (n : G.N) : G.N := G.l (gskT3 G n)
def gskT4 (G : GskAlg) (n : G.N) : G.N := G.r (gskT3 G n)

/-- `a && b`, as the theory writes it: `if a then b else false`. -/
def gskAnd (G : GskAlg) (a b : G.B) : G.B := G.ite a b G.ff
/-- `!a && b`: `if a then false else b`. -/
def gskNand (G : GskAlg) (a b : G.B) : G.B := G.ite a G.ff b

/-- The 21 cases, one per rule; `p` the presentation, `r` the recursive check,
`J` the judgement's code (`jt` its tag, `jp` its fields), `dp` the fields of the
derivation's code. -/
def gskB0 (G : GskAlg) (jt jp : G.N) : G.B := gskAnd G (G.eq jt (G.num 0)) (G.isZ (G.r jp))
def gskB1 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 0)) (gskNand G (G.isZ (G.r jp))
    (gskAnd G (r (G.pair (gskJSort G (G.l jp) (G.hd (G.r jp))) (G.l dp)))
      (r (G.pair (gskJTele G (G.app (G.l jp) (G.hd (G.r jp))) (G.tl (G.r jp))) (G.r dp)))))
def gskB2 (G : GskAlg) (p : G.N) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 1)) (gskNand G (G.isZ (G.drop p (G.l (G.r jp))))
    (gskAnd G (G.eq (G.l (G.nth p (G.l (G.r jp)))) (G.num 0))
      (r (G.pair (gskJArgs G (G.l jp) (G.r (G.r jp)) (G.r (G.r jp))
        (G.r (G.nth p (G.l (G.r jp))))) dp))))
def gskB3 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 2)) (gskNand G (G.odd (gskF2 G jp))
    (gskNand G (G.isZ (G.drop (G.l jp) (G.half (gskF2 G jp))))
      (gskAnd G (G.eq (G.nth (G.l jp) (G.half (gskF2 G jp))) (gskT2 G jp))
        (r (G.pair (gskJTele G (G.num 0) (G.l jp)) dp)))))
def gskB4 (G : GskAlg) (p : G.N) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 2)) (gskAnd G (G.odd (gskF2 G jp))
    (gskNand G (G.isZ (G.drop p (G.l (G.half (gskF2 G jp)))))
      (gskAnd G (G.eq (G.l (G.nth p (G.l (G.half (gskF2 G jp))))) (G.num 1))
        (gskAnd G (G.eq (G.subS (G.r (G.half (gskF2 G jp)))
            (G.r (G.r (G.nth p (G.l (G.half (gskF2 G jp))))))) (gskT2 G jp))
          (r (G.pair (gskJArgs G (G.l jp) (G.r (G.half (gskF2 G jp))) (G.r (G.half (gskF2 G jp)))
            (G.l (G.r (G.nth p (G.l (G.half (gskF2 G jp))))))) dp))))))
def gskB5 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 2)) (gskAnd G (r (G.pair (gskJTm G (G.l jp) (gskF2 G jp) (G.l dp)) (gskF2 G dp)))
    (r (G.pair (gskJSortEq G (G.l jp) (G.l dp) (gskT2 G jp)) (gskT2 G dp))))
def gskB6 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 3)) (gskAnd G (G.eq (gskF2 G jp) (gskF3 G jp))
    (r (G.pair (gskJTm G (G.l jp) (gskF2 G jp) (gskT3 G jp)) dp)))
def gskB7 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 3)) (r (G.pair (gskJTmEq G (G.l jp) (gskF3 G jp) (gskF2 G jp) (gskT3 G jp)) dp))
def gskB8 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 3))
    (gskAnd G (r (G.pair (gskJTmEq G (G.l jp) (gskF2 G jp) (G.l dp) (gskT3 G jp)) (gskF2 G dp)))
      (r (G.pair (gskJTmEq G (G.l jp) (G.l dp) (gskF3 G jp) (gskT3 G jp)) (gskT2 G dp))))
def gskB9 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 3))
    (gskAnd G (r (G.pair (gskJTmEq G (G.l jp) (gskF2 G jp) (gskF3 G jp) (G.l dp)) (gskF2 G dp)))
      (r (G.pair (gskJSortEq G (G.l jp) (G.l dp) (gskT3 G jp)) (gskT2 G dp))))
def gskB10 (G : GskAlg) (p : G.N) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 3)) (gskAnd G (G.odd (gskF2 G jp)) (gskAnd G (G.odd (gskF3 G jp))
    (gskAnd G (G.eq (G.l (G.half (gskF2 G jp))) (G.l (G.half (gskF3 G jp))))
      (gskNand G (G.isZ (G.drop p (G.l (G.half (gskF2 G jp)))))
        (gskAnd G (G.eq (G.l (G.nth p (G.l (G.half (gskF2 G jp))))) (G.num 1))
          (gskAnd G (G.eq (G.subS (G.r (G.half (gskF2 G jp)))
              (G.r (G.r (G.nth p (G.l (G.half (gskF2 G jp))))))) (gskT3 G jp))
            (r (G.pair (gskJArgsEq G (G.l jp) (G.r (G.half (gskF2 G jp)))
              (G.r (G.half (gskF2 G jp))) (G.r (G.half (gskF3 G jp)))
              (G.l (G.r (G.nth p (G.l (G.half (gskF2 G jp))))))) dp))))))))
def gskB11 (G : GskAlg) (p : G.N) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 3)) (gskNand G (G.isZ (G.drop p (G.l dp)))
    (gskAnd G (G.eq (G.l (G.nth p (G.l dp))) (G.num 2))
      (gskAnd G (G.eq (G.subT (gskF2 G dp) (gskF2 G (G.r (G.nth p (G.l dp))))) (gskF2 G jp))
        (gskAnd G (G.eq (G.subT (gskF2 G dp) (gskF3 G (G.r (G.nth p (G.l dp))))) (gskF3 G jp))
          (gskAnd G (G.eq (G.subS (gskF2 G dp) (gskT3 G (G.r (G.nth p (G.l dp))))) (gskT3 G jp))
            (r (G.pair (gskJArgs G (G.l jp) (gskF2 G dp) (gskF2 G dp)
              (G.l (G.r (G.nth p (G.l dp))))) (gskT2 G dp))))))))
def gskB12 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 4)) (gskAnd G (G.eq (gskF2 G jp) (gskT2 G jp))
    (r (G.pair (gskJSort G (G.l jp) (gskF2 G jp)) dp)))
def gskB13 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 4)) (r (G.pair (gskJSortEq G (G.l jp) (gskT2 G jp) (gskF2 G jp)) dp))
def gskB14 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 4))
    (gskAnd G (r (G.pair (gskJSortEq G (G.l jp) (gskF2 G jp) (G.l dp)) (gskF2 G dp)))
      (r (G.pair (gskJSortEq G (G.l jp) (G.l dp) (gskT2 G jp)) (gskT2 G dp))))
def gskB15 (G : GskAlg) (p : G.N) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 4)) (gskAnd G (G.eq (G.l (gskF2 G jp)) (G.l (gskT2 G jp)))
    (gskNand G (G.isZ (G.drop p (G.l (gskF2 G jp))))
      (gskAnd G (G.eq (G.l (G.nth p (G.l (gskF2 G jp)))) (G.num 0))
        (r (G.pair (gskJArgsEq G (G.l jp) (G.r (gskF2 G jp)) (G.r (gskF2 G jp))
          (G.r (gskT2 G jp)) (G.r (G.nth p (G.l (gskF2 G jp))))) dp)))))
def gskB16 (G : GskAlg) (p : G.N) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 4)) (gskNand G (G.isZ (G.drop p (G.l dp)))
    (gskAnd G (G.eq (G.l (G.nth p (G.l dp))) (G.num 3))
      (gskAnd G (G.eq (G.subS (gskF2 G dp) (gskF2 G (G.r (G.nth p (G.l dp))))) (gskF2 G jp))
        (gskAnd G (G.eq (G.subS (gskF2 G dp) (gskT2 G (G.r (G.nth p (G.l dp))))) (gskT2 G jp))
          (r (G.pair (gskJArgs G (G.l jp) (gskF2 G dp) (gskF2 G dp)
            (G.l (G.r (G.nth p (G.l dp))))) (gskT2 G dp)))))))
def gskB17 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 5)) (gskAnd G (G.isZ (gskF3 G jp)) (gskAnd G (G.isZ (gskT3 G jp))
    (r (G.pair (gskJTele G (G.num 0) (G.l jp)) dp))))
def gskB18 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 5)) (gskNand G (G.isZ (gskF3 G jp)) (gskNand G (G.isZ (gskT3 G jp))
    (gskAnd G (r (G.pair (gskJTm G (G.l jp) (G.hd (gskF3 G jp))
        (G.subS (gskF2 G jp) (G.hd (gskT3 G jp)))) (G.l dp)))
      (r (G.pair (gskJArgs G (G.l jp) (gskF2 G jp) (G.tl (gskF3 G jp)) (G.tl (gskT3 G jp)))
        (G.r dp))))))
def gskB19 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 6)) (gskAnd G (G.isZ (gskF3 G jp)) (gskAnd G (G.isZ (gskF4 G jp))
    (gskAnd G (G.isZ (gskT4 G jp)) (r (G.pair (gskJTele G (G.num 0) (G.l jp)) dp)))))
def gskB20 (G : GskAlg) (r : G.N → G.B) (jt jp dp : G.N) : G.B :=
  gskAnd G (G.eq jt (G.num 6)) (gskNand G (G.isZ (gskF3 G jp)) (gskNand G (G.isZ (gskF4 G jp))
    (gskNand G (G.isZ (gskT4 G jp))
      (gskAnd G (r (G.pair (gskJTmEq G (G.l jp) (G.hd (gskF3 G jp)) (G.hd (gskF4 G jp))
          (G.subS (gskF2 G jp) (G.hd (gskT4 G jp)))) (G.l dp)))
        (r (G.pair (gskJArgsEq G (G.l jp) (gskF2 G jp) (G.tl (gskF3 G jp)) (G.tl (gskF4 G jp))
          (G.tl (gskT4 G jp))) (G.r dp)))))))

/-- **The step**: dispatch on the tag `dt` of the derivation. -/
def gskDispatch (G : GskAlg) (p : G.N) (r : G.N → G.B) (jt jp dt dp : G.N) : G.B :=
  G.ite (G.eq dt (G.num 0)) (gskB0 G jt jp) <| G.ite (G.eq dt (G.num 1)) (gskB1 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 2)) (gskB2 G p r jt jp dp) <| G.ite (G.eq dt (G.num 3)) (gskB3 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 4)) (gskB4 G p r jt jp dp) <| G.ite (G.eq dt (G.num 5)) (gskB5 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 6)) (gskB6 G r jt jp dp) <| G.ite (G.eq dt (G.num 7)) (gskB7 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 8)) (gskB8 G r jt jp dp) <| G.ite (G.eq dt (G.num 9)) (gskB9 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 10)) (gskB10 G p r jt jp dp) <| G.ite (G.eq dt (G.num 11)) (gskB11 G p r jt jp dp) <|
  G.ite (G.eq dt (G.num 12)) (gskB12 G r jt jp dp) <| G.ite (G.eq dt (G.num 13)) (gskB13 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 14)) (gskB14 G r jt jp dp) <| G.ite (G.eq dt (G.num 15)) (gskB15 G p r jt jp dp) <|
  G.ite (G.eq dt (G.num 16)) (gskB16 G p r jt jp dp) <| G.ite (G.eq dt (G.num 17)) (gskB17 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 18)) (gskB18 G r jt jp dp) <| G.ite (G.eq dt (G.num 19)) (gskB19 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 20)) (gskB20 G r jt jp dp) G.ff

/-- The step on a problem `x = ⟨⌜J⌝, ⌜d⌝⟩`. -/
def gskStepA (G : GskAlg) (p : G.N) (r : G.N → G.B) (x : G.N) : G.B :=
  gskDispatch G p r (G.l (G.l x)) (G.r (G.l x)) (G.l (G.r x)) (G.r (G.r x))

/-- The step over a record of operations on numbers. -/
noncomputable def gskStepG (o : GskOps) (p : Nat) (r : Nat → Bool) (x : Nat) : Bool :=
  gskStepA (gskAlgOf o) p r x

/-- **The checker with fuel `k`.** -/
noncomputable def gskChkG (o : GskOps) (p k : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun _ rr x => gskStepG o p rr x) k

theorem gskChkG_zero (o : GskOps) (p x : Nat) : gskChkG o p 0 x = false := rfl
theorem gskChkG_succ (o : GskOps) (p k x : Nat) :
    gskChkG o p (k + 1) x = gskStepG o p (gskChkG o p k) x := rfl

/-! ## Arithmetic of codes -/

theorem gskTri_ge : ∀ s, s ≤ ginTri s
  | 0 => Nat.le_refl 0
  | s + 1 => by have := gskTri_ge s; simp only [ginTri]; omega

theorem gskPair_ge_left (a b : Nat) : a ≤ ginPair a b := by
  have := gskTri_ge (a + b); unfold ginPair; omega

theorem gskPair_ge_right (a b : Nat) : b ≤ ginPair a b := by
  unfold ginPair; omega

@[simp] theorem gskNice_eq (a b : Nat) : gskNice.eq a b = decide (a = b) := rfl
@[simp] theorem gskNice_isZ (a : Nat) : gskNice.isZ a = decide (a = 0) := rfl
@[simp] theorem gskNice_pair (a b : Nat) : gskNice.pair a b = ginPair a b := rfl
@[simp] theorem gskNice_l (a b : Nat) : gskNice.l (ginPair a b) = a := by
  show (ginUnpair (ginPair a b)).1 = a; rw [ginUnpair_pair]
@[simp] theorem gskNice_r (a b : Nat) : gskNice.r (ginPair a b) = b := by
  show (ginUnpair (ginPair a b)).2 = b; rw [ginUnpair_pair]
@[simp] theorem gskNice_hd (a b : Nat) : gskNice.hd (ginPair a b + 1) = a := by
  show (ginUnpair (ginPair a b + 1 - 1)).1 = a; rw [Nat.add_sub_cancel, ginUnpair_pair]
@[simp] theorem gskNice_tl (a b : Nat) : gskNice.tl (ginPair a b + 1) = b := by
  show (ginUnpair (ginPair a b + 1 - 1)).2 = b; rw [Nat.add_sub_cancel, ginUnpair_pair]
@[simp] theorem gskNice_drop (l i : Nat) : gskNice.drop l i = ginDrop l i := rfl
@[simp] theorem gskNice_nth (l i : Nat) : gskNice.nth l i = ginNth l i := rfl
@[simp] theorem gskNice_odd (n : Nat) : gskNice.odd n = decide (n % 2 = 1) := rfl
@[simp] theorem gskNice_half (n : Nat) : gskNice.half n = n / 2 := rfl
@[simp] theorem gskNice_dbl (n : Nat) : gskNice.dbl n = 2 * n := rfl

theorem gskCodeL_eq : ∀ ts : List Tm, ginCodeL ts = ginCodeList ginCodeTm ts
  | [] => rfl
  | t :: ts => by simp only [ginCodeL, ginCodeList, gskCodeL_eq ts]

@[simp] theorem gskCodeL_nil : ginCodeL [] = 0 := rfl
@[simp] theorem gskCodeL_cons (t : Tm) (ts : List Tm) :
    ginCodeL (t :: ts) = ginPair (ginCodeTm t) (ginCodeL ts) + 1 := rfl
@[simp] theorem gskCodeCtx_nil : ginCodeCtx [] = 0 := rfl
@[simp] theorem gskCodeCtx_cons (A : Srt) (Γ : Ctx) :
    ginCodeCtx (A :: Γ) = ginPair (ginCodeSrt A) (ginCodeCtx Γ) + 1 := rfl
@[simp] theorem gskCodeTm_var (i : Nat) : ginCodeTm (.var i) = 2 * i := rfl
@[simp] theorem gskCodeTm_op (f : Nat) (ts : List Tm) :
    ginCodeTm (.op f ts) = 2 * ginPair f (ginCodeL ts) + 1 := rfl
theorem gskCodeSrt_eq (A : Srt) : ginCodeSrt A = ginPair A.sym (ginCodeL A.args) := rfl

/-! ## Substitution and appending are correct on codes -/

/-- The variable case: `σ.getD i (var i)` on codes. -/
theorem gskGetD_code (σ : List Tm) (i : Nat) :
    cond (decide (ginDrop (ginCodeL σ) i = 0)) (2 * i) (ginNth (ginCodeL σ) i) =
      ginCodeTm (σ.getD i (.var i)) := by
  rw [gskCodeL_eq]
  by_cases h : i < σ.length
  · have h0 : ¬ ginDrop (ginCodeList ginCodeTm σ) i = 0 := by
      rw [ginDrop_code_eq_zero]; omega
    rw [decide_eq_false h0, ginNth_code _ _ _ h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h]
    rfl
  · have h0 : ginDrop (ginCodeList ginCodeTm σ) i = 0 := by
      rw [ginDrop_code_eq_zero]; omega
    rw [decide_eq_true h0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- **Substitution on coded lists**: with fuel above the code, the code of the
substituted list. -/
theorem gskSubL_code (σ : List Tm) :
    ∀ k (ts : List Tm), ginCodeL ts < k →
      gskSubLG gskNice (ginCodeL σ) k (ginCodeL ts) = ginCodeL (ts.map (Tm.subst σ))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, [], _ => rfl
  | k + 1, t :: ts, h => by
    have hlt := gskSubL_code σ k ts
      (by have := gskPair_ge_right (ginCodeTm t) (ginCodeL ts); simp at h; omega)
    have hhd : gskSubHd gskNice (ginCodeL σ) (gskSubLG gskNice (ginCodeL σ) k) (ginCodeTm t) =
        ginCodeTm (t.subst σ) := by
      cases t with
      | var i =>
        simp only [gskSubHd, gskNice_odd, gskNice_half, gskNice_isZ, gskNice_drop, gskNice_nth,
          gskNice_dbl, gskCodeTm_var, Tm.subst_var]
        have e1 : 2 * i % 2 = 0 := by omega
        have e2 : 2 * i / 2 = i := by omega
        simp only [e1, e2, show ((0 : Nat) = 1) = False from by simp, decide_false, Bool.cond_false]
        exact gskGetD_code σ i
      | op f us =>
        have hus : ginCodeL us < k := by
          have h1 := gskPair_ge_right f (ginCodeL us)
          have h2 := gskPair_ge_left (ginCodeTm (.op f us)) (ginCodeL ts)
          simp only [gskCodeL_cons, gskCodeTm_op] at h h2
          omega
        simp only [gskSubHd, gskNice_odd, gskNice_half, gskNice_dbl, gskNice_pair, gskCodeTm_op,
          Tm.subst_op]
        have e1 : (2 * ginPair f (ginCodeL us) + 1) % 2 = 1 := by omega
        have e2 : (2 * ginPair f (ginCodeL us) + 1) / 2 = ginPair f (ginCodeL us) := by omega
        simp only [e1, e2, decide_true, Bool.cond_true, gskNice_l, gskNice_r, gskSubL_code σ k us hus]
    show cond (decide (ginPair (ginCodeTm t) (ginCodeL ts) + 1 = 0)) 0
      (ginPair (gskSubHd gskNice (ginCodeL σ) (gskSubLG gskNice (ginCodeL σ) k)
        (gskNice.hd (ginPair (ginCodeTm t) (ginCodeL ts) + 1)))
        (gskSubLG gskNice (ginCodeL σ) k (gskNice.tl (ginPair (ginCodeTm t) (ginCodeL ts) + 1))) + 1) =
      ginCodeL ((t :: ts).map (Tm.subst σ))
    simp only [gskNice_hd, gskNice_tl, hhd, hlt, List.map_cons, gskCodeL_cons]
    simp

theorem gskSubLc_code (σ ts : List Tm) :
    gskSubLc gskNice (ginCodeL σ) (ginCodeL ts) = ginCodeL (ts.map (Tm.subst σ)) :=
  gskSubL_code σ _ ts (Nat.lt_succ_self _)

/-- **Substitution on coded terms.** -/
theorem gskSubT_code (σ : List Tm) (t : Tm) :
    gskSubT gskNice (ginCodeL σ) (ginCodeTm t) = ginCodeTm (t.subst σ) := by
  unfold gskSubT
  have := gskSubLc_code σ [t]
  simp only [gskCodeL_cons, gskCodeL_nil, List.map_cons, List.map_nil] at this
  simp only [gskNice_pair, this, gskNice_hd]

/-- **Substitution on coded sorts.** -/
theorem gskSubS_code (σ : List Tm) (A : Srt) :
    gskSubS gskNice (ginCodeL σ) (ginCodeSrt A) = ginCodeSrt (A.subst σ) := by
  unfold gskSubS
  rw [gskCodeSrt_eq, gskNice_l, gskNice_r, gskSubLc_code, gskNice_pair, gskCodeSrt_eq]
  simp only [Srt.subst, Tm.substL_eq_map]

/-- **Appending on codes.** -/
theorem gskApp_code {α : Type} (c : α → Nat) (x : α) :
    ∀ k (xs : List α), ginCodeList c xs < k →
      gskAppG gskNice (c x) k (ginCodeList c xs) = ginCodeList c (xs ++ [x])
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, [], _ => rfl
  | k + 1, y :: ys, h => by
    have hys : ginCodeList c ys < k := by
      have := gskPair_ge_right (c y) (ginCodeList c ys)
      simp only [ginCodeList] at h; omega
    show cond (decide (ginPair (c y) (ginCodeList c ys) + 1 = 0)) (ginPair (c x) 0 + 1)
      (ginPair (gskNice.hd (ginPair (c y) (ginCodeList c ys) + 1))
        (gskAppG gskNice (c x) k (gskNice.tl (ginPair (c y) (ginCodeList c ys) + 1))) + 1) = _
    simp only [gskNice_hd, gskNice_tl, gskApp_code c x k ys hys, List.cons_append, ginCodeList]
    simp

theorem gskAppc_code (Γ : Ctx) (A : Srt) :
    gskAppc gskNice (ginCodeCtx Γ) (ginCodeSrt A) = ginCodeCtx (Γ ++ [A]) :=
  gskApp_code ginCodeSrt A _ Γ (Nat.lt_succ_self _)

/-! ## Lookup in a coded presentation, equality of codes -/

theorem gskLook_none {P : Pres} {k : Nat} (h : P[k]? = none) : ginDrop (gskCodePres P) k = 0 := by
  rw [gskCodePres, ginDrop_code_eq_zero]
  exact List.getElem?_eq_none_iff.1 h

theorem gskLook_some {P : Pres} {k : Nat} {D : Decl} (h : P[k]? = some D) :
    ginDrop (gskCodePres P) k ≠ 0 ∧ ginNth (gskCodePres P) k = gskCodeDecl D := by
  obtain ⟨hk, hD⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨?_, ?_⟩
  · rw [gskCodePres, Ne, ginDrop_code_eq_zero]; omega
  · rw [gskCodePres, ginNth_code _ _ _ hk, hD]

@[simp] theorem gskDecTm (t u : Tm) : decide (ginCodeTm t = ginCodeTm u) = decide (t = u) := by
  by_cases h : t = u
  · subst h; simp
  · rw [decide_eq_false (fun e => h (ginCodeTm_inj t u e)), decide_eq_false h]

@[simp] theorem gskDecSrt (A B : Srt) :
    decide (ginCodeSrt A = ginCodeSrt B) = decide (A = B) := by
  by_cases h : A = B
  · subst h; simp
  · rw [decide_eq_false (fun e => h (ginCodeSrt_inj A B e)), decide_eq_false h]

@[simp] theorem gskBeqTm (t u : Tm) : t.beq u = decide (t = u) := by
  cases h : t.beq u
  · have : t ≠ u := fun e => by rw [e, Tm.beq_self] at h; cases h
    simp [this]
  · simp [(Tm.beq_iff t u).1 h]

@[simp] theorem gskBeqSrt (A B : Srt) : A.beq B = decide (A = B) := by
  cases h : A.beq B
  · have : A ≠ B := fun e => by rw [e, Srt.beq_self] at h; cases h
    simp [this]
  · simp [(Srt.beq_iff A B).1 h]


/-! ## The checker is `check` on codes -/

/-- The codes of judgements built in the step are the codes of judgements. -/
theorem gskFoldTele (Γ Δ : Ctx) :
    ginPair 0 (ginPair (ginCodeCtx Γ) (ginCodeCtx Δ)) = gskCodeJ (.tele Γ Δ) := rfl
theorem gskFoldTele0 (Γ : Ctx) : ginPair 0 (ginPair 0 (ginCodeCtx Γ)) = gskCodeJ (.tele [] Γ) := rfl
theorem gskFoldSort (Γ : Ctx) (A : Srt) :
    ginPair 1 (ginPair (ginCodeCtx Γ) (ginCodeSrt A)) = gskCodeJ (.sort Γ A) := rfl
theorem gskFoldTm (Γ : Ctx) (t : Tm) (A : Srt) :
    ginPair 2 (ginPair (ginCodeCtx Γ) (ginPair (ginCodeTm t) (ginCodeSrt A))) =
      gskCodeJ (.tm Γ t A) := rfl
theorem gskFoldTmEq (Γ : Ctx) (t u : Tm) (A : Srt) :
    ginPair 3 (ginPair (ginCodeCtx Γ) (ginPair (ginCodeTm t) (ginPair (ginCodeTm u) (ginCodeSrt A)))) =
      gskCodeJ (.tmEq Γ t u A) := rfl
theorem gskFoldSortEq (Γ : Ctx) (A B : Srt) :
    ginPair 4 (ginPair (ginCodeCtx Γ) (ginPair (ginCodeSrt A) (ginCodeSrt B))) =
      gskCodeJ (.sortEq Γ A B) := rfl
theorem gskFoldArgs (Γ : Ctx) (σ ts : List Tm) (Δ : Ctx) :
    ginPair 5 (ginPair (ginCodeCtx Γ) (ginPair (ginCodeL σ) (ginPair (ginCodeL ts) (ginCodeCtx Δ)))) =
      gskCodeJ (.args Γ σ ts Δ) := rfl
theorem gskFoldArgsEq (Γ : Ctx) (σ ss ts : List Tm) (Δ : Ctx) :
    ginPair 6 (ginPair (ginCodeCtx Γ) (ginPair (ginCodeL σ) (ginPair (ginCodeL ss)
      (ginPair (ginCodeL ts) (ginCodeCtx Δ))))) = gskCodeJ (.argsEq Γ σ ss ts Δ) := rfl

@[simp] theorem gskCondF1 (a b : Bool) : cond a b false = (a && b) := by cases a <;> rfl
@[simp] theorem gskCondF2 (a b : Bool) : cond a false b = (!a && b) := by cases a <;> rfl

@[simp] theorem gskCodeL_ne (ts : List Tm) : decide (ginCodeL ts = 0) = decide (ts = []) := by
  cases ts <;> simp
@[simp] theorem gskCodeCtx_ne (Γ : Ctx) : decide (ginCodeCtx Γ = 0) = decide (Γ = []) := by
  cases Γ <;> simp

@[simp] theorem gskOdd_var (i : Nat) : decide (2 * i % 2 = 1) = false :=
  decide_eq_false (by omega)
@[simp] theorem gskOdd_op (n : Nat) : decide ((2 * n + 1) % 2 = 1) = true :=
  decide_eq_true (by omega)
@[simp] theorem gskHalf_var (i : Nat) : 2 * i / 2 = i := by omega
@[simp] theorem gskHalf_op (n : Nat) : (2 * n + 1) / 2 = n := by omega

/-- The lookup of a declaration at `k`, on codes: present with its code, or absent. -/
theorem gskLook (P : Pres) (k : Nat) :
    (P[k]? = none ∧ ginDrop (gskCodePres P) k = 0) ∨
      ∃ D, P[k]? = some D ∧ ginDrop (gskCodePres P) k ≠ 0 ∧
        ginNth (gskCodePres P) k = gskCodeDecl D := by
  cases h : P[k]? with
  | none => exact Or.inl ⟨rfl, gskLook_none h⟩
  | some D => exact Or.inr ⟨D, rfl, gskLook_some h⟩

theorem gskLookCtx (Γ : Ctx) (k : Nat) :
    (Γ[k]? = none ∧ ginDrop (ginCodeCtx Γ) k = 0) ∨
      ∃ B, Γ[k]? = some B ∧ ginDrop (ginCodeCtx Γ) k ≠ 0 ∧
        ginNth (ginCodeCtx Γ) k = ginCodeSrt B := by
  cases h : Γ[k]? with
  | none =>
    refine Or.inl ⟨rfl, ?_⟩
    rw [ginCodeCtx, ginDrop_code_eq_zero]; exact List.getElem?_eq_none_iff.1 h
  | some B =>
    obtain ⟨hk, hB⟩ := List.getElem?_eq_some_iff.1 h
    refine Or.inr ⟨B, rfl, ?_, ?_⟩
    · rw [ginCodeCtx, Ne, ginDrop_code_eq_zero]; omega
    · rw [ginCodeCtx, ginNth_code _ _ _ hk, hB]

@[simp] theorem gskNice_lSrt (A : Srt) : gskNice.l (ginCodeSrt A) = A.sym := by
  rw [gskCodeSrt_eq, gskNice_l]
@[simp] theorem gskNice_rSrt (A : Srt) : gskNice.r (ginCodeSrt A) = ginCodeL A.args := by
  rw [gskCodeSrt_eq, gskNice_r]
@[simp] theorem gskBeqNat (a b : Nat) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]
@[simp] theorem gskMod_var (i : Nat) : 2 * i % 2 = 0 := by omega
@[simp] theorem gskMod_op (n : Nat) : (2 * n + 1) % 2 = 1 := by omega

@[simp] theorem gskDecl_l_sort (Δ : Ctx) : gskNice.l (gskCodeDecl (.sort Δ)) = 0 := gskNice_l _ _
@[simp] theorem gskDecl_r_sort (Δ : Ctx) : gskNice.r (gskCodeDecl (.sort Δ)) = ginCodeCtx Δ :=
  gskNice_r _ _
@[simp] theorem gskDecl_l_op (Δ : Ctx) (B : Srt) : gskNice.l (gskCodeDecl (.op Δ B)) = 1 :=
  gskNice_l _ _
@[simp] theorem gskDecl_r_op (Δ : Ctx) (B : Srt) :
    gskNice.r (gskCodeDecl (.op Δ B)) = ginPair (ginCodeCtx Δ) (ginCodeSrt B) := gskNice_r _ _
@[simp] theorem gskDecl_l_ax (Δ : Ctx) (l r : Tm) (A : Srt) :
    gskNice.l (gskCodeDecl (.ax Δ l r A)) = 2 := gskNice_l _ _
@[simp] theorem gskDecl_r_ax (Δ : Ctx) (l r : Tm) (A : Srt) :
    gskNice.r (gskCodeDecl (.ax Δ l r A)) =
      ginPair (ginCodeCtx Δ) (ginPair (ginCodeTm l) (ginPair (ginCodeTm r) (ginCodeSrt A))) :=
  gskNice_r _ _
@[simp] theorem gskDecl_l_sortAx (Δ : Ctx) (A B : Srt) :
    gskNice.l (gskCodeDecl (.sortAx Δ A B)) = 3 := gskNice_l _ _
@[simp] theorem gskDecl_r_sortAx (Δ : Ctx) (A B : Srt) :
    gskNice.r (gskCodeDecl (.sortAx Δ A B)) =
      ginPair (ginCodeCtx Δ) (ginPair (ginCodeSrt A) (ginCodeSrt B)) := gskNice_r _ _

/-- Reduce the step on the code of a problem to its case. -/
macro "gsk_pre" : tactic => `(tactic| (
  simp only [gskStepG, gskStepA, gskProb, gskCodeJ, gskCodeD, gskAlgOf, gskNice_l, gskNice_r]))

macro "gsk_go" : tactic => `(tactic| (
  simp [gskDispatch, gskB0, gskB1, gskB2, gskB3, gskB4, gskB5, gskB6, gskB7, gskB8, gskB9, gskB10,
    gskB11, gskB12, gskB13, gskB14, gskB15, gskB16, gskB17, gskB18, gskB19, gskB20, check,
    gskAnd, gskNand, gskF2, gskT2, gskF3, gskT3, gskF4, gskT4, gskJTele, gskJSort, gskJTm,
    gskJTmEq, gskJSortEq, gskJArgs, gskJArgsEq, gskFoldTele, gskFoldTele0, gskFoldSort, gskFoldTm,
    gskFoldTmEq, gskFoldSortEq, gskFoldArgs, gskFoldArgsEq,
    gskSubS_code, gskSubT_code, gskAppc_code, Bool.and_assoc, *]))

set_option maxHeartbeats 1000000 in
/-- **The checker on codes is `check`**: with fuel above the height of the
derivation, on the codes of a presentation, a judgement and a derivation. -/
theorem gskChk_code (P : Pres) :
    ∀ (d : Deriv) (J : Judgement) (k : Nat), gskHt d < k →
      gskChkG gskNice (gskCodePres P) k (gskProb J d) = check P J d := by
  intro d
  induction d with
  | teleNil =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    rw [gskChkG_succ]
    rcases J with ⟨Γ, _ | ⟨A, Δ⟩⟩ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | teleCons dA dΔ ihA ihΔ =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have hA : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD dA)) =
      check P J dA := fun J => ihA J k (by omega)
    have hΔ : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD dΔ)) =
      check P J dΔ := fun J => ihΔ J k (by omega)
    clear ihA ihΔ hk
    rw [gskChkG_succ]
    rcases J with ⟨Γ, _ | ⟨A, Δ⟩⟩ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | sortSym dσ ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD dσ)) =
      check P J dσ := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | ⟨Γ, ⟨S, σ⟩⟩ | _ | _ | _ | _ | _ <;> gsk_pre
    all_goals try (gsk_go; done)
    rcases gskLook P S with ⟨hn, hd⟩ | ⟨D, hs, hd, hn⟩
    · gsk_go
    · cases D <;> gsk_go
  | var dΓ ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD dΓ)) =
      check P J dΓ := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | ⟨Γ, i | ⟨f, σ⟩, A⟩ | _ | _ | _ | _ <;> gsk_pre
    all_goals try (gsk_go; done)
    rcases gskLookCtx Γ i with ⟨hn, hd⟩ | ⟨B, hs, hd, hn⟩
    · gsk_go
    · gsk_go
  | op dσ ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD dσ)) =
      check P J dσ := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, σ⟩, A⟩ | _ | _ | _ | _ <;> gsk_pre
    all_goals try (gsk_go; done)
    rcases gskLook P f with ⟨hn, hd⟩ | ⟨D, hs, hd, hn⟩
    · gsk_go
    · cases D <;> gsk_go
  | conv A d1 d2 ih1 ih2 =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d1)) =
      check P J d1 := fun J => ih1 J k (by omega)
    have h2 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d2)) =
      check P J d2 := fun J => ih2 J k (by omega)
    clear ih1 ih2 hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | refl d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | symm d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | trans u d1 d2 ih1 ih2 =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d1)) =
      check P J d1 := fun J => ih1 J k (by omega)
    have h2 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d2)) =
      check P J d2 := fun J => ih2 J k (by omega)
    clear ih1 ih2 hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | convEq A d1 d2 ih1 ih2 =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d1)) =
      check P J d1 := fun J => ih1 J k (by omega)
    have h2 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d2)) =
      check P J d2 := fun J => ih2 J k (by omega)
    clear ih1 ih2 hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | opCong d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | ⟨Γ, _ | ⟨f, σ⟩, _ | ⟨g, τ⟩, A⟩ | _ | _ | _ <;> gsk_pre
    all_goals try (gsk_go; done)
    by_cases hfg : f = g
    · subst hfg
      rcases gskLook P f with ⟨hn, hd⟩ | ⟨D, hs, hd, hn⟩
      · gsk_go
      · cases D <;> gsk_go
    · gsk_go
  | ax k0 σ d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre
    all_goals try (gsk_go; done)
    rcases gskLook P k0 with ⟨hn, hd⟩ | ⟨D, hs, hd, hn⟩
    · gsk_go
    · cases D <;> gsk_go
  | sortRefl d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | sortSymm d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | sortTrans B d1 d2 ih1 ih2 =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d1)) =
      check P J d1 := fun J => ih1 J k (by omega)
    have h2 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d2)) =
      check P J d2 := fun J => ih2 J k (by omega)
    clear ih1 ih2 hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre <;> gsk_go
  | sortCong d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | ⟨Γ, ⟨S, σ⟩, ⟨S', τ⟩⟩ | _ | _ <;> gsk_pre
    all_goals try (gsk_go; done)
    by_cases hS : S = S'
    · subst hS
      rcases gskLook P S with ⟨hn, hd⟩ | ⟨D, hs, hd, hn⟩
      · gsk_go
      · cases D <;> gsk_go
    · gsk_go
  | sortAx k0 σ d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | _ <;> gsk_pre
    all_goals try (gsk_go; done)
    rcases gskLook P k0 with ⟨hn, hd⟩ | ⟨D, hs, hd, hn⟩
    · gsk_go
    · cases D <;> gsk_go
  | argsNil d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _ <;> gsk_pre <;> gsk_go
  | argsCons d ds ih ihs =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    have h2 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD ds)) =
      check P J ds := fun J => ihs J k (by omega)
    clear ih ihs hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _ <;> gsk_pre <;> gsk_go
  | argsEqNil d ih =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    clear ih hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      gsk_pre <;> gsk_go
  | argsEqCons d ds ih ihs =>
    intro J k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [gskHt] at hk; omega⟩
    simp only [gskHt] at hk
    have h1 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD d)) =
      check P J d := fun J => ih J k (by omega)
    have h2 : ∀ J, gskChkG gskNice (gskCodePres P) k (ginPair (gskCodeJ J) (gskCodeD ds)) =
      check P J ds := fun J => ihs J k (by omega)
    clear ih ihs hk
    rw [gskChkG_succ]
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      gsk_pre <;> gsk_go

/-- **Derivability by the checker on codes**, with fuel one above the height. -/
theorem gskChk_derivable (P : Pres) (J : Judgement) :
    Derivable P J ↔ ∃ d, gskChkG gskNice (gskCodePres P) (gskHt d + 1) (gskProb J d) = true := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := check_complete h
    exact ⟨d, by rw [gskChk_code P d J _ (Nat.lt_succ_self _)]; exact hd⟩
  · rintro ⟨d, hd⟩
    rw [gskChk_code P d J _ (Nat.lt_succ_self _)] at hd
    exact check_sound d hd

/-! ## Relations preserved by the operations -/

/-- **A relation between two algebras** `G` and `C`, pointwise over `X`, that
every operation preserves. Typing in the theory (with `C` ignored) and
denotation in the model (with `C` Lean's operations) are instances, so the step
is typed, and denotes the step on numbers, by one argument each
(`gskDispatch_rel`, `gskStepA_rel`). -/
structure GskRel (G C : GskAlg) (X : Type) where
  RN : G.N → (X → C.N) → Prop
  RB : G.B → (X → C.B) → Prop
  eq : ∀ {a b fa fb}, RN a fa → RN b fb → RB (G.eq a b) (fun x => C.eq (fa x) (fb x))
  isZ : ∀ {a fa}, RN a fa → RB (G.isZ a) (fun x => C.isZ (fa x))
  l : ∀ {a fa}, RN a fa → RN (G.l a) (fun x => C.l (fa x))
  r : ∀ {a fa}, RN a fa → RN (G.r a) (fun x => C.r (fa x))
  pair : ∀ {a b fa fb}, RN a fa → RN b fb → RN (G.pair a b) (fun x => C.pair (fa x) (fb x))
  hd : ∀ {a fa}, RN a fa → RN (G.hd a) (fun x => C.hd (fa x))
  tl : ∀ {a fa}, RN a fa → RN (G.tl a) (fun x => C.tl (fa x))
  drop : ∀ {a b fa fb}, RN a fa → RN b fb → RN (G.drop a b) (fun x => C.drop (fa x) (fb x))
  nth : ∀ {a b fa fb}, RN a fa → RN b fb → RN (G.nth a b) (fun x => C.nth (fa x) (fb x))
  odd : ∀ {a fa}, RN a fa → RB (G.odd a) (fun x => C.odd (fa x))
  half : ∀ {a fa}, RN a fa → RN (G.half a) (fun x => C.half (fa x))
  num : ∀ k, RN (G.num k) (fun _ => C.num k)
  subS : ∀ {a b fa fb}, RN a fa → RN b fb → RN (G.subS a b) (fun x => C.subS (fa x) (fb x))
  subT : ∀ {a b fa fb}, RN a fa → RN b fb → RN (G.subT a b) (fun x => C.subT (fa x) (fb x))
  app : ∀ {a b fa fb}, RN a fa → RN b fb → RN (G.app a b) (fun x => C.app (fa x) (fb x))
  ite : ∀ {a b c fa fb fc}, RB a fa → RB b fb → RB c fc →
    RB (G.ite a b c) (fun x => C.ite (fa x) (fb x) (fc x))
  ff : RB G.ff (fun _ => C.ff)

/-- **The step preserves every relation.** -/
theorem gskDispatch_rel {G C : GskAlg} {X : Type} (R : GskRel G C X) {p jt jp dt dp : G.N}
    {r : G.N → G.B} {fp fjt fjp fdt fdp : X → C.N} {fr : X → C.N → C.B}
    (hp : R.RN p fp) (hr : ∀ {a fa}, R.RN a fa → R.RB (r a) (fun x => fr x (fa x)))
    (hjt : R.RN jt fjt) (hjp : R.RN jp fjp) (hdt : R.RN dt fdt) (hdp : R.RN dp fdp) :
    R.RB (gskDispatch G p r jt jp dt dp)
      (fun x => gskDispatch C (fp x) (fr x) (fjt x) (fjp x) (fdt x) (fdp x)) := by
  simp only [gskDispatch, gskB0, gskB1, gskB2, gskB3, gskB4, gskB5, gskB6, gskB7, gskB8, gskB9,
    gskB10, gskB11, gskB12, gskB13, gskB14, gskB15, gskB16, gskB17, gskB18, gskB19, gskB20,
    gskAnd, gskNand, gskF2, gskT2, gskF3, gskT3, gskF4, gskT4, gskJTele, gskJSort, gskJTm,
    gskJTmEq, gskJSortEq, gskJArgs, gskJArgsEq]
  repeat' (first
    | assumption
    | apply R.ite | apply R.eq | apply R.isZ | apply R.l | apply R.r
    | apply R.pair | apply R.hd | apply R.tl | apply R.drop | apply R.nth
    | apply R.odd | apply R.half | apply R.num | apply R.subS | apply R.subT
    | apply R.app | exact R.ff | apply hr)

theorem gskStepA_rel {G C : GskAlg} {X : Type} (R : GskRel G C X) {p x : G.N}
    {r : G.N → G.B} {fp fx : X → C.N} {fr : X → C.N → C.B}
    (hp : R.RN p fp) (hr : ∀ {a fa}, R.RN a fa → R.RB (r a) (fun y => fr y (fa y)))
    (hx : R.RN x fx) :
    R.RB (gskStepA G p r x) (fun y => gskStepA C (fp y) (fr y) (fx y)) :=
  gskDispatch_rel R hp hr (R.l (R.l hx)) (R.r (R.l hx)) (R.l (R.r hx)) (R.r (R.r hx))

end Gat
end TreeCalculus

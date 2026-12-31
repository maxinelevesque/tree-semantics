/-
# Quotients and normalizers for the symbolic machine

A quotient code `quot b nf` (`SymMachine.Code.quot`, the confirmer's `QuotC`)
has the members of its base `b`. Two of them are related when `nf` gives them
the same normal form (`Code.Rel`). Quotients raise two kinds of claim. At a
quotient codomain, two answers are compared by their normal forms, not as
trees. The confirmer compared them as trees (its hole H1, fixed in our
`same_at`). Here `sameAt` runs the normalizer symbolically, without calls, and
compares the results, and the pair check built on it is stable (`pairAt_stable`).
At a quotient domain, membership of `f` is respect: `f a = f (nf a)` for every
member `a` of the base. The confirmer proves that by induction on `a`. Run on a
smaller symbol `k`, the normalizer answers the neutral `nf k` (the normalizer
clause of `SymMachine`). The induction token on it is consumed by the
hypothesis' partner clause, which names `f k` and `f (nf k)` alike.

Here a respect claim is one machine state: the step applied to the token, then
to the input, paired with `tok (nf a)` (`respMk`). The check accepts the pair
when its two sides are equal up to the partner clause (`ihPair`: `tok k`
against `tok (nf k)`, with `k` a member and a proper piece of the input), or
when the second side is the function on the input itself, which is what the
step computed (`rootTok`). Soundness is a well-founded induction on the size of
the input, over the quotient's base. The input symbol has the base's code, so
the search splits the base and the conclusion ranges over the base's members;
the confirmer's hole H6 was a quotient over `Bool` or `Tree` passed to a check
written for `Nat`. With parity, `is_even` and parity itself are proved to
respect parity, the identity is refuted on `2` with a genuine counterexample,
and over `Bool` (where parity is the identity) the identity is proved.

At a quotient codomain `quot b' nf'` a respect claim asks only that `F a` and
`F (nf a)` be related, so the partner clause cannot name `tok k` and
`tok (nf k)` alike: they are related, not equal, and a context that does not
respect the relation (a stem around them, say) tells them apart. Here the
claim's machine applies `nf'` to both sides (`respMkQ`), so it pairs two normal
forms. On a token answer the normalizer clause leaves the neutral `nf' (tok k)`,
and the partner clause relates `nf' (tok k)` and `nf' (tok (nf k))`
(`ihPairQ`), which the hypothesis does make equal; the comparison is equality
up to that clause through stems and forks (`relQ`). The relation at a quotient
holds of two different trees only when both normal forms finish, so the
correct statement has them finish too (`NFin`): wherever `F n`, `nf n`,
`F (nf n)` and the two normal forms finish, the normal forms are equal, so the
answers are related (`checkRespAt_nf`, `checkRespAt_sound`). `n ↦ n + 2`,
written by recursion, is proved into `Parity` and refuted as trees; "is
positive" is refuted into `Parity`, with computed normal forms that differ.

A claim over a quotient domain is a claim over its base's members. The machine
is stuck on a symbol of quotient code (a quotient has no table), so the search
`qSearch` splits an input symbol along its base (`Code.qtable`), also when the
run is stuck on it. Its soundness is `inSearch`'s, with the base's table
covering the quotient (`qtable_cover`). Equality and membership claims over
`Parity` that need a split are proved (`checkEqQ`, `checkMemQ`).

* `Code.Rel`, `Parity`              the relation at a code; the quotient of `Nat` by parity
* `nfRun`, `sameAt`, `sameAt_sound`   **equality at a quotient compares normal forms** (our fix
                                    `same_at` of H1), computed by a run without calls
* `pairAt`, `PairRel`, `pairAt_stable`   **the pair check is stable**: what it accepts has only
                                    instances that are members related at the code
* `pairT`, `eqMk`, `checkEq`, `checkEq_sound`   equality claims "`f` and `g` agree at `c` on
                                    `d`", searched by input (`inSearch`), sound
                                    wherever both finish
* `notRelB`, `eqGref`, `checkEq_refuted`   **a refuted equality claim has a genuine
                                    counterexample**: answers that are not members, or not related
                                    (at a quotient: different normal forms, both computed)
* `eq_parity`, `eq_parity_fuel`     `λ_. 0` and `λ_. 2` agree at `Parity`: proved without calls;
                                    compared as trees (at `Nat`) the pair is rejected; `λ_. 0` and
                                    `λ_. 1` are refuted on `zero`; normalization running out of fuel
                                    cannot by itself refute (a non-member answer still can)
* `respMk`, `ihPair`, `relC`, `rootTok`, `respV`   the respect claim's start, the partner clause,
                                    equality up to it, and the respect check
* `Resp`, `RIH`, `ihPair_sound`, `relC_sound`   the claim at one input, the induction hypothesis
                                    (the claim at every smaller member of the base), and the
                                    partner clause's soundness under it
* `respB_eval`, `respB_back`, `resp_reach`, `resp_back`   the concrete run of a respect claim,
                                    forwards and backwards: it pairs `step F` on the input with
                                    `F (nf a)`
* `checkResp`, `checkRespQ`, `checkResp_sound`   **a proved respect claim holds, by well-founded
                                    induction over the quotient's base**: for every function that
                                    unfolds the step and every member `n` of the base, wherever
                                    `F n`, `nf n` and `F (nf n)` finish, the answers agree
* `checkResp_refuted`               **a refutation is a genuine counterexample**: a member of the
                                    base on which `F t` and `F (nf t)` finish differently
* `ieStep`, `idStepK`, `resp_examples`, `isEven_respects`, `id_not_respects`   `is_even` and
                                    parity respect parity; the identity is refuted on `2`; over
                                    the quotient of `Bool` by parity the identity is proved
* `respMkQ`, `ihPairQ`, `relQ`, `rootTokQ`, `respVQ`   at a quotient codomain: the claim's start
                                    (both sides normalized), the partner clause on normal forms of
                                    token answers, equality up to it, and the check
* `RespNF`, `RIHNF`, `ihPairQ_sound`, `relQ_sound`   the claim at one input (equal normal forms
                                    wherever everything finishes), the induction hypothesis, and
                                    the partner clause's soundness under it
* `respBQ_eval`, `respQ_back`, `respQ_reach`   the concrete run at a quotient codomain
* `checkRespAt`, `checkRespAt_nf`   **a proved respect claim at a quotient codomain holds, by
                                    well-founded induction over the base**: for every function that
                                    unfolds the step and every member `n` of the base, wherever
                                    `F n`, `nf n`, `F (nf n)` and their normal forms finish, the
                                    normal forms are equal
* `NFin`, `checkRespAt_sound`       **so the answers are related at the codomain** (at a quotient,
                                    given that both normal forms finish; elsewhere `checkResp`)
* `respGrefQ`, `checkRespAt_refuted`   **a refutation is a genuine counterexample**: a member of the
                                    base on which `F t` and `F (nf t)` finish with answers not
                                    related (at a quotient, computed normal forms that differ)
* `plus2Step`, `posStep`, `respAt_examples`, `plus2_respects`, `pos_not_respects`   `n ↦ n + 2` by
                                    recursion respects parity into `Parity` (refuted as trees, on
                                    `2`); "is positive" is refuted into `Parity` on `2` (normal
                                    forms `1` and `0`)
* `Code.qtable`, `qtable_cover`     **a quotient splits along its base**: the base's table covers
                                    the quotient's members
* `qSearch`, `QMkOK`, `qSearch_proved`, `qSearch_refuted`   **the search by input, splitting
                                    along the base, is sound**: an input symbol is split on a need,
                                    after a rejection, and when the run is stuck on it (`qStuck`)
* `checkEqQ`, `checkEqQ_sound`, `checkEqQ_refuted`   **equality claims over a quotient domain,
                                    split along the base**: sound wherever both finish; a
                                    refutation is a genuine counterexample
* `claimMk`, `checkMemQ`, `checkMemQ_sound`, `checkMemQ_refuted`   membership claims over a
                                    quotient domain, likewise
* `zeroTwoN`, `eqQ_examples`, `zeroTwoN_parity`   `0` on `zero` and `2` on successors agrees with
                                    `λ_. 0` at `Parity` over `Parity` after one split, which
                                    `checkEq` leaves `Open`; disagreeing with `λ_. 1` is refuted on
                                    `zero`; membership into `Nat` proved, into `Bool` refuted on `1`

Not proved here. At a quotient codomain the answers are shown related only
where both normal forms finish (`NFin`). Without that the relation is tree
equality, which a comparison of normal forms cannot show, so the version with
`NFin` is the one that holds for every proved claim. The normal forms must come
out equal up to the partner clause on `nf' (tok k)`; nothing else about the
normalizer is used (it is not checked to be idempotent or to map the base into
itself). So a respecting function whose second side stays an opaque token
answer is not proved: the non-recursive `n ↦ n + 2` (`λself. succ (succ ·)`) and
the identity into `Parity` stay `Open` (not refuted), since `nf' (tok (nf a))`
is not unfolded. The normalizer clause fires only for declared normalizers
(`SymMachine.normalizers`, parity), so at a quotient codomain with any other
normalizer, evaluating the normal form of an opaque token answer may get stuck
when it has to inspect that answer, and then the claim is not proved (a
normalizer that does not inspect its argument, such as a constant one, can
still give a proof). The base of a respect claim may be any code, but respect claims split
only bases with a split table (`Nat`, `Bool`, `Tree`), through `inSearch`; the
examples use `Nat` and `Bool`. A respect claim's step is a known tree; steps with
symbols (as `SymInduction.checkIndV` allows) are not covered. Respect proofs
make calls (the token, the normalizer), so they are partial correctness.
`sameAt` compares normal forms only when the normalizer's run makes no call,
needs no split and finishes within the fuel; otherwise the pair is rejected (and
the search splits the input). A rejection refutes only through the concrete
re-check: either an answer is a computed non-member of the code, or both normal
forms are computed and differ. Normalization running out of fuel cannot by
itself refute. `qSearch` splits only symbols of the input (it re-runs the
claim from the start), so a quotient symbol elsewhere in the state (a step's
hypothesis) is not split; `SymSearch.checkClaim` and `checkEq` still do not split
a quotient, and `qSearch` is not shown to agree with `inSearch` on other
domains. Termination of either search is not proved. The relation and the
respect claims are stated for `nf` as given.
-/
import TreeCalculus.SymInduction

namespace TreeCalculus
namespace Tree
namespace SymM
open Expr

/-! ## The relation at a code -/

/-- The relation at a code: tree equality, except at a quotient `quot b nf`,
where two trees are related when they are equal or `nf` gives them the same
normal form. -/
def Code.Rel : Code → Tree → Tree → Prop
  | .quot _ nf, x, y => x = y ∨ ∃ r k k', EvalDisp nf x r k ∧ EvalDisp nf y r k'
  | _, x, y => x = y

/-- The quotient of the naturals by parity. -/
def Parity : Code := .quot .nat parityT

/-- The normal form of a value, by a run that makes no call. -/
def nfRun (fuel : Nat) (nf : Tree) (v : Val) : Option Val :=
  match smRun fuel (.run (.known nf) v []) with
  | ⟨.live (.done w), _, []⟩ => some w
  | _ => none

theorem nfRun_sound {fuel : Nat} {nf : Tree} {v w : Val} (h : nfRun fuel nf v = some w) (σ φ) :
    ∃ k, EvalDisp nf (inst σ φ v) (inst σ φ w) k := by
  unfold nfRun at h
  split at h
  · rename_i w' k e
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨k, smRun_evalDisp_uniform e σ φ⟩
  · simp at h

/-- **Equality at a code** (our fix `same_at` of the confirmer's hole H1): the
same value, or, at a quotient, the same normal form, computed symbolically by
a run without calls. -/
def sameAt (fuel : Nat) : Code → Val → Val → Bool
  | .quot _ nf, a, b => a == b ||
    (match nfRun fuel nf a, nfRun fuel nf b with
     | some x, some y => x == y
     | _, _ => false)
  | _, a, b => a == b

theorem sameAt_sound {fuel : Nat} {c : Code} {a b : Val} (h : sameAt fuel c a b = true) (σ φ) :
    c.Rel (inst σ φ a) (inst σ φ b) := by
  cases c with
  | quot base nf =>
    simp only [sameAt, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact .inl rfl
    · right
      split at h
      · rename_i x y hx hy
        simp only [beq_iff_eq] at h
        subst h
        obtain ⟨k, hk⟩ := nfRun_sound hx σ φ
        obtain ⟨k', hk'⟩ := nfRun_sound hy σ φ
        exact ⟨_, k, k', hk, hk'⟩
      · simp at h
  | _ => simp only [sameAt, beq_iff_eq] at h; subst h; rfl

/-- The pair check: the value is a fork of two members of `c` related at `c`. -/
def pairAt (fuel : Nat) (c : Code) (v : Val) : Bool :=
  match view v with
  | some (.fork a b) => memV c a && memV c b && sameAt fuel c a b
  | _ => false

/-- A fork of two members of `c` related at `c`. -/
def PairRel (c : Code) (R : Tree) : Prop :=
  ∃ r1 r2, R = .fork r1 r2 ∧ c.Mem r1 ∧ c.Mem r2 ∧ c.Rel r1 r2

/-- **The pair check is stable**: what it accepts has only related instances,
at a quotient by normal forms. -/
theorem pairAt_stable (fuel : Nat) (c : Code) : Stable (pairAt fuel c) (PairRel c) := by
  intro v h σ φ hσ hA
  unfold pairAt at h
  split at h
  · rename_i a b hv
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨ha, hb⟩, hs⟩ := h
    have hn := view_nbs_fork hv
    refine ⟨inst σ φ a, inst σ φ b, view_fork hv, memV_sound hσ a c ha fun p hp => hA p (hn.1 p hp),
      memV_sound hσ b c hb fun p hp => hA p (hn.2 p hp), sameAt_sound hs σ φ⟩
  · simp at h

/-- `λx. △ (f x) (g x)`: `S (S (K △) f) g`. -/
def pairT (f g : Tree) : Tree := .fork (.stem (.fork (.stem (.fork .leaf .leaf)) f)) g

theorem pairT_eval {f g x r1 r2 : Tree} {k1 k2 : Nat} (h1 : EvalDisp f x r1 k1) (h2 : EvalDisp g x r2 k2) :
    ∃ k, EvalDisp (pairT f g) x (.fork r1 r2) k := by
  have hfirst : EvalDisp (.fork (.stem (.fork .leaf .leaf)) f) x (.stem r1) _ :=
    .s (.k .leaf x) (fun w h => by cases h) h1 (.leaf r1)
  exact ⟨_, .s hfirst (fun w h => by cases h) h2 (.stem r1 r2)⟩

/-- The start of an equality claim: `λx. △ (f x) (g x)` applied to the input. -/
def eqMk (f g : Tree) (inp : Val) : SMachine := .run (.known (pairT f g)) inp []

theorem eqMk_ok (f g : Tree) : MkOK (eqMk f g) (fun _ => True) where
  subst s alt inp _ _ _ σ φ := by simp [eqMk, substM, substV]
  keep _ _ _ _ _ _ _ := trivial
  syms inp s hs := by simp [eqMk, SMachine.syms, stSyms, hs]
  nbs inp h := by simp [eqMk, SMachine.nbs, SMachine.vals, stVals, Val.nbs, h]

/-- A sound test that two trees are not related at a code: different trees,
and at a quotient also different normal forms, both computed. If a normal form
does not finish within the fuel, nothing is concluded. -/
def notRelB (fuel : Nat) : Code → Tree → Tree → Bool
  | .quot _ nf, r1, r2 => r1 != r2 &&
    (match runDisp fuel nf r1, runDisp fuel nf r2 with
     | some (n1, _), some (n2, _) => n1 != n2
     | _, _ => false)
  | _, r1, r2 => r1 != r2

theorem notRelB_sound {fuel : Nat} {c : Code} {r1 r2 : Tree} (h : notRelB fuel c r1 r2 = true) :
    ¬ c.Rel r1 r2 := by
  cases c with
  | quot b nf =>
    simp only [notRelB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨hne, h⟩ := h
    split at h
    · rename_i n1 k1 n2 k2 e1 e2
      simp only [bne_iff_ne, ne_eq] at h
      rintro (e | ⟨r, k, k', h1, h2⟩)
      · exact hne e
      · obtain ⟨rfl, -⟩ := h1.det (runDisp_sound _ _ _ _ _ e1)
        obtain ⟨rfl, -⟩ := h2.det (runDisp_sound _ _ _ _ _ e2)
        exact h rfl
    · simp at h
  | _ => simpa [notRelB, Code.Rel] using h

/-- The concrete re-check of an equality claim on a ground input: both
functions finish, and an answer is not a member, or the two are not related
(`notRelB`). -/
def eqGref (fuel : Nat) (c : Code) (f g : Tree) (t : Tree) : Bool :=
  match runDisp fuel f t, runDisp fuel g t with
  | some (r1, _), some (r2, _) => c.notMemB r1 || c.notMemB r2 || notRelB fuel c r1 r2
  | _, _ => false

/-- **An equality claim at a code**: "`f` and `g` agree at `c` on every member
of `d`", searched as `λx. △ (f x) (g x)` with the pair check, by the search by
input (`inSearch`): a rejection is refuted only by a concrete re-check that
finishes (`eqGref`), never because a normal form ran out of fuel. -/
def checkEq (d c : Code) (f g : Tree) (fuel depth : Nat) : Verdict :=
  inSearch (eqMk f g) (fun _ v => pairAt fuel c v) (eqGref fuel c f g) d fuel depth (.sym d 0)

/-- **A proved equality claim holds**: on every member of `d` where both
finish, the answers are members of `c`, related at `c`. -/
theorem checkEq_sound {d c : Code} {f g : Tree} {fuel depth : Nat} {b : Bool}
    (h : checkEq d c f g fuel depth = .proved b) {x : Tree} (hx : d.Mem x) {r1 r2 : Tree} {k1 k2 : Nat}
    (h1 : EvalDisp f x r1 k1) (h2 : EvalDisp g x r2 k2) : c.Mem r1 ∧ c.Mem r2 ∧ c.Rel r1 r2 := by
  obtain ⟨k, hE⟩ := pairT_eval h1 h2
  have hN : mSettle (mAdvance (instM (claimFill d x) dispAns (eqMk f g (.sym d 0))) k) =
      .done (.fork r1 r2) := by
    rw [show eqMk f g (.sym d 0) = .run (.known (pairT f g)) (.sym d 0) [] from rfl, instM_claim]
    exact (evalDisp_iff_reach.1 hE).1
  have := inSearch_proved (eqMk_ok f g) (tok := (.arr d .tree, 0)) rfl rfl (P := fun _ R => PairRel c R)
    (fun _ v hv σ φ hσ _ _ hA _ => pairAt_stable fuel c v hv σ φ hσ hA)
    depth (.sym d 0) b trivial rfl h (claimFill d x) dispAns (typed_claimFill hx) rfl dispAns_truthful _ _ hN
  obtain ⟨r1', r2', e, m1, m2, hr⟩ := this
  simp only [Tree.fork.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨m1, m2, hr⟩

/-- **A refuted equality claim has a genuine counterexample**: a member of `d`
on which `f` and `g` finish with answers that are not both members of `c`
related at `c` (a computed non-member, or, at a quotient, two members whose
computed normal forms differ). -/
theorem checkEq_refuted {d c : Code} {f g : Tree} {fuel depth : Nat} {t : Tree}
    (h : checkEq d c f g fuel depth = .refuted t) :
    d.Mem t ∧ ∃ r1 r2 k1 k2, EvalDisp f t r1 k1 ∧ EvalDisp g t r2 k2 ∧
      ¬ (c.Mem r1 ∧ c.Mem r2 ∧ c.Rel r1 r2) := by
  obtain ⟨hm, hg⟩ := inSearch_refuted depth _ t h
  refine ⟨hm, ?_⟩
  unfold eqGref at hg
  split at hg
  · rename_i r1 k1 r2 k2 e1 e2
    refine ⟨r1, r2, k1, k2, runDisp_sound _ _ _ _ _ e1, runDisp_sound _ _ _ _ _ e2, ?_⟩
    rintro ⟨m1, m2, hr⟩
    simp only [Bool.or_eq_true] at hg
    rcases hg with (hg | hg) | hg
    · exact Code.notMemB_sound hg m1
    · exact Code.notMemB_sound hg m2
    · exact notRelB_sound hg hr
  · simp at hg

/-- **Equality at a quotient codomain compares normal forms** (the confirmer's
hole H1, fixed by `same_at`). `λ_. 0` and `λ_. 2` agree at `Parity` on every
natural: proved, without calls. Compared as trees they differ, and the check at
`Nat` rejects the pair; at `Parity` it accepts it. `λ_. 0` and `λ_. 1` do not
agree at `Parity`: refuted on `zero`, where the normal forms are `0` and `1`. -/
theorem eq_parity :
    checkEq .nat Parity (.fork .leaf .leaf) (.fork .leaf twoD) 200 2 = .proved true ∧
    pairAt 200 .nat (.known (.fork .leaf twoD)) = false ∧
    pairAt 200 Parity (.known (.fork .leaf twoD)) = true ∧
    checkEq .nat Parity (.fork .leaf .leaf) (.fork .leaf oneD) 200 2 = .refuted .leaf := by
  decide

/-- The triage `△ (△ △ (K 2)) △`: `0` on `△`, `2` on `△ △`. -/
def zeroTwo : Tree := .fork (.fork .leaf (.fork .leaf twoD)) .leaf

/-- **Running out of fuel in a normal form is not a refutation.** On `Bool`,
`zeroTwo` and `λ_. 0` agree at `Parity` (`2` and `0` have the normal form `0`).
At fuel 10 parity of `2` does not finish: the claim stays `Open` (before the
fix it was refuted on `△ △`); at fuel 200 it is proved. -/
theorem eq_parity_fuel :
    (checkEq .bool Parity zeroTwo (.fork .leaf .leaf) 10 2 matches .open_ _) = true ∧
    checkEq .bool Parity zeroTwo (.fork .leaf .leaf) 200 2 = .proved true := by
  decide

/-! ## Respect for a normalizer, by induction -/

/-- `λy. I (tok y)`: `S (K I) tok`, so that the token is called as the second
branch of an S step. -/
def respX (b : Code) : Val := .hfork (.known (.stem (.fork .leaf idL))) (tokV b)

/-- `λa. respX (nf a)`: `S (K respX) nf`. -/
def respB (nf : Tree) (b : Code) : Val := .hfork (.hstem (.hfork (.known .leaf) (respX b))) (.known nf)

/-- The start of a respect claim: `step tok a`, then `△` of it, then the S
tail computes `tok (nf a)`, and the two are paired. -/
def respMk (step nf : Tree) (b : Code) (inp : Val) : SMachine :=
  .run (.known step) (tokV b) [.to inp, .res (.known .leaf), .s (respB nf b) inp]

/-- The induction hypothesis' partner clause (the confirmer's `partner`):
`tok k` and `tok (nf k)`, with `k` a member of the base and a proper piece of
the input. -/
def ihPair (nf : Tree) (d : Code) (inp : Val) (a b : Val) : Bool :=
  match a, b with
  | .app (.sym (.arr d1 .tree) 0) k, .app (.sym (.arr d2 .tree) 0) (.app (.known nf') k') =>
    d1 == d && d2 == d && nf' == nf && k == k' && memV d k && subV k inp
  | _, _ => false

/-- Equality up to the partner clause, through stems and forks. -/
def relC (nf : Tree) (d : Code) (inp : Val) : Val → Val → Bool
  | .hstem a, .hstem b => relC nf d inp a b
  | .hfork a1 a2, .hfork b1 b2 => relC nf d inp a1 b1 && relC nf d inp a2 b2
  | a, b => a == b || ihPair nf d inp a b || ihPair nf d inp b a

/-- `tok x` with `x` the input itself: the claim's function on the input, which
is what the step computed. -/
def rootTok (d : Code) (inp : Val) : Val → Bool
  | .app (.sym (.arr d' .tree) 0) x => d' == d && x == inp
  | _ => false

/-- **The respect check**: the result is a pair `△ v1 v2` of the step's answer
on the input and `tok (nf a)`, with `v2` the function on the input itself, or
`v1` and `v2` equal up to the partner clause. -/
def respV (nf : Tree) (d : Code) (inp v : Val) : Bool :=
  match view v with
  | some (.fork v1 v2) => relC nf d inp v1 v2 || rootTok d inp v2
  | _ => false

/-- The claim at one input: wherever `F t`, `nf t` and `F (nf t)` finish, the
two answers agree. -/
def Resp (F nf t : Tree) : Prop :=
  ∀ r1 t' r2 k1 k2 k3, EvalDisp F t r1 k1 → EvalDisp nf t t' k2 → EvalDisp F t' r2 k3 → r1 = r2

/-- The induction hypothesis: the claim at every smaller member of the base. -/
def RIH (F nf : Tree) (b : Code) (n : Tree) : Prop := ∀ t, size t < size n → b.Mem t → Resp F nf t

theorem ihPair_sound {nf : Tree} {d : Code} {inp a b : Val} (h : ihPair nf d inp a b = true)
    {σ φ} (hσ : Typed σ) (hih : RIH (σ (.arr d .tree) 0) nf d (inst σ φ inp))
    (ha : AnsweredV σ φ a) (hb : AnsweredV σ φ b) : inst σ φ a = inst σ φ b := by
  unfold ihPair at h
  split at h
  · rename_i d1 k d2 nf' k'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hk⟩, hsub⟩ := h
    have hka : AnsweredV σ φ k := fun p hp => ha p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
    have e1 := ha _ (List.mem_cons_self ..)
    have e2 := hb _ (List.mem_cons_self ..)
    have e3 := hb (.known nf', k) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    simp only [AnsP, inst] at e1 e2 e3
    exact hih _ (subV_size hsub) (memV_sound hσ k _ hk hka) _ _ _ _ _ _ e1 e3 e2
  · simp at h

theorem relC_base {nf : Tree} {d : Code} {inp : Val} {σ φ} (hσ : Typed σ)
    (hih : RIH (σ (.arr d .tree) 0) nf d (inst σ φ inp)) {a b : Val}
    (h : (a == b || ihPair nf d inp a b || ihPair nf d inp b a) = true)
    (ha : AnsweredV σ φ a) (hb : AnsweredV σ φ b) : inst σ φ a = inst σ φ b := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | h) | h
  · rfl
  · exact ihPair_sound h hσ hih ha hb
  · exact (ihPair_sound h hσ hih hb ha).symm

theorem relC_sound {nf : Tree} {d : Code} {inp : Val} {σ φ} (hσ : Typed σ)
    (hih : RIH (σ (.arr d .tree) 0) nf d (inst σ φ inp)) (a : Val) :
    ∀ (b : Val), relC nf d inp a b = true → AnsweredV σ φ a → AnsweredV σ φ b →
      inst σ φ a = inst σ φ b := by
  induction a with
  | hstem a iha =>
    intro b h ha hb
    cases b with
    | hstem b =>
      simp only [relC] at h
      simp only [inst]
      rw [iha b h (fun p hp => ha p hp) (fun p hp => hb p hp)]
    | _ => exact relC_base hσ hih (by simpa [relC] using h) ha hb
  | hfork a1 a2 ih1 ih2 =>
    intro b h ha hb
    cases b with
    | hfork b1 b2 =>
      simp only [relC, Bool.and_eq_true] at h
      simp only [inst]
      rw [ih1 b1 h.1 (fun p hp => ha p (List.mem_append_left _ hp))
          (fun p hp => hb p (List.mem_append_left _ hp)),
        ih2 b2 h.2 (fun p hp => ha p (List.mem_append_right _ hp))
          (fun p hp => hb p (List.mem_append_right _ hp))]
    | _ => exact relC_base hσ hih (by simpa [relC] using h) ha hb
  | known t =>
    intro b h ha hb
    exact relC_base hσ hih (by cases b <;> simpa [relC] using h) ha hb
  | sym c n =>
    intro b h ha hb
    exact relC_base hσ hih (by cases b <;> simpa [relC] using h) ha hb
  | app f x _ _ =>
    intro b h ha hb
    exact relC_base hσ hih (by cases b <;> simpa [relC] using h) ha hb
  | nk f _ =>
    intro b h ha hb
    exact relC_base hσ hih (by cases b <;> simpa [relC] using h) ha hb

/-! ### The concrete run of a respect claim -/

/-- `B n` runs `nf n` and then `F` on its answer, through `I`. -/
theorem respB_back {nf X F n r2 : Tree} {k : Nat} (hX : isKLit X = false)
    (hXe : X = .fork (.stem (.fork .leaf idL)) F)
    (h : EvalDisp (.fork (.stem (.fork .leaf X)) nf) n r2 k) :
    ∃ n' r2' k2 k3, EvalDisp nf n n' k2 ∧ EvalDisp F n' r2' k3 ∧ r2' = r2 := by
  cases h with
  | sk h1 => cases h1; simp [isKLit] at hX
  | s h1 _ h2 h3 =>
    cases h1
    subst hXe
    cases h3 with
    | sk h4 => cases h4
    | s h4 _ h5 h6 =>
      cases h4
      exact ⟨_, _, _, _, h2, h5, (h6.det (idL_eval _)).1.symm⟩

theorem respB_eval {nf F n n' r2 : Tree} {k2 k3 : Nat} (h2 : EvalDisp nf n n' k2)
    (h3 : EvalDisp F n' r2 k3) :
    ∃ k, EvalDisp (.fork (.stem (.fork .leaf (.fork (.stem (.fork .leaf idL)) F))) nf) n r2 k :=
  ⟨_, .s (.k _ n) (fun w h => by cases h) h2 (.s (.k idL n') (fun w h => by cases h) h3 (idL_eval r2))⟩

/-- The concrete respect run, backwards: where it finishes, it computed
`step F` to some `G`, `G n` and `B n`, and paired the two answers. -/
theorem resp_back {S F B n R : Tree} {N : Nat} (hB : isKLit B = false)
    (h : mSettle (mAdvance (.run S F [.to n, .res .leaf, .s B n]) N) = .done R) :
    ∃ G r1 r2 k1 k2 k3, EvalDisp S F G k1 ∧ EvalDisp G n r1 k2 ∧ EvalDisp B n r2 k3 ∧
      R = .fork r1 r2 := by
  obtain ⟨G, k1, h1, _, h'⟩ := reach_back N S F _ R h
  obtain ⟨r1, k2, h2, _, h''⟩ := reach_back _ G n _ R h'
  obtain ⟨r1', k, hl, _, h3⟩ := reach_back _ .leaf r1 _ R h''
  cases hl
  rw [show mDeliver (.stem r1) [.s B n] = .run B n [.res (.stem r1)] from
    deliver_s_bnk rfl hB n []] at h3
  obtain ⟨r2, k3, hb, _, h4⟩ := reach_back _ B n _ R h3
  obtain ⟨r', k', hs, _, h5⟩ := reach_back _ (.stem r1) r2 [] R h4
  cases hs
  simp only [mDeliver, mAdvance_done, mSettle_done, Machine.done.injEq] at h5
  exact ⟨G, r1, r2, k1, k2, k3, h1, h2, hb, h5.symm⟩

/-- The concrete respect run, forwards. -/
theorem resp_reach {S F B n G r1 r2 : Tree} {k1 k2 k3 : Nat} (hB : isKLit B = false)
    (h1 : EvalDisp S F G k1) (h2 : EvalDisp G n r1 k2) (h3 : EvalDisp B n r2 k3) :
    mSettle (mAdvance (.run S F [.to n, .res .leaf, .s B n]) (k1 + k2 + k3)) = .done (.fork r1 r2) := by
  have a1 := (h1.reach [.to n, .res .leaf, .s B n]).trans (h2.reach [.res .leaf, .s B n])
  have a2 : MReach (mDeliver r1 [.res .leaf, .s B n]) 0 (.run B n [.res (.stem r1)]) :=
    .of_settle (by
      show mSettle (.run .leaf r1 [.s B n]) = _
      rw [mSettle_leaf, deliver_s_bnk rfl hB n []])
  have a3 := h3.reach [.res (.stem r1)]
  have a4 : MReach (mDeliver r2 [.res (.stem r1)]) 0 (.done (.fork r1 r2)) :=
    .of_settle (by show mSettle (.run (.stem r1) r2 []) = _; rw [mSettle_stem]; rfl)
  have := ((a1.trans a2).trans a3).trans a4
  rw [show k1 + k2 + 0 + k3 + 0 = k1 + k2 + k3 by omega] at this
  exact this.1

/-! ### The search and its soundness -/

theorem inst_substV_fresh {σ φ} {s : SymId} {alt v : Val} (h : s ∉ v.syms) :
    inst σ φ (substV s alt v) = inst σ φ v := by
  rw [inst_subst]
  refine inst_congr v fun s' hs' => ?_
  have : (s'.1, s'.2) ≠ s := fun e => h (by rw [← e]; exact hs')
  exact upd_other this

theorem respMk_ok (step nf : Tree) (b : Code) : MkOK (respMk step nf b) (fun _ => True) where
  subst s alt inp _ hs _ σ φ := by
    have hne : (Code.arr b .tree, 0) ≠ s := by
      intro e; rw [← e] at hs; simp [Code.splits] at hs
    have hB : inst σ φ (substV s alt (respB nf b)) = inst σ φ (respB nf b) :=
      inst_substV_fresh (by simp [respB, respX, tokV, Val.syms]; exact fun e => hne e.symm)
    simp [respMk, substM, instM, tokV, substV, substF, instSt, instF, hne, hB]
  keep _ _ _ _ _ _ _ := trivial
  syms inp s hs := by simp [respMk, SMachine.syms, stSyms, SFrame.syms, hs]
  nbs inp h := by
    simp [respMk, respB, respX, tokV, SMachine.nbs, SMachine.vals, stVals, SFrame.vals, Val.nbs, h]

/-- The concrete re-check of a respect claim on a ground input: `F t`, `nf t`
and `F (nf t)` finish and the two answers differ. -/
def respGref (F nf : Tree) (fuel : Nat) (t : Tree) : Bool :=
  match runDisp fuel F t, runDisp fuel nf t with
  | some (r1, _), some (t', _) =>
    match runDisp fuel F t' with
    | some (r2, _) => r1 != r2
    | none => false
  | _, _ => false

/-- **A respect claim** at the quotient `quot b nf`: "the fixed point of `step`
respects `nf`: `F a = F (nf a)` for every member `a` of the base `b`", by
induction on `a`. The input symbol has the base's code: the search splits the
base, not `Nat` whatever the base (the confirmer's hole H6). The codomain's
relation is tree equality. -/
def checkResp (b : Code) (nf step F : Tree) (fuel depth : Nat) : Verdict :=
  inSearch (respMk step nf b) (respV nf b) (respGref F nf fuel) b fuel depth (.sym b 0)

/-- The respect claim for a quotient code: its base and its normalizer. -/
def checkRespQ (q : Code) (step F : Tree) (fuel depth : Nat) : Verdict :=
  match q with
  | .quot b nf => checkResp b nf step F fuel depth
  | _ => .open_ (.opaque (.known .leaf))

/-- **A proved respect claim holds, by well-founded induction on the input.**
For every function `F'` that unfolds `step` and every member `n` of the base:
wherever disp's evaluator finishes `F' n`, `nf n` and `F' (nf n)`, the two
answers are equal. -/
theorem checkResp_sound {b : Code} {nf step F : Tree} {fuel depth : Nat} {bb : Bool}
    (h : checkResp b nf step F fuel depth = .proved bb) {F' : Tree} (hF : Unfolds step F') :
    ∀ n, b.Mem n → Resp F' nf n := by
  intro n
  induction hs : size n using Nat.strongRecOn generalizing n with
  | _ s ih =>
    intro hn r1 n' r2 k1 k2 k3 h1 h2 h3
    obtain ⟨G, j1, j2, hg1, hg2⟩ := hF n r1 k1 h1
    let Bt : Tree := .fork (.stem (.fork .leaf (.fork (.stem (.fork .leaf idL)) F'))) nf
    obtain ⟨j3, hb⟩ := respB_eval (F := F') h2 h3
    let σ := upd (upd (fun c _ => c.dflt) (b, 0) n) (tokS b) F'
    have hσ : Typed σ := typed_upd (typed_upd (fun c _ => Code.mem_dflt c) hn) (fun _ _ _ _ _ => trivial)
    have hσF : σ (tokS b).1 (tokS b).2 = F' := upd_same _ _ _
    have hne : (b, 0) ≠ tokS b := fun e => code_arr_ne b (congrArg Prod.fst e).symm
    have hσn : σ b 0 = n := by
      show upd (upd (fun c _ => c.dflt) (b, 0) n) (tokS b) F' b 0 = n
      rw [upd_other hne]; exact upd_same _ _ _
    have hinst : ∀ inp φ, instM σ φ (respMk step nf b inp) =
        .run step F' [.to (inst σ φ inp), .res .leaf,
          .s (.fork (.stem (.fork .leaf (.fork (.stem (.fork .leaf idL)) F'))) nf) (inst σ φ inp)] := by
      intro inp φ
      simp only [respMk, respB, respX, instM, inst, instSt, List.map, instF, tokV]
      rw [show σ (.arr b .tree) 0 = F' from hσF]
    have hN0 := resp_reach (B := Bt) rfl hg1 hg2 hb
    have hN : mSettle (mAdvance (instM σ dispAns (respMk step nf b (.sym b 0))) (j1 + j2 + j3)) =
        .done (.fork r1 r2) := by
      rw [hinst]; simp only [inst, hσn]; exact hN0
    have := inSearch_proved (respMk_ok step nf b) (tok := tokS b) rfl rfl (F := F')
      (P := fun n R => RIH F' nf b n → ∀ r1 r2, R = .fork r1 r2 → r1 = r2)
      (fun inp v hv σ φ hσ hFt hT hA ⟨N, hN⟩ hih r1 r2 hR => by
        have hσF' : σ (.arr b .tree) 0 = F' := hFt
        have hi : instM σ φ (respMk step nf b inp) =
            .run step F' [.to (inst σ φ inp), .res .leaf,
              .s (.fork (.stem (.fork .leaf (.fork (.stem (.fork .leaf idL)) F'))) nf) (inst σ φ inp)] := by
          simp only [respMk, respB, respX, instM, inst, instSt, List.map, instF, tokV, hσF']
        rw [hi] at hN
        obtain ⟨G, r1', r2', _, _, _, hG1, hG2, hB2, hR'⟩ := resp_back rfl hN
        unfold respV at hv
        split at hv
        · rename_i v1 v2 hview
          have hn := view_nbs_fork hview
          have hA1 : AnsweredV σ φ v1 := fun p hp => hA p (hn.1 p hp)
          have hA2 : AnsweredV σ φ v2 := fun p hp => hA p (hn.2 p hp)
          rw [view_fork hview] at hR hR'
          simp only [Tree.fork.injEq] at hR hR'
          obtain ⟨rfl, rfl⟩ := hR
          simp only [Bool.or_eq_true] at hv
          rcases hv with hv | hv
          · rw [← hσF'] at hih; exact relC_sound hσ hih v1 v2 hv hA1 hA2
          · -- the function on the input itself: what the step computed
            unfold rootTok at hv
            split at hv
            · rename_i d' x
              simp only [Bool.and_eq_true, beq_iff_eq] at hv
              obtain ⟨rfl, rfl⟩ := hv
              have e := hA2 _ (List.mem_cons_self ..)
              simp only [AnsP, inst, hσF'] at e
              obtain ⟨G', _, _, hG1', hG2'⟩ := hF _ _ _ e
              obtain ⟨rfl, _⟩ := hG1.det hG1'
              rw [hR'.1]
              simp only [inst, hσF']
              exact (hG2.det hG2').1
            · simp at hv
        · simp at hv)
      depth (.sym b 0) bb trivial rfl h σ dispAns hσ hσF dispAns_truthful _ _ hN
    simp only [inst, hσn] at this
    exact this (fun t ht ht' => ih (size t) (hs ▸ ht) t rfl ht') r1 r2 rfl

/-- **A refuted respect claim has a genuine counterexample**: a member `t` of
the base on which `F t` and `F (nf t)` finish with different answers. -/
theorem checkResp_refuted {b : Code} {nf step F : Tree} {fuel depth : Nat} {t : Tree}
    (h : checkResp b nf step F fuel depth = .refuted t) :
    b.Mem t ∧ ∃ r1 t' r2 k1 k2 k3, EvalDisp F t r1 k1 ∧ EvalDisp nf t t' k2 ∧
      EvalDisp F t' r2 k3 ∧ r1 ≠ r2 := by
  obtain ⟨hm, hg⟩ := inSearch_refuted depth _ t h
  refine ⟨hm, ?_⟩
  unfold respGref at hg
  split at hg
  · rename_i r1 k1 t' k2 e1 e2
    split at hg
    · rename_i r2 k3 e3
      exact ⟨r1, t', r2, k1, k2, k3, runDisp_sound _ _ _ _ _ e1, runDisp_sound _ _ _ _ _ e2,
        runDisp_sound _ _ _ _ _ e3, by simpa using hg⟩
    · simp at hg
  · simp at hg

/-! ## Respect at a quotient codomain

At a codomain `quot b' nf'` the two answers `F a` and `F (nf a)` need only be
related: the claim compares their normal forms. The claim's machine computes
them (`respMkQ`), so the normalizer runs inside the claim, and on a token answer
`tok k` (a neutral) the normalizer clause leaves the neutral `nf' (tok k)`.
The induction hypothesis is the claim at smaller members, so the partner clause
(`ihPairQ`) relates `nf' (tok k)` and `nf' (tok (nf k))`, two normal forms,
and never `tok k` and `tok (nf k)` themselves, which are only related. -/

/-- `λy. nf' (tok y)`: `S (K nf') tok`, the token called as the second branch
of an S step and the normalizer applied to its answer. -/
def respXQ (nf' : Tree) (b : Code) : Val := .hfork (.known (.stem (.fork .leaf nf'))) (tokV b)

/-- `λa. respXQ (nf a)`: `S (K respXQ) nf`. -/
def respBQ (nf nf' : Tree) (b : Code) : Val := .hfork (.hstem (.hfork (.known .leaf) (respXQ nf' b))) (.known nf)

/-- The start of a respect claim at a codomain `quot b' nf'`: `step tok a`,
then `nf'` of it, then `△` of that, then the S tail computes `nf' (tok (nf a))`,
and the two normal forms are paired. -/
def respMkQ (step nf nf' : Tree) (b : Code) (inp : Val) : SMachine :=
  .run (.known step) (tokV b) [.to inp, .res (.known nf'), .res (.known .leaf), .s (respBQ nf nf' b) inp]

/-- The partner clause at a quotient codomain: `nf' (tok k)` against
`nf' (tok (nf k))`, with `k` a member of the base and a proper piece of the
input. -/
def ihPairQ (nf nf' : Tree) (d : Code) (inp : Val) (a b : Val) : Bool :=
  match a, b with
  | .app (.known n1) (.app (.sym (.arr d1 .tree) 0) k),
    .app (.known n2) (.app (.sym (.arr d2 .tree) 0) (.app (.known n3) k')) =>
    n1 == nf' && n2 == nf' && n3 == nf && d1 == d && d2 == d && k == k' && memV d k && subV k inp
  | _, _ => false

/-- Equality of normal forms up to the partner clause, through stems and
forks. -/
def relQ (nf nf' : Tree) (d : Code) (inp : Val) : Val → Val → Bool
  | .hstem a, .hstem b => relQ nf nf' d inp a b
  | .hfork a1 a2, .hfork b1 b2 => relQ nf nf' d inp a1 b1 && relQ nf nf' d inp a2 b2
  | a, b => a == b || ihPairQ nf nf' d inp a b || ihPairQ nf nf' d inp b a

/-- `nf' (tok x)` with `x` the input itself: the normal form of the claim's
function on the input, which is what the first side computed. -/
def rootTokQ (nf' : Tree) (d : Code) (inp : Val) : Val → Bool
  | .app (.known n1) (.app (.sym (.arr d' .tree) 0) x) => n1 == nf' && d' == d && x == inp
  | _ => false

/-- **The respect check at a quotient codomain**: the result is a pair
`△ v1 v2` of the normal forms of the step's answer on the input and of
`tok (nf a)`, with `v2` the normal form of the function on the input itself,
or `v1` and `v2` equal up to the partner clause. -/
def respVQ (nf nf' : Tree) (d : Code) (inp v : Val) : Bool :=
  match view v with
  | some (.fork v1 v2) => relQ nf nf' d inp v1 v2 || rootTokQ nf' d inp v2
  | _ => false

/-- The claim at one input, at a codomain with normalizer `nf'`: wherever
`F t`, `nf t`, `F (nf t)` and the normal forms of the two answers finish, the
normal forms are equal. -/
def RespNF (F nf nf' t : Tree) : Prop :=
  ∀ r1 t' r2 m1 m2 k1 k2 k3 k4 k5, EvalDisp F t r1 k1 → EvalDisp nf t t' k2 → EvalDisp F t' r2 k3 →
    EvalDisp nf' r1 m1 k4 → EvalDisp nf' r2 m2 k5 → m1 = m2

/-- The induction hypothesis at a quotient codomain: the claim at every
smaller member of the base. -/
def RIHNF (F nf nf' : Tree) (b : Code) (n : Tree) : Prop :=
  ∀ t, size t < size n → b.Mem t → RespNF F nf nf' t

theorem ihPairQ_sound {nf nf' : Tree} {d : Code} {inp a b : Val} (h : ihPairQ nf nf' d inp a b = true)
    {σ φ} (hσ : Typed σ) (hih : RIHNF (σ (.arr d .tree) 0) nf nf' d (inst σ φ inp))
    (ha : AnsweredV σ φ a) (hb : AnsweredV σ φ b) : inst σ φ a = inst σ φ b := by
  unfold ihPairQ at h
  split at h
  · rename_i n1 d1 k n2 d2 n3 k'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, hk⟩, hsub⟩ := h
    subst n1 n2 n3 d1 d2 k'
    have hka : AnsweredV σ φ k := fun p hp =>
      ha p (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ hp))))
    have ea1 := ha _ (List.mem_cons_self ..)
    have ea2 := ha (.sym (.arr d .tree) 0, k)
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    have eb1 := hb _ (List.mem_cons_self ..)
    have eb2 := hb (.sym (.arr d .tree) 0, .app (.known nf) k)
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    have eb3 := hb (.known nf, k)
      (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))))
    simp only [AnsP, inst] at ea1 ea2 eb1 eb2 eb3
    simp only [inst]
    exact hih _ (subV_size hsub) (memV_sound hσ k _ hk hka) _ _ _ _ _ _ _ _ _ _ ea2 eb3 eb2 ea1 eb1
  · simp at h

theorem relQ_base {nf nf' : Tree} {d : Code} {inp : Val} {σ φ} (hσ : Typed σ)
    (hih : RIHNF (σ (.arr d .tree) 0) nf nf' d (inst σ φ inp)) {a b : Val}
    (h : (a == b || ihPairQ nf nf' d inp a b || ihPairQ nf nf' d inp b a) = true)
    (ha : AnsweredV σ φ a) (hb : AnsweredV σ φ b) : inst σ φ a = inst σ φ b := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | h) | h
  · rfl
  · exact ihPairQ_sound h hσ hih ha hb
  · exact (ihPairQ_sound h hσ hih hb ha).symm

theorem relQ_sound {nf nf' : Tree} {d : Code} {inp : Val} {σ φ} (hσ : Typed σ)
    (hih : RIHNF (σ (.arr d .tree) 0) nf nf' d (inst σ φ inp)) (a : Val) :
    ∀ (b : Val), relQ nf nf' d inp a b = true → AnsweredV σ φ a → AnsweredV σ φ b →
      inst σ φ a = inst σ φ b := by
  induction a with
  | hstem a iha =>
    intro b h ha hb
    cases b with
    | hstem b =>
      simp only [relQ] at h
      simp only [inst]
      rw [iha b h (fun p hp => ha p hp) (fun p hp => hb p hp)]
    | _ => exact relQ_base hσ hih (by simpa [relQ] using h) ha hb
  | hfork a1 a2 ih1 ih2 =>
    intro b h ha hb
    cases b with
    | hfork b1 b2 =>
      simp only [relQ, Bool.and_eq_true] at h
      simp only [inst]
      rw [ih1 b1 h.1 (fun p hp => ha p (List.mem_append_left _ hp))
          (fun p hp => hb p (List.mem_append_left _ hp)),
        ih2 b2 h.2 (fun p hp => ha p (List.mem_append_right _ hp))
          (fun p hp => hb p (List.mem_append_right _ hp))]
    | _ => exact relQ_base hσ hih (by simpa [relQ] using h) ha hb
  | known t =>
    intro b h ha hb
    exact relQ_base hσ hih (by cases b <;> simpa [relQ] using h) ha hb
  | sym c n =>
    intro b h ha hb
    exact relQ_base hσ hih (by cases b <;> simpa [relQ] using h) ha hb
  | app f x _ _ =>
    intro b h ha hb
    exact relQ_base hσ hih (by cases b <;> simpa [relQ] using h) ha hb
  | nk f _ =>
    intro b h ha hb
    exact relQ_base hσ hih (by cases b <;> simpa [relQ] using h) ha hb

/-! ### The concrete run of a respect claim at a quotient codomain -/

/-- `respBQ`'s instance on `n` runs `nf n`, then `F` on its answer, then `nf'`
on that (whether or not `nf'` is written `△ △ w`). -/
theorem respBQ_eval {nf nf' F n n' r2 m2 : Tree} {k2 k3 k4 : Nat} (h2 : EvalDisp nf n n' k2)
    (h3 : EvalDisp F n' r2 k3) (h4 : EvalDisp nf' r2 m2 k4) :
    ∃ k, EvalDisp (.fork (.stem (.fork .leaf (.fork (.stem (.fork .leaf nf')) F))) nf) n m2 k := by
  have hX : ∃ k, EvalDisp (.fork (.stem (.fork .leaf nf')) F) n' m2 k := by
    rcases isKLit_cases nf' with hk | ⟨w, rfl⟩
    · exact ⟨_, .s (.k nf' n') (fun w e => by rw [e] at hk; simp [isKLit] at hk) h3 h4⟩
    · cases h4
      exact ⟨_, .sk (.k _ n')⟩
  obtain ⟨k, hX⟩ := hX
  exact ⟨_, .s (.k _ n) (fun w h => by cases h) h2 hX⟩

/-- The concrete respect run at a quotient codomain, backwards: where it
finishes, it computed `step F` to some `G`, `G n`, and `nf'` of that, and
paired that normal form with a second answer. -/
theorem respQ_back {S F N' B n R : Tree} {N : Nat} (hB : isKLit B = false)
    (h : mSettle (mAdvance (.run S F [.to n, .res N', .res .leaf, .s B n]) N) = .done R) :
    ∃ G r1 m1 r2 k1 k2 k3, EvalDisp S F G k1 ∧ EvalDisp G n r1 k2 ∧ EvalDisp N' r1 m1 k3 ∧
      R = .fork m1 r2 := by
  obtain ⟨G, k1, h1, _, h'⟩ := reach_back N S F _ R h
  obtain ⟨r1, k2, h2, _, h''⟩ := reach_back _ G n _ R h'
  obtain ⟨m1, k3, h3, _, h'''⟩ := reach_back _ N' r1 _ R h''
  obtain ⟨m1', k, hl, _, h4⟩ := reach_back _ .leaf m1 _ R h'''
  cases hl
  rw [show mDeliver (.stem m1) [.s B n] = .run B n [.res (.stem m1)] from
    deliver_s_bnk rfl hB n []] at h4
  obtain ⟨r2, k4, _, _, h5⟩ := reach_back _ B n _ R h4
  obtain ⟨r', k', hs, _, h6⟩ := reach_back _ (.stem m1) r2 [] R h5
  cases hs
  simp only [mDeliver, mAdvance_done, mSettle_done, Machine.done.injEq] at h6
  exact ⟨G, r1, m1, r2, k1, k2, k3, h1, h2, h3, h6.symm⟩

/-- The concrete respect run at a quotient codomain, forwards. -/
theorem respQ_reach {S F N' B n G r1 m1 r2 : Tree} {k1 k2 k3 k4 : Nat} (hB : isKLit B = false)
    (h1 : EvalDisp S F G k1) (h2 : EvalDisp G n r1 k2) (h3 : EvalDisp N' r1 m1 k3)
    (h4 : EvalDisp B n r2 k4) :
    mSettle (mAdvance (.run S F [.to n, .res N', .res .leaf, .s B n]) (k1 + k2 + k3 + k4)) =
      .done (.fork m1 r2) := by
  have a1 := ((h1.reach [.to n, .res N', .res .leaf, .s B n]).trans
    (h2.reach [.res N', .res .leaf, .s B n])).trans (h3.reach [.res .leaf, .s B n])
  have a2 : MReach (mDeliver m1 [.res .leaf, .s B n]) 0 (.run B n [.res (.stem m1)]) :=
    .of_settle (by
      show mSettle (.run .leaf m1 [.s B n]) = _
      rw [mSettle_leaf, deliver_s_bnk rfl hB n []])
  have a3 := h4.reach [.res (.stem m1)]
  have a4 : MReach (mDeliver r2 [.res (.stem m1)]) 0 (.done (.fork m1 r2)) :=
    .of_settle (by show mSettle (.run (.stem m1) r2 []) = _; rw [mSettle_stem]; rfl)
  have := ((a1.trans a2).trans a3).trans a4
  rw [show k1 + k2 + k3 + 0 + k4 + 0 = k1 + k2 + k3 + k4 by omega] at this
  exact this.1

theorem respMkQ_ok (step nf nf' : Tree) (b : Code) : MkOK (respMkQ step nf nf' b) (fun _ => True) where
  subst s alt inp _ hs _ σ φ := by
    have hne : (Code.arr b .tree, 0) ≠ s := by
      intro e; rw [← e] at hs; simp [Code.splits] at hs
    have hB : inst σ φ (substV s alt (respBQ nf nf' b)) = inst σ φ (respBQ nf nf' b) :=
      inst_substV_fresh (by simp [respBQ, respXQ, tokV, Val.syms]; exact fun e => hne e.symm)
    simp [respMkQ, substM, instM, tokV, substV, substF, instSt, instF, hne, hB]
  keep _ _ _ _ _ _ _ := trivial
  syms inp s hs := by simp [respMkQ, SMachine.syms, stSyms, SFrame.syms, hs]
  nbs inp h := by
    simp [respMkQ, respBQ, respXQ, tokV, SMachine.nbs, SMachine.vals, stVals, SFrame.vals, Val.nbs, h]

/-- The concrete re-check of a respect claim at a codomain `c'` on a ground
input: `F t`, `nf t` and `F (nf t)` finish and the two answers are not related
at `c'` (`notRelB`: at a quotient, both normal forms computed and different). -/
def respGrefQ (F nf : Tree) (c' : Code) (fuel : Nat) (t : Tree) : Bool :=
  match runDisp fuel F t, runDisp fuel nf t with
  | some (r1, _), some (t', _) =>
    match runDisp fuel F t' with
    | some (r2, _) => notRelB fuel c' r1 r2
    | none => false
  | _, _ => false

/-- **A respect claim at a codomain** `c'`: "the fixed point of `step` maps
related inputs (`a` and `nf a`, for `a` in the base `b`) to answers related at
`c'`". At a quotient codomain `quot b' nf'` the claim compares normal forms
(`respMkQ`, `respVQ`); at any other codomain it is `checkResp`. -/
def checkRespAt (b : Code) (nf : Tree) (c' : Code) (step F : Tree) (fuel depth : Nat) : Verdict :=
  match c' with
  | .quot b' nf' =>
    inSearch (respMkQ step nf nf' b) (respVQ nf nf' b) (respGrefQ F nf (.quot b' nf') fuel) b fuel depth
      (.sym b 0)
  | _ => checkResp b nf step F fuel depth

/-- **A proved respect claim at a quotient codomain holds, by well-founded
induction over the base.** For every function `F'` that unfolds `step` and every
member `n` of the base: wherever `F' n`, `nf n`, `F' (nf n)` and the normal forms
`nf'` of the two answers finish, the normal forms are equal. -/
theorem checkRespAt_nf {b b' : Code} {nf nf' step F : Tree} {fuel depth : Nat} {bb : Bool}
    (h : checkRespAt b nf (.quot b' nf') step F fuel depth = .proved bb) {F' : Tree}
    (hF : Unfolds step F') : ∀ n, b.Mem n → RespNF F' nf nf' n := by
  intro n
  induction hs : size n using Nat.strongRecOn generalizing n with
  | _ s ih =>
    intro hn r1 n' r2 m1 m2 k1 k2 k3 k4 k5 h1 h2 h3 h4 h5
    obtain ⟨G, j1, j2, hg1, hg2⟩ := hF n r1 k1 h1
    let Bt : Tree := .fork (.stem (.fork .leaf (.fork (.stem (.fork .leaf nf')) F'))) nf
    obtain ⟨j3, hb⟩ := respBQ_eval (F := F') h2 h3 h5
    let σ := upd (upd (fun c _ => c.dflt) (b, 0) n) (tokS b) F'
    have hσ : Typed σ := typed_upd (typed_upd (fun c _ => Code.mem_dflt c) hn) (fun _ _ _ _ _ => trivial)
    have hσF : σ (tokS b).1 (tokS b).2 = F' := upd_same _ _ _
    have hne : (b, 0) ≠ tokS b := fun e => code_arr_ne b (congrArg Prod.fst e).symm
    have hσn : σ b 0 = n := by
      show upd (upd (fun c _ => c.dflt) (b, 0) n) (tokS b) F' b 0 = n
      rw [upd_other hne]; exact upd_same _ _ _
    have hinst : ∀ inp φ, instM σ φ (respMkQ step nf nf' b inp) =
        .run step F' [.to (inst σ φ inp), .res nf', .res .leaf, .s Bt (inst σ φ inp)] := by
      intro inp φ
      simp only [respMkQ, respBQ, respXQ, instM, inst, instSt, List.map, instF, tokV]
      rw [show σ (.arr b .tree) 0 = F' from hσF]
    have hN0 := respQ_reach (B := Bt) rfl hg1 hg2 h4 hb
    have hN : mSettle (mAdvance (instM σ dispAns (respMkQ step nf nf' b (.sym b 0))) (j1 + j2 + k4 + j3)) =
        .done (.fork m1 m2) := by
      rw [hinst]; simp only [inst, hσn]; exact hN0
    have := inSearch_proved (respMkQ_ok step nf nf' b) (tok := tokS b) rfl rfl (F := F')
      (P := fun n R => RIHNF F' nf nf' b n → ∀ m1 m2, R = .fork m1 m2 → m1 = m2)
      (fun inp v hv σ φ hσ hFt hT hA ⟨N, hN⟩ hih m1 m2 hR => by
        have hσF' : σ (.arr b .tree) 0 = F' := hFt
        have hi : instM σ φ (respMkQ step nf nf' b inp) =
            .run step F' [.to (inst σ φ inp), .res nf', .res .leaf,
              .s (.fork (.stem (.fork .leaf (.fork (.stem (.fork .leaf nf')) F'))) nf) (inst σ φ inp)] := by
          simp only [respMkQ, respBQ, respXQ, instM, inst, instSt, List.map, instF, tokV, hσF']
        rw [hi] at hN
        obtain ⟨G, r1', m1', r2', _, _, _, hG1, hG2, hG3, hR'⟩ := respQ_back rfl hN
        unfold respVQ at hv
        split at hv
        · rename_i v1 v2 hview
          have hn := view_nbs_fork hview
          have hA1 : AnsweredV σ φ v1 := fun p hp => hA p (hn.1 p hp)
          have hA2 : AnsweredV σ φ v2 := fun p hp => hA p (hn.2 p hp)
          rw [view_fork hview] at hR hR'
          simp only [Tree.fork.injEq] at hR hR'
          obtain ⟨rfl, rfl⟩ := hR
          simp only [Bool.or_eq_true] at hv
          rcases hv with hv | hv
          · rw [← hσF'] at hih; exact relQ_sound hσ hih v1 v2 hv hA1 hA2
          · -- the normal form of the function on the input itself
            unfold rootTokQ at hv
            split at hv
            · rename_i n1 d' x
              simp only [Bool.and_eq_true, beq_iff_eq] at hv
              obtain ⟨⟨e1, e2⟩, e3⟩ := hv
              subst n1 d' x
              have e1 := hA2 _ (List.mem_cons_self ..)
              have e2 := hA2 (.sym (.arr b .tree) 0, inp)
                (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
              simp only [AnsP, inst, hσF'] at e1 e2
              obtain ⟨G', _, _, hG1', hG2'⟩ := hF _ _ _ e2
              obtain ⟨rfl, _⟩ := hG1.det hG1'
              obtain ⟨rfl, _⟩ := hG2.det hG2'
              rw [hR'.1]
              simp only [inst, hσF']
              exact (hG3.det e1).1
            · simp at hv
        · simp at hv)
      depth (.sym b 0) bb trivial rfl h σ dispAns hσ hσF dispAns_truthful _ _ hN
    simp only [inst, hσn] at this
    exact this (fun t ht ht' => ih (size t) (hs ▸ ht) t rfl ht') m1 m2 rfl

/-- What a respect claim at `c'` needs to have finished besides `F n`, `nf n`
and `F (nf n)`: at a quotient codomain, the normal forms of the two answers
(without them two different answers are not related); elsewhere nothing. -/
def NFin : Code → Tree → Tree → Prop
  | .quot _ nf', r1, r2 => (∃ m k, EvalDisp nf' r1 m k) ∧ ∃ m k, EvalDisp nf' r2 m k
  | _, _, _ => True

/-- **A proved respect claim holds at its codomain.** For every function `F'`
that unfolds `step` and every member `n` of the base: wherever `F' n`, `nf n`,
`F' (nf n)` finish (and, at a quotient codomain, the normal forms of the two
answers), the answers are related at `c'`. -/
theorem checkRespAt_sound {b c' : Code} {nf step F : Tree} {fuel depth : Nat} {bb : Bool}
    (h : checkRespAt b nf c' step F fuel depth = .proved bb) {F' : Tree} (hF : Unfolds step F') :
    ∀ n, b.Mem n → ∀ r1 n' r2 k1 k2 k3, EvalDisp F' n r1 k1 → EvalDisp nf n n' k2 →
      EvalDisp F' n' r2 k3 → NFin c' r1 r2 → c'.Rel r1 r2 := by
  intro n hn r1 n' r2 k1 k2 k3 h1 h2 h3 hfin
  cases c' with
  | quot b' nf' =>
    obtain ⟨⟨m1, k4, h4⟩, ⟨m2, k5, h5⟩⟩ := hfin
    have e := checkRespAt_nf h hF n hn r1 n' r2 m1 m2 k1 k2 k3 k4 k5 h1 h2 h3 h4 h5
    subst e
    exact .inr ⟨m1, k4, k5, h4, h5⟩
  | nat => exact checkResp_sound h hF n hn r1 n' r2 k1 k2 k3 h1 h2 h3
  | bool => exact checkResp_sound h hF n hn r1 n' r2 k1 k2 k3 h1 h2 h3
  | tree => exact checkResp_sound h hF n hn r1 n' r2 k1 k2 k3 h1 h2 h3
  | arr _ _ => exact checkResp_sound h hF n hn r1 n' r2 k1 k2 k3 h1 h2 h3

/-- **A refuted respect claim at a codomain has a genuine counterexample**: a
member `t` of the base on which `F t` and `F (nf t)` finish with answers not
related at `c'` (at a quotient: different trees whose computed normal forms
differ). -/
theorem checkRespAt_refuted {b c' : Code} {nf step F : Tree} {fuel depth : Nat} {t : Tree}
    (h : checkRespAt b nf c' step F fuel depth = .refuted t) :
    b.Mem t ∧ ∃ r1 t' r2 k1 k2 k3, EvalDisp F t r1 k1 ∧ EvalDisp nf t t' k2 ∧
      EvalDisp F t' r2 k3 ∧ ¬ c'.Rel r1 r2 := by
  cases c' with
  | quot b' nf' =>
    obtain ⟨hm, hg⟩ := inSearch_refuted depth _ t h
    refine ⟨hm, ?_⟩
    unfold respGrefQ at hg
    split at hg
    · rename_i r1 k1 t' k2 e1 e2
      split at hg
      · rename_i r2 k3 e3
        exact ⟨r1, t', r2, k1, k2, k3, runDisp_sound _ _ _ _ _ e1, runDisp_sound _ _ _ _ _ e2,
          runDisp_sound _ _ _ _ _ e3, notRelB_sound hg⟩
      · simp at hg
    · simp at hg
  | nat => exact checkResp_refuted h
  | bool => exact checkResp_refuted h
  | tree => exact checkResp_refuted h
  | arr _ _ => exact checkResp_refuted h

/-! ## Examples: parity -/

/-- `is_even`'s step: `e 0 = true`, `e 1 = false`, `e (n + 2) = e n`, the
recursive call in head position. -/
def ieStep : Tree :=
  lam ρ0 (bF (.const (.fork .leaf .leaf)) (bF (.const .leaf)
    (bF (.const (.fork (.stem .leaf) .leaf)) (bF (.const .leaf) (.var none)))))

/-- The identity as a step that ignores its recursion: `λself. I`. -/
def idStepK : Tree := .fork .leaf idL

/-- The respect claim at the code `Parity` is the claim over its base `Nat`. -/
theorem checkRespQ_parity (step F : Tree) (fuel depth : Nat) :
    checkRespQ Parity step F fuel depth = checkResp .nat parityT step F fuel depth := rfl

set_option maxRecDepth 100000 in
/-- **A parity-respecting function is proved; one that distinguishes `0` and
`2` is refuted, with a genuine counterexample.** `is_even` respects parity
(two splits: on `succ (succ j)` both sides are the token on `j`, the second
through the normalizer clause, `tok (parity j)`, and the partner clause matches
them). Parity respects itself. The identity is refuted on `2`: `id 2 = 2`, but
`parity 2 = 0` and `id 0 = 0`. Over the quotient of `Bool` by the same
normalizer (where parity is the identity) the identity is proved: the
induction runs over the quotient's base, which is the confirmer's hole H6. -/
theorem resp_examples :
    checkResp .nat parityT ieStep (fixD ieStep) 300 3 = .proved false ∧
    checkResp .nat parityT parityStep parityT 300 3 = .proved false ∧
    checkResp .nat parityT idStepK (fixD idStepK) 300 4 = .refuted twoD ∧
    checkResp .bool parityT idStepK (fixD idStepK) 300 2 = .proved false := by
  decide

/-- So `is_even` respects parity: wherever `is_even n`, `parity n` and
`is_even (parity n)` finish, the two answers agree. -/
theorem isEven_respects {n : Tree} (hn : IsNat n) : Resp (fixD ieStep) parityT n :=
  checkResp_sound resp_examples.1 (fixD_unfolds ieStep) n hn

/-- And the identity does not: on `2` it answers `2`, on `parity 2` it answers
something else. -/
theorem id_not_respects : ∃ r1 t' r2 k1 k2 k3, EvalDisp (fixD idStepK) twoD r1 k1 ∧
    EvalDisp parityT twoD t' k2 ∧ EvalDisp (fixD idStepK) t' r2 k3 ∧ r1 ≠ r2 :=
  (checkResp_refuted resp_examples.2.2.1).2

/-! ## Examples: respect into `Parity` -/

/-- `3`. -/
def threeD : Tree := .fork .leaf twoD

/-- `n ↦ n + 2` by recursion: `F 0 = 2`, `F 1 = 3`, `F (n + 2) = succ (succ (F n))`,
the recursive call as the second branch of an S step. -/
def plus2Step : Tree :=
  lam ρ0 (bF (.const (.fork twoD .leaf)) (bF (.const .leaf)
    (bF (.const (.fork threeD .leaf)) (bF (.const .leaf) (bF (bS (.const (.fork .leaf succ2))) (.var none))))))

/-- "Is positive", into the naturals: `F 0 = 0`, `F (n + 1) = 1`. Its step
ignores the recursion. -/
def posStep : Tree := .fork .leaf (.fork (.fork .leaf .leaf) (.fork .leaf (.fork .leaf oneD)))

set_option maxRecDepth 100000 in
/-- **Respect at a quotient codomain compares normal forms.** `n ↦ n + 2`,
written by recursion, maps parity-related inputs to parity-related answers:
proved at the codomain `Parity` (two splits, three terminal cases; on `succ (succ j)` the two normal
forms are `parity (tok j)` and `parity (tok (parity j))`, which the partner
clause matches). Compared as trees it is refuted on `2`: `F 2 = 4`, but
`parity 2 = 0` and `F 0 = 2`. "Is positive" does not respect parity even at
`Parity`: refuted on `2`, where `F 2 = 1` and `F (parity 2) = F 0 = 0` have the
computed normal forms `1` and `0`. -/
theorem respAt_examples :
    checkRespAt .nat parityT Parity plus2Step (fixD plus2Step) 300 3 = .proved false ∧
    checkRespAt .nat parityT .nat plus2Step (fixD plus2Step) 300 4 = .refuted twoD ∧
    checkRespAt .nat parityT Parity posStep (fixD posStep) 300 4 = .refuted twoD := by
  decide

/-- So `n ↦ n + 2` respects parity into `Parity`: wherever `F n`, `parity n`,
`F (parity n)` and the parities of the two answers finish, the answers are
related at `Parity`. -/
theorem plus2_respects {n r1 n' r2 : Tree} {k1 k2 k3 : Nat} (hn : IsNat n)
    (h1 : EvalDisp (fixD plus2Step) n r1 k1) (h2 : EvalDisp parityT n n' k2)
    (h3 : EvalDisp (fixD plus2Step) n' r2 k3) (hfin : NFin Parity r1 r2) : Parity.Rel r1 r2 :=
  checkRespAt_sound respAt_examples.1 (fixD_unfolds plus2Step) n hn r1 n' r2 k1 k2 k3 h1 h2 h3 hfin

/-- And "is positive" does not: on `2` its two answers have different
normal forms. -/
theorem pos_not_respects : ∃ r1 t' r2 k1 k2 k3, EvalDisp (fixD posStep) twoD r1 k1 ∧
    EvalDisp parityT twoD t' k2 ∧ EvalDisp (fixD posStep) t' r2 k3 ∧ ¬ Parity.Rel r1 r2 :=
  (checkRespAt_refuted respAt_examples.2.2).2

/-! ## Claims over a quotient domain, split along the base

A quotient has no split table (`Code.splits`), and the symbolic machine is
stuck, not in need, on a symbol of quotient code. But a quotient's members are
its base's members, so its symbol may be split by its base's table
(`Code.qtable`): every typed filling of the quotient symbol is a member of the
base, which the base's table covers (`qtable_cover`). The search here
(`qSearch`) is `inSearch` with this table, which also splits an input symbol
the run is stuck on when it has a table along its base (`qStuck`). Its
soundness is proved once (`qSearch_proved`), as for `inSearch`. -/

/-- The split table of a code, where a quotient splits along its base. -/
def Code.qtable : Code → Nat → Option (List Val)
  | .quot b _, k => b.qtable k
  | c, k => c.table k

/-- A code with a table along its base. -/
def Code.qsplits : Code → Bool
  | .quot b _ => b.qsplits
  | c => c.splits

/-- **The table along the base covers the code.** Every member of the code (at
a quotient, of its base) is a typed instance of an alternative, by a filling
that agrees with any given one below the fresh names. -/
theorem qtable_cover {c : Code} {k : Nat} {alts : List Val} (h : c.qtable k = some alts)
    {t : Tree} (ht : c.Mem t) {σ φ} (hσ : Typed σ) :
    ∃ alt ∈ alts, ∃ σ', Typed σ' ∧ (∀ c' n, n < k → σ' c' n = σ c' n) ∧ inst σ' φ alt = t := by
  induction c with
  | quot b nf ih => exact ih h ht
  | nat => exact table_cover h ht hσ
  | bool => exact table_cover h ht hσ
  | tree => exact table_cover h ht hσ
  | arr _ _ _ _ => exact table_cover h ht hσ

theorem qtable_nbs {c : Code} {k : Nat} {alts : List Val} (h : c.qtable k = some alts) {alt : Val}
    (ha : alt ∈ alts) : alt.nbs = [] := by
  induction c with
  | quot b nf ih => exact ih h
  | nat => exact table_nbs h ha
  | bool => exact table_nbs h ha
  | tree => exact table_nbs h ha
  | arr _ _ _ _ => exact table_nbs h ha

/-- The first symbol of a value with a table along its base. -/
def qFirstSplit : Val → Option SymId
  | .known _ => none
  | .sym c n => if c.qsplits then some (c, n) else none
  | .hstem a => qFirstSplit a
  | .hfork a b => match qFirstSplit a with
    | some s => some s
    | none => qFirstSplit b
  | .app f a => match qFirstSplit f with
    | some s => some s
    | none => qFirstSplit a
  | .nk f => qFirstSplit f

theorem qFirstSplit_mem : ∀ {v : Val} {s : SymId}, qFirstSplit v = some s → s ∈ v.syms
  | .known _, _, h => by simp [qFirstSplit] at h
  | .sym c n, s, h => by
    simp only [qFirstSplit] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp [Val.syms]
    · simp at h
  | .hstem a, s, h => by simpa [Val.syms] using qFirstSplit_mem (v := a) h
  | .nk f, s, h => by simpa [Val.syms] using qFirstSplit_mem (v := f) h
  | .hfork a b, s, h => by
    simp only [qFirstSplit] at h
    split at h
    · rename_i s' e
      simp only [Option.some.injEq] at h; subst h
      exact List.mem_append_left _ (qFirstSplit_mem e)
    · exact List.mem_append_right _ (qFirstSplit_mem h)
  | .app f a, s, h => by
    simp only [qFirstSplit] at h
    split at h
    · rename_i s' e
      simp only [Option.some.injEq] at h; subst h
      exact List.mem_append_left _ (qFirstSplit_mem e)
    · exact List.mem_append_right _ (qFirstSplit_mem h)

/-- Split `s` by its table along its base, with names from `k`, and search
each alternative. -/
def qSplitOn (rec : Val → Verdict) (k : Nat) (s : SymId) (inp : Val) : Verdict :=
  match s.1.qtable k with
  | some alts => combine (alts.map fun alt => rec (substV s alt inp))
  | none => .open_ (.opaque (.sym s.1 s.2))

theorem qSplitOn_proved {rec : Val → Verdict} {k : Nat} {s : SymId} {inp : Val} {b : Bool}
    (h : qSplitOn rec k s inp = .proved b) :
    ∃ alts, s.1.qtable k = some alts ∧ ∀ alt ∈ alts, ∃ b', rec (substV s alt inp) = .proved b' := by
  unfold qSplitOn at h
  split at h
  · next alts ht =>
    refine ⟨alts, ht, fun alt ha => ?_⟩
    obtain ⟨b', e, _⟩ := combine_proved h _ (List.mem_map_of_mem ha)
    exact ⟨b', e⟩
  · simp at h

theorem qSplitOn_refuted {rec : Val → Verdict} {k : Nat} {s : SymId} {inp : Val} {t : Tree}
    (h : qSplitOn rec k s inp = .refuted t) : ∃ alt, rec (substV s alt inp) = .refuted t := by
  unfold qSplitOn at h
  split at h
  · obtain ⟨alt, _, e⟩ := List.mem_map.1 (combine_refuted h)
    exact ⟨alt, e⟩
  · simp at h

/-- A run stuck on a symbol of the input (a quotient's, which the machine does
not split) splits it along its base. -/
def qStuck (rec : Val → Verdict) (k : Nat) (inp : Val) : Why → Verdict
  | .opaque (.sym c n) =>
    if (c, n) ∈ inp.syms then qSplitOn rec k (c, n) inp else .open_ (.opaque (.sym c n))
  | w => .open_ w

theorem qStuck_proved {rec : Val → Verdict} {k : Nat} {inp : Val} {w : Why} {b : Bool}
    (h : qStuck rec k inp w = .proved b) : ∃ s ∈ inp.syms, qSplitOn rec k s inp = .proved b := by
  unfold qStuck at h
  split at h
  · split at h
    · exact ⟨_, ‹_›, h⟩
    · simp at h
  · simp at h

theorem qStuck_refuted {rec : Val → Verdict} {k : Nat} {inp : Val} {w : Why} {t : Tree}
    (h : qStuck rec k inp w = .refuted t) : ∃ s, qSplitOn rec k s inp = .refuted t := by
  unfold qStuck at h
  split at h
  · split at h
    · exact ⟨_, h⟩
    · simp at h
  · simp at h

/-- **The search by input, splitting along the base**: `inSearch`, where a
symbol of the input is split by its table along its base (`Code.qtable`), on a
`Need`, after a symbolic rejection, and when the run is stuck on it. -/
def qSearch (mk : Val → SMachine) (ok : Val → Val → Bool) (gref : Tree → Bool) (dom : Code)
    (fuel : Nat) : Nat → Val → Verdict
  | 0, _ => .open_ .depth
  | d + 1, inp =>
    match smRun fuel (mk inp) with
    | ⟨.live (.done v), _, calls⟩ =>
      if ok inp v then .proved calls.isEmpty
      else
        match inp with
        | .known t => if gref t && dom.memB t then .refuted t else .open_ (.rejected v)
        | _ =>
          match qFirstSplit inp with
          | some s => qSplitOn (qSearch mk ok gref dom fuel d) (freshK (mk inp)) s inp
          | none => .open_ (.rejected v)
    | ⟨.need s _, _, _⟩ =>
      if s ∈ inp.syms then qSplitOn (qSearch mk ok gref dom fuel d) (freshK (mk inp)) s inp
      else .open_ (.opaque (.sym s.1 s.2))
    | ⟨.stuck w _, _, _⟩ => qStuck (qSearch mk ok gref dom fuel d) (freshK (mk inp)) inp w
    | ⟨.live _, _, _⟩ => .open_ .fuel

/-- What the search along the base asks of the claim's start state: as
`MkOK`, for every symbol of the input (a quotient's included). -/
structure QMkOK (mk : Val → SMachine) (G : Val → Prop) : Prop where
  subst : ∀ s alt inp, G inp → s ∈ inp.syms →
    ∀ σ φ, instM σ φ (substM s alt (mk inp)) = instM σ φ (mk (substV s alt inp))
  keep : ∀ s alt inp alts, G inp → s.1.qtable (freshK (mk inp)) = some alts → alt ∈ alts →
    G (substV s alt inp)
  syms : ∀ inp, ∀ s ∈ inp.syms, s ∈ (mk inp).syms
  nbs : ∀ inp, inp.nbs = [] → (mk inp).nbs = []

/-- A branch of a split along the base stands for the original. -/
theorem qbranch_of {mk : Val → SMachine} {G : Val → Prop} (hmk : QMkOK mk G) {tok : SymId}
    (htok : ∀ k, tok.1.qtable k = none) (htok0 : tok.2 = 0) {σ φ} (hσ : Typed σ) {s : SymId}
    {inp : Val} {alts : List Val} (hG : G inp) (hsi : s ∈ inp.syms)
    (ht : s.1.qtable (freshK (mk inp)) = some alts) :
    ∃ alt ∈ alts, ∃ σ', Typed σ' ∧ σ' tok.1 tok.2 = σ tok.1 tok.2 ∧
      instM σ' φ (mk (substV s alt inp)) = instM σ φ (mk inp) ∧
      inst σ' φ (substV s alt inp) = inst σ φ inp := by
  obtain ⟨alt, ha, σ', hσ', hag, e⟩ := qtable_cover ht (hσ s.1 s.2) hσ (φ := φ)
  have hb : BranchInst σ φ s (freshK (mk inp)) alt σ' := ⟨hσ', e, fun c n _ hn => hag c n hn⟩
  refine ⟨alt, ha, σ', hσ', ?_, ?_, ?_⟩
  · refine hb.2.2 tok.1 tok.2 (fun e => ?_) (by rw [htok0]; exact freshK_pos _)
    have h1 := htok (freshK (mk inp))
    rw [show tok.1 = s.1 from congrArg Prod.fst e, ht] at h1
    cases h1
  · rw [← hmk.subst _ _ _ hG hsi]
    exact split_inst (fresh_freshK _) hb
  · exact inst_branch (fun s' hs' => fresh_freshK _ s' (hmk.syms inp s' hs')) hb

/-- **Proved is sound, for the search along the base**: as `inSearch_proved`. -/
theorem qSearch_proved {mk : Val → SMachine} {ok : Val → Val → Bool} {gref : Tree → Bool}
    {dom : Code} {fuel : Nat} {G : Val → Prop} (hmk : QMkOK mk G) {tok : SymId}
    (htok : ∀ k, tok.1.qtable k = none) (htok0 : tok.2 = 0) {F : Tree} {P : Tree → Tree → Prop}
    (hok : ∀ inp v, ok inp v = true → ∀ σ φ, Typed σ → σ tok.1 tok.2 = F → Truthful φ →
      AnsweredV σ φ v → (∃ N, mSettle (mAdvance (instM σ φ (mk inp)) N) = .done (inst σ φ v)) →
      P (inst σ φ inp) (inst σ φ v)) :
    ∀ (d : Nat) (inp : Val) (b : Bool), G inp → inp.nbs = [] →
    qSearch mk ok gref dom fuel d inp = .proved b →
    ∀ σ φ, Typed σ → σ tok.1 tok.2 = F → Truthful φ →
    ∀ N R, mSettle (mAdvance (instM σ φ (mk inp)) N) = .done R → P (inst σ φ inp) R
  | 0, _, _, _, _, h => by simp [qSearch] at h
  | d + 1, inp, b, hG, hinp, h => by
    intro σ φ hσ hF hT N R hN
    have hsplit : ∀ s b', s ∈ inp.syms →
        qSplitOn (qSearch mk ok gref dom fuel d) (freshK (mk inp)) s inp = .proved b' →
        P (inst σ φ inp) R := by
      intro s b' hsi hs
      obtain ⟨alts, ht, hall⟩ := qSplitOn_proved hs
      obtain ⟨alt, ha, σ', hσ', htok', hm, hi⟩ := qbranch_of hmk htok htok0 hσ (φ := φ) hG hsi ht
      obtain ⟨b'', hb''⟩ := hall alt ha
      have := qSearch_proved hmk htok htok0 hok d _ b'' (hmk.keep _ _ _ _ hG ht ha)
        (nbs_nil_subst (qtable_nbs ht ha) hinp) hb'' σ' φ hσ' (htok'.trans hF) hT N R (by rw [hm]; exact hN)
      rwa [hi] at this
    have hAm : Answered σ φ (mk inp) := fun p hp => by rw [hmk.nbs inp hinp] at hp; cases hp
    simp only [qSearch] at h
    split at h
    · rename_i v k calls e
      have hsim := smRun_sim fuel (mk inp)
      have hcov := smRun_cover fuel (mk inp)
      rw [e] at hsim hcov
      obtain ⟨h1, h2⟩ := hsim σ φ
      have hC := h2 hT ⟨N, R, hN⟩
      have hR := ((h1 hC).done_of hN).2
      simp only [instM, Outcome.machine, mAdvance_done, mSettle_done, Machine.done.injEq] at hR
      subst hR
      split at h
      · rename_i hv
        exact hok inp v hv σ φ hσ hF hT (answered_done (answered_cover hcov hAm hC)) ⟨N, hN⟩
      · split at h
        · split at h <;> simp at h
        · split at h
          · next s hs => exact hsplit _ _ (qFirstSplit_mem hs) h
          · simp at h
    · rename_i s m' k calls e
      split at h
      · next hsi => exact hsplit _ _ hsi h
      · simp at h
    · obtain ⟨s, hsi, hs⟩ := qStuck_proved h
      exact hsplit _ _ hsi hs
    · simp at h

/-- **Refuted is a ground witness**, for the search along the base. -/
theorem qSearch_refuted {mk : Val → SMachine} {ok : Val → Val → Bool} {gref : Tree → Bool}
    {dom : Code} {fuel : Nat} :
    ∀ (d : Nat) (inp : Val) (t : Tree), qSearch mk ok gref dom fuel d inp = .refuted t →
    dom.Mem t ∧ gref t = true
  | 0, _, _, h => by simp [qSearch] at h
  | d + 1, inp, t, h => by
    simp only [qSearch] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · split at h
          · rename_i hc
            simp only [Verdict.refuted.injEq] at h; subst h
            simp only [Bool.and_eq_true] at hc
            exact ⟨Code.memB_sound hc.2, hc.1⟩
          · simp at h
        · split at h
          · obtain ⟨alt, e⟩ := qSplitOn_refuted h
            exact qSearch_refuted d _ t e
          · simp at h
    · split at h
      · obtain ⟨alt, e⟩ := qSplitOn_refuted h
        exact qSearch_refuted d _ t e
      · simp at h
    · obtain ⟨s, hs⟩ := qStuck_refuted h
      obtain ⟨alt, e⟩ := qSplitOn_refuted hs
      exact qSearch_refuted d _ t e
    · simp at h

theorem eqMk_qok (f g : Tree) : QMkOK (eqMk f g) (fun _ => True) where
  subst s alt inp _ _ σ φ := by simp [eqMk, substM, substV]
  keep _ _ _ _ _ _ _ := trivial
  syms inp s hs := by simp [eqMk, SMachine.syms, stSyms, hs]
  nbs inp h := by simp [eqMk, SMachine.nbs, SMachine.vals, stVals, Val.nbs, h]

/-- **An equality claim over a domain split along its base**: `checkEq`, with
the input symbol of code `d` (a quotient included) split by its base's table. -/
def checkEqQ (d c : Code) (f g : Tree) (fuel depth : Nat) : Verdict :=
  qSearch (eqMk f g) (fun _ v => pairAt fuel c v) (eqGref fuel c f g) d fuel depth (.sym d 0)

/-- **A proved equality claim over a quotient domain holds**: on every member
of `d` (at a quotient, of its base) where both finish, the answers are members
of `c`, related at `c`. -/
theorem checkEqQ_sound {d c : Code} {f g : Tree} {fuel depth : Nat} {b : Bool}
    (h : checkEqQ d c f g fuel depth = .proved b) {x : Tree} (hx : d.Mem x) {r1 r2 : Tree} {k1 k2 : Nat}
    (h1 : EvalDisp f x r1 k1) (h2 : EvalDisp g x r2 k2) : c.Mem r1 ∧ c.Mem r2 ∧ c.Rel r1 r2 := by
  obtain ⟨k, hE⟩ := pairT_eval h1 h2
  have hN : mSettle (mAdvance (instM (claimFill d x) dispAns (eqMk f g (.sym d 0))) k) =
      .done (.fork r1 r2) := by
    rw [show eqMk f g (.sym d 0) = .run (.known (pairT f g)) (.sym d 0) [] from rfl, instM_claim]
    exact (evalDisp_iff_reach.1 hE).1
  have := qSearch_proved (eqMk_qok f g) (tok := (.arr d .tree, 0)) (fun _ => rfl) rfl
    (P := fun _ R => PairRel c R)
    (fun _ v hv σ φ hσ _ _ hA _ => pairAt_stable fuel c v hv σ φ hσ hA)
    depth (.sym d 0) b trivial rfl h (claimFill d x) dispAns (typed_claimFill hx) rfl dispAns_truthful _ _ hN
  obtain ⟨r1', r2', e, m1, m2, hr⟩ := this
  simp only [Tree.fork.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨m1, m2, hr⟩

/-- **A refuted equality claim over a quotient domain has a genuine
counterexample**: a member of `d` on which `f` and `g` finish with answers that
are not both members of `c` related at `c`. -/
theorem checkEqQ_refuted {d c : Code} {f g : Tree} {fuel depth : Nat} {t : Tree}
    (h : checkEqQ d c f g fuel depth = .refuted t) :
    d.Mem t ∧ ∃ r1 r2 k1 k2, EvalDisp f t r1 k1 ∧ EvalDisp g t r2 k2 ∧
      ¬ (c.Mem r1 ∧ c.Mem r2 ∧ c.Rel r1 r2) := by
  obtain ⟨hm, hg⟩ := qSearch_refuted depth _ t h
  refine ⟨hm, ?_⟩
  unfold eqGref at hg
  split at hg
  · rename_i r1 k1 r2 k2 e1 e2
    refine ⟨r1, r2, k1, k2, runDisp_sound _ _ _ _ _ e1, runDisp_sound _ _ _ _ _ e2, ?_⟩
    rintro ⟨m1, m2, hr⟩
    simp only [Bool.or_eq_true] at hg
    rcases hg with (hg | hg) | hg
    · exact Code.notMemB_sound hg m1
    · exact Code.notMemB_sound hg m2
    · exact notRelB_sound hg hr
  · simp at hg

/-- The start of a membership claim: the function applied to the input. -/
def claimMk (f : Tree) (inp : Val) : SMachine := .run (.known f) inp []

theorem claimMk_qok (f : Tree) : QMkOK (claimMk f) (fun _ => True) where
  subst s alt inp _ _ σ φ := by simp [claimMk, substM, substV]
  keep _ _ _ _ _ _ _ := trivial
  syms inp s hs := by simp [claimMk, SMachine.syms, stSyms, hs]
  nbs inp h := by simp [claimMk, SMachine.nbs, SMachine.vals, stVals, Val.nbs, h]

/-- **A membership claim over a domain split along its base**: "`f` maps every
member of `d` into `c`" (`SymSearch.checkClaim` with `memV c`), with the input
symbol of code `d` (a quotient included) split by its base's table. -/
def checkMemQ (d c : Code) (f : Tree) (fuel depth : Nat) : Verdict :=
  qSearch (claimMk f) (fun _ v => memV c v) (indGref f c fuel) d fuel depth (.sym d 0)

/-- **A proved membership claim over a quotient domain holds**: on every member
of `d` where `f` finishes, the answer is a member of `c`. -/
theorem checkMemQ_sound {d c : Code} {f : Tree} {fuel depth : Nat} {b : Bool}
    (h : checkMemQ d c f fuel depth = .proved b) {x : Tree} (hx : d.Mem x) {r : Tree} {k : Nat}
    (hE : EvalDisp f x r k) : c.Mem r := by
  have hN : mSettle (mAdvance (instM (claimFill d x) dispAns (claimMk f (.sym d 0))) k) = .done r := by
    rw [show claimMk f (.sym d 0) = .run (.known f) (.sym d 0) [] from rfl, instM_claim]
    exact (evalDisp_iff_reach.1 hE).1
  exact qSearch_proved (claimMk_qok f) (tok := (.arr d .tree, 0)) (fun _ => rfl) rfl
    (P := fun _ R => c.Mem R) (fun _ v hv σ φ hσ _ _ hA _ => memV_sound hσ v c hv hA)
    depth (.sym d 0) b trivial rfl h (claimFill d x) dispAns (typed_claimFill hx) rfl dispAns_truthful _ _ hN

/-- **A refuted membership claim has a genuine counterexample**: a member of
`d` on which `f` answers a tree outside `c`. -/
theorem checkMemQ_refuted {d c : Code} {f : Tree} {fuel depth : Nat} {t : Tree}
    (h : checkMemQ d c f fuel depth = .refuted t) : d.Mem t ∧ ∃ r k, EvalDisp f t r k ∧ ¬ c.Mem r := by
  obtain ⟨hm, hg⟩ := qSearch_refuted depth _ t h
  refine ⟨hm, ?_⟩
  unfold indGref at hg
  split at hg
  · rename_i r k e
    exact ⟨r, k, runDisp_sound _ _ _ _ _ e, Code.notMemB_sound hg⟩
  · simp at hg

/-! ## Examples: over the domain `Parity` -/

/-- The triage `△ (△ △ △) (K (K 2))`: `0` on `zero`, `2` on every successor. -/
def zeroTwoN : Tree := .fork (.fork .leaf .leaf) (.fork .leaf (.fork .leaf twoD))

/-- **An equality over a quotient domain that needs a split.** `zeroTwoN` and
`λ_. 0` agree at `Parity` on every member of `Parity`: the input symbol has the
code `Parity`, the triage is stuck on it, and it is split along `Nat` (`zero`,
`succ k`), after which both branches are proved without calls (`2` and `0`
have the normal form `0`). `checkEq`, which does not split a quotient, leaves
the claim `Open` on the stuck symbol. `zeroTwoN` and `λ_. 1` are refuted on
`zero` (normal forms `0` and `1`). Over `Parity` `zeroTwoN` maps into `Nat`, and
not into `Bool` (refuted on `1`, where it answers `2`). -/
theorem eqQ_examples :
    checkEqQ Parity Parity zeroTwoN (.fork .leaf .leaf) 200 2 = .proved true ∧
    checkEq Parity Parity zeroTwoN (.fork .leaf .leaf) 200 2 = .open_ (.opaque (.sym Parity 0)) ∧
    checkEqQ Parity Parity zeroTwoN (.fork .leaf oneD) 200 2 = .refuted .leaf ∧
    checkMemQ Parity .nat zeroTwoN 200 2 = .proved true ∧
    checkMemQ Parity .bool zeroTwoN 200 3 = .refuted oneD := by
  decide

/-- So `zeroTwoN` and `λ_. 0` agree at `Parity` on every member of `Parity`. -/
theorem zeroTwoN_parity {x r1 r2 : Tree} {k1 k2 : Nat} (hx : Parity.Mem x)
    (h1 : EvalDisp zeroTwoN x r1 k1) (h2 : EvalDisp (.fork .leaf .leaf) x r2 k2) : Parity.Rel r1 r2 :=
  (checkEqQ_sound eqQ_examples.1 hx h1 h2).2.2

end SymM
end Tree
end TreeCalculus

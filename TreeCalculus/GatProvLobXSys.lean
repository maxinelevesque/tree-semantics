/-
# A provability logic over trees whose proofs cost their size, with derived internal conditions

A proof system over trees in which a proof is a tree and its cost is its size
(number of nodes, formulas and data included), grades are binary numerals, the
internal derivability conditions are instances of one generic rule, and
bounded proof search is a finite enumeration. It is an instance of the sized
system `GatProvLobX.GpwSys`, so bounded Löb's theorem for provability holds in
Critch's form, with costs growing with the size of `ψ` and with `log k`. This
closes, for this system, the first gap of `GatProvLobTree` (costs counted
inferences, so bounded search was not finite) and replaces its three internal
axiom schemes by one rule.

**Sentences are trees**, read by `gpwTrue Ax`: `gpwImp φ ψ = △ △ (△ φ ψ)` is
implication, `gpwEv f x v` the evaluation claim "`f x` evaluates to `v`",
`gpwBox kN f x` the box "`f x` evaluates to a sentence with a proof of cost at
most `gpwVal kN`", and every other tree is false (`leaf` is `⊥`). Grades are
binary numerals (`gpwN`, least significant bit first, `gpwVal` reads any tree
as a number), so the quoted box `gpwBx k φ` has size `|φ| + |gpwN k| + 9`, and
`|gpwN k| ≤ gpwB k = 2 · bitlength k + 1` (`gpwN_size`, `gpwB_sq`:
`gpwB k² ≤ 16k + 16`).

**Proofs are trees**, checked by the total, computable `gpwChk Ax ctx t`, which
returns the sentence proved and the cost. Nine rules, each a tag `num i` and a
payload: K and S (the formulas are written in the proof), modus ponens,
`run` (an evaluation claim, checked by running with the unary fuel written in
the proof), quoted necessitation `nec` (a proof `p` of cost at most `k` gives
`□ₖ φ`), `bc` (two programs computing the same code give equivalent boxes),
`ax` (the axiom scheme `Ax`: any output of the tree `Ax` on an input, run with
written fuel, is an axiom; `Ax` is a parameter, meant for a scheme that tells
the system how some bots behave, and only the trivial scheme `gpwAx0` is used
here), and the generic rule `seal` (`GpwChkR.tmpl`) with its hypotheses `hyp`. Without
hypotheses the cost of a proof is its size (`gpwR_size`); inside a template a
hypothesis `hyp i` counts its grade, see below. The
relation `GpwChkR` is the checker as rules; `gpwChk_iff` relates them.

**The generic rule.** `seal hs kN T` proves `□_{k₁} s₁ ⇒ … ⇒ □_{kₙ} sₙ ⇒ □_k s`
when the checker, run on the *template* `T` with the hypotheses
`hs = [(k₁, s₁), …, (kₙ, sₙ)]`, accepts it as a proof of `s` of nominal cost at
most `k`; inside `T` the leaf `hyp i` stands for an unknown proof of `sᵢ` of
cost at most `kᵢ`, and counts `kᵢ`. It is the checker's own run on a proof
with holes: one run stands for every filling of the holes by real proofs
(`gpwFill`: the filled proof is accepted, proves `s`, and costs at most the
nominal cost). The three internal conditions of bounded Löb are instances,
with no axiom of their own:

* distribution (`gpwPrv_dist`): template `mp (hyp 0) (hyp 1)`;
* provability of provability (`gpwPrv_intNec`): template `nec (hyp 0)`,
  `□ₖ φ ⇒ □_{k + |gpwN k| + 7} □ₖ φ`;
* monotonicity (`gpwPrv_mono_box`): template `hyp 0` at a larger grade.

**Truth and soundness.** `gpwTrue Ax` reads boxes as the system's own bounded
provability `gpwPrv Ax`. If every output of `Ax` is true (`GpwAxTrue Ax`),
every accepted sentence is true (`gpwSound`); `seal` is sound by `gpwFill`. For
`Ax = gpwAx0`, whose outputs are `⊥ ⇒ ⊥`, the system is consistent.

**Finite search.** A proof of cost at most `k` (empty hypotheses) is a tree of
size at most `k`, and every such tree is in the finite list `gpwAll k`
(`gpwPrv_finite`); `gpwSearch Ax k s` checks them all, and
`gpwSearch Ax k s = true ↔ gpwPrv Ax k s` (`gpwSearch_iff`).

**Bounded Löb.** `gpwSys Ax` is a `GpwSys` with `gpwK = 6384`; so (`gpwTreeLob`)
if `□ₖ ψ ⇒ ψ` has a proof of cost `m` and
`2m + 1700 |ψ| + 1800 gpwB k + 3192000 ≤ k`, then `ψ` has a proof of cost
`2m + 1100 |ψ| + 1200 gpwB k + 1915200`; the explicit threshold
`k ≥ 2 (2m + 1700 |ψ| + 3192000) + 64 · 1800²` suffices (`gpwTreeLob_thr`).
With `ψ = ⊥`, bounded second incompleteness (`gpwTree_no_cheap_consistency`).

* `gpwN`, `gpwVal`, `gpwB`, `gpwVal_N`, **`gpwN_size`**, `gpwB_mono`, **`gpwB_sq`**   binary numerals
* `gpwImp`, `gpwEv`, `gpwBox`, `gpwQ`, `gpwBx`; proof builders `gpwPK`, …, `gpwPAx`
* **`gpwChk`**, **`GpwChkR`**, `gpwChk_iff`, **`gpwR_size`**   the checker, its rules, cost = size
* `gpwPrv`, `gpwTrue`, `gpwQ_true`, **`gpwFill`**, **`gpwSound`**, `gpwConsistent0`
* `gpwAll`, `gpwAll_complete`, **`gpwPrv_finite`**, `gpwSearch`, **`gpwSearch_iff`**
* `gpwPrv_mp`, `gpwPrv_K`, `gpwPrv_S`, `gpwPrv_nec`, `gpwPrv_run`, `gpwPrv_bc`, `gpwPrv_ax`
* **`gpwPrv_dist`**, **`gpwPrv_intNec`**, **`gpwPrv_mono_box`**   the internal conditions, as
                                   instances of `seal`
* `gpwDiagA`, `gpwFix`, `gpwDiag_run`, `gpwDiagFwd`, `gpwDiagBwd`   the diagonal
* `gpwProp`, `gpwSys`, **`gpwTreeLob`**, **`gpwTreeLob_thr`**, `gpwTree_no_cheap_consistency`

Not proved here. The checker and the box are defined through a Lean function;
`GatProvLobXProg` compiles the same checker into a tree `gpwCT` and proves it
exact, so the box is equivalently a statement about that tree, as a theorem
there. `seal` is sound by a theorem about
this checker (`gpwFill`, by induction on its rules), not by the sealed
evaluation of `Sealing`/`SealingFn` (`EvalN.fill`): the template is checked by
the Lean checker, not by a sealed run of a checker tree, so "derived" means
"an instance of one generic rule of the system", not "derived from a
description of the checker inside the system" as in arithmetic. The rule
`bc` and the scheme `ax` remain primitive. Proofs that use `seal` cost their
size, but the template's own cost counts each `hyp i` as `kᵢ`, not as its
size. Under-specified trees are false sentences, not rejected ones. The
thresholds are what the proofs give, far from optimal. The enumeration
`gpwAll k` is finite but has doubly exponentially many entries (it also lists
trees larger than `k`, which the cost check discards).
-/
import TreeCalculus.GatProvLobTree
import TreeCalculus.GatProvLobX

namespace TreeCalculus
namespace Gat

/-! ## Binary numerals -/

theorem gpwIfT {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem gpwIfF {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Binary numerals with fuel, least significant bit first: `stem t` is a
one bit, `△ △ t` a zero bit, `△` the end. -/
def gpwNf : Nat → Nat → Tree
  | 0, _ => .leaf
  | f + 1, n => if n = 0 then .leaf
    else if n % 2 = 1 then .stem (gpwNf f (n / 2)) else .fork .leaf (gpwNf f (n / 2))

/-- The binary numeral of `n`. -/
def gpwN (n : Nat) : Tree := gpwNf n n

/-- The value of any tree read as a binary numeral (a fork is a zero bit,
whatever its left part). -/
def gpwVal : Tree → Nat
  | .leaf => 0
  | .stem t => 2 * gpwVal t + 1
  | .fork _ t => 2 * gpwVal t

theorem gpwVal_Nf : ∀ (f n : Nat), n ≤ f → gpwVal (gpwNf f n) = n
  | 0, n, h => by simp only [gpwNf, gpwVal]; omega
  | f + 1, n, h => by
    by_cases h0 : n = 0
    · subst h0; simp [gpwNf, gpwVal]
    · have ih := gpwVal_Nf f (n / 2) (by omega)
      by_cases h1 : n % 2 = 1
      · rw [gpwNf, gpwIfF h0, gpwIfT h1, gpwVal, ih] <;> omega
      · rw [gpwNf, gpwIfF h0, gpwIfF h1, gpwVal, ih] <;> omega

theorem gpwVal_N (n : Nat) : gpwVal (gpwN n) = n := gpwVal_Nf n n (Nat.le_refl n)

/-- Bit length, with fuel. -/
def gpwLenf : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else gpwLenf f (n / 2) + 1

/-- **The bound on the size of a numeral**: `2 · bitlength + 1`. -/
def gpwB (n : Nat) : Nat := 2 * gpwLenf n n + 1

theorem gpwNf_size : ∀ (f n : Nat), (gpwNf f n).size ≤ 2 * gpwLenf f n + 1
  | 0, n => by simp [gpwNf, gpwLenf, Tree.size]
  | f + 1, n => by
    by_cases h0 : n = 0
    · subst h0; simp [gpwNf, gpwLenf, Tree.size]
    · have ih := gpwNf_size f (n / 2)
      by_cases h1 : n % 2 = 1
      · rw [gpwNf, gpwIfF h0, gpwIfT h1, gpwLenf, gpwIfF h0]
        simp only [Tree.size] <;> omega
      · rw [gpwNf, gpwIfF h0, gpwIfF h1, gpwLenf, gpwIfF h0]
        simp only [Tree.size] <;> omega

/-- **The numeral of `n` has size at most `gpwB n`.** -/
theorem gpwN_size (n : Nat) : (gpwN n).size ≤ gpwB n := gpwNf_size n n

theorem gpwLenf_le : ∀ (f n : Nat), gpwLenf f n ≤ n
  | 0, n => by simp [gpwLenf]
  | f + 1, n => by
    by_cases h0 : n = 0
    · subst h0; simp [gpwLenf]
    · have ih := gpwLenf_le f (n / 2)
      rw [gpwLenf, gpwIfF h0] <;> omega

theorem gpwLenf_irr : ∀ (f g n : Nat), n ≤ f → n ≤ g → gpwLenf f n = gpwLenf g n
  | 0, g, n, h1, h2 => by
    have : n = 0 := by omega
    subst this
    cases g <;> simp [gpwLenf]
  | f + 1, 0, n, h1, h2 => by
    have : n = 0 := by omega
    subst this
    simp [gpwLenf]
  | f + 1, g + 1, n, h1, h2 => by
    by_cases h0 : n = 0
    · subst h0; simp [gpwLenf]
    · have ih := gpwLenf_irr f g (n / 2) (by omega) (by omega)
      simp only [gpwLenf, gpwIfF h0, ih]

theorem gpwLenf_mono : ∀ (f n m : Nat), n ≤ m → gpwLenf f n ≤ gpwLenf f m
  | 0, n, m, _ => by simp [gpwLenf]
  | f + 1, n, m, h => by
    by_cases h0 : n = 0
    · subst h0; simp [gpwLenf]
    · have hm : m ≠ 0 := by omega
      have ih := gpwLenf_mono f (n / 2) (m / 2) (by omega)
      simp only [gpwLenf, gpwIfF h0, gpwIfF hm] <;> omega

theorem gpwB_mono {n m : Nat} (h : n ≤ m) : gpwB n ≤ gpwB m := by
  unfold gpwB
  rw [gpwLenf_irr n m n (Nat.le_refl n) h]
  have := gpwLenf_mono m n m h
  omega

theorem gpwB_sq_f : ∀ (f k : Nat),
    (2 * gpwLenf f k + 1) * (2 * gpwLenf f k + 1) ≤ 16 * k + 16
  | 0, k => by simp only [gpwLenf]; omega
  | f + 1, k => by
    by_cases h0 : k = 0
    · subst h0; simp [gpwLenf]
    · have ih := gpwB_sq_f f (k / 2)
      have hl := gpwLenf_le f (k / 2)
      simp only [gpwLenf, gpwIfF h0]
      generalize gpwLenf f (k / 2) = L at ih hl ⊢
      generalize hx : 2 * L + 1 = x at ih
      have e1 : 2 * (L + 1) + 1 = x + 2 := by omega
      rw [e1]
      have e2 : (x + 2) * (x + 2) = x * x + 4 * x + 4 := by
        simp only [Nat.add_mul, Nat.mul_add] <;> omega
      rw [e2]
      omega

/-- **`gpwB k² ≤ 16 k + 16`**: numeral sizes grow like `log k`. -/
theorem gpwB_sq (k : Nat) : gpwB k * gpwB k ≤ 16 * k + 16 := gpwB_sq_f k k

/-- Unary fuel: the number of stems. -/
def gpwFuel : Tree → Nat
  | .leaf => 0
  | .stem t => gpwFuel t + 1
  | .fork _ _ => 0

theorem gpwFuel_num : ∀ n : Nat, gpwFuel (Tree.num n) = n
  | 0 => rfl
  | n + 1 => by simp [Tree.num, gpwFuel, gpwFuel_num n]

theorem gpwNum_size : ∀ n : Nat, (Tree.num n).size = n + 1
  | 0 => rfl
  | n + 1 => by simp only [Tree.num, Tree.size, gpwNum_size n]

theorem gpwSize_pos (t : Tree) : 1 ≤ t.size := by
  cases t <;> simp only [Tree.size] <;> omega

/-! ## Sentences and proofs -/

/-- Implication `φ ⇒ ψ`. -/
def gpwImp (φ ψ : Tree) : Tree := .fork .leaf (.fork φ ψ)

/-- The evaluation claim "`f x` evaluates to `v`". -/
def gpwEv (f x v : Tree) : Tree := .fork (.stem .leaf) (.fork f (.fork x v))

/-- The box: "`f x` evaluates to a sentence with a proof of cost at most `gpwVal kN`". -/
def gpwBox (kN f x : Tree) : Tree := .fork (.stem (.stem .leaf)) (.fork kN (.fork f x))

/-- The box of a quoted sentence: `φ` named by the program `K φ` on a leaf. -/
def gpwQ (kN φ : Tree) : Tree := gpwBox kN (.fork .leaf φ) .leaf

/-- `□ₖ φ`, with the binary numeral of `k`. -/
def gpwBx (k : Nat) (φ : Tree) : Tree := gpwQ (gpwN k) φ

/-- The S axiom. -/
def gpwSAx (φ ψ χ : Tree) : Tree :=
  gpwImp (gpwImp φ (gpwImp ψ χ)) (gpwImp (gpwImp φ ψ) (gpwImp φ χ))

/-- Proof of K (tag 0). -/
def gpwPK (φ ψ : Tree) : Tree := .fork .leaf (.fork φ ψ)
/-- Proof of S (tag 1). -/
def gpwPS (φ ψ χ : Tree) : Tree := .fork (.stem .leaf) (.fork φ (.fork ψ χ))
/-- Modus ponens (tag 2). -/
def gpwPMP (p q : Tree) : Tree := .fork (.stem (.stem .leaf)) (.fork p q)
/-- An evaluation claim, by running with unary fuel `n` (tag 3). -/
def gpwPRun (n f x : Tree) : Tree := .fork (.stem (.stem (.stem .leaf))) (.fork n (.fork f x))
/-- Quoted necessitation at grade `kN` (tag 4). -/
def gpwPNec (kN p : Tree) : Tree := .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN p)
/-- Box congruence (tag 5). -/
def gpwPBc (kN n f x m g y : Tree) : Tree :=
  .fork (.stem (.stem (.stem (.stem (.stem .leaf)))))
    (.fork kN (.fork (.fork n (.fork f x)) (.fork m (.fork g y))))
/-- The generic rule (tag 6): hypotheses, grade, template. -/
def gpwPSeal (hs kN T : Tree) : Tree :=
  .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T))
/-- A hypothesis of a template (tag 7), by its unary index. -/
def gpwPHyp (i : Tree) : Tree := .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) i
/-- An instance of the axiom scheme `Ax` (tag 8), with unary fuel. -/
def gpwPAx (n Y : Tree) : Tree :=
  .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) (.fork n Y)

/-! ## Hypotheses of templates -/

/-- The `i`-th entry of a fork-list. -/
def gpwNth : Tree → Nat → Option Tree
  | .leaf, _ => none
  | .stem _, _ => none
  | .fork e _, 0 => some e
  | .fork _ r, i + 1 => gpwNth r i

/-- The grade of an entry `△ kN s`. -/
def gpwEntK : Tree → Tree
  | .leaf => .leaf
  | .stem _ => .leaf
  | .fork k _ => k

/-- The sentence of an entry `△ kN s`. -/
def gpwEntS : Tree → Tree
  | .leaf => .leaf
  | .stem _ => .leaf
  | .fork _ s => s

/-- `□_{k₁} s₁ ⇒ … ⇒ □_{kₙ} sₙ ⇒ c`. -/
def gpwChain : Tree → Tree → Tree
  | .leaf, c => c
  | .stem _, c => c
  | .fork e r, c => gpwImp (gpwQ (gpwEntK e) (gpwEntS e)) (gpwChain r c)

/-! ## The checker -/

def gpwKC : Tree → Option (Tree × Nat)
  | .fork φ ψ => some (gpwImp φ (gpwImp ψ φ), φ.size + ψ.size + 3)
  | _ => none

def gpwSC : Tree → Option (Tree × Nat)
  | .fork φ (.fork ψ χ) => some (gpwSAx φ ψ χ, φ.size + ψ.size + χ.size + 5)
  | _ => none

def gpwMPC (o1 o2 : Option (Tree × Nat)) : Option (Tree × Nat) :=
  match o1, o2 with
  | some (.fork .leaf (.fork A B), c1), some (A', c2) =>
    if A = A' then some (B, c1 + c2 + 5) else none
  | _, _ => none

def gpwRunC : Tree → Option (Tree × Nat)
  | .fork n (.fork f x) =>
    match Tree.ap (gpwFuel n) f x with
    | some v => some (gpwEv f x v, n.size + f.size + x.size + 7)
    | none => none
  | _ => none

def gpwNecC (kN : Tree) : Option (Tree × Nat) → Option (Tree × Nat)
  | some (s, c) => if c ≤ gpwVal kN then some (gpwQ kN s, c + kN.size + 7) else none
  | none => none

def gpwBcC : Tree → Option (Tree × Nat)
  | .fork kN (.fork (.fork n (.fork f x)) (.fork m (.fork g y))) =>
    match Tree.ap (gpwFuel n) f x, Tree.ap (gpwFuel m) g y with
    | some r, some r' =>
      if r = r' then
        some (gpwImp (gpwBox kN f x) (gpwBox kN g y),
          kN.size + n.size + f.size + x.size + m.size + g.size + y.size + 13)
      else none
    | _, _ => none
  | _ => none

def gpwSealC (hs kN T : Tree) : Option (Tree × Nat) → Option (Tree × Nat)
  | some (s, c) =>
    if c ≤ gpwVal kN then some (gpwChain hs (gpwQ kN s), hs.size + kN.size + T.size + 10) else none
  | none => none

def gpwHypC (ctx i : Tree) : Option (Tree × Nat) :=
  match gpwNth ctx (gpwFuel i) with
  | some e => some (gpwEntS e, gpwVal (gpwEntK e))
  | none => none

def gpwAxC (Ax : Tree) : Tree → Option (Tree × Nat)
  | .fork n Y =>
    match Tree.ap (gpwFuel n) Ax Y with
    | some s => some (s, n.size + Y.size + 11)
    | none => none
  | _ => none

/-- **The checker.** `gpwChk Ax ctx t` is the sentence the proof `t` proves
and its cost, under the hypotheses `ctx` (a fork-list of entries `△ kN s`). -/
def gpwChk (Ax : Tree) : Tree → Tree → Option (Tree × Nat)
  | _, .leaf => none
  | _, .stem _ => none
  | _, .fork .leaf pl => gpwKC pl
  | _, .fork (.stem .leaf) pl => gpwSC pl
  | ctx, .fork (.stem (.stem .leaf)) (.fork p q) => gpwMPC (gpwChk Ax ctx p) (gpwChk Ax ctx q)
  | _, .fork (.stem (.stem .leaf)) .leaf => none
  | _, .fork (.stem (.stem .leaf)) (.stem _) => none
  | _, .fork (.stem (.stem (.stem .leaf))) pl => gpwRunC pl
  | ctx, .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN p) => gpwNecC kN (gpwChk Ax ctx p)
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) .leaf => none
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) (.stem _) => none
  | _, .fork (.stem (.stem (.stem (.stem (.stem .leaf))))) pl => gpwBcC pl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T)) =>
    gpwSealC hs kN T (gpwChk Ax hs T)
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) .leaf => none
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.stem _) => none
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ .leaf) => none
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ (.stem _)) => none
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) i => gpwHypC ctx i
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) pl =>
    gpwAxC Ax pl
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem _))))))))) _ => none
  | _, .fork (.fork _ _) _ => none
  | _, .fork (.stem (.fork _ _)) _ => none
  | _, .fork (.stem (.stem (.fork _ _))) _ => none
  | _, .fork (.stem (.stem (.stem (.fork _ _)))) _ => none
  | _, .fork (.stem (.stem (.stem (.stem (.fork _ _))))) _ => none
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))) _ => none
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))) _ => none
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))))) _ => none
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))))) _ => none

/-- **The checker as rules.** `GpwChkR Ax ctx t s c`: under the hypotheses
`ctx`, `t` proves `s` at cost `c`. -/
inductive GpwChkR (Ax : Tree) : Tree → Tree → Tree → Nat → Prop where
  | k (ctx φ ψ : Tree) : GpwChkR Ax ctx (gpwPK φ ψ) (gpwImp φ (gpwImp ψ φ)) (φ.size + ψ.size + 3)
  | s (ctx φ ψ χ : Tree) :
      GpwChkR Ax ctx (gpwPS φ ψ χ) (gpwSAx φ ψ χ) (φ.size + ψ.size + χ.size + 5)
  | mp {ctx p q A B : Tree} {c1 c2 : Nat} : GpwChkR Ax ctx p (gpwImp A B) c1 →
      GpwChkR Ax ctx q A c2 → GpwChkR Ax ctx (gpwPMP p q) B (c1 + c2 + 5)
  | run {ctx n f x v : Tree} : Tree.ap (gpwFuel n) f x = some v →
      GpwChkR Ax ctx (gpwPRun n f x) (gpwEv f x v) (n.size + f.size + x.size + 7)
  | nec {ctx kN p s : Tree} {c : Nat} : GpwChkR Ax ctx p s c → c ≤ gpwVal kN →
      GpwChkR Ax ctx (gpwPNec kN p) (gpwQ kN s) (c + kN.size + 7)
  | bc {ctx kN n f x m g y r : Tree} : Tree.ap (gpwFuel n) f x = some r →
      Tree.ap (gpwFuel m) g y = some r →
      GpwChkR Ax ctx (gpwPBc kN n f x m g y) (gpwImp (gpwBox kN f x) (gpwBox kN g y))
        (kN.size + n.size + f.size + x.size + m.size + g.size + y.size + 13)
  | tmpl {ctx hs kN T s : Tree} {c : Nat} : GpwChkR Ax hs T s c → c ≤ gpwVal kN →
      GpwChkR Ax ctx (gpwPSeal hs kN T) (gpwChain hs (gpwQ kN s)) (hs.size + kN.size + T.size + 10)
  | hyp {ctx i e : Tree} : gpwNth ctx (gpwFuel i) = some e →
      GpwChkR Ax ctx (gpwPHyp i) (gpwEntS e) (gpwVal (gpwEntK e))
  | ax {ctx n Y s : Tree} : Tree.ap (gpwFuel n) Ax Y = some s →
      GpwChkR Ax ctx (gpwPAx n Y) s (n.size + Y.size + 11)

theorem gpwChk_of_R {Ax : Tree} : ∀ {ctx t s : Tree} {c : Nat}, GpwChkR Ax ctx t s c →
    gpwChk Ax ctx t = some (s, c) := by
  intro ctx t s c h
  induction h with
  | k ctx φ ψ => simp [gpwPK, gpwChk, gpwKC]
  | s ctx φ ψ χ => simp [gpwPS, gpwChk, gpwSC]
  | mp _ _ ih1 ih2 => simp [gpwPMP, gpwChk, ih1, ih2, gpwMPC, gpwImp]
  | run hv => simp [gpwPRun, gpwChk, gpwRunC, hv]
  | nec _ hle ih => simp [gpwPNec, gpwChk, ih, gpwNecC, hle]
  | bc h1 h2 => simp [gpwPBc, gpwChk, gpwBcC, h1, h2]
  | tmpl _ hle ih => simp [gpwPSeal, gpwChk, ih, gpwSealC, hle]
  | hyp he => simp [gpwPHyp, gpwChk, gpwHypC, he]
  | ax hs => simp [gpwPAx, gpwChk, gpwAxC, hs]

theorem gpwMPC_inv {o1 o2 : Option (Tree × Nat)} {s : Tree} {c : Nat}
    (h : gpwMPC o1 o2 = some (s, c)) :
    ∃ A c1 c2, o1 = some (gpwImp A s, c1) ∧ o2 = some (A, c2) ∧ c = c1 + c2 + 5 := by
  rcases o1 with _ | ⟨t, c1⟩
  · simp [gpwMPC] at h
  rcases o2 with _ | ⟨A', c2⟩
  · simp [gpwMPC] at h
  match t, h with
  | .leaf, h | .stem _, h | .fork (.stem _) _, h | .fork (.fork _ _) _, h
  | .fork .leaf .leaf, h | .fork .leaf (.stem _), h => simp [gpwMPC] at h
  | .fork .leaf (.fork A B), h =>
    by_cases hA : A = A'
    · have h' : gpwMPC (some (.fork .leaf (.fork A B), c1)) (some (A', c2))
          = some (B, c1 + c2 + 5) := by simp [gpwMPC, hA]
      rw [h'] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨A, c1, c2, rfl, by rw [hA], rfl⟩
    · simp [gpwMPC, hA] at h

theorem gpwNecC_inv {kN : Tree} {o : Option (Tree × Nat)} {s : Tree} {c : Nat}
    (h : gpwNecC kN o = some (s, c)) :
    ∃ s' c', o = some (s', c') ∧ c' ≤ gpwVal kN ∧ s = gpwQ kN s' ∧ c = c' + kN.size + 7 := by
  rcases o with _ | ⟨s', c'⟩
  · simp [gpwNecC] at h
  by_cases hc : c' ≤ gpwVal kN
  · simp only [gpwNecC, gpwIfT hc, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨s', c', rfl, hc, h.1.symm, h.2.symm⟩
  · simp [gpwNecC, hc] at h

theorem gpwSealC_inv {hs kN T : Tree} {o : Option (Tree × Nat)} {s : Tree} {c : Nat}
    (h : gpwSealC hs kN T o = some (s, c)) :
    ∃ s' c', o = some (s', c') ∧ c' ≤ gpwVal kN ∧ s = gpwChain hs (gpwQ kN s') ∧
      c = hs.size + kN.size + T.size + 10 := by
  rcases o with _ | ⟨s', c'⟩
  · simp [gpwSealC] at h
  by_cases hc : c' ≤ gpwVal kN
  · simp only [gpwSealC, gpwIfT hc, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨s', c', rfl, hc, h.1.symm, h.2.symm⟩
  · simp [gpwSealC, hc] at h

/-- The checker's answers are the rules' conclusions. -/
theorem gpwR_of_chk (Ax : Tree) : ∀ (ctx t s : Tree) (c : Nat),
    gpwChk Ax ctx t = some (s, c) → GpwChkR Ax ctx t s c
  | _, .leaf, _, _, h => by simp [gpwChk] at h
  | _, .stem _, _, _, h => by simp [gpwChk] at h
  | ctx, .fork .leaf pl, s, c, h => by
    match pl, h with
    | .leaf, h | .stem _, h => simp [gpwChk, gpwKC] at h
    | .fork φ ψ, h =>
      simp only [gpwChk, gpwKC, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .k ctx φ ψ
  | ctx, .fork (.stem .leaf) pl, s, c, h => by
    match pl, h with
    | .leaf, h | .stem _, h | .fork _ .leaf, h | .fork _ (.stem _), h => simp [gpwChk, gpwSC] at h
    | .fork φ (.fork ψ χ), h =>
      simp only [gpwChk, gpwSC, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .s ctx φ ψ χ
  | ctx, .fork (.stem (.stem .leaf)) (.fork p q), s, c, h => by
    simp only [gpwChk] at h
    obtain ⟨A, c1, c2, h1, h2, rfl⟩ := gpwMPC_inv h
    exact .mp (gpwR_of_chk Ax ctx p _ _ h1) (gpwR_of_chk Ax ctx q _ _ h2)
  | _, .fork (.stem (.stem .leaf)) .leaf, _, _, h => by simp [gpwChk] at h
  | _, .fork (.stem (.stem .leaf)) (.stem _), _, _, h => by simp [gpwChk] at h
  | ctx, .fork (.stem (.stem (.stem .leaf))) pl, s, c, h => by
    match pl, h with
    | .leaf, h | .stem _, h | .fork _ .leaf, h | .fork _ (.stem _), h => simp [gpwChk, gpwRunC] at h
    | .fork n (.fork f x), h =>
      cases hv : Tree.ap (gpwFuel n) f x with
      | none => simp [gpwChk, gpwRunC, hv] at h
      | some v =>
        simp only [gpwChk, gpwRunC, hv, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .run hv
  | ctx, .fork (.stem (.stem (.stem (.stem .leaf)))) (.fork kN p), s, c, h => by
    simp only [gpwChk] at h
    obtain ⟨s', c', h1, hle, rfl, rfl⟩ := gpwNecC_inv h
    exact .nec (gpwR_of_chk Ax ctx p _ _ h1) hle
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) .leaf, _, _, h => by simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.stem .leaf)))) (.stem _), _, _, h => by simp [gpwChk] at h
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem .leaf))))) pl, s, c, h => by
    match pl, h with
    | .fork kN (.fork (.fork n (.fork f x)) (.fork m (.fork g y))), h =>
      cases h1 : Tree.ap (gpwFuel n) f x with
      | none => simp [gpwChk, gpwBcC, h1] at h
      | some r =>
        cases h2 : Tree.ap (gpwFuel m) g y with
        | none => simp [gpwChk, gpwBcC, h1, h2] at h
        | some r' =>
          by_cases hr : r = r'
          · subst hr
            simp only [gpwChk, gpwBcC, h1, h2] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .bc h1 h2
          · simp [gpwChk, gpwBcC, h1, h2, hr] at h
    | .leaf, h | .stem _, h | .fork _ .leaf, h | .fork _ (.stem _), h
    | .fork _ (.fork .leaf _), h | .fork _ (.fork (.stem _) _), h
    | .fork _ (.fork (.fork _ .leaf) _), h | .fork _ (.fork (.fork _ (.stem _)) _), h
    | .fork _ (.fork (.fork _ (.fork _ _)) .leaf), h
    | .fork _ (.fork (.fork _ (.fork _ _)) (.stem _)), h
    | .fork _ (.fork (.fork _ (.fork _ _)) (.fork _ .leaf)), h
    | .fork _ (.fork (.fork _ (.fork _ _)) (.fork _ (.stem _))), h => simp [gpwChk, gpwBcC] at h
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork hs (.fork kN T)), s, c,
      h => by
    simp only [gpwChk] at h
    obtain ⟨s', c', h1, hle, rfl, rfl⟩ := gpwSealC_inv h
    exact .tmpl (gpwR_of_chk Ax hs T _ _ h1) hle
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) .leaf, _, _, h => by
    simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.stem _), _, _, h => by
    simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ .leaf), _, _, h => by
    simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))) (.fork _ (.stem _)), _, _, h => by
    simp [gpwChk] at h
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf))))))) i, s, c, h => by
    cases he : gpwNth ctx (gpwFuel i) with
    | none => simp [gpwChk, gpwHypC, he] at h
    | some e =>
      simp only [gpwChk, gpwHypC, he, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .hyp he
  | ctx, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem .leaf)))))))) pl, s, c, h => by
    match pl, h with
    | .leaf, h | .stem _, h => simp [gpwChk, gpwAxC] at h
    | .fork n Y, h =>
      cases hs : Tree.ap (gpwFuel n) Ax Y with
      | none => simp [gpwChk, gpwAxC, hs] at h
      | some s' =>
        simp only [gpwChk, gpwAxC, hs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .ax hs
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem _))))))))) _, _, _, h => by
    simp [gpwChk] at h
  | _, .fork (.fork _ _) _, _, _, h => by simp [gpwChk] at h
  | _, .fork (.stem (.fork _ _)) _, _, _, h => by simp [gpwChk] at h
  | _, .fork (.stem (.stem (.fork _ _))) _, _, _, h => by simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.fork _ _)))) _, _, _, h => by simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.stem (.fork _ _))))) _, _, _, h => by simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))) _, _, _, h => by simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))) _, _, _, h => by
    simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _)))))))) _, _, _, h => by
    simp [gpwChk] at h
  | _, .fork (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.stem (.fork _ _))))))))) _, _, _,
      h => by simp [gpwChk] at h

/-- **The checker is its rules.** -/
theorem gpwChk_iff {Ax ctx t s : Tree} {c : Nat} :
    gpwChk Ax ctx t = some (s, c) ↔ GpwChkR Ax ctx t s c :=
  ⟨gpwR_of_chk Ax ctx t s c, gpwChk_of_R⟩

/-- **Without hypotheses, the cost of a proof is its size.** -/
theorem gpwR_size {Ax : Tree} : ∀ {ctx t s : Tree} {c : Nat}, GpwChkR Ax ctx t s c →
    ctx = .leaf → c = t.size := by
  intro ctx t s c h
  induction h with
  | k => intro _; simp only [gpwPK, Tree.size] <;> omega
  | s => intro _; simp only [gpwPS, Tree.size] <;> omega
  | mp _ _ ih1 ih2 =>
    intro e; have := ih1 e; have := ih2 e; simp only [gpwPMP, Tree.size] <;> omega
  | run => intro _; simp only [gpwPRun, Tree.size] <;> omega
  | nec _ _ ih => intro e; have := ih e; simp only [gpwPNec, Tree.size] <;> omega
  | bc => intro _; simp only [gpwPBc, Tree.size] <;> omega
  | tmpl => intro _; simp only [gpwPSeal, Tree.size] <;> omega
  | hyp he => intro e; subst e; simp [gpwNth] at he
  | ax => intro _; simp only [gpwPAx, Tree.size] <;> omega

/-! ## Bounded provability, truth, soundness -/

/-- **Bounded provability**: `s` has a proof of cost at most `n`. -/
def gpwPrv (Ax : Tree) (n : Nat) (s : Tree) : Prop :=
  ∃ t c, GpwChkR Ax .leaf t s c ∧ c ≤ n

theorem gpwPrv_mono {Ax : Tree} {n m : Nat} {s : Tree} (h : n ≤ m) : gpwPrv Ax n s → gpwPrv Ax m s
  | ⟨t, c, ht, hc⟩ => ⟨t, c, ht, by omega⟩

/-- **Truth**: implication classically, evaluation claims by running, the box
as the system's own bounded provability; other trees are false. -/
def gpwTrue (Ax : Tree) : Tree → Prop
  | .fork .leaf (.fork φ ψ) => gpwTrue Ax φ → gpwTrue Ax ψ
  | .fork (.stem .leaf) (.fork f (.fork x v)) => ∃ n, Tree.ap n f x = some v
  | .fork (.stem (.stem .leaf)) (.fork kN (.fork f x)) =>
    ∃ n c, Tree.ap n f x = some c ∧ gpwPrv Ax (gpwVal kN) c
  | _ => False

theorem gpwTrue_imp {Ax φ ψ : Tree} : gpwTrue Ax (gpwImp φ ψ) ↔ (gpwTrue Ax φ → gpwTrue Ax ψ) :=
  Iff.rfl

/-- The quoted box is true exactly when the sentence has a proof within the grade. -/
theorem gpwQ_true {Ax kN φ : Tree} : gpwTrue Ax (gpwQ kN φ) ↔ gpwPrv Ax (gpwVal kN) φ := by
  constructor
  · rintro ⟨n, c, h1, h2⟩
    have e := gpvAp_K h1
    subst e
    exact h2
  · intro h
    exact ⟨1, φ, gpvAp_K1 _ _, h⟩

/-- Every output of the axiom scheme is true. -/
def GpwAxTrue (Ax : Tree) : Prop := ∀ n Y s, Tree.ap n Ax Y = some s → gpwTrue Ax s

/-- The hypotheses of a context all hold: each has a proof within its grade. -/
def GpwCtxOK (Ax ctx : Tree) : Prop :=
  ∀ i e, gpwNth ctx i = some e → gpwPrv Ax (gpwVal (gpwEntK e)) (gpwEntS e)

/-- **One run of the checker on a template stands for every filling.** If the
checker accepts the template `t` as a proof of `s` of nominal cost `c` under
hypotheses that all have proofs within their grades, then `s` has a real
proof of cost at most `c` (the template with its holes filled). -/
theorem gpwFill {Ax : Tree} : ∀ {ctx t s : Tree} {c : Nat}, GpwChkR Ax ctx t s c →
    GpwCtxOK Ax ctx → gpwPrv Ax c s := by
  intro ctx t s c h
  induction h with
  | k ctx φ ψ => intro _; exact ⟨_, _, .k .leaf φ ψ, Nat.le_refl _⟩
  | s ctx φ ψ χ => intro _; exact ⟨_, _, .s .leaf φ ψ χ, Nat.le_refl _⟩
  | mp _ _ ih1 ih2 =>
    intro hc
    obtain ⟨p, c1, hp, h1⟩ := ih1 hc
    obtain ⟨q, c2, hq, h2⟩ := ih2 hc
    exact ⟨_, _, .mp hp hq, by omega⟩
  | run hv => intro _; exact ⟨_, _, .run hv, Nat.le_refl _⟩
  | nec _ hle ih =>
    intro hc
    obtain ⟨p, c1, hp, h1⟩ := ih hc
    exact ⟨_, _, .nec hp (by omega), by omega⟩
  | bc h1 h2 => intro _; exact ⟨_, _, .bc h1 h2, Nat.le_refl _⟩
  | tmpl hT hle _ => intro _; exact ⟨_, _, .tmpl hT hle, Nat.le_refl _⟩
  | hyp he => intro hc; exact hc _ _ he
  | ax hs => intro _; exact ⟨_, _, .ax hs, Nat.le_refl _⟩

theorem gpwChain_true {Ax : Tree} : ∀ (hs X : Tree), (GpwCtxOK Ax hs → gpwTrue Ax X) →
    gpwTrue Ax (gpwChain hs X)
  | .leaf, X, h => h (fun i e he => by simp [gpwNth] at he)
  | .stem _, X, h => h (fun i e he => by simp [gpwNth] at he)
  | .fork e r, X, h => by
    show gpwTrue Ax (gpwQ (gpwEntK e) (gpwEntS e)) → gpwTrue Ax (gpwChain r X)
    intro he
    apply gpwChain_true r X
    intro hr
    apply h
    intro i e' hi
    cases i with
    | zero =>
      simp only [gpwNth, Option.some.injEq] at hi
      subst hi
      exact gpwQ_true.1 he
    | succ i => exact hr i e' hi

/-- **Soundness.** If every output of `Ax` is true, every sentence the checker
accepts (without hypotheses) is true. -/
theorem gpwSound {Ax : Tree} (hAx : GpwAxTrue Ax) : ∀ {ctx t s : Tree} {c : Nat},
    GpwChkR Ax ctx t s c → ctx = .leaf → gpwTrue Ax s := by
  intro ctx t s c h
  induction h with
  | k => intro _; exact fun a _ => a
  | s => intro _; exact fun h1 h2 h3 => h1 h3 (h2 h3)
  | mp _ _ ih1 ih2 => intro e; exact (ih1 e) (ih2 e)
  | run hv => intro _; exact ⟨_, hv⟩
  | nec hp hle _ =>
    intro e
    subst e
    exact gpwQ_true.2 ⟨_, _, hp, hle⟩
  | bc h1 h2 =>
    intro _
    rintro ⟨n', c', h3, h4⟩
    have e := gpvAp_det h3 h1
    subst e
    exact ⟨_, _, h2, h4⟩
  | tmpl hT hle _ =>
    intro _
    exact gpwChain_true _ _ (fun hc => gpwQ_true.2 (gpwPrv_mono hle (gpwFill hT hc)))
  | hyp he => intro e; subst e; simp [gpwNth] at he
  | ax hs => intro _; exact hAx _ _ _ hs

theorem gpwSound_prv {Ax : Tree} (hAx : GpwAxTrue Ax) {n : Nat} {s : Tree} :
    gpwPrv Ax n s → gpwTrue Ax s
  | ⟨_, _, h, _⟩ => gpwSound hAx h rfl

/-- The trivial axiom scheme: every output is `⊥ ⇒ ⊥`. -/
def gpwAx0 : Tree := .fork .leaf (gpwImp .leaf .leaf)

theorem gpwAx0_true : GpwAxTrue gpwAx0 := by
  intro n Y s h
  have e := gpvAp_K h
  subst e
  exact fun h => h

/-- **Consistency** for the trivial scheme: `⊥` has no proof. -/
theorem gpwConsistent0 (n : Nat) : ¬ gpwPrv gpwAx0 n .leaf :=
  fun h => gpwSound_prv gpwAx0_true h

/-! ## Bounded search is a finite enumeration -/

/-- A finite list containing every tree of size at most `n`. -/
def gpwAll : Nat → List Tree
  | 0 => []
  | n + 1 => .leaf :: ((gpwAll n).map .stem ++
      (gpwAll n).flatMap (fun a => (gpwAll n).map (fun b => .fork a b)))

theorem gpwAll_complete : ∀ (n : Nat) (t : Tree), t.size ≤ n → t ∈ gpwAll n
  | 0, t, h => by have := gpwSize_pos t; omega
  | n + 1, .leaf, _ => by simp [gpwAll]
  | n + 1, .stem a, h => by
    simp only [Tree.size] at h
    exact List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨a, gpwAll_complete n a (by omega), rfl⟩))
  | n + 1, .fork a b, h => by
    simp only [Tree.size] at h
    have := gpwSize_pos a
    have := gpwSize_pos b
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨a, gpwAll_complete n a (by omega),
        List.mem_map.2 ⟨b, gpwAll_complete n b (by omega), rfl⟩⟩))

/-- **Finitely many proofs of each cost**: every proof of cost at most `k` is in
the finite list `gpwAll k`. -/
theorem gpwPrv_finite {Ax t s : Tree} {c k : Nat} (h : GpwChkR Ax .leaf t s c) (hc : c ≤ k) :
    t ∈ gpwAll k :=
  gpwAll_complete k t (by rw [← gpwR_size h rfl]; exact hc)

/-- Accept `t` as a proof of `s` of cost at most `k`. -/
def gpwAccept (Ax : Tree) (k : Nat) (s t : Tree) : Bool :=
  match gpwChk Ax .leaf t with
  | some (s', c) => decide (s' = s) && decide (c ≤ k)
  | none => false

/-- **Bounded proof search**: check every tree of size at most `k`. -/
def gpwSearch (Ax : Tree) (k : Nat) (s : Tree) : Bool := (gpwAll k).any (gpwAccept Ax k s)

/-- **Bounded search is correct and complete.** -/
theorem gpwSearch_iff {Ax : Tree} {k : Nat} {s : Tree} : gpwSearch Ax k s = true ↔ gpwPrv Ax k s := by
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := List.any_eq_true.1 h
    cases hc : gpwChk Ax .leaf t with
    | none => simp [gpwAccept, hc] at ht
    | some p =>
      obtain ⟨s', c⟩ := p
      simp only [gpwAccept, hc, Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨rfl, hk⟩ := ht
      exact ⟨t, c, gpwChk_iff.1 hc, hk⟩
  · rintro ⟨t, c, h, hc⟩
    apply List.any_eq_true.2
    refine ⟨t, gpwPrv_finite h hc, ?_⟩
    simp [gpwAccept, gpwChk_of_R h, hc]

/-! ## The rules, with their costs -/

theorem gpwPrv_mp {Ax : Tree} {a b : Nat} {φ ψ : Tree} :
    gpwPrv Ax a (gpwImp φ ψ) → gpwPrv Ax b φ → gpwPrv Ax (a + b + 5) ψ
  | ⟨p, c1, hp, h1⟩, ⟨q, c2, hq, h2⟩ => ⟨_, _, .mp hp hq, by omega⟩

theorem gpwPrv_K (Ax φ ψ : Tree) : gpwPrv Ax (φ.size + ψ.size + 3) (gpwImp φ (gpwImp ψ φ)) :=
  ⟨_, _, .k .leaf φ ψ, Nat.le_refl _⟩

theorem gpwPrv_S (Ax φ ψ χ : Tree) :
    gpwPrv Ax (φ.size + ψ.size + χ.size + 5) (gpwSAx φ ψ χ) :=
  ⟨_, _, .s .leaf φ ψ χ, Nat.le_refl _⟩

/-- **Necessitation**: a proof of cost `n ≤ k` gives a proof of `□ₖ φ` of cost
`n + |gpwN k| + 7`. -/
theorem gpwPrv_nec {Ax : Tree} {n k : Nat} {φ : Tree} (h : gpwPrv Ax n φ) (hk : n ≤ k) :
    gpwPrv Ax (n + (gpwN k).size + 7) (gpwBx k φ) := by
  obtain ⟨p, c, hp, hc⟩ := h
  exact ⟨_, _, .nec (kN := gpwN k) hp (by rw [gpwVal_N]; omega), by omega⟩

/-- **Σ₁-completeness for runs**: a run of `n` steps has a proof of cost
`n + |f| + |x| + 8`. -/
theorem gpwPrv_run {Ax f x v : Tree} {n : Nat} (h : Tree.EvalC f x v n) :
    gpwPrv Ax (n + f.size + x.size + 8) (gpwEv f x v) := by
  have hv : Tree.ap (gpwFuel (Tree.num n)) f x = some v := by rw [gpwFuel_num]; exact h.ap
  refine ⟨_, _, .run hv, ?_⟩
  rw [gpwNum_size]; omega

theorem gpwPrv_bc {Ax kN f x g y r : Tree} {n m : Nat} (h1 : Tree.ap n f x = some r)
    (h2 : Tree.ap m g y = some r) :
    gpwPrv Ax (kN.size + n + f.size + x.size + m + g.size + y.size + 15)
      (gpwImp (gpwBox kN f x) (gpwBox kN g y)) := by
  have h1' : Tree.ap (gpwFuel (Tree.num n)) f x = some r := by rw [gpwFuel_num]; exact h1
  have h2' : Tree.ap (gpwFuel (Tree.num m)) g y = some r := by rw [gpwFuel_num]; exact h2
  refine ⟨_, _, .bc (kN := kN) h1' h2', ?_⟩
  rw [gpwNum_size, gpwNum_size]; omega

theorem gpwPrv_ax {Ax Y s : Tree} {n : Nat} (h : Tree.ap n Ax Y = some s) :
    gpwPrv Ax (n + Y.size + 12) s := by
  have h' : Tree.ap (gpwFuel (Tree.num n)) Ax Y = some s := by rw [gpwFuel_num]; exact h
  refine ⟨_, _, .ax h', ?_⟩
  rw [gpwNum_size]; omega

/-! ## The internal conditions, as instances of the generic rule -/

/-- The hypotheses `(a, φ ⇒ ψ)`, `(b, φ)` of distribution. -/
def gpwDistHs (a b : Nat) (φ ψ : Tree) : Tree :=
  .fork (.fork (gpwN a) (gpwImp φ ψ)) (.fork (.fork (gpwN b) φ) .leaf)

/-- **Distribution, derived**: the template `mp (hyp 0) (hyp 1)` under the
hypotheses `(a, φ ⇒ ψ)`, `(b, φ)`. -/
theorem gpwPrv_dist (Ax : Tree) (a b : Nat) (φ ψ : Tree) :
    gpwPrv Ax (2 * φ.size + ψ.size + (gpwN a).size + (gpwN b).size + (gpwN (a + b + 5)).size + 44)
      (gpwImp (gpwBx a (gpwImp φ ψ)) (gpwImp (gpwBx b φ) (gpwBx (a + b + 5) ψ))) := by
  have h0 : GpwChkR Ax (gpwDistHs a b φ ψ) (gpwPHyp (Tree.num 0)) (gpwImp φ ψ) (gpwVal (gpwN a)) :=
    GpwChkR.hyp (e := .fork (gpwN a) (gpwImp φ ψ)) rfl
  have h1 : GpwChkR Ax (gpwDistHs a b φ ψ) (gpwPHyp (Tree.num 1)) φ (gpwVal (gpwN b)) :=
    GpwChkR.hyp (e := .fork (gpwN b) φ) rfl
  have hT := GpwChkR.mp h0 h1
  have hS := GpwChkR.tmpl (ctx := .leaf) (kN := gpwN (a + b + 5)) hT
    (by simp only [gpwVal_N] <;> omega)
  refine ⟨_, _, hS, ?_⟩
  simp only [gpwDistHs, gpwImp, gpwPMP, gpwPHyp, Tree.num, Tree.size] <;> omega

/-- The grade shift of provability of provability: the size of the
necessitation node, numeral included. -/
def gpwGE (k : Nat) : Nat := (gpwN k).size + 7

/-- **Provability of provability, derived**: the template `nec (hyp 0)` under
the hypothesis `(k, φ)`: `⊢ □ₖ φ ⇒ □_{k + |gpwN k| + 7} □ₖ φ`. -/
theorem gpwPrv_intNec (Ax : Tree) (k : Nat) (φ : Tree) :
    gpwPrv Ax (φ.size + 2 * (gpwN k).size + (gpwN (k + gpwGE k)).size + 30)
      (gpwImp (gpwBx k φ) (gpwBx (k + gpwGE k) (gpwBx k φ))) := by
  have h0 : GpwChkR Ax (.fork (.fork (gpwN k) φ) .leaf) (gpwPHyp (Tree.num 0)) φ (gpwVal (gpwN k)) :=
    GpwChkR.hyp (e := .fork (gpwN k) φ) rfl
  have hT := GpwChkR.nec (kN := gpwN k) h0 (Nat.le_refl _)
  have hS := GpwChkR.tmpl (ctx := .leaf) (kN := gpwN (k + gpwGE k)) hT
    (by simp only [gpwVal_N, gpwGE] <;> omega)
  refine ⟨_, _, hS, ?_⟩
  simp only [gpwPNec, gpwPHyp, Tree.num, Tree.size] <;> omega

/-- **Monotonicity, derived**: the template `hyp 0` under `(a, φ)`, at grade `b`. -/
theorem gpwPrv_mono_box (Ax : Tree) {a b : Nat} (φ : Tree) (h : a ≤ b) :
    gpwPrv Ax (φ.size + (gpwN a).size + (gpwN b).size + 23)
      (gpwImp (gpwBx a φ) (gpwBx b φ)) := by
  have hT : GpwChkR Ax (.fork (.fork (gpwN a) φ) .leaf) (gpwPHyp (Tree.num 0)) φ
      (gpwVal (gpwN a)) :=
    GpwChkR.hyp (e := .fork (gpwN a) φ) rfl
  have hS := GpwChkR.tmpl (ctx := .leaf) (kN := gpwN b) hT (by simp only [gpwVal_N] <;> omega)
  refine ⟨_, _, hS, ?_⟩
  simp only [gpwPHyp, Tree.num, Tree.size] <;> omega

/-! ## The diagonal -/

/-- The body of the diagonal program, in the variable `x`:
`⌜box a (x x) ⇒ ψ⌝`. -/
def gpwDiagBody (a : Nat) (ψ : Tree) : Tree.Expr (Option Empty) :=
  gpvMkF (.const .leaf)
    (gpvMkF
      (gpvMkF (.const (.stem (.stem .leaf)))
        (gpvMkF (.const (gpwN a)) (gpvMkF (.var none) (.var none))))
      (.const ψ))

/-- The diagonal program `A = λx. ⌜box a (x x) ⇒ ψ⌝`. -/
def gpwDiagA (a : Nat) (ψ : Tree) : Tree :=
  Tree.Expr.lam (fun e : Empty => e.elim) (gpwDiagBody a ψ)

/-- The diagonal sentence `λ = (box a A A ⇒ ψ)`; `A A` computes `λ`. -/
def gpwFix (a : Nat) (ψ : Tree) : Tree := gpwImp (gpwBox (gpwN a) (gpwDiagA a ψ) (gpwDiagA a ψ)) ψ

theorem gpwDiag_body (a : Nat) (ψ v : Tree) :
    Tree.Expr.EvC (Tree.Expr.ext (fun e : Empty => e.elim) v) (gpwDiagBody a ψ)
      (gpwImp (gpwBox (gpwN a) v v) ψ) 10 := by
  have hx : Tree.Expr.EvC (Tree.Expr.ext (fun e : Empty => e.elim) v)
      (Tree.Expr.var none) v 0 := Tree.Expr.EvC.var none
  exact gpvEvC_cast
    (gpvMkF_ev (Tree.Expr.EvC.const _)
      (gpvMkF_ev
        (gpvMkF_ev (Tree.Expr.EvC.const _)
          (gpvMkF_ev (Tree.Expr.EvC.const _) (gpvMkF_ev hx hx)))
        (Tree.Expr.EvC.const _)))
    (by omega)

/-- `A A` computes the diagonal sentence in exactly 37 steps. -/
theorem gpwDiag_run (a : Nat) (ψ : Tree) :
    Tree.EvalC (gpwDiagA a ψ) (gpwDiagA a ψ) (gpwFix a ψ) 37 :=
  Tree.EvalC.cast (Tree.Expr.lam_cost (gpwDiag_body a ψ (gpwDiagA a ψ)))
    (by simp [gpwDiagBody, gpvMkF, Tree.Expr.overhead])

theorem gpwDiagA_size (a : Nat) (ψ : Tree) :
    (gpwDiagA a ψ).size ≤ (gpwN a).size + ψ.size + 60 := by
  simp only [gpwDiagA, gpwDiagBody, gpvMkF, Tree.Expr.lam, Tree.size]
  omega

theorem gpwFix_size (a : Nat) (ψ : Tree) :
    (gpwFix a ψ).size = (gpwN a).size + 2 * (gpwDiagA a ψ).size + ψ.size + 9 := by
  simp only [gpwFix, gpwImp, gpwBox, Tree.size]
  omega

/-- The propositional part of the system, as a `GpwProp`. -/
def gpwProp (Ax : Tree) : GpwProp where
  Sen := Tree
  imp := gpwImp
  Pf := gpwPrv Ax
  mono := fun h p => gpwPrv_mono h p
  sz := Tree.size
  κI := 3
  szImp := fun φ ψ => by simp only [gpwImp, Tree.size]; omega
  cMP := 5
  mp := gpwPrv_mp
  κK := 3
  axK := gpwPrv_K Ax
  κS := 5
  axS := gpwPrv_S Ax

/-- `□ₐ λ ⇒ box a A A`, by box congruence (1 and 37 steps). -/
theorem gpwDiag_bcF (Ax : Tree) (a : Nat) (ψ : Tree) :
    gpwPrv Ax ((gpwN a).size + 1 + (Tree.fork .leaf (gpwFix a ψ)).size + Tree.leaf.size + 37
        + (gpwDiagA a ψ).size + (gpwDiagA a ψ).size + 15)
      (gpwImp (gpwBx a (gpwFix a ψ)) (gpwBox (gpwN a) (gpwDiagA a ψ) (gpwDiagA a ψ))) :=
  gpwPrv_bc (kN := gpwN a) (gpvAp_K1 _ _) (gpwDiag_run a ψ).ap

/-- `box a A A ⇒ □ₐ λ`. -/
theorem gpwDiag_bcB (Ax : Tree) (a : Nat) (ψ : Tree) :
    gpwPrv Ax ((gpwN a).size + 37 + (gpwDiagA a ψ).size + (gpwDiagA a ψ).size + 1
        + (Tree.fork .leaf (gpwFix a ψ)).size + Tree.leaf.size + 15)
      (gpwImp (gpwBox (gpwN a) (gpwDiagA a ψ) (gpwDiagA a ψ)) (gpwBx a (gpwFix a ψ))) :=
  gpwPrv_bc (kN := gpwN a) (gpwDiag_run a ψ).ap (gpvAp_K1 _ _)

/-- **The diagonal, forwards**: `⊢ λ ⇒ (□ₐ λ ⇒ ψ)`. -/
theorem gpwDiagFwd (Ax : Tree) (a : Nat) (ψ : Tree) :
    gpwPrv Ax (300 * ψ.size + 300 * gpwB a + 6000)
      (gpwImp (gpwFix a ψ) (gpwImp (gpwBx a (gpwFix a ψ)) ψ)) := by
  have h := gpwSuf (gpwProp Ax) ψ (gpwDiag_bcF Ax a ψ)
  simp only [gpwProp] at h
  have e1 := gpwDiagA_size a ψ
  have e2 := gpwFix_size a ψ
  have e3 := gpwN_size a
  refine gpwPrv_mono ?_ h
  simp only [gpwBx, gpwQ, gpwBox, Tree.size] <;> omega

/-- **The diagonal, backwards**: `⊢ (□ₐ λ ⇒ ψ) ⇒ λ`. -/
theorem gpwDiagBwd (Ax : Tree) (a : Nat) (ψ : Tree) :
    gpwPrv Ax (300 * ψ.size + 300 * gpwB a + 6000)
      (gpwImp (gpwImp (gpwBx a (gpwFix a ψ)) ψ) (gpwFix a ψ)) := by
  have h := gpwSuf (gpwProp Ax) ψ (gpwDiag_bcB Ax a ψ)
  simp only [gpwProp] at h
  have e1 := gpwDiagA_size a ψ
  have e2 := gpwFix_size a ψ
  have e3 := gpwN_size a
  refine gpwPrv_mono ?_ h
  simp only [gpwBx, gpwQ, gpwBox, Tree.size] <;> omega

/-! ## The system as a sized graded provability system, and bounded Löb -/

/-- **The system over trees as a `GpwSys`**: sizes are node counts, numerals
binary, the internal conditions instances of `seal`. -/
def gpwSys (Ax : Tree) : GpwSys where
  toGpwProp := gpwProp Ax
  box := gpwBx
  B := gpwB
  B_mono := gpwB_mono
  κB := 9
  szBox := fun k φ => by
    have := gpwN_size k
    show (gpwBx k φ).size ≤ φ.size + gpwB k + 9
    simp only [gpwBx, gpwQ, gpwBox, Tree.size] <;> omega
  κN := 7
  nec := fun {n k φ} h hk => by
    have := gpwN_size k
    show gpwPrv Ax (n + gpwB k + 7) (gpwBx k φ)
    exact gpwPrv_mono (by omega) (gpwPrv_nec h hk)
  κM := 40
  boxMono := fun {a b} φ h => by
    have := gpwN_size a
    have := gpwN_size b
    show gpwPrv Ax (φ.size + gpwB a + gpwB b + 40) (gpwImp (gpwBx a φ) (gpwBx b φ))
    exact gpwPrv_mono (by omega) (gpwPrv_mono_box Ax φ h)
  gD := 5
  κDi := 60
  dist := fun a b φ ψ => by
    have := gpwN_size a
    have := gpwN_size b
    have := gpwN_size (a + b + 5)
    show gpwPrv Ax (2 * φ.size + ψ.size + gpwB a + gpwB b + gpwB (a + b + 5) + 60)
      (gpwImp (gpwBx a (gpwImp φ ψ)) (gpwImp (gpwBx b φ) (gpwBx (a + b + 5) ψ)))
    exact gpwPrv_mono (by omega) (gpwPrv_dist Ax a b φ ψ)
  gE := gpwGE
  κE := 7
  gE_le := fun k => by have := gpwN_size k; show gpwGE k ≤ gpwB k + 7; unfold gpwGE; omega
  κIn := 40
  intNec := fun k φ => by
    have := gpwN_size k
    have := gpwN_size (k + gpwGE k)
    show gpwPrv Ax (φ.size + 2 * gpwB k + gpwB (k + gpwGE k) + 40)
      (gpwImp (gpwBx k φ) (gpwBx (k + gpwGE k) (gpwBx k φ)))
    exact gpwPrv_mono (by omega) (gpwPrv_intNec Ax k φ)
  diag := gpwFix
  κL := 200
  szDiag := fun a ψ => by
    have e1 := gpwDiagA_size a ψ
    have e2 := gpwFix_size a ψ
    have e3 := gpwN_size a
    show (gpwFix a ψ).size ≤ 4 * ψ.size + 4 * gpwB a + 200
    omega
  κDg := 6000
  diagFwd := gpwDiagFwd Ax
  diagBwd := gpwDiagBwd Ax

theorem gpwSys_K (Ax : Tree) : gpwK (gpwSys Ax) = 6384 := by
  simp [gpwK, gpwSys, gpwProp]

/-- **Bounded Löb's theorem (provability) for the system over trees, costs =
sizes.** If `□ₖ ψ ⇒ ψ` has a proof of cost `m` and
`2m + 1700 |ψ| + 1800 gpwB k + 3192000 ≤ k`, then `ψ` has a proof of cost
`2m + 1100 |ψ| + 1200 gpwB k + 1915200`. -/
theorem gpwTreeLob {Ax ψ : Tree} {k m : Nat} (hH : gpwPrv Ax m (gpwImp (gpwBx k ψ) ψ))
    (hk : 2 * m + 1700 * ψ.size + 1800 * gpwB k + 3192000 ≤ k) :
    gpwPrv Ax (2 * m + 1100 * ψ.size + 1200 * gpwB k + 1915200) ψ := by
  have h := gpwLob (gpwSys Ax) (ψ := ψ) (k := k) (m := m) hH
    (by rw [gpwSys_K]; show 2 * m + 1700 * ψ.size + 1800 * gpwB k + 500 * 6384 ≤ k; omega)
  rw [gpwSys_K] at h
  have h' : gpwPrv Ax (2 * m + 1100 * ψ.size + 1200 * gpwB k + 300 * 6384) ψ := h
  exact gpwPrv_mono (by omega) h'

/-- **With an explicit threshold**: for every
`k ≥ 2 (2m + 1700 |ψ| + 3192000) + 64 · 1800²`. -/
theorem gpwTreeLob_thr {Ax ψ : Tree} {k m : Nat} (hH : gpwPrv Ax m (gpwImp (gpwBx k ψ) ψ))
    (hk : 2 * (2 * m + 1700 * ψ.size + 3192000) + 64 * 1800 * 1800 ≤ k) :
    gpwPrv Ax (2 * m + 1100 * ψ.size + 1200 * gpwB k + 1915200) ψ := by
  have h := gpwLogThr (Q := 1800) (gpwB_sq k) (by omega)
  exact gpwTreeLob hH (by omega)

/-- With soundness, `ψ` is true. -/
theorem gpwTreeLob_true {Ax ψ : Tree} (hAx : GpwAxTrue Ax) {k m : Nat}
    (hH : gpwPrv Ax m (gpwImp (gpwBx k ψ) ψ))
    (hk : 2 * m + 1700 * ψ.size + 1800 * gpwB k + 3192000 ≤ k) : gpwTrue Ax ψ :=
  gpwSound_prv hAx (gpwTreeLob hH hk)

/-- **Bounded second incompleteness**: `□ₖ ⊥ ⇒ ⊥` has no proof of cost `m`
once `2m + 1800 gpwB k + 3193700 ≤ k` (the size of `⊥` is 1). -/
theorem gpwTree_no_cheap_consistency {k m : Nat}
    (hk : 2 * m + 1700 + 1800 * gpwB k + 3192000 ≤ k) :
    ¬ gpwPrv gpwAx0 m (gpwImp (gpwBx k .leaf) .leaf) :=
  fun h => gpwConsistent0 _ (gpwTreeLob h (by simp only [Tree.size]; omega))

/-- The checker runs: distribution at grades 1 and 2 for `φ = ψ = ⊥`, derived
by the generic rule, is accepted by the kernel's evaluation of `gpwChk`. -/
example : gpwChk gpwAx0 .leaf
      (gpwPSeal (.fork (.fork (gpwN 1) (gpwImp .leaf .leaf)) (.fork (.fork (gpwN 2) .leaf) .leaf))
        (gpwN 8) (gpwPMP (gpwPHyp (Tree.num 0)) (gpwPHyp (Tree.num 1))))
    = some (gpwImp (gpwBx 1 (gpwImp .leaf .leaf)) (gpwImp (gpwBx 2 .leaf) (gpwBx 8 .leaf)), 61) := by
  decide +kernel

end Gat
end TreeCalculus

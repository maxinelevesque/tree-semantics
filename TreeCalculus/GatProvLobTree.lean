/-
# A provability logic over trees that talks about its own proofs, and its bounded Löb theorem

A small proof system whose sentences talk about tree evaluation and about its
own provability with a cost bound, a checker for its proofs, the derivability
conditions of `GatProvLob.GpvSys` with their costs, soundness for the reading
of the box as the system's own bounded provability, and so bounded Löb's
theorem for provability (Critch's form; not the guarded or graded Löb rules of
`Guard` and `GradedLob`) with explicit constants.

**Sentences** (`GpvSen`): `⊥`; `φ ⇒ ψ`; evaluation claims `ev f x v`
("applying `f` to `x` gives `v`"); boxes `box k f x` ("`f x` evaluates to the
code of a sentence that has a proof of cost at most `k`"); and the moves of
bots in the prisoner's dilemma, `play X Y` ("`X` cooperates against `Y`"),
used in `GatProvLobBot`. Sentences are coded as trees (`gpvEnc`, decoded by
`gpvDec`), so a box can name a sentence by a program that computes its code.
`gpvBx k φ` is the box of the quoted `φ`: the program `K ⌜φ⌝` applied to a leaf.

**Proofs** (`GpvPf`) are a datatype checked by a total, computable function
`gpvCheck` that returns the proved sentence. The cost `gpvCost` counts one per
inference and, for every evaluation the checker performs, its fuel: an
evaluation claim `ev f x v` is proved by running, with a proof of cost `n + 1`
when the run takes `n` steps (`gpvPrv_run`, from `EvalC`); a box is proved by
exhibiting the proof it talks about (`nec`, cost: the proof's cost plus the
fuel to compute the code, plus one). The other rules: K, S, a suffixing axiom,
modus ponens; `bcong` (two programs that evaluate to the same code give
equivalent boxes, checked by running both); and the internal axiom schemes
distribution `□ₐ(φ⇒ψ) ⇒ □_b φ ⇒ □_{a+b+1} ψ`, provability of provability
`□ₖ φ ⇒ □_{k+2} □ₖ φ`, and monotonicity `□ₐ φ ⇒ □_b φ` for `a ≤ b`; and the two
bot axioms of `GatProvLobBot`.

**Truth** (`gpvTrue`): evaluation claims by running (`Tree.ap`), implication
classically, and `box k f x` true when `f x` evaluates to the code of a sentence
with a proof of cost at most `k` (`gpvPrv`). **Soundness** (`gpvSound`): every
sentence the checker accepts is true. The internal axiom schemes are true
because the external rules hold with the stated costs: distribution because
modus ponens adds one, provability of provability because a proof of `φ` of
cost at most `k` is, inside the `nec` rule, a proof of `□ₖ φ` of cost at most
`k + 2`. So the system is consistent (`gpvConsistent`).

**The diagonal** is Gödel's, with tree application in place of substitution:
`gpvDiagA a ψ` is the closure (`Expr.lam`) of `x ↦ ⌜□ₐ(x x) ⇒ ψ⌝`, and applied
to itself it computes the code of `λ = gpvFix a ψ = (box a A A ⇒ ψ)` in exactly
37 steps of `EvalC`, whatever `a` and `ψ` (`gpvDiag_run`). With `bcong` this gives
`λ ⇔ (□ₐ λ ⇒ ψ)` at cost 41 in each direction.

**Bounded Löb, concretely.** The system is a `GpvSys` (`gpvTreeSys`) with
constants `cMP = cK = cS = 1`, `cNec = 2`, `cMono = cDist = cInt = 1`, `gD = 1`,
`gE = 2`, `cDiag = 41`, so `gpvLobSlack = 261` and `gpvLobCost m = 2m + 177`:

  `gpvPrv m (□ₖ ψ ⇒ ψ) → 2m + 261 ≤ k → gpvPrv (2m + 177) ψ`   (`gpvTreeLob`)

and, with soundness, `ψ` is true. With `ψ = ⊥` this is a bounded second
incompleteness theorem: `□ₖ ⊥ ⇒ ⊥` has no proof of cost `m` with
`2m + 261 ≤ k` (`gpvTree_no_cheap_consistency`).

* `GpvBot`, `GpvSen`, `gpvEnc`, `gpvDec`, `gpvDec_enc`, `gpvBx`   sentences and their codes
* `GpvPf`, `gpvCheck`, `gpvCost`, `gpvPrv`   proofs, the checker, costs, bounded provability
* `gpvPlays`, `gpvTrue`, `gpvBx_true`        the intended reading; `gpvTrue (gpvBx k φ) ↔ gpvPrv k φ`
* **`gpvSound`**, `gpvSound_prv`, **`gpvConsistent`**   soundness and consistency
* `gpvPrv_mp`, **`gpvPrv_nec`**, **`gpvPrv_run`**, `gpvPrv_bcong`   the external rules with costs
                                   (necessitation `gpvPrv n φ → n ≤ k → gpvPrv (n + 2) (gpvBx k φ)`;
                                   a run of `n` steps has a proof of cost `n + 1`)
* `gpvPrv_dist`, `gpvPrv_intNec`, `gpvPrv_boxMono`   the internal conditions (axiom schemes)
* `gpvDiagA`, `gpvFix`, **`gpvDiag_run`**, `gpvFixFwd`, `gpvFixBwd`   the diagonal, priced
* `gpvTreeSys`                     the system as a `GpvSys`
* **`gpvTreeLob`**, `gpvTreeLob_true`, **`gpvTree_no_cheap_consistency`**

Not proved here. The checker is a Lean function, not a tree: there is no tree
that checks these proofs, so the box is not read by running a tree, and no
exact cost of checking is given. The cost counts inferences and evaluation
fuel, not the size of the formulas in a proof (an axiom instance costs one
however large its formulas); Critch's resource is length in characters. The
internal derivability conditions (distribution, provability of provability,
monotonicity) are axiom schemes of the system: what is proved about them is
that they are true when the box is read as the system's own bounded
provability (soundness), which is the external rule with its cost. They are
not derived inside the system from a description of its checker, as in
arithmetic, where they come from formalized Σ₁-completeness; the system has no
quantifiers and no arithmetic in which such a derivation could be carried out.
The diagonal is the self-application of a closure, not `fixD`. Only the quoted
boxes `gpvBx` enter the derivability conditions; boxes naming a sentence by
another program are related to them only through `bcong`.
-/
import TreeCalculus.Programs
import TreeCalculus.GatProvLob

namespace TreeCalculus
namespace Gat

/-! ## Sentences and their codes -/

/-- Bots for the prisoner's dilemma: a tree, which cooperates against `Y` when
it maps the code of `Y` to a leaf, or FairBot with budget `k` (`GatProvLobBot`). -/
inductive GpvBot where
  | prog (t : Tree)
  | fair (k : Nat)
  deriving DecidableEq

/-- Sentences: falsity, implication, evaluation claims, boxes naming a sentence
by a program that computes its code, and moves of bots. -/
inductive GpvSen where
  | bot
  | imp (φ ψ : GpvSen)
  | ev (f x v : Tree)
  | box (k : Nat) (f x : Tree)
  | play (X Y : GpvBot)
  deriving DecidableEq

/-- Unary numerals. -/
def gpvNum : Nat → Tree
  | 0 => .leaf
  | n + 1 => .stem (gpvNum n)

def gpvNumDec : Tree → Option Nat
  | .leaf => some 0
  | .stem t => (gpvNumDec t).map (· + 1)
  | .fork _ _ => none

theorem gpvNumDec_num : ∀ n, gpvNumDec (gpvNum n) = some (n : Nat)
  | 0 => rfl
  | n + 1 => by simp [gpvNum, gpvNumDec, gpvNumDec_num n]

/-- The code of a bot. -/
def gpvBotEnc : GpvBot → Tree
  | .prog t => .stem t
  | .fair k => .fork .leaf (gpvNum k)

def gpvBotDec : Tree → Option GpvBot
  | .stem t => some (.prog t)
  | .fork .leaf n => (gpvNumDec n).map GpvBot.fair
  | _ => none

theorem gpvBotDec_enc : ∀ X, gpvBotDec (gpvBotEnc X) = some X
  | .prog _ => rfl
  | .fair k => by simp [gpvBotEnc, gpvBotDec, gpvNumDec_num]

/-- The code of a sentence. -/
def gpvEnc : GpvSen → Tree
  | .bot => .leaf
  | .imp φ ψ => .fork .leaf (.fork (gpvEnc φ) (gpvEnc ψ))
  | .ev f x v => .fork (.stem .leaf) (.fork f (.fork x v))
  | .box k f x => .fork (.stem (.stem .leaf)) (.fork (gpvNum k) (.fork f x))
  | .play X Y => .fork (.stem (.stem (.stem .leaf))) (.fork (gpvBotEnc X) (gpvBotEnc Y))

/-- Decoding. -/
def gpvDec : Tree → Option GpvSen
  | .leaf => some .bot
  | .fork .leaf (.fork a b) =>
    match gpvDec a, gpvDec b with
    | some φ, some ψ => some (.imp φ ψ)
    | _, _ => none
  | .fork (.stem .leaf) (.fork f (.fork x v)) => some (.ev f x v)
  | .fork (.stem (.stem .leaf)) (.fork n (.fork f x)) =>
    (gpvNumDec n).map (fun k => GpvSen.box k f x)
  | .fork (.stem (.stem (.stem .leaf))) (.fork X Y) =>
    match gpvBotDec X, gpvBotDec Y with
    | some X, some Y => some (.play X Y)
    | _, _ => none
  | _ => none

theorem gpvDec_enc : ∀ φ, gpvDec (gpvEnc φ) = some φ
  | .bot => by simp [gpvEnc, gpvDec]
  | .imp φ ψ => by simp [gpvEnc, gpvDec, gpvDec_enc φ, gpvDec_enc ψ]
  | .ev f x v => by simp [gpvEnc, gpvDec]
  | .box k f x => by simp [gpvEnc, gpvDec, gpvNumDec_num]
  | .play X Y => by simp [gpvEnc, gpvDec, gpvBotDec_enc]

/-- The box of a quoted sentence: `□ₖ φ` names `φ` by the program `K ⌜φ⌝`,
applied to a leaf. -/
def gpvBx (k : Nat) (φ : GpvSen) : GpvSen := .box k (.fork .leaf (gpvEnc φ)) .leaf

/-! ## Proofs, the checker, costs -/

/-- Proofs. -/
inductive GpvPf where
  /-- `φ ⇒ ψ ⇒ φ` -/
  | axK (φ ψ : GpvSen)
  /-- `(φ ⇒ ψ ⇒ χ) ⇒ (φ ⇒ ψ) ⇒ φ ⇒ χ` -/
  | axS (φ ψ χ : GpvSen)
  /-- `(φ ⇒ ψ) ⇒ (ψ ⇒ χ) ⇒ φ ⇒ χ` -/
  | axSuf (φ ψ χ : GpvSen)
  | mp (p q : GpvPf)
  /-- `ev f x v`, checked by running `f x` with fuel `n`. -/
  | run (f x v : Tree) (n : Nat)
  /-- `box k f x`, from a proof of cost at most `k` of the sentence whose code
  `f x` computes with fuel `n`. -/
  | nec (k : Nat) (f x : Tree) (n : Nat) (p : GpvPf)
  /-- `box k f x ⇒ box k g y`, when `f x` (fuel `n`) and `g y` (fuel `m`) give
  the same code. -/
  | bcong (k : Nat) (f x g y : Tree) (n m : Nat)
  /-- `□ₐ(φ ⇒ ψ) ⇒ □_b φ ⇒ □_{a+b+1} ψ` -/
  | dist (a b : Nat) (φ ψ : GpvSen)
  /-- `□ₖ φ ⇒ □_{k+2} □ₖ φ` -/
  | intNec (k : Nat) (φ : GpvSen)
  /-- `□ₐ φ ⇒ □_b φ`, for `a ≤ b` -/
  | boxMono (a b : Nat) (φ : GpvSen)
  /-- FairBot's definition: `□ₖ (play Y (fair k)) ⇒ play (fair k) Y` -/
  | fair (k : Nat) (Y : GpvBot)
  /-- A tree bot's move is its run: `ev t ⌜Y⌝ leaf ⇒ play (prog t) Y` -/
  | prog (t : Tree) (Y : GpvBot)

/-- The cost of a proof: one per inference, plus the fuel of every run. -/
def gpvCost : GpvPf → Nat
  | .mp p q => gpvCost p + gpvCost q + 1
  | .run _ _ _ n => n + 1
  | .nec _ _ _ n p => n + gpvCost p + 1
  | .bcong _ _ _ _ _ n m => n + m + 1
  | _ => 1

theorem gpvCost_pos : ∀ p : GpvPf, 1 ≤ gpvCost p := by
  intro p; cases p <;> simp [gpvCost] <;> omega

/-- **The checker**: the sentence a proof proves, if any. -/
def gpvCheck : GpvPf → Option GpvSen
  | .axK φ ψ => some (.imp φ (.imp ψ φ))
  | .axS φ ψ χ => some (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | .axSuf φ ψ χ => some (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ)))
  | .mp p q =>
    match gpvCheck p, gpvCheck q with
    | some (.imp A B), some A' => if A = A' then some B else none
    | _, _ => none
  | .run f x v n => if Tree.ap n f x = some v then some (.ev f x v) else none
  | .nec k f x n p =>
    match Tree.ap n f x with
    | some c =>
      match gpvDec c, gpvCheck p with
      | some φ, some φ' => if φ = φ' ∧ gpvCost p ≤ k then some (.box k f x) else none
      | _, _ => none
    | none => none
  | .bcong k f x g y n m =>
    match Tree.ap n f x, Tree.ap m g y with
    | some c, some c' => if c = c' then some (.imp (.box k f x) (.box k g y)) else none
    | _, _ => none
  | .dist a b φ ψ => some (.imp (gpvBx a (.imp φ ψ)) (.imp (gpvBx b φ) (gpvBx (a + b + 1) ψ)))
  | .intNec k φ => some (.imp (gpvBx k φ) (gpvBx (k + 2) (gpvBx k φ)))
  | .boxMono a b φ => if a ≤ b then some (.imp (gpvBx a φ) (gpvBx b φ)) else none
  | .fair k Y => some (.imp (gpvBx k (.play Y (.fair k))) (.play (.fair k) Y))
  | .prog t Y => some (.imp (.ev t (gpvBotEnc Y) .leaf) (.play (.prog t) Y))

/-- **Bounded provability**: `φ` has a proof of cost at most `n`. -/
def gpvPrv (n : Nat) (φ : GpvSen) : Prop := ∃ p, gpvCheck p = some φ ∧ gpvCost p ≤ n

theorem gpvPrv_mono {n m : Nat} {φ : GpvSen} (h : n ≤ m) : gpvPrv n φ → gpvPrv m φ
  | ⟨p, hp, hc⟩ => ⟨p, hp, by omega⟩

/-! ## The intended reading -/

/-- Moves: a tree bot cooperates against `Y` when it maps `Y`'s code to a leaf;
FairBot with budget `k` cooperates against `Y` when it has a proof of cost at
most `k` that `Y` cooperates against it. -/
def gpvPlays : GpvBot → GpvBot → Prop
  | .prog t, Y => ∃ n, Tree.ap n t (gpvBotEnc Y) = some .leaf
  | .fair k, Y => gpvPrv k (.play Y (.fair k))

/-- Truth. The box is read as the system's own bounded provability. -/
def gpvTrue : GpvSen → Prop
  | .bot => False
  | .imp φ ψ => gpvTrue φ → gpvTrue ψ
  | .ev f x v => ∃ n, Tree.ap n f x = some v
  | .box k f x => ∃ n c φ, Tree.ap n f x = some c ∧ gpvDec c = some φ ∧ gpvPrv k φ
  | .play X Y => gpvPlays X Y

theorem gpvAp_det {n m : Nat} {f x c c' : Tree} (h : Tree.ap n f x = some c)
    (h' : Tree.ap m f x = some c') : c = c' := by
  have e1 := Tree.ap_mono_le (Nat.le_max_left n m) h
  have e2 := Tree.ap_mono_le (Nat.le_max_right n m) h'
  rw [e1] at e2
  exact Option.some.inj e2

theorem gpvAp_K {n : Nat} {y z c : Tree} (h : Tree.ap n (.fork .leaf y) z = some c) : c = y := by
  cases n with
  | zero => simp [Tree.ap] at h
  | succ n => simp [Tree.ap] at h; exact h.symm

theorem gpvAp_K1 (y z : Tree) : Tree.ap 1 (.fork .leaf y) z = some y := rfl

/-- The quoted box is true exactly when the sentence is provable within the grade. -/
theorem gpvBx_true {k : Nat} {φ : GpvSen} : gpvTrue (gpvBx k φ) ↔ gpvPrv k φ := by
  constructor
  · rintro ⟨n, c, φ', h1, h2, h3⟩
    have e := gpvAp_K h1
    subst e
    rw [gpvDec_enc] at h2
    cases h2
    exact h3
  · intro h
    exact ⟨1, gpvEnc φ, φ, gpvAp_K1 _ _, gpvDec_enc φ, h⟩

/-! ## The external rules, with their costs -/

theorem gpvPrv_mp {a b : Nat} {φ ψ : GpvSen} : gpvPrv a (.imp φ ψ) → gpvPrv b φ →
    gpvPrv (a + b + 1) ψ
  | ⟨p, hp, hpc⟩, ⟨q, hq, hqc⟩ =>
    ⟨.mp p q, by simp [gpvCheck, hp, hq], by simp [gpvCost]; omega⟩

theorem gpvPrv_axK (φ ψ : GpvSen) : gpvPrv 1 (.imp φ (.imp ψ φ)) :=
  ⟨.axK φ ψ, rfl, Nat.le_refl _⟩

theorem gpvPrv_axS (φ ψ χ : GpvSen) :
    gpvPrv 1 (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) :=
  ⟨.axS φ ψ χ, rfl, Nat.le_refl _⟩

theorem gpvPrv_axSuf (φ ψ χ : GpvSen) :
    gpvPrv 1 (.imp (.imp φ ψ) (.imp (.imp ψ χ) (.imp φ χ))) :=
  ⟨.axSuf φ ψ χ, rfl, Nat.le_refl _⟩

/-- **Bounded necessitation.** A proof of cost `n ≤ k` gives a proof of `□ₖ φ` of
cost `n + 2`. -/
theorem gpvPrv_nec {n k : Nat} {φ : GpvSen} (h : gpvPrv n φ) (hk : n ≤ k) :
    gpvPrv (n + 2) (gpvBx k φ) := by
  obtain ⟨p, hp, hc⟩ := h
  have h2 : gpvCost p ≤ k := by omega
  refine ⟨.nec k (.fork .leaf (gpvEnc φ)) .leaf 1 p, ?_, ?_⟩
  · simp [gpvCheck, gpvAp_K1, gpvDec_enc, hp, h2, gpvBx]
  · simp [gpvCost]; omega

/-- **Σ₁-completeness for runs, with the cost of the run.** A run of `n` steps has
a proof of cost `n + 1`. -/
theorem gpvPrv_run {f x v : Tree} {n : Nat} (h : Tree.EvalC f x v n) :
    gpvPrv (n + 1) (.ev f x v) :=
  ⟨.run f x v n, by simp [gpvCheck, h.ap], Nat.le_refl _⟩

theorem gpvPrv_bcong (k : Nat) {f x g y c : Tree} {n m : Nat} (h1 : Tree.ap n f x = some c)
    (h2 : Tree.ap m g y = some c) : gpvPrv (n + m + 1) (.imp (.box k f x) (.box k g y)) :=
  ⟨.bcong k f x g y n m, by simp [gpvCheck, h1, h2], Nat.le_refl _⟩

/-- Internal distribution (an axiom scheme). -/
theorem gpvPrv_dist (a b : Nat) (φ ψ : GpvSen) :
    gpvPrv 1 (.imp (gpvBx a (.imp φ ψ)) (.imp (gpvBx b φ) (gpvBx (a + b + 1) ψ))) :=
  ⟨.dist a b φ ψ, rfl, Nat.le_refl _⟩

/-- Internal necessitation, provability of provability (an axiom scheme). -/
theorem gpvPrv_intNec (k : Nat) (φ : GpvSen) :
    gpvPrv 1 (.imp (gpvBx k φ) (gpvBx (k + 2) (gpvBx k φ))) :=
  ⟨.intNec k φ, rfl, Nat.le_refl _⟩

/-- Internal monotonicity (an axiom scheme). -/
theorem gpvPrv_boxMono {a b : Nat} (φ : GpvSen) (h : a ≤ b) :
    gpvPrv 1 (.imp (gpvBx a φ) (gpvBx b φ)) :=
  ⟨.boxMono a b φ, by simp [gpvCheck, h], Nat.le_refl _⟩

/-! ## Soundness -/

/-- **Soundness.** Every sentence the checker accepts is true, the box read as
the system's own bounded provability. -/
theorem gpvSound : ∀ (p : GpvPf) {φ : GpvSen}, gpvCheck p = some φ → gpvTrue φ := by
  intro p
  induction p with
  | axK φ ψ =>
    intro φ0 h
    simp only [gpvCheck, Option.some.injEq] at h
    subst h
    exact fun a _ => a
  | axS φ ψ χ =>
    intro φ0 h
    simp only [gpvCheck, Option.some.injEq] at h
    subst h
    exact fun h1 h2 h3 => h1 h3 (h2 h3)
  | axSuf φ ψ χ =>
    intro φ0 h
    simp only [gpvCheck, Option.some.injEq] at h
    subst h
    exact fun h1 h2 h3 => h2 (h1 h3)
  | mp p q ihp ihq =>
    intro φ0 h
    cases hp : gpvCheck p with
    | none => simp [gpvCheck, hp] at h
    | some s =>
      cases hq : gpvCheck q with
      | none => cases s <;> simp [gpvCheck, hp, hq] at h
      | some A' =>
        cases s with
        | imp A B =>
          by_cases he : A = A'
          · subst he
            simp [gpvCheck, hp, hq] at h
            subst h
            exact (ihp hp) (ihq hq)
          · simp [gpvCheck, hp, hq, he] at h
        | bot => simp [gpvCheck, hp, hq] at h
        | ev => simp [gpvCheck, hp, hq] at h
        | box => simp [gpvCheck, hp, hq] at h
        | play => simp [gpvCheck, hp, hq] at h
  | run f x v n =>
    intro φ0 h
    by_cases hr : Tree.ap n f x = some v
    · simp [gpvCheck, hr] at h
      subst h
      exact ⟨n, hr⟩
    · simp [gpvCheck, hr] at h
  | nec k f x n p ih =>
    intro φ0 h
    cases hc : Tree.ap n f x with
    | none => simp [gpvCheck, hc] at h
    | some c =>
      cases hd : gpvDec c with
      | none => simp [gpvCheck, hc, hd] at h
      | some ψ =>
        cases hp : gpvCheck p with
        | none => simp [gpvCheck, hc, hd, hp] at h
        | some ψ' =>
          by_cases he : ψ = ψ'
          · subst he
            by_cases hk : gpvCost p ≤ k
            · simp [gpvCheck, hc, hd, hp, hk] at h
              subst h
              exact ⟨n, c, ψ, hc, hd, p, hp, hk⟩
            · simp [gpvCheck, hc, hd, hp, hk] at h
          · simp [gpvCheck, hc, hd, hp, he] at h
  | bcong k f x g y n m =>
    intro φ0 h
    cases h1 : Tree.ap n f x with
    | none => simp [gpvCheck, h1] at h
    | some c =>
      cases h2 : Tree.ap m g y with
      | none => simp [gpvCheck, h1, h2] at h
      | some c' =>
        by_cases he : c = c'
        · subst he
          simp [gpvCheck, h1, h2] at h
          subst h
          intro hb
          obtain ⟨n', c'', ψ, h3, h4, h5⟩ := hb
          have e := gpvAp_det h3 h1
          subst e
          exact ⟨m, c'', ψ, h2, h4, h5⟩
        · simp [gpvCheck, h1, h2, he] at h
  | dist a b φ ψ =>
    intro φ0 h
    simp only [gpvCheck, Option.some.injEq] at h
    subst h
    intro h1 h2
    exact gpvBx_true.2 (gpvPrv_mp (gpvBx_true.1 h1) (gpvBx_true.1 h2))
  | intNec k φ =>
    intro φ0 h
    simp only [gpvCheck, Option.some.injEq] at h
    subst h
    intro h1
    exact gpvBx_true.2 (gpvPrv_nec (gpvBx_true.1 h1) (Nat.le_refl k))
  | boxMono a b φ =>
    intro φ0 h
    by_cases hab : a ≤ b
    · simp [gpvCheck, hab] at h
      subst h
      intro h1
      exact gpvBx_true.2 (gpvPrv_mono hab (gpvBx_true.1 h1))
    · simp [gpvCheck, hab] at h
  | fair k Y =>
    intro φ0 h
    simp only [gpvCheck, Option.some.injEq] at h
    subst h
    intro h1
    exact gpvBx_true.1 h1
  | prog t Y =>
    intro φ0 h
    simp only [gpvCheck, Option.some.injEq] at h
    subst h
    intro h1
    exact h1

theorem gpvSound_prv {n : Nat} {φ : GpvSen} : gpvPrv n φ → gpvTrue φ
  | ⟨p, hp, _⟩ => gpvSound p hp

/-- **Consistency**: `⊥` has no proof, at any cost. -/
theorem gpvConsistent (n : Nat) : ¬ gpvPrv n .bot := gpvSound_prv

/-! ## The diagonal, priced -/

/-- `p q ↦ △ p q`, which evaluates to `fork p q` in two steps. -/
def gpvMkF {V : Type} (p q : Tree.Expr V) : Tree.Expr V := .app (.app (.const .leaf) p) q

/-- The body of the diagonal program, in the variable `x`:
`⌜□ₐ(x x) ⇒ ψ⌝ = fork leaf (fork (fork tag (fork ⌜a⌝ (fork x x))) ⌜ψ⌝)`. -/
def gpvDiagBody (a : Nat) (ψ : GpvSen) : Tree.Expr (Option Empty) :=
  gpvMkF (.const .leaf)
    (gpvMkF
      (gpvMkF (.const (.stem (.stem .leaf)))
        (gpvMkF (.const (gpvNum a)) (gpvMkF (.var none) (.var none))))
      (.const (gpvEnc ψ)))

/-- The diagonal program `A = λx. ⌜□ₐ(x x) ⇒ ψ⌝`. -/
def gpvDiagA (a : Nat) (ψ : GpvSen) : Tree :=
  Tree.Expr.lam (fun e : Empty => e.elim) (gpvDiagBody a ψ)

/-- The diagonal sentence `λ = (box a A A ⇒ ψ)`: `A A` computes `⌜λ⌝`. -/
def gpvFix (a : Nat) (ψ : GpvSen) : GpvSen := .imp (.box a (gpvDiagA a ψ) (gpvDiagA a ψ)) ψ

theorem gpvEvC_cast {V : Type} {ρ : V → Tree} {e : Tree.Expr V} {r : Tree} {n m : Nat}
    (h : Tree.Expr.EvC ρ e r n) (he : n = m) : Tree.Expr.EvC ρ e r m := he ▸ h

theorem gpvMkF_ev {V : Type} {ρ : V → Tree} {p q : Tree.Expr V} {a b : Tree} {n1 n2 : Nat}
    (h1 : Tree.Expr.EvC ρ p a n1) (h2 : Tree.Expr.EvC ρ q b n2) :
    Tree.Expr.EvC ρ (gpvMkF p q) (.fork a b) (n1 + n2 + 2) :=
  gpvEvC_cast
    (Tree.Expr.EvC.app (Tree.Expr.EvC.app (Tree.Expr.EvC.const Tree.leaf) h1 (Tree.EvalC.leaf a))
      h2 (Tree.EvalC.stem a b))
    (by omega)

theorem gpvDiag_body (a : Nat) (ψ : GpvSen) (v : Tree) :
    Tree.Expr.EvC (Tree.Expr.ext (fun e : Empty => e.elim) v) (gpvDiagBody a ψ)
      (gpvEnc (.imp (.box a v v) ψ)) 10 := by
  have hx : Tree.Expr.EvC (Tree.Expr.ext (fun e : Empty => e.elim) v)
      (Tree.Expr.var none) v 0 := Tree.Expr.EvC.var none
  exact gpvEvC_cast
    (gpvMkF_ev (Tree.Expr.EvC.const _)
      (gpvMkF_ev
        (gpvMkF_ev (Tree.Expr.EvC.const _)
          (gpvMkF_ev (Tree.Expr.EvC.const _) (gpvMkF_ev hx hx)))
        (Tree.Expr.EvC.const _)))
    (by omega)

/-- **The price of the diagonal.** `A A` computes the code of `λ` in exactly 37
steps, whatever the grade and the sentence. -/
theorem gpvDiag_run (a : Nat) (ψ : GpvSen) :
    Tree.EvalC (gpvDiagA a ψ) (gpvDiagA a ψ) (gpvEnc (gpvFix a ψ)) 37 :=
  Tree.EvalC.cast (Tree.Expr.lam_cost (gpvDiag_body a ψ (gpvDiagA a ψ)))
    (by simp [gpvDiagBody, gpvMkF, Tree.Expr.overhead])

theorem gpvDiag_ap (a : Nat) (ψ : GpvSen) :
    Tree.ap 37 (gpvDiagA a ψ) (gpvDiagA a ψ) = some (gpvEnc (gpvFix a ψ)) :=
  (gpvDiag_run a ψ).ap

/-- The checker runs: the step `□₀ (A A) ⇒ □₀ λ` of the diagonal for `a = 0`,
`ψ = ⊥`, checked by evaluating `A A` (37 steps) and `K ⌜λ⌝` on a leaf. -/
example : gpvCheck (.bcong 0 (gpvDiagA 0 .bot) (gpvDiagA 0 .bot)
      (.fork .leaf (gpvEnc (gpvFix 0 .bot))) .leaf 37 1)
    = some (.imp (.box 0 (gpvDiagA 0 .bot) (gpvDiagA 0 .bot)) (gpvBx 0 (gpvFix 0 .bot))) := by
  decide +kernel

/-- The diagonal, forwards: `⊢₄₁ λ ⇒ (□ₐ λ ⇒ ψ)`. -/
theorem gpvFixFwd (a : Nat) (ψ : GpvSen) :
    gpvPrv 41 (.imp (gpvFix a ψ) (.imp (gpvBx a (gpvFix a ψ)) ψ)) :=
  gpvPrv_mp (gpvPrv_axSuf _ _ ψ) (gpvPrv_bcong a (gpvAp_K1 _ _) (gpvDiag_ap a ψ))

/-- The diagonal, backwards: `⊢₄₁ (□ₐ λ ⇒ ψ) ⇒ λ`. -/
theorem gpvFixBwd (a : Nat) (ψ : GpvSen) :
    gpvPrv 41 (.imp (.imp (gpvBx a (gpvFix a ψ)) ψ) (gpvFix a ψ)) :=
  gpvPrv_mp (gpvPrv_axSuf _ _ ψ) (gpvPrv_bcong a (gpvDiag_ap a ψ) (gpvAp_K1 _ _))

/-! ## The system as a graded provability system, and bounded Löb -/

/-- The proof system over trees as a `GpvSys`. -/
def gpvTreeSys : GpvSys where
  Sen := GpvSen
  imp := .imp
  box := gpvBx
  Pf := gpvPrv
  mono := fun h p => gpvPrv_mono h p
  cMP := 1
  mp := gpvPrv_mp
  cK := 1
  axK := gpvPrv_axK
  cS := 1
  axS := gpvPrv_axS
  cNec := 2
  nec := gpvPrv_nec
  cMono := 1
  boxMono := gpvPrv_boxMono
  gD := 1
  cDist := 1
  dist := gpvPrv_dist
  gE := 2
  cInt := 1
  intNec := gpvPrv_intNec
  diag := gpvFix
  cDiag := 41
  diagFwd := gpvFixFwd
  diagBwd := gpvFixBwd

theorem gpvTreeSys_slack : gpvLobSlack gpvTreeSys = 261 := rfl

theorem gpvTreeSys_cost (m : Nat) : gpvLobCost gpvTreeSys m = 2 * m + 177 := by
  show 2 * m + 2 * 66 + 41 + 2 + 2 * 1 = 2 * m + 177
  omega

/-- **Bounded Löb's theorem (provability) for the system over trees.** If
`□ₖ ψ ⇒ ψ` has a proof of cost `m` and `2m + 261 ≤ k`, then `ψ` has a proof of
cost `2m + 177`. -/
theorem gpvTreeLob {ψ : GpvSen} {k m : Nat} (hH : gpvPrv m (.imp (gpvBx k ψ) ψ))
    (hk : 2 * m + 261 ≤ k) : gpvPrv (2 * m + 177) ψ := by
  have h := gpvLob_simple gpvTreeSys (ψ := ψ) (k := k) (m := m) hH (by rw [gpvTreeSys_slack]; exact hk)
  rw [gpvTreeSys_cost] at h
  exact h

/-- With soundness: under the same hypotheses `ψ` is true. -/
theorem gpvTreeLob_true {ψ : GpvSen} {k m : Nat} (hH : gpvPrv m (.imp (gpvBx k ψ) ψ))
    (hk : 2 * m + 261 ≤ k) : gpvTrue ψ :=
  gpvSound_prv (gpvTreeLob hH hk)

/-- **Bounded second incompleteness.** The consistency statement `□ₖ ⊥ ⇒ ⊥` has
no proof of cost `m` when `2m + 261 ≤ k`. -/
theorem gpvTree_no_cheap_consistency {k m : Nat} (hk : 2 * m + 261 ≤ k) :
    ¬ gpvPrv m (.imp (gpvBx k .bot) .bot) :=
  fun h => gpvConsistent _ (gpvTreeLob h hk)

end Gat
end TreeCalculus

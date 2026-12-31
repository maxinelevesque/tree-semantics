/-
# A reflective reversible tree calculus in six rules: the rules and the contract

Definitions and basic facts for the six-rule calculus summarised in `RevTCDesign`.
It is the calculus of `RevTCCore` with its three `tri` rules removed and two body
shapes reassigned. Programs are trees read by shape, `rtcRev` (swap the markers `△`
and `△△` of `(△, q)` and `(△△, q)`) is the reversal, `△` is `eval`, and backward
runs come from `sym`, exactly as there.

**Rules.** `RtdApply p x p' y`: applying `p` to `x` gives the pair `(p', y)`.

| rule  | program                  | input          | output program            | output     | premise                   |
|-------|--------------------------|----------------|---------------------------|------------|---------------------------|
| sym   | `p'`                     | `y`            | `p`                       | `x`        | `p x ⇒ p' y`              |
| eval  | `△`                      | `(c, x)`       | `△`                       | `(c', y)`  | `c x ⇒ c' y`              |
| stem  | `(△, △)`                 | `x`            | `(△△, △)`                 | `△x`       |                           |
| rot   | `(△, (△, a))`            | `(u, (v, w))`  | `(△△, (△, a))`            | `(w, y)`   | `a (u, v) ⇒ _ y`          |
| seq   | `(△, (△k, (a, b)))`      | `x`            | `(△△, (△k, (a, b)))`      | `z`        | `a x ⇒ _ y`, `b y ⇒ _ z`  |
| push  | `(△, ((k₁, k₂), u))`     | `x`            | `(△△, ((k₁, k₂), u))`     | `(u, x)`   |                           |

A fork body `(τ, s)` is a *case on its left part* `τ`, which is never run: `τ = △`
gives `rot`, a stem `τ = △k` gives `seq` (reading its two parts from `s`), a fork
gives `push s`. The body `△` is `stem`; bodies `△u` have no runs. So `eval`, run
on a program `(△, (t, s))` built from data `t`, applies `rot`, `seq` or `push`
according to the shape of `t` and returns `t` untouched in the reversed program: that
is how `RevTCDesignTri` branches without a `tri` rule.

**What is proved here.**

* `RtdApply`                       **the six rules**
* `rtdApply_rev`                   the output program is always `rtcRev p`
* `rtdBody`, `rtdStep`, `rtdRun_iff_step`   the rules as a syntax-directed interpreter
* `rtdRun_det`, `rtdRun_inj`, `rtdApply_det`   **every tree denotes a partial injection**
* `rtd_contract`                   **apply undoes itself, with `flip` the identity**
* `rtdRun_rev_iff`                 running `rtcRev p` is running `p` backwards
* `RtdN`, `RtdRunN`, `rtdRunN_step`, `rtdRun_iff_exists_runN`   derivations with a height
* `rtdId`, `rtdPop`, `rtdFlipOn`, `rtdSwap`, `rtdOn`, `rtdAssocInv`, `rtdAssoc`, `rtdXchg`,
  `rtdMk`, `rtdUnmk`               derived programs, each with an exact `iff` lemma
* `rtdUncall_iff`, `rtdCopy_iff`   reflection: running a program from the data backwards;
                                   copying a tree

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.RevTCLoop

namespace TreeCalculus
namespace RevTC
open Tree

/-! ## The rules -/

/-- **The six-rule calculus.** `RtdApply p x p' y`: the tree `p` applied to `x` gives
the program `p'` (always `rtcRev p`) and the output `y`. -/
inductive RtdApply : Tree → Tree → Tree → Tree → Prop where
  /-- Apply undoes itself. -/
  | sym {p x p' y : Tree} : RtdApply p x p' y → RtdApply p' y p x
  /-- `△` runs the program on the left of its input on the right part. -/
  | eval {c x c' y : Tree} : RtdApply c x c' y → RtdApply leaf (fork c x) leaf (fork c' y)
  /-- Body `△`: make a stem. -/
  | stem (x : Tree) : RtdApply (fork leaf leaf) x (fork (stem leaf) leaf) (stem x)
  /-- Body `(△, a)`: move the bottom of the right spine to the left, and run `a` on the
  rest. -/
  | rot {a a' u v w y : Tree} : RtdApply a (fork u v) a' y →
      RtdApply (fork leaf (fork leaf a)) (fork u (fork v w))
        (fork (stem leaf) (fork leaf a)) (fork w y)
  /-- Body `(△k, (a, b))`: run `a`, then `b`; `k` is not used. -/
  | seq {k a a' b b' x y z : Tree} : RtdApply a x a' y → RtdApply b y b' z →
      RtdApply (fork leaf (fork (stem k) (fork a b))) x
        (fork (stem leaf) (fork (stem k) (fork a b))) z
  /-- Body `((k₁, k₂), u)`: put `u` on the left; `k₁` and `k₂` are not used. -/
  | push (k₁ k₂ u x : Tree) :
      RtdApply (fork leaf (fork (fork k₁ k₂) u)) x
        (fork (stem leaf) (fork (fork k₁ k₂) u)) (fork u x)

/-- **The output program is the reversal of the program.** -/
theorem rtdApply_rev {p x p' y : Tree} (h : RtdApply p x p' y) : p' = rtcRev p := by
  induction h with
  | sym _ ih => rw [ih, rtcRev_rtcRev]
  | _ => rfl

/-- `RtdRun p x y`: `p` maps `x` to `y`. -/
def RtdRun (p x y : Tree) : Prop := RtdApply p x (rtcRev p) y

theorem RtdApply.run {p x p' y : Tree} (h : RtdApply p x p' y) : RtdRun p x y := by
  have := rtdApply_rev h
  subst this
  exact h

theorem rtdApply_iff_run {p x p' y : Tree} : RtdApply p x p' y ↔ p' = rtcRev p ∧ RtdRun p x y :=
  ⟨fun h => ⟨rtdApply_rev h, h.run⟩, fun ⟨e, h⟩ => e ▸ h⟩

theorem RtdRun.rev {p x y : Tree} (h : RtdRun p x y) : RtdRun (rtcRev p) y x := by
  have h' := RtdApply.sym h
  unfold RtdRun
  rw [rtcRev_rtcRev]
  exact h'

/-- **Running `rtcRev p` is running `p` backwards.** -/
theorem rtdRun_rev_iff {p x y : Tree} : RtdRun (rtcRev p) y x ↔ RtdRun p x y :=
  ⟨fun h => by have := h.rev; rwa [rtcRev_rtcRev] at this, RtdRun.rev⟩

/-! ## The rules as an interpreter -/

/-- One forward step of a body `q`, with runs of sub-programs given by `S`. -/
def rtdBody (S : Tree → Tree → Tree → Prop) : Tree → Tree → Tree → Prop
  | leaf, x, y => y = stem x
  | stem _, _, _ => False
  | fork leaf a, x, y => ∃ u v w y₀, x = fork u (fork v w) ∧ S a (fork u v) y₀ ∧ y = fork w y₀
  | fork (stem _) leaf, _, _ => False
  | fork (stem _) (stem _), _, _ => False
  | fork (stem _) (fork a b), x, z => ∃ y, S a x y ∧ S b y z
  | fork (fork _ _) u, x, y => y = fork u x

/-- **One step of the interpreter.** -/
def rtdStep (S : Tree → Tree → Tree → Prop) (p x y : Tree) : Prop :=
  (p = leaf ∧ ∃ c x₀ y₀, x = fork c x₀ ∧ y = fork (rtcRev c) y₀ ∧ S c x₀ y₀) ∨
  (∃ q, p = fork leaf q ∧ rtdBody S q x y) ∨
  (∃ q, p = fork (stem leaf) q ∧ rtdBody S q y x)

theorem rtdBody_mono {S S' : Tree → Tree → Tree → Prop} (hS : ∀ p x y, S p x y → S' p x y) :
    ∀ {q x y : Tree}, rtdBody S q x y → rtdBody S' q x y
  | leaf, _, _, h => h
  | stem _, _, _, h => h
  | fork leaf _, _, _, ⟨u, v, w, y₀, h1, h2, h3⟩ => ⟨u, v, w, y₀, h1, hS _ _ _ h2, h3⟩
  | fork (stem _) leaf, _, _, h => h
  | fork (stem _) (stem _), _, _, h => h
  | fork (stem _) (fork _ _), _, _, ⟨y, h1, h2⟩ => ⟨y, hS _ _ _ h1, hS _ _ _ h2⟩
  | fork (fork _ _) _, _, _, h => h

/-- The judgement forms, read off the last rule up to `sym`. -/
def rtdForm (S : Tree → Tree → Tree → Prop) (p x p' y : Tree) : Prop :=
  (p = leaf ∧ p' = leaf ∧ ∃ c x₀ y₀, x = fork c x₀ ∧ y = fork (rtcRev c) y₀ ∧ S c x₀ y₀) ∨
  (∃ q, p = fork leaf q ∧ p' = fork (stem leaf) q ∧ rtdBody S q x y) ∨
  (∃ q, p = fork (stem leaf) q ∧ p' = fork leaf q ∧ rtdBody S q y x)

theorem rtdForm_sym {S : Tree → Tree → Tree → Prop}
    (hS : ∀ p x y, S p x y → S (rtcRev p) y x) {p x p' y : Tree}
    (h : rtdForm S p x p' y) : rtdForm S p' y p x := by
  rcases h with ⟨h0, h0', c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, h0', h1⟩ | ⟨q, h0, h0', h1⟩
  · refine .inl ⟨h0', h0, rtcRev c, y₀, x₀, h2, ?_, hS _ _ _ h3⟩
    rw [h1, rtcRev_rtcRev]
  · exact .inr (.inr ⟨q, h0', h0, h1⟩)
  · exact .inr (.inl ⟨q, h0', h0, h1⟩)

theorem rtdApply_form {p x p' y : Tree} (h : RtdApply p x p' y) : rtdForm RtdRun p x p' y := by
  induction h with
  | sym _ ih => exact rtdForm_sym (fun _ _ _ h => h.rev) ih
  | eval h _ =>
    exact .inl ⟨rfl, rfl, _, _, _, rfl, by rw [rtdApply_rev h], h.run⟩
  | stem x => exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
  | rot h _ => exact .inr (.inl ⟨_, rfl, rfl, _, _, _, _, rfl, h.run, rfl⟩)
  | seq h1 h2 _ _ => exact .inr (.inl ⟨_, rfl, rfl, _, h1.run, h2.run⟩)
  | push k₁ k₂ u x => exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)

/-- A forward body step whose sub-runs are runs is a derivation. -/
theorem rtdApply_of_body : ∀ {q x y : Tree}, rtdBody RtdRun q x y →
    RtdApply (fork leaf q) x (fork (stem leaf) q) y
  | leaf, x, _, h => by subst h; exact .stem x
  | stem _, _, _, h => h.elim
  | fork leaf _, _, _, ⟨_, _, _, _, h1, h2, h3⟩ => by subst h1 h3; exact .rot h2
  | fork (stem _) leaf, _, _, h => h.elim
  | fork (stem _) (stem _), _, _, h => h.elim
  | fork (stem _) (fork _ _), _, _, ⟨_, h1, h2⟩ => .seq h1 h2
  | fork (fork k₁ k₂) u, x, _, h => by subst h; exact .push k₁ k₂ u x

/-- **The rules are a syntax-directed interpreter.** -/
theorem rtdRun_iff_step {p x y : Tree} : RtdRun p x y ↔ rtdStep RtdRun p x y := by
  constructor
  · intro h
    rcases rtdApply_form h with ⟨h0, -, c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, -, h1⟩ | ⟨q, h0, -, h1⟩
    · exact .inl ⟨h0, c, x₀, y₀, h1, h2, h3⟩
    · exact .inr (.inl ⟨q, h0, h1⟩)
    · exact .inr (.inr ⟨q, h0, h1⟩)
  · rintro (⟨rfl, c, x₀, y₀, rfl, rfl, h⟩ | ⟨q, rfl, h⟩ | ⟨q, rfl, h⟩)
    · exact RtdApply.eval h
    · exact rtdApply_of_body h
    · exact RtdApply.sym (rtdApply_of_body h)

theorem rtdRun_leaf_iff {x y : Tree} :
    RtdRun leaf x y ↔ ∃ c x₀ y₀, x = fork c x₀ ∧ y = fork (rtcRev c) y₀ ∧ RtdRun c x₀ y₀ := by
  rw [rtdRun_iff_step]
  constructor
  · rintro (⟨-, h⟩ | ⟨q, h, -⟩ | ⟨q, h, -⟩)
    · exact h
    · cases h
    · cases h
  · intro h; exact .inl ⟨rfl, h⟩

theorem rtdRun_fwd_iff {q x y : Tree} : RtdRun (fork leaf q) x y ↔ rtdBody RtdRun q x y := by
  rw [rtdRun_iff_step]
  constructor
  · rintro (⟨h, -⟩ | ⟨q', h, h'⟩ | ⟨q', h, -⟩)
    · cases h
    · cases h; exact h'
    · cases h
  · intro h; exact .inr (.inl ⟨q, rfl, h⟩)

theorem rtdRun_bwd_iff {q x y : Tree} : RtdRun (fork (stem leaf) q) y x ↔ rtdBody RtdRun q x y := by
  rw [rtdRun_iff_step]
  constructor
  · rintro (⟨h, -⟩ | ⟨q', h, -⟩ | ⟨q', h, h'⟩)
    · cases h
    · cases h
    · cases h; exact h'
  · intro h; exact .inr (.inr ⟨q, rfl, h⟩)

/-- Stems, and forks whose left part is not a marker, have no runs. -/
theorem rtdRun_none {p x y : Tree} (hp : p ≠ leaf) (hf : ∀ q, p ≠ fork leaf q)
    (hb : ∀ q, p ≠ fork (stem leaf) q) : ¬ RtdRun p x y := by
  rw [rtdRun_iff_step]
  rintro (⟨h, -⟩ | ⟨q, h, -⟩ | ⟨q, h, -⟩)
  · exact hp h
  · exact hf q h
  · exact hb q h

theorem rtdRun_stem_none {t x y : Tree} : ¬ RtdRun (stem t) x y :=
  rtdRun_none (by intro h; cases h) (by intro q h; cases h) (by intro q h; cases h)

/-! ## Determinism and the contract -/

theorem rtdApply_det_inj {p x p' y : Tree} (h : RtdApply p x p' y) :
    (∀ y₂, RtdRun p x y₂ → y₂ = y) ∧ (∀ x₂, RtdRun p x₂ y → x₂ = x) := by
  induction h with
  | @sym p x p' y h ih =>
    have hp : p' = rtcRev p := rtdApply_rev h
    subst hp
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · have := h₂.rev; rw [rtcRev_rtcRev] at this; exact ih.2 _ this
    · have := h₂.rev; rw [rtcRev_rtcRev] at this; exact ih.1 _ this
  | @eval c x c' y h ih =>
    have hc : c' = rtcRev c := rtdApply_rev h
    subst hc
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · obtain ⟨c₂, x₀, y₀, e1, rfl, h3⟩ := rtdRun_leaf_iff.mp h₂
      cases e1
      rw [ih.1 _ h3]
    · obtain ⟨c₂, x₀, y₀, rfl, e2, h3⟩ := rtdRun_leaf_iff.mp h₂
      injection e2 with e e'
      have := rtcRev_injective e
      subst this e'
      rw [ih.2 _ h3]
  | stem x =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · exact rtdRun_fwd_iff.mp h₂
    · have := rtdRun_fwd_iff.mp h₂
      cases this; rfl
  | rot h ih =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · obtain ⟨u, v, w, y₀, e1, h2, rfl⟩ := rtdRun_fwd_iff.mp h₂
      cases e1
      rw [ih.1 _ h2]
    · obtain ⟨u, v, w, y₀, rfl, h2, e3⟩ := rtdRun_fwd_iff.mp h₂
      cases e3
      have := ih.2 _ h2
      cases this
      rfl
  | seq h1 h2 ih1 ih2 =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · obtain ⟨y', g1, g2⟩ := rtdRun_fwd_iff.mp h₂
      have := ih1.1 _ g1
      subst this
      exact ih2.1 _ g2
    · obtain ⟨y', g1, g2⟩ := rtdRun_fwd_iff.mp h₂
      have := ih2.2 _ g2
      subst this
      exact ih1.2 _ g1
  | push k₁ k₂ u x =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · exact rtdRun_fwd_iff.mp h₂
    · have := rtdRun_fwd_iff.mp h₂
      cases this; rfl

/-- **Every tree is a partial function.** -/
theorem rtdRun_det {p x y y' : Tree} (h : RtdRun p x y) (h' : RtdRun p x y') : y' = y :=
  (rtdApply_det_inj h).1 _ h'

/-- **Every tree is injective.** -/
theorem rtdRun_inj {p x x' y : Tree} (h : RtdRun p x y) (h' : RtdRun p x' y) : x' = x :=
  (rtdApply_det_inj h).2 _ h'

theorem rtdApply_det {p x p₁ y₁ p₂ y₂ : Tree} (h₁ : RtdApply p x p₁ y₁)
    (h₂ : RtdApply p x p₂ y₂) : p₁ = p₂ ∧ y₁ = y₂ :=
  ⟨by rw [rtdApply_rev h₁, rtdApply_rev h₂], (rtdRun_det h₂.run h₁.run)⟩

/-- **The contract.** Applying the output pair gives back the input pair, and nothing
else; `flip` is the identity. -/
theorem rtd_contract {p x p' y : Tree} (h : RtdApply p x p' y) :
    p' = rtcRev p ∧ RtdApply p' y p x ∧ ∀ q z, RtdApply p' y q z ↔ q = p ∧ z = x := by
  refine ⟨rtdApply_rev h, h.sym, fun q z => ⟨fun h' => ?_, fun ⟨e1, e2⟩ => e1 ▸ e2 ▸ h.sym⟩⟩
  exact rtdApply_det h' h.sym

/-! ## Derivations with a height -/

/-- `RtdN n p x p' y`: a derivation of height at most `n`. -/
inductive RtdN : Nat → Tree → Tree → Tree → Tree → Prop where
  | sym {n p x p' y} : RtdN n p x p' y → RtdN (n + 1) p' y p x
  | eval {n c x c' y} : RtdN n c x c' y → RtdN (n + 1) leaf (fork c x) leaf (fork c' y)
  | stem (n x) : RtdN (n + 1) (fork leaf leaf) x (fork (stem leaf) leaf) (stem x)
  | rot {n a a' u v w y} : RtdN n a (fork u v) a' y →
      RtdN (n + 1) (fork leaf (fork leaf a)) (fork u (fork v w))
        (fork (stem leaf) (fork leaf a)) (fork w y)
  | seq {n k a a' b b' x y z} : RtdN n a x a' y → RtdN n b y b' z →
      RtdN (n + 1) (fork leaf (fork (stem k) (fork a b))) x
        (fork (stem leaf) (fork (stem k) (fork a b))) z
  | push (n k₁ k₂ u x) : RtdN (n + 1) (fork leaf (fork (fork k₁ k₂) u)) x
      (fork (stem leaf) (fork (fork k₁ k₂) u)) (fork u x)

theorem RtdN.succ {n p x p' y} (h : RtdN n p x p' y) : RtdN (n + 1) p x p' y := by
  induction h with
  | sym _ ih => exact .sym ih
  | eval _ ih => exact .eval ih
  | stem n x => exact .stem _ x
  | rot _ ih => exact .rot ih
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | push n k₁ k₂ u x => exact .push _ k₁ k₂ u x

theorem RtdN.mono {m n p x p' y} (h : RtdN m p x p' y) (hmn : m ≤ n) : RtdN n p x p' y := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem RtdN.toApply {n p x p' y} (h : RtdN n p x p' y) : RtdApply p x p' y := by
  induction h with
  | sym _ ih => exact .sym ih
  | eval _ ih => exact .eval ih
  | stem n x => exact .stem x
  | rot _ ih => exact .rot ih
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | push n k₁ k₂ u x => exact .push k₁ k₂ u x

theorem RtdApply.toN {p x p' y} (h : RtdApply p x p' y) : ∃ n, RtdN n p x p' y := by
  induction h with
  | sym _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .sym h⟩
  | eval _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .eval h⟩
  | stem x => exact ⟨_, .stem 0 x⟩
  | rot _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .rot h⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨n, h1⟩ := ih1
    obtain ⟨m, h2⟩ := ih2
    exact ⟨_, .seq (h1.mono (Nat.le_max_left n m)) (h2.mono (Nat.le_max_right n m))⟩
  | push k₁ k₂ u x => exact ⟨_, .push 0 k₁ k₂ u x⟩

/-- Runs of height at most `n`. -/
def RtdRunN (n : Nat) (p x y : Tree) : Prop := RtdN n p x (rtcRev p) y

theorem RtdRunN.toRun {n p x y} (h : RtdRunN n p x y) : RtdRun p x y := RtdN.toApply h

theorem RtdRunN.mono {m n p x y} (h : RtdRunN m p x y) (hmn : m ≤ n) : RtdRunN n p x y :=
  RtdN.mono h hmn

theorem rtdRun_iff_exists_runN {p x y : Tree} : RtdRun p x y ↔ ∃ n, RtdRunN n p x y :=
  ⟨fun h => RtdApply.toN h, fun ⟨_, h⟩ => h.toRun⟩

theorem RtdN.run {n p x p' y} (h : RtdN n p x p' y) : RtdRunN n p x y := by
  have := rtdApply_rev h.toApply
  subst this
  exact h

theorem RtdRunN.rev {n p x y} (h : RtdRunN n p x y) : RtdRunN (n + 1) (rtcRev p) y x := by
  have h' := RtdN.sym h
  unfold RtdRunN
  rw [rtcRev_rtcRev]
  exact h'

theorem rtdN_form {n p x p' y} (h : RtdN n p x p' y) :
    ∃ m, n = m + 1 ∧ rtdForm (RtdRunN m) p x p' y := by
  induction h with
  | @sym n p x p' y h ih =>
    obtain ⟨m, rfl, hf⟩ := ih
    refine ⟨m + 1, rfl, ?_⟩
    rcases hf with ⟨h0, h0', c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, h0', h1⟩ | ⟨q, h0, h0', h1⟩
    · refine .inl ⟨h0', h0, rtcRev c, y₀, x₀, h2, ?_, h3.rev⟩
      rw [h1, rtcRev_rtcRev]
    · exact .inr (.inr ⟨q, h0', h0, rtdBody_mono (fun _ _ _ h => h.mono (Nat.le_succ m)) h1⟩)
    · exact .inr (.inl ⟨q, h0', h0, rtdBody_mono (fun _ _ _ h => h.mono (Nat.le_succ m)) h1⟩)
  | eval h _ =>
    exact ⟨_, rfl, .inl ⟨rfl, rfl, _, _, _, rfl, by rw [rtdApply_rev h.toApply], h.run⟩⟩
  | stem n x => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, rfl⟩)⟩
  | rot h _ => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, _, _, _, _, rfl, h.run, rfl⟩)⟩
  | seq h1 h2 _ _ => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, _, h1.run, h2.run⟩)⟩
  | push n k₁ k₂ u x => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, rfl⟩)⟩

/-- **A run of height `n + 1` is one interpreter step over runs of height `n`.** -/
theorem rtdRunN_step {n : Nat} {p x y : Tree} (h : RtdRunN (n + 1) p x y) :
    rtdStep (RtdRunN n) p x y := by
  obtain ⟨m, hm, hf⟩ := rtdN_form h
  cases hm
  rcases hf with ⟨h0, -, c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, -, h1⟩ | ⟨q, h0, -, h1⟩
  · exact .inl ⟨h0, c, x₀, y₀, h1, h2, h3⟩
  · exact .inr (.inl ⟨q, h0, h1⟩)
  · exact .inr (.inr ⟨q, h0, h1⟩)

theorem rtdRunN_zero {p x y : Tree} : ¬ RtdRunN 0 p x y := by
  intro h
  obtain ⟨m, hm, -⟩ := rtdN_form h
  cases hm

/-! ## Named programs -/

/-- `eval`: the leaf. -/
def rtdEval : Tree := leaf
/-- Body `△`: `x ↦ △x`. -/
def rtdStemP : Tree := fork leaf leaf
/-- Body `(△, a)`: `(u, (v, w)) ↦ (w, a (u, v))`. -/
def rtdRot (a : Tree) : Tree := fork leaf (fork leaf a)
/-- Body `(△△, (a, b))`: `a` then `b`. -/
def rtdSeq (a b : Tree) : Tree := fork leaf (fork (stem leaf) (fork a b))
/-- Body `((△, △), u)`: `x ↦ (u, x)`. -/
def rtdPush (u : Tree) : Tree := fork leaf (fork (fork leaf leaf) u)
/-- A program with no runs. -/
def rtdFail : Tree := stem leaf

theorem rtdRun_eval_iff {x y : Tree} :
    RtdRun rtdEval x y ↔ ∃ c x₀ y₀, x = fork c x₀ ∧ y = fork (rtcRev c) y₀ ∧ RtdRun c x₀ y₀ :=
  rtdRun_leaf_iff

theorem rtdRun_eval_fork_iff {c x y : Tree} :
    RtdRun rtdEval (fork c x) y ↔ ∃ y₀, y = fork (rtcRev c) y₀ ∧ RtdRun c x y₀ := by
  rw [rtdRun_eval_iff]
  constructor
  · rintro ⟨c', x', y', e, rfl, h⟩
    cases e
    exact ⟨_, rfl, h⟩
  · rintro ⟨y₀, rfl, h⟩
    exact ⟨_, _, _, rfl, rfl, h⟩

theorem rtdRun_stemP_iff {x y : Tree} : RtdRun rtdStemP x y ↔ y = stem x :=
  rtdRun_fwd_iff

theorem rtdRun_stemInv_iff {x y : Tree} : RtdRun (rtcRev rtdStemP) x y ↔ x = stem y := by
  rw [rtdRun_rev_iff, rtdRun_stemP_iff]

theorem rtdRun_push_iff {u x y : Tree} : RtdRun (rtdPush u) x y ↔ y = fork u x :=
  rtdRun_fwd_iff

/-- `push u` read backwards: pop `u`, checking that the left part is `u`. -/
def rtdPop (u : Tree) : Tree := rtcRev (rtdPush u)

theorem rtdRun_pop_iff {u x y : Tree} : RtdRun (rtdPop u) x y ↔ x = fork u y := by
  rw [rtdPop, rtdRun_rev_iff, rtdRun_push_iff]

theorem rtdRun_rot_iff {a x y : Tree} :
    RtdRun (rtdRot a) x y ↔
      ∃ u v w y₀, x = fork u (fork v w) ∧ RtdRun a (fork u v) y₀ ∧ y = fork w y₀ :=
  rtdRun_fwd_iff

theorem rtdRun_seq_iff {a b x z : Tree} :
    RtdRun (rtdSeq a b) x z ↔ ∃ y, RtdRun a x y ∧ RtdRun b y z :=
  rtdRun_fwd_iff

theorem RtdRun.seq {a b x y z : Tree} (h₁ : RtdRun a x y) (h₂ : RtdRun b y z) :
    RtdRun (rtdSeq a b) x z :=
  rtdRun_seq_iff.mpr ⟨y, h₁, h₂⟩

theorem rtdRun_fail {x y : Tree} : ¬ RtdRun rtdFail x y := rtdRun_stem_none

/-- Height-indexed `seq`. -/
theorem rtdRunN_seq {a b x z : Tree} {k : Nat} (h : RtdRunN (k + 1) (rtdSeq a b) x z) :
    ∃ y, RtdRunN k a x y ∧ RtdRunN k b y z := by
  rcases rtdRunN_step h with ⟨e, -⟩ | ⟨q, e, hb⟩ | ⟨q, e, -⟩
  · cases e
  · cases e; exact hb
  · cases e

/-- Height-indexed `eval`. -/
theorem rtdRunN_eval {c x y : Tree} {k : Nat} (h : RtdRunN (k + 1) rtdEval (fork c x) y) :
    ∃ y₀, y = fork (rtcRev c) y₀ ∧ RtdRunN k c x y₀ := by
  rcases rtdRunN_step h with ⟨-, c', x', y', e, rfl, hc⟩ | ⟨q, e, -⟩ | ⟨q, e, -⟩
  · cases e; exact ⟨_, rfl, hc⟩
  · cases e
  · cases e

/-- Height-indexed `rot`. -/
theorem rtdRunN_rot {a x y : Tree} {k : Nat} (h : RtdRunN (k + 1) (rtdRot a) x y) :
    ∃ u v w y₀, x = fork u (fork v w) ∧ RtdRunN k a (fork u v) y₀ ∧ y = fork w y₀ := by
  rcases rtdRunN_step h with ⟨e, -⟩ | ⟨q, e, hb⟩ | ⟨q, e, -⟩
  · cases e
  · cases e; exact hb
  · cases e

theorem rtdRunN_seq' {k : Nat} {a b x z : Tree} (h : RtdRunN k (rtdSeq a b) x z) :
    ∃ k', k = k' + 1 ∧ ∃ y, RtdRunN k' a x y ∧ RtdRunN k' b y z := by
  cases k with
  | zero => exact absurd h rtdRunN_zero
  | succ k => exact ⟨k, rfl, rtdRunN_seq h⟩

theorem rtdRunN_eval' {k : Nat} {c x y : Tree} (h : RtdRunN k rtdEval (fork c x) y) :
    ∃ k', k = k' + 1 ∧ ∃ y₀, y = fork (rtcRev c) y₀ ∧ RtdRunN k' c x y₀ := by
  cases k with
  | zero => exact absurd h rtdRunN_zero
  | succ k => exact ⟨k, rfl, rtdRunN_eval h⟩

theorem rtdRunN_rot' {k : Nat} {a x y : Tree} (h : RtdRunN k (rtdRot a) x y) :
    ∃ k', k = k' + 1 ∧
      ∃ u v w y₀, x = fork u (fork v w) ∧ RtdRunN k' a (fork u v) y₀ ∧ y = fork w y₀ := by
  cases k with
  | zero => exact absurd h rtdRunN_zero
  | succ k => exact ⟨k, rfl, rtdRunN_rot h⟩

/-! ## Derived programs -/

/-- The identity: `△` then its reversal. -/
def rtdId : Tree := rtdSeq rtdStemP (rtcRev rtdStemP)

@[simp] theorem rtdRun_id_iff {x y : Tree} : RtdRun rtdId x y ↔ y = x := by
  simp only [rtdId, rtdRun_seq_iff, rtdRun_stemP_iff, rtdRun_stemInv_iff]
  constructor
  · rintro ⟨_, rfl, h⟩; cases h; rfl
  · rintro rfl; exact ⟨_, rfl, rfl⟩

/-- `(p, q) ↦ (q, a p)`. -/
def rtdFlipOn (a : Tree) : Tree := rtdSeq (rtdPush leaf) (rtdRot (rtdSeq (rtdPop leaf) a))

theorem rtdRun_flipOn_iff {a x y : Tree} :
    RtdRun (rtdFlipOn a) x y ↔ ∃ p q p', x = fork p q ∧ RtdRun a p p' ∧ y = fork q p' := by
  simp only [rtdFlipOn, rtdRun_seq_iff, rtdRun_push_iff, rtdRun_rot_iff, rtdRun_pop_iff]
  constructor
  · rintro ⟨_, rfl, u, v, w, y₀, e, ⟨_, e', h⟩, rfl⟩
    cases e; cases e'
    exact ⟨_, _, _, rfl, h, rfl⟩
  · rintro ⟨p, q, p', rfl, h, rfl⟩
    exact ⟨_, rfl, _, _, _, _, rfl, ⟨_, rfl, h⟩, rfl⟩

/-- `(p, q) ↦ (q, p)`. -/
def rtdSwap : Tree := rtdFlipOn rtdId

theorem rtdRun_swap_iff {x y : Tree} : RtdRun rtdSwap x y ↔ ∃ p q, x = fork p q ∧ y = fork q p := by
  simp only [rtdSwap, rtdRun_flipOn_iff, rtdRun_id_iff]
  constructor
  · rintro ⟨p, q, _, rfl, rfl, rfl⟩; exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨p, q, rfl, rfl⟩; exact ⟨_, _, _, rfl, rfl, rfl⟩

@[simp] theorem rtdRun_swap_fork {p q y : Tree} : RtdRun rtdSwap (fork p q) y ↔ y = fork q p := by
  rw [rtdRun_swap_iff]
  constructor
  · rintro ⟨_, _, e, rfl⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, rfl, rfl⟩

/-- `(p, q) ↦ (a p, b q)`, on forks. -/
def rtdOn (a b : Tree) : Tree := rtdSeq (rtdFlipOn a) (rtdFlipOn b)

theorem rtdRun_on_iff {a b x y : Tree} :
    RtdRun (rtdOn a b) x y ↔
      ∃ p q p' q', x = fork p q ∧ RtdRun a p p' ∧ RtdRun b q q' ∧ y = fork p' q' := by
  simp only [rtdOn, rtdRun_seq_iff, rtdRun_flipOn_iff]
  constructor
  · rintro ⟨_, ⟨p, q, p', rfl, h1, rfl⟩, ⟨_, _, q', e, h2, rfl⟩⟩
    cases e
    exact ⟨_, _, _, _, rfl, h1, h2, rfl⟩
  · rintro ⟨p, q, p', q', rfl, h1, h2, rfl⟩
    exact ⟨_, ⟨_, _, _, rfl, h1, rfl⟩, ⟨_, _, _, rfl, h2, rfl⟩⟩

@[simp] theorem rtdRun_on_fork {a b p q y : Tree} :
    RtdRun (rtdOn a b) (fork p q) y ↔ ∃ p' q', RtdRun a p p' ∧ RtdRun b q q' ∧ y = fork p' q' := by
  rw [rtdRun_on_iff]
  constructor
  · rintro ⟨_, _, p', q', e, h1, h2, rfl⟩; cases e; exact ⟨_, _, h1, h2, rfl⟩
  · rintro ⟨p', q', h1, h2, rfl⟩; exact ⟨_, _, _, _, rfl, h1, h2, rfl⟩

/-- `(u, (v, w)) ↦ ((u, v), w)`. -/
def rtdAssocInv : Tree := rtdSeq (rtdRot rtdId) rtdSwap

theorem rtdRun_assocInv_iff {x y : Tree} :
    RtdRun rtdAssocInv x y ↔ ∃ u v w, x = fork u (fork v w) ∧ y = fork (fork u v) w := by
  simp only [rtdAssocInv, rtdRun_seq_iff, rtdRun_rot_iff, rtdRun_id_iff, rtdRun_swap_iff]
  constructor
  · rintro ⟨_, ⟨u, v, w, _, rfl, rfl, rfl⟩, ⟨_, _, e, rfl⟩⟩
    cases e
    exact ⟨_, _, _, rfl, rfl⟩
  · rintro ⟨u, v, w, rfl, rfl⟩
    exact ⟨_, ⟨_, _, _, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩

/-- `((u, v), w) ↦ (u, (v, w))`: the reversal of `rtdAssocInv`. -/
def rtdAssoc : Tree := rtcRev rtdAssocInv

theorem rtdRun_assoc_iff {x y : Tree} :
    RtdRun rtdAssoc x y ↔ ∃ u v w, x = fork (fork u v) w ∧ y = fork u (fork v w) := by
  rw [rtdAssoc, rtdRun_rev_iff, rtdRun_assocInv_iff]
  constructor
  · rintro ⟨u, v, w, h1, h2⟩; exact ⟨u, v, w, h2, h1⟩
  · rintro ⟨u, v, w, h1, h2⟩; exact ⟨u, v, w, h2, h1⟩

@[simp] theorem rtdRun_assoc_fork {u v w y : Tree} :
    RtdRun rtdAssoc (fork (fork u v) w) y ↔ y = fork u (fork v w) := by
  rw [rtdRun_assoc_iff]
  constructor
  · rintro ⟨_, _, _, e, rfl⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, _, rfl, rfl⟩

@[simp] theorem rtdRun_assocInv_fork {u v w y : Tree} :
    RtdRun rtdAssocInv (fork u (fork v w)) y ↔ y = fork (fork u v) w := by
  rw [rtdRun_assocInv_iff]
  constructor
  · rintro ⟨_, _, _, e, rfl⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, _, rfl, rfl⟩

/-- `(p, (q, s)) ↦ (q, (p, s))`. -/
def rtdXchg : Tree := rtdSeq rtdAssocInv (rtdSeq (rtdOn rtdSwap rtdId) rtdAssoc)

theorem rtdRun_xchg_iff {x y : Tree} :
    RtdRun rtdXchg x y ↔ ∃ p q s, x = fork p (fork q s) ∧ y = fork q (fork p s) := by
  simp only [rtdXchg, rtdRun_seq_iff, rtdRun_assocInv_iff, rtdRun_assoc_iff, rtdRun_on_iff,
    rtdRun_swap_iff, rtdRun_id_iff]
  constructor
  · rintro ⟨_, ⟨p, q, s, rfl, rfl⟩, _, ⟨_, _, _, _, e, ⟨_, _, e', rfl⟩, rfl, rfl⟩,
      ⟨_, _, _, e'', rfl⟩⟩
    cases e; cases e'; cases e''
    exact ⟨_, _, _, rfl, rfl⟩
  · rintro ⟨p, q, s, rfl, rfl⟩
    exact ⟨_, ⟨_, _, _, rfl, rfl⟩, _, ⟨_, _, _, _, rfl, ⟨_, _, rfl, rfl⟩, rfl, rfl⟩,
      ⟨_, _, _, rfl, rfl⟩⟩

@[simp] theorem rtdRun_xchg_fork {p q s y : Tree} :
    RtdRun rtdXchg (fork p (fork q s)) y ↔ y = fork q (fork p s) := by
  rw [rtdRun_xchg_iff]
  constructor
  · rintro ⟨_, _, _, e, rfl⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, _, rfl, rfl⟩

/-- Put a stem on the left part: `(l, r) ↦ (△l, r)`. On a program in the data it turns
`(△, q)` into `(△△, q)`. -/
def rtdMk : Tree := rtdOn rtdStemP rtdId

/-- `(△l, r) ↦ (l, r)`. -/
def rtdUnmk : Tree := rtcRev rtdMk

@[simp] theorem rtdRun_mk_fork {l r y : Tree} : RtdRun rtdMk (fork l r) y ↔ y = fork (stem l) r := by
  simp only [rtdMk, rtdRun_on_fork, rtdRun_stemP_iff, rtdRun_id_iff]
  constructor
  · rintro ⟨_, _, rfl, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, _, rfl, rfl, rfl⟩

@[simp] theorem rtdRun_unmk_iff {x y : Tree} :
    RtdRun rtdUnmk x y ↔ ∃ l r, y = fork l r ∧ x = fork (stem l) r := by
  rw [rtdUnmk, rtdRun_rev_iff]
  constructor
  · intro h
    rcases rtdRun_on_iff.mp h with ⟨l, r, _, _, rfl, -, -, -⟩
    rw [rtdRun_mk_fork] at h
    exact ⟨l, r, rfl, h⟩
  · rintro ⟨l, r, rfl, rfl⟩
    exact rtdRun_mk_fork.mpr rfl

@[simp] theorem rtdRun_unmk_fork {l r y : Tree} :
    RtdRun rtdUnmk (fork (stem l) r) y ↔ y = fork l r := by
  rw [rtdRun_unmk_iff]
  constructor
  · rintro ⟨_, _, rfl, e⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, rfl, rfl⟩

/-! ## Reflection -/

/-- **Uncall.** `((△, q), y) ↦ ((△, q), x)` where `(△, q)` maps `x` to `y`: put a stem
on the marker of the program in the data, then evaluate. -/
def rtdUncall : Tree := rtdSeq (rtdOn rtdMk rtdId) rtdEval

theorem rtdUncall_iff {q y w : Tree} :
    RtdRun rtdUncall (fork (fork leaf q) y) w ↔
      ∃ x, w = fork (fork leaf q) x ∧ RtdRun (fork leaf q) x y := by
  constructor
  · intro h
    obtain ⟨_, h1, h2⟩ := rtdRun_seq_iff.mp h
    obtain ⟨_, _, g1, g2, rfl⟩ := rtdRun_on_fork.mp h1
    rw [rtdRun_mk_fork] at g1; rw [rtdRun_id_iff] at g2; subst g1 g2
    obtain ⟨x, rfl, h3⟩ := rtdRun_eval_fork_iff.mp h2
    exact ⟨x, rfl, rtdRun_fwd_iff.mpr (rtdRun_bwd_iff.mp h3)⟩
  · rintro ⟨x, rfl, h⟩
    exact (rtdRun_on_fork.mpr ⟨_, _, rtdRun_mk_fork.mpr rfl, rtdRun_id_iff.mpr rfl, rfl⟩).seq
      (rtdRun_eval_fork_iff.mpr ⟨x, rfl, rtdRun_bwd_iff.mpr (rtdRun_fwd_iff.mp h)⟩)

/-- `x ↦ push x`, the program `(△, ((△, △), x))`. -/
def rtdMkPush : Tree := rtdSeq (rtdPush (fork leaf leaf)) (rtdPush leaf)

theorem rtdRun_mkPush_iff {x y : Tree} : RtdRun rtdMkPush x y ↔ y = rtdPush x := by
  simp only [rtdMkPush, rtdRun_seq_iff, rtdRun_push_iff]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, rfl, rfl⟩

/-- **Copy.** `x ↦ (x, x)`: build the program `push x`, evaluate it on `△`, and take the
two copies of `x` apart. -/
def rtdCopy : Tree :=
  rtdSeq rtdMkPush (rtdSeq (rtdPush leaf) (rtdSeq rtdSwap (rtdSeq rtdEval
    (rtdOn (rtdSeq rtdUnmk (rtcRev rtdMkPush)) (rtdSeq rtdSwap (rtdPop leaf))))))

theorem rtdCopy_iff {x y : Tree} : RtdRun rtdCopy x y ↔ y = fork x x := by
  constructor
  · intro h
    obtain ⟨_, h0, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_mkPush_iff] at h0; subst h0
    obtain ⟨_, h1, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_push_iff] at h1; subst h1
    obtain ⟨_, h3, h⟩ := rtdRun_seq_iff.mp h
    rw [rtdRun_swap_fork] at h3; subst h3
    obtain ⟨_, h4, h⟩ := rtdRun_seq_iff.mp h
    obtain ⟨w, hw, h4⟩ := rtdRun_eval_fork_iff.mp h4
    have hw' : w = fork x leaf := (rtdRun_push_iff (u := x)).mp h4
    subst hw' hw
    obtain ⟨p', q', g1, g2, rfl⟩ := rtdRun_on_fork.mp h
    obtain ⟨_, k1, k⟩ := rtdRun_seq_iff.mp g1
    rw [show rtcRev (rtdPush x) = fork (stem leaf) (fork (fork leaf leaf) x) from rfl,
      rtdRun_unmk_fork] at k1
    subst k1
    rw [rtdRun_rev_iff, rtdRun_mkPush_iff, rtdPush] at k
    injection k with _ k
    injection k with _ k
    subst k
    obtain ⟨_, m1, m2⟩ := rtdRun_seq_iff.mp g2
    rw [rtdRun_swap_fork] at m1; subst m1
    rw [rtdRun_pop_iff] at m2; cases m2
    rfl
  · rintro rfl
    refine (rtdRun_mkPush_iff.mpr rfl).seq <| (rtdRun_push_iff.mpr rfl).seq <|
      (rtdRun_swap_fork.mpr rfl).seq <|
      (rtdRun_eval_fork_iff.mpr ⟨_, rfl, rtdRun_push_iff.mpr rfl⟩).seq ?_
    rw [show rtcRev (rtdPush x) = fork (stem leaf) (fork (fork leaf leaf) x) from rfl]
    exact rtdRun_on_fork.mpr ⟨_, _,
      (rtdRun_unmk_fork.mpr rfl).seq (rtdRun_rev_iff.mpr (rtdRun_mkPush_iff.mpr rfl)),
      (rtdRun_swap_fork.mpr rfl).seq (rtdRun_pop_iff.mpr rfl), rfl⟩

end RevTC
end TreeCalculus

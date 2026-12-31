/-
# A reflective reversible tree calculus: the rules and the contract

Definitions and basic facts for the calculus summarised in `RevTC`. Programs are
trees, read by shape; there is no separate syntax and no decoding.

**Polarity.** A program of the form `(△, q)` runs the *body* `q` forwards, and
`(△△, q)` runs it backwards. `rtcRev` swaps the two markers and is the identity on
every other tree; it is an involution (`rtcRev_rtcRev`). The leaf `△` is `eval`,
which is its own reversal. Stems and forks whose left part is neither `△` nor `△△`
are programs with no runs.

**Rules.** `RtcApply p x p' y`: applying `p` to `x` gives the pair `(p', y)`.

| rule  | program                | input            | output program          | output        | premise                     |
|-------|------------------------|------------------|-------------------------|---------------|-----------------------------|
| sym   | `p'`                   | `y`              | `p`                     | `x`           | `p x ⇒ p' y`                |
| eval  | `△`                    | `(c, x)`         | `△`                     | `(c', y)`     | `c x ⇒ c' y`                |
| stem  | `(△, △)`               | `x`              | `(△△, △)`               | `△x`          |                             |
| push  | `(△, △u)`              | `x`              | `(△△, △u)`              | `(u, x)`      |                             |
| rot   | `(△, (△, a))`          | `(u, (v, w))`    | `(△△, (△, a))`          | `(w, y)`      | `a (u, v) ⇒ _ y`            |
| seq   | `(△, (△a, b))`         | `x`              | `(△△, (△a, b))`         | `z`           | `a x ⇒ _ y`, `b y ⇒ _ z`    |
| triL  | `(△, ((a, b), c))`     | `(△, r)`         | `(△△, ((a, b), c))`     | `(△, r')`     | `a (△, r) ⇒ _ (△, r')`      |
| triS  | `(△, ((a, b), c))`     | `(△t, r)`        | `(△△, ((a, b), c))`     | `(△t', r')`   | `b (△t, r) ⇒ _ (△t', r')`   |
| triF  | `(△, ((a, b), c))`     | `((t₁,t₂), r)`   | `(△△, ((a, b), c))`     | `((s₁,s₂), r')` | `c ((t₁,t₂), r) ⇒ _ ((s₁,s₂), r')` |

The five body shapes are tree calculus's five: `△` (whose rule makes a stem), `△u`
(whose rule makes a fork `(u, x)`), `(△, a)`, `(△a, b)` and `((a, b), c)`. There are
nine rules; backward runs are not separate rules but come from `sym`.

**What is proved here.**

* `rtcRev`, `rtcRev_rtcRev`, `rtcRev_injective`   the reversal, an involution
* `RtcApply`                      **the nine rules**
* `rtcApply_rev`                  **the output program is always `rtcRev p`**
* `rtcBody`, `rtcStep`, `rtcRun_iff_step`   **the rules as a syntax-directed
                                  interpreter**: a backward run is a forward run of the
                                  body with input and output exchanged
* `rtcRun_det`, `rtcRun_inj`, `rtcApply_det`   **every tree denotes a partial
                                  injection**
* `rtc_contract`                  **apply undoes itself: `RtcApply p x p' y` gives
                                  `RtcApply p' y p x`, and that is the only result
                                  (`flip` is the identity)**
* `rtcRun_rev_iff`                running `rtcRev p` is running `p` backwards
* `RtcN`, `RtcRunN`, `rtcRunN_step`, `rtcRun_iff_exists_runN`   derivations with a
                                  height, for induction over recursive programs
* `rtcId`, `rtcPop`, `rtcFlipOn`, `rtcSwap`, `rtcOn`, `rtcAssocInv`, `rtcAssoc`,
  `rtcXchg`, `rtcMk`, `rtcOnAll`  derived programs, each with an exact `iff` lemma
* `rtcUncall_iff`, `rtcCopy_iff`  reflection: running a program from the data
                                  backwards by flipping its marker; copying a tree

**Not proved here.** Recursion, the loop and universality (`RevTCLoop`, `RevTC`);
which rules are necessary (`RevTCBounds`). Nothing about cost.
-/
import TreeCalculus.RevContract

namespace TreeCalculus
namespace RevTC
open Tree

/-! ## Reversal -/

/-- **Reversal.** Swap the polarity marker of `(△, q)` and `(△△, q)`; every other
tree, `△` (`eval`) included, is its own reversal. -/
def rtcRev : Tree → Tree
  | leaf => leaf
  | stem t => stem t
  | fork leaf q => fork (stem leaf) q
  | fork (stem leaf) q => fork leaf q
  | fork (stem (stem s)) q => fork (stem (stem s)) q
  | fork (stem (fork s s')) q => fork (stem (fork s s')) q
  | fork (fork a b) q => fork (fork a b) q

@[simp] theorem rtcRev_rtcRev (t : Tree) : rtcRev (rtcRev t) = t := by
  match t with
  | leaf => rfl
  | stem _ => rfl
  | fork leaf _ => rfl
  | fork (stem leaf) _ => rfl
  | fork (stem (stem _)) _ => rfl
  | fork (stem (fork _ _)) _ => rfl
  | fork (fork _ _) _ => rfl

theorem rtcRev_injective {s t : Tree} (h : rtcRev s = rtcRev t) : s = t := by
  rw [← rtcRev_rtcRev s, h, rtcRev_rtcRev]

@[simp] theorem rtcRev_inj {s t : Tree} : rtcRev s = rtcRev t ↔ s = t :=
  ⟨rtcRev_injective, fun h => h ▸ rfl⟩

@[simp] theorem rtcRev_leaf : rtcRev leaf = leaf := rfl
@[simp] theorem rtcRev_stem (t : Tree) : rtcRev (stem t) = stem t := rfl
@[simp] theorem rtcRev_fwd (q : Tree) : rtcRev (fork leaf q) = fork (stem leaf) q := rfl
@[simp] theorem rtcRev_bwd (q : Tree) : rtcRev (fork (stem leaf) q) = fork leaf q := rfl

/-! ## The rules -/

/-- **The reflective reversible tree calculus.** `RtcApply p x p' y`: the tree `p`
applied to the tree `x` gives the program `p'` (always `rtcRev p`, `rtcApply_rev`)
and the output `y`. Nine rules; see the table in the module comment. -/
inductive RtcApply : Tree → Tree → Tree → Tree → Prop where
  /-- Apply undoes itself. -/
  | sym {p x p' y : Tree} : RtcApply p x p' y → RtcApply p' y p x
  /-- `△` runs the program on the left of its input on the right part. -/
  | eval {c x c' y : Tree} : RtcApply c x c' y → RtcApply leaf (fork c x) leaf (fork c' y)
  /-- Body `△`: make a stem. -/
  | stem (x : Tree) : RtcApply (fork leaf leaf) x (fork (stem leaf) leaf) (stem x)
  /-- Body `△u`: make a fork with `u` on the left. -/
  | push (u x : Tree) :
      RtcApply (fork leaf (stem u)) x (fork (stem leaf) (stem u)) (fork u x)
  /-- Body `(△, a)`: move the bottom of the right spine to the left, and run `a` on the
  rest. -/
  | rot {a a' u v w y : Tree} : RtcApply a (fork u v) a' y →
      RtcApply (fork leaf (fork leaf a)) (fork u (fork v w))
        (fork (stem leaf) (fork leaf a)) (fork w y)
  /-- Body `(△a, b)`: run `a`, then `b`. -/
  | seq {a a' b b' x y z : Tree} : RtcApply a x a' y → RtcApply b y b' z →
      RtcApply (fork leaf (fork (stem a) b)) x (fork (stem leaf) (fork (stem a) b)) z
  /-- Body `((a, b), c)` on a fork with left part `△`: run `a`; the output's left part
  must again be `△`. -/
  | triL {a a' b c r r' : Tree} : RtcApply a (fork leaf r) a' (fork leaf r') →
      RtcApply (fork leaf (fork (fork a b) c)) (fork leaf r)
        (fork (stem leaf) (fork (fork a b) c)) (fork leaf r')
  /-- Body `((a, b), c)` on a fork with a stem on the left: run `b`; the output's left
  part must again be a stem. -/
  | triS {a b b' c t r t' r' : Tree} : RtcApply b (fork (stem t) r) b' (fork (stem t') r') →
      RtcApply (fork leaf (fork (fork a b) c)) (fork (stem t) r)
        (fork (stem leaf) (fork (fork a b) c)) (fork (stem t') r')
  /-- Body `((a, b), c)` on a fork with a fork on the left: run `c`; the output's left
  part must again be a fork. -/
  | triF {a b c c' t₁ t₂ r s₁ s₂ r' : Tree} :
      RtcApply c (fork (fork t₁ t₂) r) c' (fork (fork s₁ s₂) r') →
      RtcApply (fork leaf (fork (fork a b) c)) (fork (fork t₁ t₂) r)
        (fork (stem leaf) (fork (fork a b) c)) (fork (fork s₁ s₂) r')

/-- **The output program is the reversal of the program.** -/
theorem rtcApply_rev {p x p' y : Tree} (h : RtcApply p x p' y) : p' = rtcRev p := by
  induction h with
  | sym _ ih => rw [ih, rtcRev_rtcRev]
  | _ => rfl

/-- `RtcRun p x y`: `p` maps `x` to `y` (the output program being `rtcRev p`). -/
def RtcRun (p x y : Tree) : Prop := RtcApply p x (rtcRev p) y

theorem RtcApply.run {p x p' y : Tree} (h : RtcApply p x p' y) : RtcRun p x y := by
  have := rtcApply_rev h
  subst this
  exact h

theorem rtcApply_iff_run {p x p' y : Tree} : RtcApply p x p' y ↔ p' = rtcRev p ∧ RtcRun p x y :=
  ⟨fun h => ⟨rtcApply_rev h, h.run⟩, fun ⟨e, h⟩ => e ▸ h⟩

/-- Running backwards. -/
theorem RtcRun.rev {p x y : Tree} (h : RtcRun p x y) : RtcRun (rtcRev p) y x := by
  have h' := RtcApply.sym h
  unfold RtcRun
  rw [rtcRev_rtcRev]
  exact h'

/-- **Running `rtcRev p` is running `p` backwards.** -/
theorem rtcRun_rev_iff {p x y : Tree} : RtcRun (rtcRev p) y x ↔ RtcRun p x y :=
  ⟨fun h => by have := h.rev; rwa [rtcRev_rtcRev] at this, RtcRun.rev⟩

/-! ## The rules as an interpreter -/

/-- The three cases of `tri`, with exit assertions. -/
def rtcTriRel (S : Tree → Tree → Tree → Prop) (a b c x y : Tree) : Prop :=
  (∃ r r', x = fork leaf r ∧ y = fork leaf r' ∧ S a x y) ∨
  (∃ t r t' r', x = fork (stem t) r ∧ y = fork (stem t') r' ∧ S b x y) ∨
  (∃ t₁ t₂ r s₁ s₂ r', x = fork (fork t₁ t₂) r ∧ y = fork (fork s₁ s₂) r' ∧ S c x y)

/-- One forward step of a body `q`, with runs of sub-programs given by `S`. -/
def rtcBody (S : Tree → Tree → Tree → Prop) : Tree → Tree → Tree → Prop
  | leaf, x, y => y = stem x
  | stem u, x, y => y = fork u x
  | fork leaf a, x, y => ∃ u v w y₀, x = fork u (fork v w) ∧ S a (fork u v) y₀ ∧ y = fork w y₀
  | fork (stem a) b, x, z => ∃ y, S a x y ∧ S b y z
  | fork (fork a b) c, x, y => rtcTriRel S a b c x y

/-- **One step of the interpreter.** `△` evaluates; `(△, q)` runs the body `q`
forwards; `(△△, q)` runs it backwards, which is a forward step with input and output
exchanged. Nothing else runs. -/
def rtcStep (S : Tree → Tree → Tree → Prop) (p x y : Tree) : Prop :=
  (p = leaf ∧ ∃ c x₀ y₀, x = fork c x₀ ∧ y = fork (rtcRev c) y₀ ∧ S c x₀ y₀) ∨
  (∃ q, p = fork leaf q ∧ rtcBody S q x y) ∨
  (∃ q, p = fork (stem leaf) q ∧ rtcBody S q y x)

theorem rtcTriRel_mono {S S' : Tree → Tree → Tree → Prop} (hS : ∀ p x y, S p x y → S' p x y)
    {a b c x y : Tree} (h : rtcTriRel S a b c x y) : rtcTriRel S' a b c x y := by
  rcases h with ⟨r, r', h1, h2, h3⟩ | ⟨t, r, t', r', h1, h2, h3⟩ |
    ⟨t₁, t₂, r, s₁, s₂, r', h1, h2, h3⟩
  · exact .inl ⟨r, r', h1, h2, hS _ _ _ h3⟩
  · exact .inr (.inl ⟨t, r, t', r', h1, h2, hS _ _ _ h3⟩)
  · exact .inr (.inr ⟨t₁, t₂, r, s₁, s₂, r', h1, h2, hS _ _ _ h3⟩)

theorem rtcBody_mono {S S' : Tree → Tree → Tree → Prop} (hS : ∀ p x y, S p x y → S' p x y) :
    ∀ {q x y : Tree}, rtcBody S q x y → rtcBody S' q x y
  | leaf, _, _, h => h
  | stem _, _, _, h => h
  | fork leaf _, _, _, ⟨u, v, w, y₀, h1, h2, h3⟩ => ⟨u, v, w, y₀, h1, hS _ _ _ h2, h3⟩
  | fork (stem _) _, _, _, ⟨y, h1, h2⟩ => ⟨y, hS _ _ _ h1, hS _ _ _ h2⟩
  | fork (fork _ _) _, _, _, h => rtcTriRel_mono hS h

theorem rtcStep_mono {S S' : Tree → Tree → Tree → Prop} (hS : ∀ p x y, S p x y → S' p x y)
    {p x y : Tree} (h : rtcStep S p x y) : rtcStep S' p x y := by
  rcases h with ⟨h0, c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, h1⟩ | ⟨q, h0, h1⟩
  · exact .inl ⟨h0, c, x₀, y₀, h1, h2, hS _ _ _ h3⟩
  · exact .inr (.inl ⟨q, h0, rtcBody_mono hS h1⟩)
  · exact .inr (.inr ⟨q, h0, rtcBody_mono hS h1⟩)

/-- The judgement forms, read off the last rule up to `sym`. -/
def rtcForm (S : Tree → Tree → Tree → Prop) (p x p' y : Tree) : Prop :=
  (p = leaf ∧ p' = leaf ∧ ∃ c x₀ y₀, x = fork c x₀ ∧ y = fork (rtcRev c) y₀ ∧ S c x₀ y₀) ∨
  (∃ q, p = fork leaf q ∧ p' = fork (stem leaf) q ∧ rtcBody S q x y) ∨
  (∃ q, p = fork (stem leaf) q ∧ p' = fork leaf q ∧ rtcBody S q y x)

theorem rtcForm_sym {S : Tree → Tree → Tree → Prop}
    (hS : ∀ p x y, S p x y → S (rtcRev p) y x) {p x p' y : Tree}
    (h : rtcForm S p x p' y) : rtcForm S p' y p x := by
  rcases h with ⟨h0, h0', c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, h0', h1⟩ | ⟨q, h0, h0', h1⟩
  · refine .inl ⟨h0', h0, rtcRev c, y₀, x₀, h2, ?_, hS _ _ _ h3⟩
    rw [h1, rtcRev_rtcRev]
  · exact .inr (.inr ⟨q, h0', h0, h1⟩)
  · exact .inr (.inl ⟨q, h0', h0, h1⟩)

theorem rtcApply_form {p x p' y : Tree} (h : RtcApply p x p' y) : rtcForm RtcRun p x p' y := by
  induction h with
  | sym _ ih => exact rtcForm_sym (fun _ _ _ h => h.rev) ih
  | eval h _ =>
    exact .inl ⟨rfl, rfl, _, _, _, rfl, by rw [rtcApply_rev h], h.run⟩
  | stem x => exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
  | push u x => exact .inr (.inl ⟨_, rfl, rfl, rfl⟩)
  | rot h _ => exact .inr (.inl ⟨_, rfl, rfl, _, _, _, _, rfl, h.run, rfl⟩)
  | seq h1 h2 _ _ => exact .inr (.inl ⟨_, rfl, rfl, _, h1.run, h2.run⟩)
  | triL h _ => exact .inr (.inl ⟨_, rfl, rfl, .inl ⟨_, _, rfl, rfl, h.run⟩⟩)
  | triS h _ => exact .inr (.inl ⟨_, rfl, rfl, .inr (.inl ⟨_, _, _, _, rfl, rfl, h.run⟩)⟩)
  | triF h _ =>
    exact .inr (.inl ⟨_, rfl, rfl, .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, h.run⟩)⟩)

/-- A forward body step whose sub-runs are runs is a derivation. -/
theorem rtcApply_of_body : ∀ {q x y : Tree}, rtcBody RtcRun q x y →
    RtcApply (fork leaf q) x (fork (stem leaf) q) y
  | leaf, x, _, h => by subst h; exact .stem x
  | stem u, x, _, h => by subst h; exact .push u x
  | fork leaf _, _, _, ⟨_, _, _, _, h1, h2, h3⟩ => by subst h1 h3; exact .rot h2
  | fork (stem _) _, _, _, ⟨_, h1, h2⟩ => .seq h1 h2
  | fork (fork _ _) _, _, _, h => by
    rcases h with ⟨_, _, h1, h2, h3⟩ | ⟨_, _, _, _, h1, h2, h3⟩ | ⟨_, _, _, _, _, _, h1, h2, h3⟩
    · subst h1 h2; exact .triL h3
    · subst h1 h2; exact .triS h3
    · subst h1 h2; exact .triF h3

/-- **The rules are a syntax-directed interpreter.** -/
theorem rtcRun_iff_step {p x y : Tree} : RtcRun p x y ↔ rtcStep RtcRun p x y := by
  constructor
  · intro h
    rcases rtcApply_form h with ⟨h0, -, c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, -, h1⟩ | ⟨q, h0, -, h1⟩
    · exact .inl ⟨h0, c, x₀, y₀, h1, h2, h3⟩
    · exact .inr (.inl ⟨q, h0, h1⟩)
    · exact .inr (.inr ⟨q, h0, h1⟩)
  · rintro (⟨rfl, c, x₀, y₀, rfl, rfl, h⟩ | ⟨q, rfl, h⟩ | ⟨q, rfl, h⟩)
    · exact RtcApply.eval h
    · exact rtcApply_of_body h
    · exact RtcApply.sym (rtcApply_of_body h)

theorem rtcRun_leaf_iff {x y : Tree} :
    RtcRun leaf x y ↔ ∃ c x₀ y₀, x = fork c x₀ ∧ y = fork (rtcRev c) y₀ ∧ RtcRun c x₀ y₀ := by
  rw [rtcRun_iff_step]
  constructor
  · rintro (⟨-, h⟩ | ⟨q, h, -⟩ | ⟨q, h, -⟩)
    · exact h
    · cases h
    · cases h
  · intro h; exact .inl ⟨rfl, h⟩

theorem rtcRun_fwd_iff {q x y : Tree} : RtcRun (fork leaf q) x y ↔ rtcBody RtcRun q x y := by
  rw [rtcRun_iff_step]
  constructor
  · rintro (⟨h, -⟩ | ⟨q', h, h'⟩ | ⟨q', h, -⟩)
    · cases h
    · cases h; exact h'
    · cases h
  · intro h; exact .inr (.inl ⟨q, rfl, h⟩)

theorem rtcRun_bwd_iff {q x y : Tree} : RtcRun (fork (stem leaf) q) y x ↔ rtcBody RtcRun q x y := by
  rw [rtcRun_iff_step]
  constructor
  · rintro (⟨h, -⟩ | ⟨q', h, -⟩ | ⟨q', h, h'⟩)
    · cases h
    · cases h
    · cases h; exact h'
  · intro h; exact .inr (.inr ⟨q, rfl, h⟩)

/-- Stems, and forks whose left part is not a marker, have no runs. -/
theorem rtcRun_none {p x y : Tree} (hp : p ≠ leaf) (hf : ∀ q, p ≠ fork leaf q)
    (hb : ∀ q, p ≠ fork (stem leaf) q) : ¬ RtcRun p x y := by
  rw [rtcRun_iff_step]
  rintro (⟨h, -⟩ | ⟨q, h, -⟩ | ⟨q, h, -⟩)
  · exact hp h
  · exact hf q h
  · exact hb q h

theorem rtcRun_stem_none {t x y : Tree} : ¬ RtcRun (stem t) x y :=
  rtcRun_none (by intro h; cases h) (by intro q h; cases h) (by intro q h; cases h)

/-! ## Determinism and the contract -/

theorem rtcApply_det_inj {p x p' y : Tree} (h : RtcApply p x p' y) :
    (∀ y₂, RtcRun p x y₂ → y₂ = y) ∧ (∀ x₂, RtcRun p x₂ y → x₂ = x) := by
  induction h with
  | @sym p x p' y h ih =>
    have hp : p' = rtcRev p := rtcApply_rev h
    subst hp
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · have := h₂.rev; rw [rtcRev_rtcRev] at this; exact ih.2 _ this
    · have := h₂.rev; rw [rtcRev_rtcRev] at this; exact ih.1 _ this
  | @eval c x c' y h ih =>
    have hc : c' = rtcRev c := rtcApply_rev h
    subst hc
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · obtain ⟨c₂, x₀, y₀, e1, rfl, h3⟩ := rtcRun_leaf_iff.mp h₂
      cases e1
      rw [ih.1 _ h3]
    · obtain ⟨c₂, x₀, y₀, rfl, e2, h3⟩ := rtcRun_leaf_iff.mp h₂
      injection e2 with e e'
      have := rtcRev_injective e
      subst this e'
      rw [ih.2 _ h3]
  | stem x =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · exact rtcRun_fwd_iff.mp h₂
    · have := rtcRun_fwd_iff.mp h₂
      cases this; rfl
  | push u x =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · exact rtcRun_fwd_iff.mp h₂
    · have := rtcRun_fwd_iff.mp h₂
      cases this; rfl
  | rot h ih =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · obtain ⟨u, v, w, y₀, e1, h2, rfl⟩ := rtcRun_fwd_iff.mp h₂
      cases e1
      rw [ih.1 _ h2]
    · obtain ⟨u, v, w, y₀, rfl, h2, e3⟩ := rtcRun_fwd_iff.mp h₂
      cases e3
      have := ih.2 _ h2
      cases this
      rfl
  | seq h1 h2 ih1 ih2 =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · obtain ⟨y', g1, g2⟩ := rtcRun_fwd_iff.mp h₂
      have := ih1.1 _ g1
      subst this
      exact ih2.1 _ g2
    · obtain ⟨y', g1, g2⟩ := rtcRun_fwd_iff.mp h₂
      have := ih2.2 _ g2
      subst this
      exact ih1.2 _ g1
  | triL h ih =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · rcases rtcRun_fwd_iff.mp h₂ with ⟨_, _, _, rfl, g⟩ | ⟨_, _, _, _, e, -⟩ |
        ⟨_, _, _, _, _, _, e, -⟩
      · exact ih.1 _ g
      · cases e
      · cases e
    · rcases rtcRun_fwd_iff.mp h₂ with ⟨_, _, rfl, _, g⟩ | ⟨_, _, _, _, -, e, -⟩ |
        ⟨_, _, _, _, _, _, -, e, -⟩
      · exact ih.2 _ g
      · cases e
      · cases e
  | triS h ih =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · rcases rtcRun_fwd_iff.mp h₂ with ⟨_, _, e, -⟩ | ⟨_, _, _, _, _, rfl, g⟩ |
        ⟨_, _, _, _, _, _, e, -⟩
      · cases e
      · exact ih.1 _ g
      · cases e
    · rcases rtcRun_fwd_iff.mp h₂ with ⟨_, _, -, e, -⟩ | ⟨_, _, _, _, rfl, _, g⟩ |
        ⟨_, _, _, _, _, _, -, e, -⟩
      · cases e
      · exact ih.2 _ g
      · cases e
  | triF h ih =>
    refine ⟨fun y₂ h₂ => ?_, fun x₂ h₂ => ?_⟩
    · rcases rtcRun_fwd_iff.mp h₂ with ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ |
        ⟨_, _, _, _, _, _, _, rfl, g⟩
      · cases e
      · cases e
      · exact ih.1 _ g
    · rcases rtcRun_fwd_iff.mp h₂ with ⟨_, _, -, e, -⟩ | ⟨_, _, _, _, -, e, -⟩ |
        ⟨_, _, _, _, _, _, rfl, _, g⟩
      · cases e
      · cases e
      · exact ih.2 _ g

/-- **Every tree is a partial function.** -/
theorem rtcRun_det {p x y y' : Tree} (h : RtcRun p x y) (h' : RtcRun p x y') : y' = y :=
  (rtcApply_det_inj h).1 _ h'

/-- **Every tree is injective.** -/
theorem rtcRun_inj {p x x' y : Tree} (h : RtcRun p x y) (h' : RtcRun p x' y) : x' = x :=
  (rtcApply_det_inj h).2 _ h'

/-- Determinism of `apply`: the pair `(p', y)` is a function of `(p, x)`. -/
theorem rtcApply_det {p x p₁ y₁ p₂ y₂ : Tree} (h₁ : RtcApply p x p₁ y₁)
    (h₂ : RtcApply p x p₂ y₂) : p₁ = p₂ ∧ y₁ = y₂ :=
  ⟨by rw [rtcApply_rev h₁, rtcApply_rev h₂], (rtcRun_det h₂.run h₁.run)⟩

/-- **The contract.** Applying the output pair gives back the input pair, and nothing
else: with `flip` the identity, `apply (flip (apply (p, x))) = (p, x)`. The output
program is `rtcRev p`, an involution on all trees. -/
theorem rtc_contract {p x p' y : Tree} (h : RtcApply p x p' y) :
    p' = rtcRev p ∧ RtcApply p' y p x ∧ ∀ q z, RtcApply p' y q z ↔ q = p ∧ z = x := by
  refine ⟨rtcApply_rev h, h.sym, fun q z => ⟨fun h' => ?_, fun ⟨e1, e2⟩ => e1 ▸ e2 ▸ h.sym⟩⟩
  have := rtcApply_det h' h.sym
  exact this

/-! ## Derivations with a height

Recursion through `eval` is analysed by induction on the height of derivations. -/

/-- `RtcN n p x p' y`: a derivation of height at most `n` (each rule adds one). -/
inductive RtcN : Nat → Tree → Tree → Tree → Tree → Prop where
  | sym {n p x p' y} : RtcN n p x p' y → RtcN (n + 1) p' y p x
  | eval {n c x c' y} : RtcN n c x c' y → RtcN (n + 1) leaf (fork c x) leaf (fork c' y)
  | stem (n x) : RtcN (n + 1) (fork leaf leaf) x (fork (stem leaf) leaf) (stem x)
  | push (n u x) : RtcN (n + 1) (fork leaf (stem u)) x (fork (stem leaf) (stem u)) (fork u x)
  | rot {n a a' u v w y} : RtcN n a (fork u v) a' y →
      RtcN (n + 1) (fork leaf (fork leaf a)) (fork u (fork v w))
        (fork (stem leaf) (fork leaf a)) (fork w y)
  | seq {n a a' b b' x y z} : RtcN n a x a' y → RtcN n b y b' z →
      RtcN (n + 1) (fork leaf (fork (stem a) b)) x (fork (stem leaf) (fork (stem a) b)) z
  | triL {n a a' b c r r'} : RtcN n a (fork leaf r) a' (fork leaf r') →
      RtcN (n + 1) (fork leaf (fork (fork a b) c)) (fork leaf r)
        (fork (stem leaf) (fork (fork a b) c)) (fork leaf r')
  | triS {n a b b' c t r t' r'} : RtcN n b (fork (stem t) r) b' (fork (stem t') r') →
      RtcN (n + 1) (fork leaf (fork (fork a b) c)) (fork (stem t) r)
        (fork (stem leaf) (fork (fork a b) c)) (fork (stem t') r')
  | triF {n a b c c' t₁ t₂ r s₁ s₂ r'} :
      RtcN n c (fork (fork t₁ t₂) r) c' (fork (fork s₁ s₂) r') →
      RtcN (n + 1) (fork leaf (fork (fork a b) c)) (fork (fork t₁ t₂) r)
        (fork (stem leaf) (fork (fork a b) c)) (fork (fork s₁ s₂) r')

theorem RtcN.succ {n p x p' y} (h : RtcN n p x p' y) : RtcN (n + 1) p x p' y := by
  induction h with
  | sym _ ih => exact .sym ih
  | eval _ ih => exact .eval ih
  | stem n x => exact .stem _ x
  | push n u x => exact .push _ u x
  | rot _ ih => exact .rot ih
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | triL _ ih => exact .triL ih
  | triS _ ih => exact .triS ih
  | triF _ ih => exact .triF ih

theorem RtcN.mono {m n p x p' y} (h : RtcN m p x p' y) (hmn : m ≤ n) : RtcN n p x p' y := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem RtcN.toApply {n p x p' y} (h : RtcN n p x p' y) : RtcApply p x p' y := by
  induction h with
  | sym _ ih => exact .sym ih
  | eval _ ih => exact .eval ih
  | stem n x => exact .stem x
  | push n u x => exact .push u x
  | rot _ ih => exact .rot ih
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | triL _ ih => exact .triL ih
  | triS _ ih => exact .triS ih
  | triF _ ih => exact .triF ih

theorem RtcApply.toN {p x p' y} (h : RtcApply p x p' y) : ∃ n, RtcN n p x p' y := by
  induction h with
  | sym _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .sym h⟩
  | eval _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .eval h⟩
  | stem x => exact ⟨_, .stem 0 x⟩
  | push u x => exact ⟨_, .push 0 u x⟩
  | rot _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .rot h⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨n, h1⟩ := ih1
    obtain ⟨m, h2⟩ := ih2
    exact ⟨_, .seq (h1.mono (Nat.le_max_left n m)) (h2.mono (Nat.le_max_right n m))⟩
  | triL _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .triL h⟩
  | triS _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .triS h⟩
  | triF _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .triF h⟩

/-- Runs of height at most `n`. -/
def RtcRunN (n : Nat) (p x y : Tree) : Prop := RtcN n p x (rtcRev p) y

theorem RtcRunN.toRun {n p x y} (h : RtcRunN n p x y) : RtcRun p x y := RtcN.toApply h

theorem RtcRunN.mono {m n p x y} (h : RtcRunN m p x y) (hmn : m ≤ n) : RtcRunN n p x y :=
  RtcN.mono h hmn

theorem rtcRun_iff_exists_runN {p x y : Tree} : RtcRun p x y ↔ ∃ n, RtcRunN n p x y :=
  ⟨fun h => RtcApply.toN h, fun ⟨_, h⟩ => h.toRun⟩

theorem RtcN.run {n p x p' y} (h : RtcN n p x p' y) : RtcRunN n p x y := by
  have := rtcApply_rev h.toApply
  subst this
  exact h

theorem RtcRunN.rev {n p x y} (h : RtcRunN n p x y) : RtcRunN (n + 1) (rtcRev p) y x := by
  have h' := RtcN.sym h
  unfold RtcRunN
  rw [rtcRev_rtcRev]
  exact h'

theorem rtcN_form {n p x p' y} (h : RtcN n p x p' y) :
    ∃ m, n = m + 1 ∧ rtcForm (RtcRunN m) p x p' y := by
  induction h with
  | @sym n p x p' y h ih =>
    obtain ⟨m, rfl, hf⟩ := ih
    refine ⟨m + 1, rfl, ?_⟩
    rcases hf with ⟨h0, h0', c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, h0', h1⟩ | ⟨q, h0, h0', h1⟩
    · refine .inl ⟨h0', h0, rtcRev c, y₀, x₀, h2, ?_, h3.rev⟩
      rw [h1, rtcRev_rtcRev]
    · exact .inr (.inr ⟨q, h0', h0, rtcBody_mono (fun _ _ _ h => h.mono (Nat.le_succ m)) h1⟩)
    · exact .inr (.inl ⟨q, h0', h0, rtcBody_mono (fun _ _ _ h => h.mono (Nat.le_succ m)) h1⟩)
  | eval h _ =>
    exact ⟨_, rfl, .inl ⟨rfl, rfl, _, _, _, rfl, by rw [rtcApply_rev h.toApply], h.run⟩⟩
  | stem n x => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, rfl⟩)⟩
  | push n u x => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, rfl⟩)⟩
  | rot h _ => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, _, _, _, _, rfl, h.run, rfl⟩)⟩
  | seq h1 h2 _ _ => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, _, h1.run, h2.run⟩)⟩
  | triL h _ => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, .inl ⟨_, _, rfl, rfl, h.run⟩⟩)⟩
  | triS h _ =>
    exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, .inr (.inl ⟨_, _, _, _, rfl, rfl, h.run⟩)⟩)⟩
  | triF h _ =>
    exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl, .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, h.run⟩)⟩)⟩

/-- **A run of height `n + 1` is one interpreter step over runs of height `n`.** -/
theorem rtcRunN_step {n : Nat} {p x y : Tree} (h : RtcRunN (n + 1) p x y) : rtcStep (RtcRunN n) p x y := by
  obtain ⟨m, hm, hf⟩ := rtcN_form h
  cases hm
  rcases hf with ⟨h0, -, c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, -, h1⟩ | ⟨q, h0, -, h1⟩
  · exact .inl ⟨h0, c, x₀, y₀, h1, h2, h3⟩
  · exact .inr (.inl ⟨q, h0, h1⟩)
  · exact .inr (.inr ⟨q, h0, h1⟩)

theorem rtcRunN_zero {p x y : Tree} : ¬ RtcRunN 0 p x y := by
  intro h
  obtain ⟨m, hm, -⟩ := rtcN_form h
  cases hm

/-! ## Named programs -/

/-- `eval`: the leaf. -/
def rtcEval : Tree := leaf
/-- Body `△`: `x ↦ △x`. -/
def rtcStemP : Tree := fork leaf leaf
/-- Body `△u`: `x ↦ (u, x)`. -/
def rtcPush (u : Tree) : Tree := fork leaf (stem u)
/-- Body `(△, a)`: `(u, (v, w)) ↦ (w, a (u, v))`. -/
def rtcRot (a : Tree) : Tree := fork leaf (fork leaf a)
/-- Body `(△a, b)`: `a` then `b`. -/
def rtcSeq (a b : Tree) : Tree := fork leaf (fork (stem a) b)
/-- Body `((a, b), c)`: branch on the left part. -/
def rtcTri (a b c : Tree) : Tree := fork leaf (fork (fork a b) c)
/-- A program with no runs. -/
def rtcFail : Tree := stem leaf

theorem rtcRun_eval_iff {x y : Tree} :
    RtcRun rtcEval x y ↔ ∃ c x₀ y₀, x = fork c x₀ ∧ y = fork (rtcRev c) y₀ ∧ RtcRun c x₀ y₀ :=
  rtcRun_leaf_iff

theorem rtcRun_eval_fork_iff {c x y : Tree} :
    RtcRun rtcEval (fork c x) y ↔ ∃ y₀, y = fork (rtcRev c) y₀ ∧ RtcRun c x y₀ := by
  rw [rtcRun_eval_iff]
  constructor
  · rintro ⟨c', x', y', e, rfl, h⟩
    cases e
    exact ⟨_, rfl, h⟩
  · rintro ⟨y₀, rfl, h⟩
    exact ⟨_, _, _, rfl, rfl, h⟩

theorem rtcRun_stemP_iff {x y : Tree} : RtcRun rtcStemP x y ↔ y = stem x :=
  rtcRun_fwd_iff

theorem rtcRun_stemInv_iff {x y : Tree} : RtcRun (rtcRev rtcStemP) x y ↔ x = stem y := by
  rw [rtcRun_rev_iff, rtcRun_stemP_iff]

theorem rtcRun_push_iff {u x y : Tree} : RtcRun (rtcPush u) x y ↔ y = fork u x :=
  rtcRun_fwd_iff

/-- `△u` read backwards: pop `u`, checking that the left part is `u`. -/
def rtcPop (u : Tree) : Tree := rtcRev (rtcPush u)

theorem rtcRun_pop_iff {u x y : Tree} : RtcRun (rtcPop u) x y ↔ x = fork u y := by
  rw [rtcPop, rtcRun_rev_iff, rtcRun_push_iff]

theorem rtcRun_rot_iff {a x y : Tree} :
    RtcRun (rtcRot a) x y ↔
      ∃ u v w y₀, x = fork u (fork v w) ∧ RtcRun a (fork u v) y₀ ∧ y = fork w y₀ :=
  rtcRun_fwd_iff

theorem rtcRun_seq_iff {a b x z : Tree} :
    RtcRun (rtcSeq a b) x z ↔ ∃ y, RtcRun a x y ∧ RtcRun b y z :=
  rtcRun_fwd_iff

theorem RtcRun.seq {a b x y z : Tree} (h₁ : RtcRun a x y) (h₂ : RtcRun b y z) :
    RtcRun (rtcSeq a b) x z :=
  rtcRun_seq_iff.mpr ⟨y, h₁, h₂⟩

theorem rtcRun_tri_iff {a b c x y : Tree} :
    RtcRun (rtcTri a b c) x y ↔ rtcTriRel RtcRun a b c x y :=
  rtcRun_fwd_iff

theorem rtcRun_tri_leaf {a b c r y : Tree} :
    RtcRun (rtcTri a b c) (fork leaf r) y ↔ ∃ r', y = fork leaf r' ∧ RtcRun a (fork leaf r) y := by
  rw [rtcRun_tri_iff]
  constructor
  · rintro (⟨_, r', -, rfl, h⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩)
    · exact ⟨r', rfl, h⟩
    · cases e
    · cases e
  · rintro ⟨r', rfl, h⟩
    exact .inl ⟨_, _, rfl, rfl, h⟩

theorem rtcRun_tri_stem {a b c t r y : Tree} :
    RtcRun (rtcTri a b c) (fork (stem t) r) y ↔
      ∃ t' r', y = fork (stem t') r' ∧ RtcRun b (fork (stem t) r) y := by
  rw [rtcRun_tri_iff]
  constructor
  · rintro (⟨_, _, e, -⟩ | ⟨_, _, t', r', -, rfl, h⟩ | ⟨_, _, _, _, _, _, e, -⟩)
    · cases e
    · exact ⟨t', r', rfl, h⟩
    · cases e
  · rintro ⟨t', r', rfl, h⟩
    exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩)

theorem rtcRun_tri_fork {a b c t₁ t₂ r y : Tree} :
    RtcRun (rtcTri a b c) (fork (fork t₁ t₂) r) y ↔
      ∃ s₁ s₂ r', y = fork (fork s₁ s₂) r' ∧ RtcRun c (fork (fork t₁ t₂) r) y := by
  rw [rtcRun_tri_iff]
  constructor
  · rintro (⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, s₁, s₂, r', -, rfl, h⟩)
    · cases e
    · cases e
    · exact ⟨s₁, s₂, r', rfl, h⟩
  · rintro ⟨s₁, s₂, r', rfl, h⟩
    exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, h⟩)

theorem rtcRun_tri_leafIn {a b c y : Tree} : ¬ RtcRun (rtcTri a b c) leaf y := by
  rw [rtcRun_tri_iff]
  rintro (⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩) <;> cases e

theorem rtcRun_tri_stemIn {a b c t y : Tree} : ¬ RtcRun (rtcTri a b c) (stem t) y := by
  rw [rtcRun_tri_iff]
  rintro (⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, _, _, e, -⟩) <;> cases e

theorem rtcRun_fail {x y : Tree} : ¬ RtcRun rtcFail x y := rtcRun_stem_none

/-- Height-indexed `seq`: the two parts run at a smaller height. -/
theorem rtcRunN_seq {a b x z : Tree} {k : Nat} (h : RtcRunN (k + 1) (rtcSeq a b) x z) :
    ∃ y, RtcRunN k a x y ∧ RtcRunN k b y z := by
  rcases rtcRunN_step h with ⟨e, -⟩ | ⟨q, e, hb⟩ | ⟨q, e, -⟩
  · cases e
  · cases e; exact hb
  · cases e

/-- Height-indexed `eval`. -/
theorem rtcRunN_eval {c x y : Tree} {k : Nat} (h : RtcRunN (k + 1) rtcEval (fork c x) y) :
    ∃ y₀, y = fork (rtcRev c) y₀ ∧ RtcRunN k c x y₀ := by
  rcases rtcRunN_step h with ⟨-, c', x', y', e, rfl, hc⟩ | ⟨q, e, -⟩ | ⟨q, e, -⟩
  · cases e; exact ⟨_, rfl, hc⟩
  · cases e
  · cases e

/-- Height-indexed `tri`. -/
theorem rtcRunN_tri {a b c x y : Tree} {k : Nat} (h : RtcRunN (k + 1) (rtcTri a b c) x y) :
    rtcTriRel (RtcRunN k) a b c x y := by
  rcases rtcRunN_step h with ⟨e, -⟩ | ⟨q, e, hb⟩ | ⟨q, e, -⟩
  · cases e
  · cases e; exact hb
  · cases e

/-! ## Derived programs -/

/-- The identity: `△` then its reversal. -/
def rtcId : Tree := rtcSeq rtcStemP (rtcRev rtcStemP)

@[simp] theorem rtcRun_id_iff {x y : Tree} : RtcRun rtcId x y ↔ y = x := by
  simp only [rtcId, rtcRun_seq_iff, rtcRun_stemP_iff, rtcRun_stemInv_iff]
  constructor
  · rintro ⟨_, rfl, h⟩; cases h; rfl
  · rintro rfl; exact ⟨_, rfl, rfl⟩

/-- `(p, q) ↦ (q, a p)`. -/
def rtcFlipOn (a : Tree) : Tree := rtcSeq (rtcPush leaf) (rtcRot (rtcSeq (rtcPop leaf) a))

theorem rtcRun_flipOn_iff {a x y : Tree} :
    RtcRun (rtcFlipOn a) x y ↔ ∃ p q p', x = fork p q ∧ RtcRun a p p' ∧ y = fork q p' := by
  simp only [rtcFlipOn, rtcRun_seq_iff, rtcRun_push_iff, rtcRun_rot_iff, rtcRun_pop_iff]
  constructor
  · rintro ⟨_, rfl, u, v, w, y₀, e, ⟨_, e', h⟩, rfl⟩
    cases e; cases e'
    exact ⟨_, _, _, rfl, h, rfl⟩
  · rintro ⟨p, q, p', rfl, h, rfl⟩
    exact ⟨_, rfl, _, _, _, _, rfl, ⟨_, rfl, h⟩, rfl⟩

/-- `(p, q) ↦ (q, p)`. -/
def rtcSwap : Tree := rtcFlipOn rtcId

theorem rtcRun_swap_iff {x y : Tree} : RtcRun rtcSwap x y ↔ ∃ p q, x = fork p q ∧ y = fork q p := by
  simp only [rtcSwap, rtcRun_flipOn_iff, rtcRun_id_iff]
  constructor
  · rintro ⟨p, q, _, rfl, rfl, rfl⟩; exact ⟨_, _, rfl, rfl⟩
  · rintro ⟨p, q, rfl, rfl⟩; exact ⟨_, _, _, rfl, rfl, rfl⟩

@[simp] theorem rtcRun_swap_fork {p q y : Tree} : RtcRun rtcSwap (fork p q) y ↔ y = fork q p := by
  rw [rtcRun_swap_iff]
  constructor
  · rintro ⟨_, _, e, rfl⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, rfl, rfl⟩

/-- `(p, q) ↦ (a p, b q)`, on forks. -/
def rtcOn (a b : Tree) : Tree := rtcSeq (rtcFlipOn a) (rtcFlipOn b)

theorem rtcRun_on_iff {a b x y : Tree} :
    RtcRun (rtcOn a b) x y ↔
      ∃ p q p' q', x = fork p q ∧ RtcRun a p p' ∧ RtcRun b q q' ∧ y = fork p' q' := by
  simp only [rtcOn, rtcRun_seq_iff, rtcRun_flipOn_iff]
  constructor
  · rintro ⟨_, ⟨p, q, p', rfl, h1, rfl⟩, ⟨_, _, q', e, h2, rfl⟩⟩
    cases e
    exact ⟨_, _, _, _, rfl, h1, h2, rfl⟩
  · rintro ⟨p, q, p', q', rfl, h1, h2, rfl⟩
    exact ⟨_, ⟨_, _, _, rfl, h1, rfl⟩, ⟨_, _, _, rfl, h2, rfl⟩⟩

@[simp] theorem rtcRun_on_fork {a b p q y : Tree} :
    RtcRun (rtcOn a b) (fork p q) y ↔ ∃ p' q', RtcRun a p p' ∧ RtcRun b q q' ∧ y = fork p' q' := by
  rw [rtcRun_on_iff]
  constructor
  · rintro ⟨_, _, p', q', e, h1, h2, rfl⟩; cases e; exact ⟨_, _, h1, h2, rfl⟩
  · rintro ⟨p', q', h1, h2, rfl⟩; exact ⟨_, _, _, _, rfl, h1, h2, rfl⟩

/-- `(u, (v, w)) ↦ ((u, v), w)`. -/
def rtcAssocInv : Tree := rtcSeq (rtcRot rtcId) rtcSwap

theorem rtcRun_assocInv_iff {x y : Tree} :
    RtcRun rtcAssocInv x y ↔ ∃ u v w, x = fork u (fork v w) ∧ y = fork (fork u v) w := by
  simp only [rtcAssocInv, rtcRun_seq_iff, rtcRun_rot_iff, rtcRun_id_iff, rtcRun_swap_iff]
  constructor
  · rintro ⟨_, ⟨u, v, w, _, rfl, rfl, rfl⟩, ⟨_, _, e, rfl⟩⟩
    cases e
    exact ⟨_, _, _, rfl, rfl⟩
  · rintro ⟨u, v, w, rfl, rfl⟩
    exact ⟨_, ⟨_, _, _, _, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩

/-- `((u, v), w) ↦ (u, (v, w))`: the reversal of `rtcAssocInv`. -/
def rtcAssoc : Tree := rtcRev rtcAssocInv

theorem rtcRun_assoc_iff {x y : Tree} :
    RtcRun rtcAssoc x y ↔ ∃ u v w, x = fork (fork u v) w ∧ y = fork u (fork v w) := by
  rw [rtcAssoc, rtcRun_rev_iff, rtcRun_assocInv_iff]
  constructor
  · rintro ⟨u, v, w, h1, h2⟩; exact ⟨u, v, w, h2, h1⟩
  · rintro ⟨u, v, w, h1, h2⟩; exact ⟨u, v, w, h2, h1⟩

/-- `(p, (q, s)) ↦ (q, (p, s))`. -/
def rtcXchg : Tree := rtcSeq rtcAssocInv (rtcSeq (rtcOn rtcSwap rtcId) rtcAssoc)

theorem rtcRun_xchg_iff {x y : Tree} :
    RtcRun rtcXchg x y ↔ ∃ p q s, x = fork p (fork q s) ∧ y = fork q (fork p s) := by
  simp only [rtcXchg, rtcRun_seq_iff, rtcRun_assocInv_iff, rtcRun_assoc_iff, rtcRun_on_iff,
    rtcRun_swap_iff, rtcRun_id_iff]
  constructor
  · rintro ⟨_, ⟨p, q, s, rfl, rfl⟩, _, ⟨_, _, _, _, e, ⟨_, _, e', rfl⟩, rfl, rfl⟩,
      ⟨_, _, _, e'', rfl⟩⟩
    cases e; cases e'; cases e''
    exact ⟨_, _, _, rfl, rfl⟩
  · rintro ⟨p, q, s, rfl, rfl⟩
    exact ⟨_, ⟨_, _, _, rfl, rfl⟩, _, ⟨_, _, _, _, rfl, ⟨_, _, rfl, rfl⟩, rfl, rfl⟩,
      ⟨_, _, _, rfl, rfl⟩⟩

@[simp] theorem rtcRun_xchg_fork {p q s y : Tree} :
    RtcRun rtcXchg (fork p (fork q s)) y ↔ y = fork q (fork p s) := by
  rw [rtcRun_xchg_iff]
  constructor
  · rintro ⟨_, _, _, e, rfl⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, _, rfl, rfl⟩

/-- Put a stem on the left part: `(l, r) ↦ (△l, r)`. On a program in the data it
turns `(△, q)` into `(△△, q)`. -/
def rtcMk : Tree := rtcOn rtcStemP rtcId

/-- `(△l, r) ↦ (l, r)`. -/
def rtcUnmk : Tree := rtcRev rtcMk

@[simp] theorem rtcRun_mk_fork {l r y : Tree} : RtcRun rtcMk (fork l r) y ↔ y = fork (stem l) r := by
  simp only [rtcMk, rtcRun_on_fork, rtcRun_stemP_iff, rtcRun_id_iff]
  constructor
  · rintro ⟨_, _, rfl, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, _, rfl, rfl, rfl⟩

@[simp] theorem rtcRun_unmk_iff {x y : Tree} : RtcRun rtcUnmk x y ↔ ∃ l r, y = fork l r ∧ x = fork (stem l) r := by
  rw [rtcUnmk, rtcRun_rev_iff]
  constructor
  · intro h
    rcases rtcRun_on_iff.mp h with ⟨l, r, _, _, rfl, -, -, -⟩
    rw [rtcRun_mk_fork] at h
    exact ⟨l, r, rfl, h⟩
  · rintro ⟨l, r, rfl, rfl⟩
    exact rtcRun_mk_fork.mpr rfl

@[simp] theorem rtcRun_unmk_fork {l r y : Tree} :
    RtcRun rtcUnmk (fork (stem l) r) y ↔ y = fork l r := by
  rw [rtcRun_unmk_iff]
  constructor
  · rintro ⟨_, _, rfl, e⟩; cases e; rfl
  · rintro rfl; exact ⟨_, _, rfl, rfl⟩

/-! ## `on` on all trees

`rtcOn` acts on forks only. RevCore's `on` also maps `△ ↦ △` and `△u ↦ △(a u)`;
a `tri` on the whole input does it. -/

/-- `△ ↦ △`, `△u ↦ △(a u)`, `(u, v) ↦ (a u, b v)`. -/
def rtcOnAll (a b : Tree) : Tree :=
  rtcSeq (rtcPush leaf) (rtcSeq rtcSwap (rtcSeq
    (rtcTri rtcId (rtcOn (rtcSeq (rtcRev rtcStemP) (rtcSeq a rtcStemP)) rtcId) (rtcOn (rtcOn a b) rtcId))
    (rtcSeq rtcSwap (rtcPop leaf))))

theorem rtcRun_onAll_leaf {a b y : Tree} : RtcRun (rtcOnAll a b) leaf y ↔ y = leaf := by
  constructor
  · intro h
    obtain ⟨_, h0, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_push_iff] at h0; subst h0
    obtain ⟨_, h1, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_swap_fork] at h1; subst h1
    obtain ⟨_, h2, h⟩ := rtcRun_seq_iff.mp h
    obtain ⟨r', rfl, h2⟩ := rtcRun_tri_leaf.mp h2
    rw [rtcRun_id_iff] at h2; cases h2
    obtain ⟨_, h3, h4⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_swap_fork] at h3; subst h3
    rw [rtcRun_pop_iff] at h4; cases h4; rfl
  · rintro rfl
    exact (rtcRun_push_iff.mpr rfl).seq <| (rtcRun_swap_fork.mpr rfl).seq <|
      (rtcRun_tri_leaf.mpr ⟨_, rfl, rtcRun_id_iff.mpr rfl⟩).seq <|
      (rtcRun_swap_fork.mpr rfl).seq (rtcRun_pop_iff.mpr rfl)

theorem rtcRun_onAll_stem {a b u y : Tree} :
    RtcRun (rtcOnAll a b) (stem u) y ↔ ∃ u', RtcRun a u u' ∧ y = stem u' := by
  constructor
  · intro h
    obtain ⟨_, h0, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_push_iff] at h0; subst h0
    obtain ⟨_, h1, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_swap_fork] at h1; subst h1
    obtain ⟨_, h2, h⟩ := rtcRun_seq_iff.mp h
    obtain ⟨t', r', rfl, h2⟩ := rtcRun_tri_stem.mp h2
    obtain ⟨p', q', g1, g2, e⟩ := rtcRun_on_fork.mp h2
    rw [rtcRun_id_iff] at g2; subst g2
    obtain ⟨_, k1, k⟩ := rtcRun_seq_iff.mp g1
    rw [rtcRun_stemInv_iff] at k1; cases k1
    obtain ⟨u', k2, k3⟩ := rtcRun_seq_iff.mp k
    rw [rtcRun_stemP_iff] at k3; subst k3
    cases e
    obtain ⟨_, h3, h4⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_swap_fork] at h3; subst h3
    rw [rtcRun_pop_iff] at h4; cases h4
    exact ⟨_, k2, rfl⟩
  · rintro ⟨u', h, rfl⟩
    exact (rtcRun_push_iff.mpr rfl).seq <| (rtcRun_swap_fork.mpr rfl).seq <|
      (rtcRun_tri_stem.mpr ⟨_, _, rfl, rtcRun_on_fork.mpr ⟨_, _,
        (rtcRun_stemInv_iff.mpr rfl).seq (h.seq (rtcRun_stemP_iff.mpr rfl)),
        rtcRun_id_iff.mpr rfl, rfl⟩⟩).seq <|
      (rtcRun_swap_fork.mpr rfl).seq (rtcRun_pop_iff.mpr rfl)

theorem rtcRun_onAll_fork {a b u v y : Tree} :
    RtcRun (rtcOnAll a b) (fork u v) y ↔
      ∃ u' v', RtcRun a u u' ∧ RtcRun b v v' ∧ y = fork u' v' := by
  constructor
  · intro h
    obtain ⟨_, h0, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_push_iff] at h0; subst h0
    obtain ⟨_, h1, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_swap_fork] at h1; subst h1
    obtain ⟨_, h2, h⟩ := rtcRun_seq_iff.mp h
    obtain ⟨s₁, s₂, r', rfl, h2⟩ := rtcRun_tri_fork.mp h2
    obtain ⟨p', q', g1, g2, e⟩ := rtcRun_on_fork.mp h2
    rw [rtcRun_id_iff] at g2; subst g2
    obtain ⟨u', v', k1, k2, rfl⟩ := rtcRun_on_fork.mp g1
    cases e
    obtain ⟨_, h3, h4⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_swap_fork] at h3; subst h3
    rw [rtcRun_pop_iff] at h4; cases h4
    exact ⟨_, _, k1, k2, rfl⟩
  · rintro ⟨u', v', h1, h2, rfl⟩
    exact (rtcRun_push_iff.mpr rfl).seq <| (rtcRun_swap_fork.mpr rfl).seq <|
      (rtcRun_tri_fork.mpr ⟨_, _, _, rfl, rtcRun_on_fork.mpr ⟨_, _,
        rtcRun_on_fork.mpr ⟨_, _, h1, h2, rfl⟩, rtcRun_id_iff.mpr rfl, rfl⟩⟩).seq <|
      (rtcRun_swap_fork.mpr rfl).seq (rtcRun_pop_iff.mpr rfl)

/-! ## Reflection

`△` runs a program held in the data. Flipping the marker of a program in the data
runs it backwards; and because the body `△u` keeps `u` in the program, building
`(△, △x)` from `x` and evaluating it copies `x`. -/

/-- **Uncall.** `((△, q), y) ↦ ((△, q), x)` where `(△, q)` maps `x` to `y`: put a stem
on the marker of the program in the data, then evaluate. -/
def rtcUncall : Tree := rtcSeq (rtcOn rtcMk rtcId) rtcEval

theorem rtcUncall_iff {q y w : Tree} :
    RtcRun rtcUncall (fork (fork leaf q) y) w ↔
      ∃ x, w = fork (fork leaf q) x ∧ RtcRun (fork leaf q) x y := by
  constructor
  · intro h
    obtain ⟨_, h1, h2⟩ := rtcRun_seq_iff.mp h
    obtain ⟨_, _, g1, g2, rfl⟩ := rtcRun_on_fork.mp h1
    rw [rtcRun_mk_fork] at g1; rw [rtcRun_id_iff] at g2; subst g1 g2
    obtain ⟨x, rfl, h3⟩ := rtcRun_eval_fork_iff.mp h2
    exact ⟨x, rfl, rtcRun_fwd_iff.mpr (rtcRun_bwd_iff.mp h3)⟩
  · rintro ⟨x, rfl, h⟩
    exact (rtcRun_on_fork.mpr ⟨_, _, rtcRun_mk_fork.mpr rfl, rtcRun_id_iff.mpr rfl, rfl⟩).seq
      (rtcRun_eval_fork_iff.mpr ⟨x, rfl, rtcRun_bwd_iff.mpr (rtcRun_fwd_iff.mp h)⟩)

/-- **Copy.** `x ↦ (x, x)`: build the program `(△, △x)` from `x`, evaluate it on `△`,
and take the two copies of `x` apart. -/
def rtcCopy : Tree :=
  rtcSeq rtcStemP (rtcSeq (rtcPush leaf) (rtcSeq (rtcPush leaf) (rtcSeq rtcSwap (rtcSeq rtcEval
    (rtcOn (rtcSeq rtcUnmk (rtcSeq (rtcPop leaf) (rtcRev rtcStemP))) (rtcSeq rtcSwap (rtcPop leaf)))))))

theorem rtcCopy_iff {x y : Tree} : RtcRun rtcCopy x y ↔ y = fork x x := by
  constructor
  · intro h
    obtain ⟨_, h0, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_stemP_iff] at h0; subst h0
    obtain ⟨_, h1, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_push_iff] at h1; subst h1
    obtain ⟨_, h2, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_push_iff] at h2; subst h2
    obtain ⟨_, h3, h⟩ := rtcRun_seq_iff.mp h
    rw [rtcRun_swap_fork] at h3; subst h3
    obtain ⟨_, h4, h⟩ := rtcRun_seq_iff.mp h
    obtain ⟨w, hw, h4⟩ := rtcRun_eval_fork_iff.mp h4
    have hw' : w = fork x leaf := (rtcRun_push_iff (u := x)).mp h4
    subst hw' hw
    rw [rtcRev_fwd] at h
    obtain ⟨p', q', g1, g2, rfl⟩ := rtcRun_on_fork.mp h
    obtain ⟨_, k1, k⟩ := rtcRun_seq_iff.mp g1
    rw [rtcRun_unmk_fork] at k1; subst k1
    obtain ⟨_, k2, k3⟩ := rtcRun_seq_iff.mp k
    rw [rtcRun_pop_iff] at k2; cases k2
    rw [rtcRun_stemInv_iff] at k3; cases k3
    obtain ⟨_, m1, m2⟩ := rtcRun_seq_iff.mp g2
    rw [rtcRun_swap_fork] at m1; subst m1
    rw [rtcRun_pop_iff] at m2; cases m2
    rfl
  · rintro rfl
    refine (rtcRun_stemP_iff.mpr rfl).seq <| (rtcRun_push_iff.mpr rfl).seq <|
      (rtcRun_push_iff.mpr rfl).seq <| (rtcRun_swap_fork.mpr rfl).seq <|
      (rtcRun_eval_fork_iff.mpr ⟨_, rfl, rtcRun_push_iff.mpr rfl⟩).seq ?_
    rw [show rtcRev (rtcPush x) = fork (stem leaf) (stem x) from rfl]
    exact rtcRun_on_fork.mpr ⟨_, _,
      (rtcRun_unmk_fork.mpr rfl).seq ((rtcRun_pop_iff.mpr rfl).seq (rtcRun_stemInv_iff.mpr rfl)),
      (rtcRun_swap_fork.mpr rfl).seq (rtcRun_pop_iff.mpr rfl), rfl⟩

end RevTC
end TreeCalculus

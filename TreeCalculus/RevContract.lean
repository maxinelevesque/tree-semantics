/-
# The two-way tree calculus: codes, reversal and the contract

This module proves the basic facts about the calculus of `RevCore`. Codes are
read back by `decode`, and `code` is injective. Reversal is an involution on
atoms and on programs, and in a fragment closed under inverses a program and
its reversal are allowed together. Every program is a partial function
(`Run.det`) and an injective one, in every fragment (`Run.inj`).

**Running backwards.** In a fragment closed under inverses, `Run ok P x y`
holds exactly when `Run ok P.rev y x` does (`run_rev`, `run_rev_iff`). The
work is in the loop. `iter_iff_chain` reads a loop run as a finite chain
`x = s₀ → s₁ → ⋯ → sₙ = z` of body steps whose interior states carry neither
tag (`Chain`, `Mid`); such a chain read backwards (`Chain.reverse`) is a chain
of the reversed body, and since `loop (!d) a.rev` has the old end tag as its
start tag and the old start tag as its end tag, it is a run of the reversed
loop (`iter_rev`). In particular `eval` undoes itself.

**The contract.** In a fragment closed under inverses, `Apply ok a b` gives
`Apply ok b a`, and `b ↦ a` is the only result: with `flip = id`,
`apply (flip (apply a)) = a` (`apply_contract`). The variant `Apply'` keeps the
code in place, `(c, x) ↦ (c, y)`, and needs a real flip, `flip'`, which swaps
the code of `P` for the code of `P.rev`; then apply, flip, apply, flip returns
to the start (`apply'_contract`).

**Shape.** Independently of this calculus: if `apply (p, x) = (h p, g p x)` and
`flip (u, v) = (f u, v)` satisfy the contract and every program halts on some
input, then `h` is a bijection with inverse `r`, `f = r ∘ r`, and `g (r p)`
undoes `g p` (`shape`). So `flip = id` exactly when the inverse of `h` is an
involution, and a calculus that leaves the program in place (`h = id`) has
`flip = id` and only self-inverse programs. RevCore's `apply` is the first
kind: `h` sends the code of `P` to the code of `P.rev`, an involution.

**Examples.** `idP` is the identity on every tree. `countdown`, started on
`(△, (X, △ⁿ⁺²△))`, moves the numeral into the tag position and counts it down
to the end tag, running its body `n + 2` times; its reversal runs it backwards.
`triSwap` has no output on `(△, △△)` because its branch changes the shape of
the left part.

* `decode_code`, `code_decode`, `code_injective`   codes are read back; `code` is injective
* `Atom.rev_rev`, `Prog.rev_rev`, `allowed_rev`   reversal is an involution; closed fragments
                                  allow `P` and `P.rev` together
* `Run.det`, `Iter.det`, `Run.mono`   programs are partial functions; runs survive
                                  enlarging the fragment
* `Chain`, `Chain.reverse`, `iter_iff_chain`   **loop runs are finite chains through untagged
                                  states, and chains reverse**
* `run_rev`, `run_rev_iff`, `iter_rev`   **for `ok` closed under `Atom.rev`:
                                  `Run ok P.rev y x ↔ Run ok P x y`**
* `Run.inj`                       **every program is injective, in every fragment**
* `eval_self_inverse`             `eval` undoes itself
* `Apply.det`, `apply_apply`, `apply_contract`   **`Apply ok a b → (Apply ok b b' ↔ b' = a)`**
* `Apply'`, `flip'`, `flip'_flip'`, `apply'_flip'`, `apply'_contract`   **the program-stays-put
                                  form: `Apply' ok a b → (Apply' ok (flip' b) b' ↔ flip' b' = a)`**
* `shape`, `shape_flip_id_of_involutive`, `shape_of_h_id`   **what the contract forces of any
                                  `apply`/`flip` pair**
* `nLeaves_code_rev`, `nStems_code_rev`   reversal keeps the leaf and stem counts of a code
* `run_idP`, `run_countdown`, `run_countdown_okCD`, `run_countdown_rev`, `not_run_triSwap`
                                  non-vacuity: identity, a loop with `n + 2` iterations,
                                  a failed exit assertion

**Not proved here.** Which pieces are needed and which are definable from the
others (`RevNecessary`, `RevUniversal`). The contract for fragments that are not
closed under inverses: there `apply_apply` can fail (a fragment with `stem`
but not `stemInv` cannot run `P.rev` for `P = stem`), though `Run.inj` still
holds. Anything about which inputs a program halts on; the `halts` premise of
`shape` is an assumption about the abstract pair, not a theorem about this
calculus. Reversal as a program of the calculus acting on codes: here `P.rev`
is computed in the metalanguage.
-/
import TreeCalculus.RevCore

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Codes -/

theorem decAtom_atomCode (a : Atom) : decAtom (atomCode a) = some a := by
  cases a <;> rfl

theorem decBool_boolCode (b : Bool) : decBool (boolCode b) = some b := by
  cases b <;> rfl

theorem decode_code (P : Prog) : decode (code P) = some P := by
  induction P with
  | atom a => simp [code, tag, decode, decAtom_atomCode]
  | seq a b iha ihb => simp [code, tag, decode, iha, ihb]
  | tri a b c iha ihb ihc => simp [code, tag, decode, iha, ihb, ihc]
  | on a b iha ihb => simp [code, tag, decode, iha, ihb]
  | loop d a ih => simp [code, tag, decode, decBool_boolCode, ih]

theorem atomCode_of_decAtom {t : Tree} {a : Atom} (h : decAtom t = some a) : atomCode a = t := by
  unfold decAtom at h
  split at h <;> cases h <;> rfl

theorem boolCode_of_decBool {t : Tree} {b : Bool} (h : decBool t = some b) : boolCode b = t := by
  unfold decBool at h
  split at h <;> cases h <;> rfl

theorem code_decode {c : Tree} {P : Prog} (h : decode c = some P) : code P = c := by
  induction c using decode.induct generalizing P with
  | case1 t =>
    simp only [decode, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [code, tag, atomCode_of_decAtom ha]
  | case2 a b p q hb ha iha ihb =>
    simp only [decode, ha, hb, Option.some.injEq] at h
    subst h; simp [code, tag, iha ha, ihb hb]
  | case3 a b hn =>
    cases ha : decode a with
    | none => simp [decode, ha] at h
    | some p => cases hb : decode b with
      | none => simp [decode, ha, hb] at h
      | some q => exact (hn _ _ ha hb).elim
  | case4 a b c p q r hc hb ha iha ihb ihc =>
    simp only [decode, ha, hb, hc, Option.some.injEq] at h
    subst h; simp [code, tag, iha ha, ihb hb, ihc hc]
  | case5 a b c hn =>
    cases ha : decode a with
    | none => simp [decode, ha] at h
    | some p => cases hb : decode b with
      | none => simp [decode, ha, hb] at h
      | some q => cases hc : decode c with
        | none => simp [decode, ha, hb, hc] at h
        | some r => exact (hn _ _ _ ha hb hc).elim
  | case6 a b p q hb ha iha ihb =>
    simp only [decode, ha, hb, Option.some.injEq] at h
    subst h; simp [code, tag, iha ha, ihb hb]
  | case7 a b hn =>
    cases ha : decode a with
    | none => simp [decode, ha] at h
    | some p => cases hb : decode b with
      | none => simp [decode, ha, hb] at h
      | some q => exact (hn _ _ ha hb).elim
  | case8 d a e p ha hd iha =>
    simp only [decode, ha, hd, Option.some.injEq] at h
    subst h; simp [code, tag, iha ha, boolCode_of_decBool hd]
  | case9 d a hn =>
    cases hd : decBool d with
    | none => simp [decode, hd] at h
    | some e => cases ha : decode a with
      | none => simp [decode, hd, ha] at h
      | some p => exact (hn _ _ hd ha).elim
  | case10 t h1 h2 h3 h4 h5 =>
    rw [decode.eq_def] at h
    split at h
    all_goals first | cases h | exact (h1 _ rfl).elim | exact (h2 _ _ rfl).elim | exact (h3 _ _ _ rfl).elim | exact (h4 _ _ rfl).elim | exact (h5 _ _ rfl).elim

/-- Codes are injective. -/
theorem code_injective {P Q : Prog} (h : code P = code Q) : P = Q := by
  have := decode_code P
  rw [h, decode_code Q] at this
  exact (Option.some.inj this).symm
/-! ## Reversal -/

@[simp] theorem Atom.rev_rev (a : Atom) : a.rev.rev = a := by
  cases a <;> rfl

@[simp] theorem Prog.rev_rev (P : Prog) : P.rev.rev = P := by
  induction P with
  | atom a => simp [Prog.rev]
  | seq a b iha ihb => simp [Prog.rev, iha, ihb]
  | tri a b c iha ihb ihc => simp [Prog.rev, iha, ihb, ihc]
  | on a b iha ihb => simp [Prog.rev, iha, ihb]
  | loop d a ih => simp [Prog.rev, ih]

theorem Prog.rev_injective {P Q : Prog} (h : P.rev = Q.rev) : P = Q := by
  rw [← Prog.rev_rev P, h, Prog.rev_rev]

/-- If the fragment is closed under inverses, a program and its reversal use
allowed atoms together. -/
theorem allowed_rev {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) (P : Prog) :
    P.rev.allowed ok = P.allowed ok := by
  induction P with
  | atom a => exact hok a
  | seq a b iha ihb => simp only [Prog.rev, Prog.allowed, iha, ihb, Bool.and_comm]
  | tri a b c iha ihb ihc => simp only [Prog.rev, Prog.allowed, iha, ihb, ihc]
  | on a b iha ihb => simp only [Prog.rev, Prog.allowed, iha, ihb]
  | loop d a ih => simp only [Prog.rev, Prog.allowed, ih]

theorem allowed_mono {ok ok' : Atom → Bool} (h : ∀ a, ok a = true → ok' a = true) :
    ∀ P : Prog, P.allowed ok = true → P.allowed ok' = true
  | .atom a, hP => h a hP
  | .seq a b, hP => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP ⊢
    exact ⟨allowed_mono h a hP.1, allowed_mono h b hP.2⟩
  | .tri a b c, hP => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP ⊢
    exact ⟨⟨allowed_mono h a hP.1.1, allowed_mono h b hP.1.2⟩, allowed_mono h c hP.2⟩
  | .on a b, hP => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP ⊢
    exact ⟨allowed_mono h a hP.1, allowed_mono h b hP.2⟩
  | .loop _ a, hP => allowed_mono h a hP

/-! ## Determinism -/

private theorem run_det_aux {ok : Atom → Bool} {P x y} (h : Run ok P x y) :
    ∀ y', Run ok P x y' → y = y' := by
  induction h using Run.rec (motive_2 := fun d a x z _ => ∀ z', Iter ok d a x z' → z = z') with
  | swap | assoc | assocInv | stem | stemInv | unit | unitInv | onL => intro y' h2; cases h2; rfl
  | eval _ hd _ _ ih =>
    intro y' h2
    cases h2 with
    | eval _ hd' _ hr' => rw [hd] at hd'; cases hd'; rw [ih _ hr']
  | seq _ _ ih ih' =>
    intro y' h2
    cases h2 with
    | seq g g' => cases ih _ g; exact ih' _ g'
  | triL _ ih => intro y' h2; cases h2 with | triL g => exact ih _ g
  | triS _ ih => intro y' h2; cases h2 with | triS g => exact ih _ g
  | triF _ ih => intro y' h2; cases h2 with | triF g => exact ih _ g
  | onS _ ih => intro y' h2; cases h2 with | onS g => rw [ih _ g]
  | onF _ _ ih ih' => intro y' h2; cases h2 with | onF g g' => rw [ih _ g, ih' _ g']
  | loop _ _ ih => intro y' h2; cases h2 with | loop _ g => exact ih _ g
  | done _ ht ih z' h2 =>
    cases h2 with
    | done g _ => exact ih _ g
    | step g hn _ _ => exact absurd (ih _ g ▸ ht) hn
  | step _ hn _ _ ih ih' z' h2 =>
    cases h2 with
    | done g ht => exact absurd (ih _ g ▸ ht) hn
    | step g _ _ gi => cases ih _ g; exact ih' _ gi

/-- A program is a partial function. -/
theorem Run.det {ok : Atom → Bool} {P : Prog} {x y y' : Tree}
    (h : Run ok P x y) (h' : Run ok P x y') : y = y' :=
  run_det_aux h y' h'

private theorem iter_det_aux {ok : Atom → Bool} {d a x z} (h : Iter ok d a x z) :
    ∀ z', Iter ok d a x z' → z = z' := by
  induction h using Iter.rec (motive_1 := fun _ _ _ _ => True) with
  | done hr ht _ =>
    intro z' h2
    cases h2 with
    | done g _ => exact hr.det g
    | step g hn _ _ => exact absurd (hr.det g ▸ ht) hn
  | step hr hn _ _ _ ih =>
    intro z' h2
    cases h2 with
    | done g ht => exact absurd (hr.det g ▸ ht) hn
    | step g _ _ gi => cases hr.det g; exact ih _ gi
  | _ => trivial

/-- A loop run reaches at most one end state. -/
theorem Iter.det {ok : Atom → Bool} {d : Bool} {a : Prog} {x z z' : Tree}
    (h : Iter ok d a x z) (h' : Iter ok d a x z') : z = z' :=
  iter_det_aux h z' h'

/-! ## Enlarging the fragment -/

private theorem run_mono_aux {ok ok' : Atom → Bool} (hle : ∀ a, ok a = true → ok' a = true)
    {P x y} (h : Run ok P x y) : Run ok' P x y := by
  induction h using Run.rec (motive_2 := fun d a x z _ => Iter ok' d a x z) with
  | swap u v h => exact .swap u v (hle _ h)
  | assoc u v w h => exact .assoc u v w (hle _ h)
  | assocInv u v w h => exact .assocInv u v w (hle _ h)
  | stem x h => exact .stem x (hle _ h)
  | stemInv x h => exact .stemInv x (hle _ h)
  | unit x h => exact .unit x (hle _ h)
  | unitInv x h => exact .unitInv x (hle _ h)
  | eval h hd ha _ ih => exact .eval (hle _ h) hd (allowed_mono hle _ ha) ih
  | seq _ _ ih ih' => exact .seq ih ih'
  | triL _ ih => exact .triL ih
  | triS _ ih => exact .triS ih
  | triF _ ih => exact .triF ih
  | onL => exact .onL
  | onS _ ih => exact .onS ih
  | onF _ _ ih ih' => exact .onF ih ih'
  | loop hx _ ih => exact .loop hx ih
  | done _ ht ih => exact .done ih ht
  | step _ hn hs _ ih ih' => exact .step ih hn hs ih'

/-- A run in a fragment is a run in every larger fragment. -/
theorem Run.mono {ok ok' : Atom → Bool} (hle : ∀ a, ok a = true → ok' a = true)
    {P : Prog} {x y : Tree} (h : Run ok P x y) : Run ok' P x y :=
  run_mono_aux hle h

/-! ## Loops as finite chains -/

/-- `Mid d y`: the state `y` carries neither tag of a loop in direction `d`. -/
def Mid (d : Bool) (y : Tree) : Prop :=
  ¬ Tagged (endTag d) y ∧ ¬ Tagged (startTag d) y

/-- `Chain R M x z`: a chain `x = s₀ R s₁ R ⋯ R sₙ = z` with `n ≥ 1` whose interior
states `s₁, …, sₙ₋₁` all satisfy `M`. -/
inductive Chain (R : Tree → Tree → Prop) (M : Tree → Prop) : Tree → Tree → Prop where
  | one {x y} : R x y → Chain R M x y
  | cons {x y z} : R x y → M y → Chain R M y z → Chain R M x z

theorem Chain.snoc {R : Tree → Tree → Prop} {M : Tree → Prop} {x y z : Tree}
    (h : Chain R M x y) (hy : M y) (hr : R y z) : Chain R M x z := by
  induction h with
  | one h => exact .cons h hy (.one hr)
  | cons h hm _ ih => exact .cons h hm (ih hy hr)

/-- A chain read backwards is a chain of the converse relation, with the same
interior. -/
theorem Chain.reverse {R : Tree → Tree → Prop} {M : Tree → Prop} {x z : Tree}
    (h : Chain R M x z) : Chain (fun u v => R v u) M z x := by
  induction h with
  | one h => exact .one h
  | cons h hm _ ih => exact ih.snoc hm h

/-- **`Iter` is a finite chain**: iterating `a` from `x` reaches `z` exactly when
there is a chain of `a`-steps from `x` to `z` through untagged states, ending
at an end-tagged state. -/
theorem iter_iff_chain {ok : Atom → Bool} {d : Bool} {a : Prog} {x z : Tree} :
    Iter ok d a x z ↔ Chain (Run ok a) (Mid d) x z ∧ Tagged (endTag d) z := by
  constructor
  · intro h
    induction h using Iter.rec (motive_1 := fun _ _ _ _ => True) with
    | done hr ht _ => exact ⟨.one hr, ht⟩
    | step hr hn hs _ _ ih => exact ⟨.cons hr ⟨hn, hs⟩ ih.1, ih.2⟩
    | _ => trivial
  · rintro ⟨h, ht⟩
    induction h with
    | one hr => exact .done hr ht
    | cons hr hm _ ih => exact .step hr hm.1 hm.2 (ih ht)

theorem Chain.mono_mid {R : Tree → Tree → Prop} {M M' : Tree → Prop} {x z : Tree}
    (h : Chain R M x z) (hM : ∀ y, M y → M' y) : Chain R M' x z := by
  induction h with
  | one h => exact .one h
  | cons h hm _ ih => exact .cons h (hM _ hm) ih

theorem startTag_not (d : Bool) : startTag (!d) = endTag d := by cases d <;> rfl
theorem endTag_not (d : Bool) : endTag (!d) = startTag d := by cases d <;> rfl

theorem mid_not {d : Bool} {y : Tree} : Mid (!d) y ↔ Mid d y := by
  simp only [Mid, startTag_not, endTag_not]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-! ## Running backwards -/

private theorem run_rev_aux {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {P x y}
    (h : Run ok P x y) : Run ok P.rev y x := by
  induction h using Run.rec (motive_2 := fun d a x z _ =>
      Chain (fun u v => Run ok a.rev v u) (Mid d) x z ∧ Tagged (endTag d) z) with
  | swap u v h => exact .swap v u h
  | assoc u v w h => exact .assocInv u v w ((hok .assoc).trans h)
  | assocInv u v w h => exact .assoc u v w ((hok .assocInv).trans h)
  | stem x h => exact .stemInv x ((hok .stem).trans h)
  | stemInv x h => exact .stem x ((hok .stemInv).trans h)
  | unit x h => exact .unitInv x ((hok .unit).trans h)
  | unitInv x h => exact .unit x ((hok .unitInv).trans h)
  | @eval c x y P h hd ha _ ih =>
    have e : c = code P.rev.rev := by rw [Prog.rev_rev]; exact (code_decode hd).symm
    rw [e]
    exact .eval h (decode_code P.rev) ((allowed_rev hok P).trans ha) ih
  | seq _ _ ih ih' => exact .seq ih' ih
  | triL _ ih => exact .triL ih
  | triS _ ih => exact .triS ih
  | triF _ ih => exact .triF ih
  | onL => exact .onL
  | onS _ ih => exact .onS ih
  | onF _ _ ih ih' => exact .onF ih ih'
  | loop hx _ ih =>
    refine .loop ?_ (iter_iff_chain.mpr ⟨?_, ?_⟩)
    · rw [startTag_not]; exact ih.2
    · exact ih.1.reverse.mono_mid fun _ => mid_not.mpr
    · rw [endTag_not]; exact hx
  | done _ ht ih => exact ⟨.one ih, ht⟩
  | step _ hn hs _ ih ih' => exact ⟨.cons ih ⟨hn, hs⟩ ih'.1, ih'.2⟩

/-- **Running backwards.** If the fragment is closed under inverses, the
reversed program maps each output of `P` back to its input. -/
theorem run_rev {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {P : Prog} {x y : Tree}
    (h : Run ok P x y) : Run ok P.rev y x :=
  run_rev_aux hok h

/-- **Running backwards**, as an equivalence. -/
theorem run_rev_iff {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {P : Prog} {x y : Tree} :
    Run ok P.rev y x ↔ Run ok P x y :=
  ⟨fun h => by simpa using run_rev hok h, run_rev hok⟩

/-- **A loop run read backwards**: the chain of `a`-steps from a start-tagged
state, reversed, is a run of the reversed loop body with the tags swapped. -/
theorem iter_rev {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {d : Bool} {a : Prog}
    {x z : Tree} (hx : Tagged (startTag d) x) (h : Iter ok d a x z) :
    Iter ok (!d) a.rev z x := by
  have h' : Run ok (.loop (!d) a.rev) z x := run_rev hok (Run.loop hx h)
  cases h' with
  | loop _ g => exact g

theorem all_rev (a : Atom) : all a.rev = all a := rfl

/-- **Programs are injective**, in every fragment: a run in `ok` is a run in the
full calculus, where it can be reversed and the reversal is deterministic. -/
theorem Run.inj {ok : Atom → Bool} {P : Prog} {x x' y : Tree}
    (h : Run ok P x y) (h' : Run ok P x' y) : x = x' :=
  have hle : ∀ a, ok a = true → all a = true := fun _ _ => rfl
  (run_rev all_rev (h.mono hle)).det (run_rev all_rev (h'.mono hle))

/-- **`eval` undoes itself**: in a fragment closed under inverses, if `eval`
sends `a` to `b` then it sends `b` to `a`. -/
theorem eval_self_inverse {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {a b : Tree}
    (h : Run ok (.atom .eval) a b) : Run ok (.atom .eval) b a :=
  run_rev hok h

/-! ## The contract -/

/-- `apply` is a partial function. -/
theorem Apply.det {ok : Atom → Bool} {a b b' : Tree × Tree}
    (h : Apply ok a b) (h' : Apply ok a b') : b = b' := by
  obtain ⟨P, hd, _, hr, h1⟩ := h
  obtain ⟨P', hd', _, hr', h1'⟩ := h'
  rw [hd] at hd'; cases hd'
  exact Prod.ext (h1.trans h1'.symm) (hr.det hr')

/-- **The contract.** In a fragment closed under inverses, handing the output
of `apply` back to `apply` gives the input: `Apply ok a b → Apply ok b a`. With
`flip = id` this is `apply (flip (apply a)) = a`. -/
theorem apply_apply {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {a b : Tree × Tree}
    (h : Apply ok a b) : Apply ok b a := by
  obtain ⟨P, hd, ha, hr, h1⟩ := h
  refine ⟨P.rev, ?_, (allowed_rev hok P).trans ha, run_rev hok hr, ?_⟩
  · rw [h1]; exact decode_code P.rev
  · rw [Prog.rev_rev]; exact (code_decode hd).symm

/-- **The contract**, with uniqueness: once `apply` sends `a` to `b`, the only
result of `apply` on `b` is `a`. -/
theorem apply_contract {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {a b b' : Tree × Tree}
    (h : Apply ok a b) : Apply ok b b' ↔ b' = a :=
  ⟨fun h' => ((apply_apply hok h).det h').symm, fun e => e ▸ apply_apply hok h⟩

/-! ### The program stays put

A variant of `apply` that leaves the code in place, `(c, x) ↦ (c, y)`, needs a
real `flip'`: it replaces the code of `P` by the code of `P.rev`. -/

/-- `Apply' ok (c, x) (c, y)`: `c` codes an allowed program that maps `x` to `y`;
the code is handed back unchanged. -/
def Apply' (ok : Atom → Bool) (a b : Tree × Tree) : Prop :=
  ∃ P, decode a.1 = some P ∧ P.allowed ok = true ∧ Run ok P a.2 b.2 ∧ b.1 = a.1

/-- Replace the code of `P` by the code of `P.rev`; leave pairs whose left part
is not a code alone. -/
def flip' (a : Tree × Tree) : Tree × Tree :=
  match decode a.1 with
  | some P => (code P.rev, a.2)
  | none => a

theorem flip'_of_decode {c y : Tree} {P : Prog} (h : decode c = some P) :
    flip' (c, y) = (code P.rev, y) := by
  simp [flip', h]

/-- `flip'` is an involution on all pairs. -/
theorem flip'_flip' (a : Tree × Tree) : flip' (flip' a) = a := by
  obtain ⟨c, y⟩ := a
  cases h : decode c with
  | none => simp [flip', h]
  | some P =>
    rw [flip'_of_decode h, flip'_of_decode (decode_code P.rev), Prog.rev_rev, code_decode h]

theorem Apply'.det {ok : Atom → Bool} {a b b' : Tree × Tree}
    (h : Apply' ok a b) (h' : Apply' ok a b') : b = b' := by
  obtain ⟨P, hd, _, hr, h1⟩ := h
  obtain ⟨P', hd', _, hr', h1'⟩ := h'
  rw [hd] at hd'; cases hd'
  exact Prod.ext (h1.trans h1'.symm) (hr.det hr')

/-- In a fragment closed under inverses, `apply'` maps `flip' b` to `flip' a`
whenever it maps `a` to `b`. -/
theorem apply'_flip' {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {a b : Tree × Tree}
    (h : Apply' ok a b) : Apply' ok (flip' b) (flip' a) := by
  obtain ⟨c, x⟩ := a
  obtain ⟨c', y⟩ := b
  obtain ⟨P, hd, ha, hr, h1⟩ := h
  simp only at hd ha hr h1
  subst h1
  rw [flip'_of_decode hd, flip'_of_decode hd]
  exact ⟨P.rev, decode_code P.rev, (allowed_rev hok P).trans ha, run_rev hok hr, rfl⟩

/-- **The contract, program staying put.** In a fragment closed under inverses,
if `apply'` sends `a` to `b`, then `apply'` on `flip' b` has exactly one result
`b'`, and `flip' b' = a`: apply, flip, apply, flip returns to `a`. -/
theorem apply'_contract {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {a b b' : Tree × Tree}
    (h : Apply' ok a b) : Apply' ok (flip' b) b' ↔ flip' b' = a := by
  constructor
  · intro h'
    rw [h'.det (apply'_flip' hok h)]; exact flip'_flip' a
  · intro e
    have e' : b' = flip' a := by rw [← e, flip'_flip']
    rw [e']; exact apply'_flip' hok h

/-! ## What the contract forces, abstractly -/

section Shape
variable {Pr D : Type _}

/-- **Shape of any `apply`/`flip` pair.** Let `apply (p, x) = (h p, g p x)` and
`flip (u, v) = (f u, v)`, and suppose every program halts on some input. If
`apply ∘ flip ∘ apply` returns every halting input, then `h` is a bijection with
inverse `r`, `f = r ∘ r`, and `g (r p)` undoes `g p`. -/
theorem shape (h f : Pr → Pr) (g : Pr → D → Option D)
    (halts : ∀ p, ∃ x y, g p x = some y)
    (contract : ∀ p x y, g p x = some y → h (f (h p)) = p ∧ g (f (h p)) y = some x) :
    ∃ r : Pr → Pr, (∀ p, r (h p) = p) ∧ (∀ p, h (r p) = p) ∧ (∀ u, f u = r (r u)) ∧
      (∀ p x y, g p x = some y → g (r p) y = some x) := by
  have hr : ∀ p, h (f (h p)) = p := fun p =>
    let ⟨_, _, hxy⟩ := halts p
    (contract _ _ _ hxy).1
  have inj : ∀ p q, h p = h q → p = q := fun p q e => by rw [← hr p, e, hr q]
  refine ⟨fun p => f (h p), fun p => inj _ _ (hr _), hr, fun u => ?_,
    fun p x y hxy => (contract p x y hxy).2⟩
  show f u = f (h (f (h u)))
  rw [hr]

/-- If `h` is an involution, the contract forces `flip` to be the identity. -/
theorem shape_flip_id_of_involutive (h f : Pr → Pr) (g : Pr → D → Option D)
    (halts : ∀ p, ∃ x y, g p x = some y)
    (contract : ∀ p x y, g p x = some y → h (f (h p)) = p ∧ g (f (h p)) y = some x)
    (hh : ∀ p, h (h p) = p) : ∀ u, f u = u := by
  obtain ⟨r, hrh, _, hf, _⟩ := shape h f g halts contract
  have hr : ∀ p, r p = h p := fun p => by rw [← hh p, hrh, hh]
  intro u
  rw [hf, hr, hr, hh]

/-- If `apply` leaves the program in place (`h = id`), the contract forces
`flip = id`, and every program undoes itself on its outputs. -/
theorem shape_of_h_id (f : Pr → Pr) (g : Pr → D → Option D)
    (halts : ∀ p, ∃ x y, g p x = some y)
    (contract : ∀ p x y, g p x = some y → f p = p ∧ g (f p) y = some x) :
    (∀ u, f u = u) ∧ (∀ p x y, g p x = some y → g p y = some x) := by
  have hf : ∀ u, f u = u := fun u =>
    let ⟨_, _, hxy⟩ := halts u
    (contract _ _ _ hxy).1
  refine ⟨hf, fun p x y hxy => ?_⟩
  have := (contract p x y hxy).2
  rwa [hf] at this

end Shape

/-! ## Counts in codes -/

/-- The number of leaves of a tree. -/
def nLeaves : Tree → Nat
  | leaf => 1
  | stem t => nLeaves t
  | fork a b => nLeaves a + nLeaves b

/-- The number of stem nodes of a tree. -/
def nStems : Tree → Nat
  | leaf => 0
  | stem t => nStems t + 1
  | fork a b => nStems a + nStems b

/-- Reversing a program does not change the number of leaves in its code. -/
theorem nLeaves_code_rev (P : Prog) : nLeaves (code P.rev) = nLeaves (code P) := by
  induction P with
  | atom a => cases a <;> rfl
  | seq a b iha ihb => simp only [Prog.rev, code, nLeaves, iha, ihb]; omega
  | tri a b c iha ihb ihc => simp only [Prog.rev, code, nLeaves, iha, ihb, ihc]
  | on a b iha ihb => simp only [Prog.rev, code, nLeaves, iha, ihb]
  | loop d a ih => cases d <;> simp only [Prog.rev, code, nLeaves, ih] <;> rfl

/-- Reversing a program does not change the number of stems in its code. -/
theorem nStems_code_rev (P : Prog) : nStems (code P.rev) = nStems (code P) := by
  induction P with
  | atom a => cases a <;> rfl
  | seq a b iha ihb => simp only [Prog.rev, code, nStems, iha, ihb]; omega
  | tri a b c iha ihb ihc => simp only [Prog.rev, code, nStems, iha, ihb, ihc]
  | on a b iha ihb => simp only [Prog.rev, code, nStems, iha, ihb]
  | loop d a ih => cases d <;> simp only [Prog.rev, code, nStems, ih] <;> rfl

/-! ## Examples -/

/-- The identity: add a stem, then remove it. -/
def idP : Prog := .seq (.atom .stem) (.atom .stemInv)

theorem run_idP {ok : Atom → Bool} (h1 : ok .stem = true) (h2 : ok .stemInv = true)
    (x : Tree) : Run ok idP x x :=
  .seq (.stem x h1) (.stemInv x h2)

/-- `(t, (u, v)) ↦ (u, (t, v))`. -/
def xchg : Prog := .seq (.atom .assocInv) (.seq (.on (.atom .swap) idP) (.atom .assoc))

/-- The fragment used by the countdown: everything except `unit`, `unitInv`
and `eval`. -/
def okCD : Atom → Bool
  | .swap | .assoc | .assocInv | .stem | .stemInv => true
  | _ => false

theorem run_xchg {ok : Atom → Bool} (h1 : ok .stem = true) (h2 : ok .stemInv = true)
    (h3 : ok .swap = true) (h4 : ok .assoc = true) (h5 : ok .assocInv = true) (t u v : Tree) :
    Run ok xchg (fork t (fork u v)) (fork u (fork t v)) :=
  .seq (.assocInv t u v h5) (.seq (.onF (.swap t u h3) (run_idP h1 h2 v)) (.assoc u t v h4))

/-- The body of the countdown loop. On `(△, (X, Y))` it gives `(Y, (△, X))`; on
`(△t, (X, Y))` it gives `(t, (△X, Y))`. -/
def cdBody : Prog :=
  .seq (.tri (.on idP (.atom .swap)) (.seq (.on (.atom .stemInv) idP) (.seq xchg (.on (.atom .stem) idP)))
    idP) xchg

/-- **A loop that counts down.** Started on `(△, (X, △ⁿ⁺²△))` it moves the
numeral into the tag position and counts it down to the end tag `△△`, running
its body `n + 2` times; the numeral of finished steps collects in the middle. -/
def countdown : Prog := .loop false cdBody

section Countdown
variable {ok : Atom → Bool} (h1 : ok .stem = true) (h2 : ok .stemInv = true)
    (h3 : ok .swap = true) (h4 : ok .assoc = true) (h5 : ok .assocInv = true)
include h1 h2 h3 h4 h5

theorem run_cdBody_leaf (X Y : Tree) : Run ok cdBody (fork leaf (fork X Y)) (fork Y (fork leaf X)) :=
  .seq (.triL (.onF (run_idP h1 h2 leaf) (.swap X Y h3))) (run_xchg h1 h2 h3 h4 h5 _ _ _)

theorem run_cdBody_stem (t X Y : Tree) :
    Run ok cdBody (fork (stem t) (fork X Y)) (fork t (fork (stem X) Y)) :=
  .seq (.triS (.seq (.onF (.stemInv t h2) (run_idP h1 h2 _))
      (.seq (run_xchg h1 h2 h3 h4 h5 _ _ _) (.onF (.stem X h1) (run_idP h1 h2 _)))))
    (run_xchg h1 h2 h3 h4 h5 _ _ _)

theorem iter_countdown (m j : Nat) (Y : Tree) :
    Iter ok false cdBody (fork (tag (m + 2)) (fork (tag j) Y))
      (fork (tag 1) (fork (tag (j + m + 1)) Y)) := by
  induction m generalizing j with
  | zero => exact .done (run_cdBody_stem h1 h2 h3 h4 h5 _ _ _) rfl
  | succ m ih =>
    have e : j + (m + 1) + 1 = (j + 1) + m + 1 := by omega
    rw [e]
    refine .step (run_cdBody_stem h1 h2 h3 h4 h5 _ _ _) ?_ ?_ (ih (j + 1))
    · intro h; cases h
    · intro h; cases h

/-- **The countdown runs** `n + 2` times through its body. -/
theorem run_countdown (n : Nat) (X : Tree) :
    Run ok countdown (fork leaf (fork X (tag (n + 2)))) (fork (tag 1) (fork (tag (n + 1)) X)) := by
  refine .loop rfl (.step (run_cdBody_leaf h1 h2 h3 h4 h5 _ _) ?_ ?_ ?_)
  · intro h; cases h
  · intro h; cases h
  · have := iter_countdown h1 h2 h3 h4 h5 n 0 X
    rwa [Nat.zero_add] at this

end Countdown

/-- The countdown needs only `okCD`, which leaves out `unit`, `unitInv` and `eval`. -/
theorem run_countdown_okCD (n : Nat) (X : Tree) :
    Run okCD countdown (fork leaf (fork X (tag (n + 2)))) (fork (tag 1) (fork (tag (n + 1)) X)) :=
  run_countdown rfl rfl rfl rfl rfl n X

/-- The countdown, run backwards by its reversal. -/
theorem run_countdown_rev (n : Nat) (X : Tree) :
    Run all countdown.rev (fork (tag 1) (fork (tag (n + 1)) X)) (fork leaf (fork X (tag (n + 2)))) :=
  run_rev all_rev (run_countdown rfl rfl rfl rfl rfl n X)

/-- The `△` branch of `triSwap` runs on `(△, △△)` but changes the shape of the
left part, so the exit assertion of `tri` fails. -/
def triSwap : Prog := .tri (.atom .swap) (.atom .swap) (.atom .swap)

theorem run_triSwap_branch {ok : Atom → Bool} (h : ok .swap = true) :
    Run ok (.atom .swap) (fork leaf (stem leaf)) (fork (stem leaf) leaf) :=
  .swap _ _ h

/-- **`tri` can fail its exit assertion**: `triSwap` has no output on
`(△, △△)`, although its branch runs there. -/
theorem not_run_triSwap {ok : Atom → Bool} (y : Tree) :
    ¬ Run ok triSwap (fork leaf (stem leaf)) y := by
  intro h
  cases h with
  | triL g => cases g

end RevCore
end TreeCalculus

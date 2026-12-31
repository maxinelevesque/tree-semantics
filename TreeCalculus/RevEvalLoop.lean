/-
# The two-way tree calculus: `loop` compiled into recursion through `eval`

`RevFrag` shows that one recursion, doubling, runs through `eval` without
`loop`. This module shows that every Janus loop does: `loop` is definable from
`eval`, `seq`, `tri`, `on` and the atoms, exactly and without leftover data.

**Why not the obvious recursion.** The obvious translation runs the body once,
tests the tag, and calls itself on the new state. But such a procedure sends
different states of one run of the loop to the same end state, so it is not a
partial injection, and no program computes it (`Run.inj`). The recursion has to
return something that tells the depths apart.

**Counting.** `elCnt d a` is that recursion with a counter. On `(y, h)`, where `h` is
the code of its helper, it runs `a`, tests the result with `elClass` (a `tri` on
the left part, with a nested `tri` to tell `△△` from the other stems), stops with
count `0` on the end tag, calls itself and adds one on neither tag, and fails on
the start tag. The branch is a `tri` on a flag whose two cases leave a leaf or a
stem on the left of the output, so the exit assertion holds. It maps `y` to
`(m, z)` when the loop from `y` reaches the end state `z` in `m + 1` steps
(`elCnt_iff`). The recursive call is `RevFrag`'s device: a helper in the data
(`elHelper`) pushes a fresh copy of the program's code before `eval` and pops the
returned code after, and `fragFlip` turns the helper's reversed code back.

**Removing the count.** `elRep b` runs `b` a counted number of times, keeping the
count, by structural recursion on the numeral. Then `elLoop d a`:

1. `x ↦ (m, z)` with `elCnt d a`, `z` the end state;
2. `(m, z) ↦ (m, x)` with `elRep a.rev` and one more `a.rev` (`m + 1` steps back);
3. `(m, x) ↦ z` with the reversal of the count of the reversed loop,
   `elCnt (!d) a.rev`: read backwards it consumes `(m, x)` exactly when the reversed
   loop runs from `z` back to `x` in `m + 1` steps, which needs `x` to carry the
   start tag.

So `elLoop d a` maps `x` to `y` exactly when `loop d a` does (`elLoop_iff`): no
auxiliary input or leftover output (temporary bookkeeping is created and
removed), and no output where the loop fails or does not stop. Every run is a
finite derivation, so a recursion that does not stop has no run. Each step is
reversed by running the reversed program (`elC_rev_iff`, `run_rev` for
constructor fragments). The bookkeeping is `elLoop_logic`.

**Induction for recursion through `eval`.** Inverting a recursive program needs the
recursive calls inside a run. `elRec A B C D` is the shape of both recursions, and
`elRec_induct` is least-fixed-point induction for it: a relation closed under one
unfolding, with calls of the program's own code answered by the relation, contains
every run. `elRec_fold` is the other direction.

* `elC_seq`, `elC_swap`, …, `elC_eval_code`, `elC_tri_leaf`, …   inversion lemmas for
                                  `RunC`
* `elC_rev_iff`                   **running backwards in a constructor fragment**
* `elWalk`, `elPowR`, `elPath`, `elPath_iff`   loop runs as counted paths
* `elRec`, `elOrc`, `elRec_induct`, `elRec_fold`   **recursion through `eval`: the
                                  runs are the least fixed point of one unfolding**
* `elHelper`, `elCallPre`, `elCallPost`, `elRun`, `elRun_iff`   calling a program
                                  whose code a helper in the data supplies
* `elClass`, `elClass_iff`, `elStep`   the loop test
* `elCnt`, `elCnt_iff`            **the loop with a step count, exactly**
* `elRep`, `elRep_iff`            counted repetition
* `elLoop_logic`                  the bookkeeping: count, go back, uncount
* `elLoop`, `elLoop_iff`          **`loop d a` without `loop`, exact, for every body in
                                  the fragment (`eval` in the body allowed)**
* `elLoop_exact`                  for bodies without `loop` and `eval`, against `Run`
* `elCompile`, `elCompile_iff`, `elCompile_loopFree`   **a compiler removing every
                                  `loop`, exact on eval-free programs**
* `loop_definable_from_eval`      **`loop` is definable from `eval`**
* `el_universal`                  **with `tape_universal`: every function a reversible
                                  Turing machine in standard form computes on trees is
                                  computed by a program without `loop`, in the fragment
                                  without `loop`**

The statements hold in every constructor fragment with `seq`, `tri` and `on`
(`FragSTO`), with every atom, whether or not it allows `loop`; the named
corollaries are for `fragNoLoop`. The codes `elLoop` evaluates (the two counts,
the repetition, the helpers and their reversals) contain no `loop` when the body
has none; in `fragNoLoop` this is checked by `eval` itself.

**Not proved here.** The compiler covers eval-free programs. A program with `eval`
can evaluate codes that contain `loop`, and a compiled program would have to
compile them while it runs; I have not written that compiler as a program. So
"every program has a loop-free equivalent" is proved for eval-free programs, which
suffices for universality (`el_universal`, which inherits the cited completeness of
reversible Turing machines and the unformalised transport step noted in
`RevTape`). Cost is not measured: the compiled loop runs the body about three
times as often as the loop (forward, back, and the reversed count), plus the
calls. Whether `tri` is needed when `loop` is present remains open (`RevFrag`).
-/
import TreeCalculus.RevFrag

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Inversion lemmas for constructor fragments -/

section Inv
variable {okc : Con → Bool}

theorem elC_det {ok : Atom → Bool} {P : Prog} {x y y' : Tree} (h : RunC okc ok P x y)
    (h' : RunC okc ok P x y') : y = y' :=
  h.toRun.det h'.toRun

theorem elC_iff_of_run {P : Prog} {x y₀ : Tree} (h₀ : RunC okc all P x y₀) (y : Tree) :
    RunC okc all P x y ↔ y = y₀ :=
  ⟨fun h => elC_det h h₀, fun e => e ▸ h₀⟩

theorem elC_seq {a b : Prog} {x z : Tree} :
    RunC okc all (.seq a b) x z ↔ ∃ y, RunC okc all a x y ∧ RunC okc all b y z :=
  ⟨fun h => by cases h with | seq h1 h2 => exact ⟨_, h1, h2⟩, fun ⟨_, h1, h2⟩ => .seq h1 h2⟩

theorem elC_swap (x y : Tree) :
    RunC okc all (.atom .swap) x y ↔ ∃ u v, x = fork u v ∧ y = fork v u :=
  ⟨fun h => by cases h; exact ⟨_, _, rfl, rfl⟩,
   fun ⟨_, _, e1, e2⟩ => by subst e1 e2; exact .swap _ _ rfl⟩

theorem elC_assoc (x y : Tree) :
    RunC okc all (.atom .assoc) x y ↔
      ∃ u v w, x = fork (fork u v) w ∧ y = fork u (fork v w) :=
  ⟨fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩,
   fun ⟨_, _, _, e1, e2⟩ => by subst e1 e2; exact .assoc _ _ _ rfl⟩

theorem elC_assocInv (x y : Tree) :
    RunC okc all (.atom .assocInv) x y ↔
      ∃ u v w, x = fork u (fork v w) ∧ y = fork (fork u v) w :=
  ⟨fun h => by cases h; exact ⟨_, _, _, rfl, rfl⟩,
   fun ⟨_, _, _, e1, e2⟩ => by subst e1 e2; exact .assocInv _ _ _ rfl⟩

theorem elC_stem (x y : Tree) : RunC okc all (.atom .stem) x y ↔ y = stem x :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .stem x rfl⟩

theorem elC_stemInv (x y : Tree) : RunC okc all (.atom .stemInv) x y ↔ x = stem y :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .stemInv y rfl⟩

theorem elC_unit (x y : Tree) : RunC okc all (.atom .unit) x y ↔ y = fork leaf x :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .unit x rfl⟩

theorem elC_unitInv (x y : Tree) : RunC okc all (.atom .unitInv) x y ↔ x = fork leaf y :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .unitInv y rfl⟩

theorem elC_eval_fork {x y : Tree} (h : RunC okc all (.atom .eval) x y) :
    ∃ c w, x = fork c w := by
  cases h; exact ⟨_, _, rfl⟩

theorem elC_eval_code (Q : Prog) (w y : Tree) :
    RunC okc all (.atom .eval) (fork (code Q) w) y ↔
      Q.allowedC okc all = true ∧ ∃ y', RunC okc all Q w y' ∧ y = fork (code Q.rev) y' :=
  ⟨fun h => by
    cases h with
    | eval _ hd ha hr => rw [decode_code] at hd; cases hd; exact ⟨ha, _, hr, rfl⟩,
   fun ⟨ha, _, hr, e⟩ => e ▸ .eval rfl (decode_code Q) ha hr⟩

theorem elC_on_leaf {a b : Prog} (y : Tree) : RunC okc all (.on a b) leaf y ↔ y = leaf :=
  ⟨fun h => by cases h; rfl, fun h => by subst h; exact .onL⟩

theorem elC_on_stem {a b : Prog} (u y : Tree) :
    RunC okc all (.on a b) (stem u) y ↔ ∃ u', RunC okc all a u u' ∧ y = stem u' :=
  ⟨fun h => by cases h with | onS h => exact ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ .onS h⟩

theorem elC_on_fork {a b : Prog} (u v y : Tree) :
    RunC okc all (.on a b) (fork u v) y ↔
      ∃ u' v', RunC okc all a u u' ∧ RunC okc all b v v' ∧ y = fork u' v' :=
  ⟨fun h => by cases h with | onF h h' => exact ⟨_, _, h, h', rfl⟩,
   fun ⟨_, _, h, h', e⟩ => e ▸ .onF h h'⟩

theorem elC_tri_leaf {a b c : Prog} (r y : Tree) :
    RunC okc all (.tri a b c) (fork leaf r) y ↔
      ∃ r', RunC okc all a (fork leaf r) (fork leaf r') ∧ y = fork leaf r' :=
  ⟨fun h => by cases h with | triL h => exact ⟨_, h, rfl⟩,
   fun ⟨_, h, e⟩ => e ▸ .triL h⟩

theorem elC_tri_stem {a b c : Prog} (t r y : Tree) :
    RunC okc all (.tri a b c) (fork (stem t) r) y ↔
      ∃ t' r', RunC okc all b (fork (stem t) r) (fork (stem t') r') ∧ y = fork (stem t') r' :=
  ⟨fun h => by cases h with | triS h => exact ⟨_, _, h, rfl⟩,
   fun ⟨_, _, h, e⟩ => e ▸ .triS h⟩

theorem elC_tri_fork {a b c : Prog} (t₁ t₂ r y : Tree) :
    RunC okc all (.tri a b c) (fork (fork t₁ t₂) r) y ↔
      ∃ s₁ s₂ r', RunC okc all c (fork (fork t₁ t₂) r) (fork (fork s₁ s₂) r') ∧
        y = fork (fork s₁ s₂) r' :=
  ⟨fun h => by cases h with | triF h => exact ⟨_, _, _, h, rfl⟩,
   fun ⟨_, _, _, h, e⟩ => e ▸ .triF h⟩

theorem elC_idP (x y : Tree) : RunC okc all idP x y ↔ y = x := by
  simp [idP, elC_seq, elC_stem, elC_stemInv, eq_comm]

theorem elC_push (C x y : Tree) : RunC okc all (pushConst C) x y ↔ y = fork C x :=
  elC_iff_of_run (fragPush C x) y

theorem elC_pop (C x y : Tree) : RunC okc all (popConst C) x y ↔ x = fork C y :=
  ⟨fun h => Run.inj h.toRun (fragPop (okc := okc) C y).toRun, fun e => e ▸ fragPop C y⟩

/-- A program with no runs: `stem`, then `unitInv`. -/
def elFail : Prog := .seq (.atom .stem) (.atom .unitInv)

theorem elC_fail (x y : Tree) : RunC okc all elFail x y ↔ False :=
  ⟨fun h => by (cases h with | seq h1 h2 => cases h1; cases h2), False.elim⟩

/-! ### Running backwards in a constructor fragment -/

theorem elIterC_iff_chain {ok : Atom → Bool} {d : Bool} {a : Prog} {x z : Tree} :
    IterC okc ok d a x z ↔ Chain (RunC okc ok a) (Mid d) x z ∧ Tagged (endTag d) z := by
  constructor
  · intro h
    induction h using IterC.rec (motive_1 := fun _ _ _ _ => True) with
    | done hr ht _ => exact ⟨.one hr, ht⟩
    | step hr hn hs _ _ ih => exact ⟨.cons hr ⟨hn, hs⟩ ih.1, ih.2⟩
    | _ => trivial
  · rintro ⟨h, ht⟩
    induction h with
    | one hr => exact .done hr ht
    | cons hr hm _ ih => exact .step hr hm.1 hm.2 (ih ht)

private theorem elC_rev_aux {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {P x y}
    (h : RunC okc ok P x y) : RunC okc ok P.rev y x := by
  induction h using RunC.rec (motive_2 := fun d a x z _ =>
      Chain (fun u v => RunC okc ok a.rev v u) (Mid d) x z ∧ Tagged (endTag d) z) with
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
    exact .eval h (decode_code P.rev) ((allowedC_rev hok P).trans ha) ih
  | seq _ _ ih ih' => exact .seq ih' ih
  | triL _ ih => exact .triL ih
  | triS _ ih => exact .triS ih
  | triF _ ih => exact .triF ih
  | onL => exact .onL
  | onS _ ih => exact .onS ih
  | onF _ _ ih ih' => exact .onF ih ih'
  | loop hx _ ih =>
    refine .loop ?_ (elIterC_iff_chain.mpr ⟨?_, ?_⟩)
    · rw [startTag_not]; exact ih.2
    · exact ih.1.reverse.mono_mid fun _ => mid_not.mpr
    · rw [endTag_not]; exact hx
  | done _ ht ih => exact ⟨.one ih, ht⟩
  | step _ hn hs _ ih ih' => exact ⟨.cons ih ⟨hn, hs⟩ ih'.1, ih'.2⟩

/-- **Running backwards** in a constructor fragment whose atoms are closed under
inverses. -/
theorem elC_rev_iff {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a) {P : Prog} {x y : Tree} :
    RunC okc ok P.rev y x ↔ RunC okc ok P x y :=
  ⟨fun h => by simpa using elC_rev_aux hok h, elC_rev_aux hok⟩

end Inv



/-! ## Walks -/

/-- `elWalk R M n x z`: `n + 1` steps of `R` from `x` to `z` whose `n` interior states
satisfy `M`. -/
def elWalk (R : Tree → Tree → Prop) (M : Tree → Prop) : Nat → Tree → Tree → Prop
  | 0, x, z => R x z
  | n + 1, x, z => ∃ y, R x y ∧ M y ∧ elWalk R M n y z

/-- `elPowR R n x z`: `n` steps of `R` from `x` to `z`. -/
def elPowR (R : Tree → Tree → Prop) : Nat → Tree → Tree → Prop
  | 0, x, z => z = x
  | n + 1, x, z => ∃ y, R x y ∧ elPowR R n y z

/-- `elPath R d x m z`: the loop in direction `d` with body `R` runs from `x` to `z`
in `m + 1` steps: the interior states carry neither tag and `z` carries the end
tag. (The start tag of `x` is not included.) -/
def elPath (R : Tree → Tree → Prop) (d : Bool) (x : Tree) (m : Nat) (z : Tree) : Prop :=
  elWalk R (Mid d) m x z ∧ Tagged (endTag d) z

section Walks
variable {R : Tree → Tree → Prop} {M : Tree → Prop}

theorem elWalk_snoc (n : Nat) (x z : Tree) :
    elWalk R M (n + 1) x z ↔ ∃ y, elWalk R M n x y ∧ M y ∧ R y z := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih =>
    show (∃ y, R x y ∧ M y ∧ elWalk R M (n + 1) y z) ↔ _
    constructor
    · rintro ⟨y, h1, h2, h3⟩
      obtain ⟨w, h4, h5, h6⟩ := (ih y).1 h3
      exact ⟨w, ⟨y, h1, h2, h4⟩, h5, h6⟩
    · rintro ⟨w, ⟨y, h1, h2, h4⟩, h5, h6⟩
      exact ⟨y, h1, h2, (ih y).2 ⟨w, h4, h5, h6⟩⟩

theorem elWalk_rev : ∀ (n : Nat) {x z : Tree}, elWalk R M n x z →
    elWalk (fun u v => R v u) M n z x
  | 0, _, _, h => h
  | n + 1, _, _, ⟨y, h1, h2, h3⟩ => (elWalk_snoc n _ _).2 ⟨y, elWalk_rev n h3, h2, h1⟩

theorem elWalk_mono {M' : Tree → Prop} (hM : ∀ y, M y → M' y) :
    ∀ (n : Nat) {x z : Tree}, elWalk R M n x z → elWalk R M' n x z
  | 0, _, _, h => h
  | n + 1, _, _, ⟨y, h1, h2, h3⟩ => ⟨y, h1, hM y h2, elWalk_mono hM n h3⟩

theorem elWalk_pow : ∀ (n : Nat) {x z : Tree}, elWalk R M n x z → elPowR R (n + 1) x z
  | 0, _, _, h => ⟨_, h, rfl⟩
  | n + 1, _, _, ⟨y, h1, _, h3⟩ => ⟨y, h1, elWalk_pow n h3⟩

theorem elPowR_snoc (n : Nat) (x z : Tree) :
    elPowR R (n + 1) x z ↔ ∃ y, elPowR R n x y ∧ R y z := by
  induction n generalizing x with
  | zero =>
    constructor
    · rintro ⟨y, h, rfl⟩; exact ⟨x, rfl, h⟩
    · rintro ⟨y, rfl, h⟩; exact ⟨z, h, rfl⟩
  | succ n ih =>
    show (∃ y, R x y ∧ elPowR R (n + 1) y z) ↔ _
    constructor
    · rintro ⟨y, h1, h2⟩
      obtain ⟨w, h3, h4⟩ := (ih y).1 h2
      exact ⟨w, ⟨y, h1, h3⟩, h4⟩
    · rintro ⟨w, ⟨y, h1, h3⟩, h4⟩
      exact ⟨y, h1, (ih y).2 ⟨w, h3, h4⟩⟩

theorem elPowR_det (hdet : ∀ {u v v'}, R u v → R u v' → v = v') :
    ∀ (n : Nat) {x z z' : Tree}, elPowR R n x z → elPowR R n x z' → z = z'
  | 0, _, _, _, h, h' => h.trans h'.symm
  | n + 1, _, _, _, ⟨_, h1, h2⟩, ⟨_, h1', h2'⟩ => by
    cases hdet h1 h1'
    exact elPowR_det hdet n h2 h2'

theorem elWalk_chain {x z : Tree} : Chain R M x z ↔ ∃ n, elWalk R M n x z := by
  constructor
  · intro h
    induction h with
    | one h => exact ⟨0, h⟩
    | cons h hm _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, h, hm, hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero => exact .one hn
    | succ n ih => obtain ⟨y, h1, h2, h3⟩ := hn; exact .cons h1 h2 (ih h3)

/-- A loop run as a counted path. -/
theorem elPath_iff {d : Bool} {x z : Tree} :
    (∃ m, elPath R d x m z) ↔ Chain R (Mid d) x z ∧ Tagged (endTag d) z := by
  rw [elWalk_chain]
  exact ⟨fun ⟨m, h1, h2⟩ => ⟨⟨m, h1⟩, h2⟩, fun ⟨⟨m, h1⟩, h2⟩ => ⟨m, h1, h2⟩⟩

/-- **The bookkeeping of the compiled loop.** Run forward and count (`m`), go back
`m + 1` steps, and run the count of the reversed body backwards: the result is the
loop. -/
theorem elLoop_logic {R' : Tree → Tree → Prop} (hrev : ∀ u v, R' u v ↔ R v u)
    (hdet : ∀ {u v v'}, R u v → R u v' → v = v')
    (hdet' : ∀ {u v v'}, R' u v → R' u v' → v = v') {d : Bool} {x y : Tree} :
    (∃ m z z₂ z₃, elPath R d x m z ∧ elPowR R' m z z₂ ∧ R' z₂ z₃ ∧ elPath R' (!d) y m z₃) ↔
      Tagged (startTag d) x ∧ ∃ m, elPath R d x m y := by
  have hR' : (fun u v => R v u) = R' := funext fun u => funext fun v => propext (hrev u v).symm
  have hR : (fun u v => R' v u) = R := funext fun u => funext fun v => propext (hrev v u)
  constructor
  · rintro ⟨m, z, z₂, z₃, ⟨hw, hz⟩, hp, h3, hw', hx⟩
    have hb := elWalk_pow m (elWalk_rev m hw)
    rw [hR'] at hb
    have e : z₃ = x :=
      elPowR_det (R := R') hdet' (m + 1) ((elPowR_snoc (R := R') m _ _).2 ⟨_, hp, h3⟩) hb
    subst e
    rw [endTag_not] at hx
    have hf := elWalk_mono (fun _ => mid_not.mp) m (elWalk_rev m hw')
    rw [hR] at hf
    have e' : y = z :=
      elPowR_det (R := R) hdet (m + 1) (elWalk_pow (R := R) m hf) (elWalk_pow (R := R) m hw)
    subst e'
    exact ⟨hx, m, hf, hz⟩
  · rintro ⟨hx, m, hw, hy⟩
    have hb := elWalk_pow m (elWalk_rev m hw)
    rw [hR'] at hb
    obtain ⟨z₂, hp, h3⟩ := (elPowR_snoc (R := R') m _ _).1 hb
    have hw' := elWalk_mono (fun _ => mid_not.mpr) m (elWalk_rev m hw)
    rw [hR'] at hw'
    exact ⟨m, y, z₂, x, ⟨hw, hy⟩, hp, h3, hw', by rw [endTag_not]; exact hx⟩

end Walks

theorem elTag_inj {m n : Nat} (h : tag m = tag n) : m = n := by
  have := congrArg fragNumLen h
  rwa [fragNumLen_tag, fragNumLen_tag, Option.some.injEq] at this

/-! ## Recursion through `eval`, generically -/

section Rec
variable {okc : Con → Bool}

/-- The branch of a recursive program: on a leaf flag, nothing; on a stem flag, `B`,
then `eval` (the recursive call), then `C`; on a fork flag, fail. -/
def elTri (B C : Prog) : Prog := .tri idP (.seq B (.seq (.atom .eval) C)) elFail

/-- A recursive program: `A`, the branch, `D`. The recursive call evaluates
whatever code `B` leaves on the left; `B` is meant to put the program's own code
there. -/
def elRec (A B C D : Prog) : Prog := .seq A (.seq (elTri B C) D)

/-- The `eval` step of one unfolding, with calls of the code of `R` answered by `S`. -/
def elEv (okc : Con → Bool) (R : Prog) (S : Tree → Tree → Prop) (c w e : Tree) : Prop :=
  (c = code R ∧ ∃ w', S w w' ∧ e = fork (code R.rev) w') ∨
    (c ≠ code R ∧ RunC okc all (.atom .eval) (fork c w) e)

/-- The branch of one unfolding, with calls of `R` answered by `S`. -/
def elTriO (okc : Con → Bool) (R B C : Prog) (S : Tree → Tree → Prop) (u v : Tree) : Prop :=
  (∃ r, u = fork leaf r ∧ v = u) ∨
    (∃ t r t' r', u = fork (stem t) r ∧ v = fork (stem t') r' ∧
      ∃ c w e, RunC okc all B u (fork c w) ∧ elEv okc R S c w e ∧ RunC okc all C e v)

/-- One unfolding of `R = elRec A B C D`, with recursive calls answered by `S`. -/
def elOrc (okc : Con → Bool) (R A B C D : Prog) (S : Tree → Tree → Prop) (x y : Tree) :
    Prop :=
  ∃ u v, RunC okc all A x u ∧ elTriO okc R B C S u v ∧ RunC okc all D v y

/-- **Induction for recursion through `eval`.** If `S` is closed under one
unfolding of `R`, every run of `R` is in `S`. This is where finiteness of runs is
used: a run is a finite derivation, so its recursive calls are nested finitely
deep. -/
theorem elRec_induct {R A B C D : Prog} (hR : R = elRec A B C D) {S : Tree → Tree → Prop}
    (hS : ∀ x y, elOrc okc R A B C D S x y → S x y) {x y : Tree}
    (h : RunC okc all R x y) : S x y := by
  subst hR
  have key : ∀ {P x y}, RunC okc all P x y →
      (P = elRec A B C D → S x y) ∧
      (P = .seq (elTri B C) D → ∃ v, elTriO okc (elRec A B C D) B C S x v ∧
        RunC okc all D v y) ∧
      (P = elTri B C → elTriO okc (elRec A B C D) B C S x y) ∧
      (P = .seq B (.seq (.atom .eval) C) → ∃ c w e, RunC okc all B x (fork c w) ∧
        elEv okc (elRec A B C D) S c w e ∧ RunC okc all C e y) ∧
      (P = .seq (.atom .eval) C → ∃ c w e, x = fork c w ∧
        elEv okc (elRec A B C D) S c w e ∧ RunC okc all C e y) ∧
      (P = .atom .eval → ∀ c w, x = fork c w → elEv okc (elRec A B C D) S c w y) := by
    intro P x y h
    induction h using RunC.rec (motive_2 := fun _ _ _ _ _ => True) with
    | swap | assoc | assocInv | stem | stemInv | unit | unitInv | onL | onS | onF | loop =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> simp [elRec, elTri] at e
    | @eval c w y Q he hd ha hr ih =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> try simp [elRec, elTri] at e
      intro c' w' ew
      cases ew
      by_cases hc : c = code (elRec A B C D)
      · subst hc
        rw [decode_code] at hd
        cases hd
        exact .inl ⟨rfl, y, ih.1 rfl, rfl⟩
      · exact .inr ⟨hc, .eval he hd ha hr⟩
    | @seq a b x y z h1 h2 ih1 ih2 =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e
      · simp only [elRec, Prog.seq.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨v, hv, hD⟩ := ih2.2.1 rfl
        exact hS _ _ ⟨_, v, h1, hv, hD⟩
      · simp only [Prog.seq.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨_, ih1.2.2.1 rfl, h2⟩
      · simp [elTri] at e
      · simp only [Prog.seq.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨c, w, e, rfl, hE, hC⟩ := ih2.2.2.2.2.1 rfl
        exact ⟨c, w, e, h1, hE, hC⟩
      · simp only [Prog.seq.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨c, w, rfl⟩ := elC_eval_fork h1
        exact ⟨c, w, _, rfl, ih1.2.2.2.2.2 rfl c w rfl, h2⟩
      · simp at e
    | @triL a b c r r' h ih =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> try simp [elRec, elTri] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact .inl ⟨r, rfl, (elC_idP _ _).1 h⟩
    | @triS a b c t r t' r' h ih =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> try simp [elRec, elTri] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact .inr ⟨t, r, t', r', rfl, rfl, ih.2.2.2.1 rfl⟩
    | @triF a b c t₁ t₂ r s₁ s₂ r' h ih =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> try simp [elRec, elTri] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ((elC_fail _ _).1 h).elim
    | done => trivial
    | step => trivial
  exact (key h).1 rfl

/-- One unfolding of `R` with recursive calls answered by `R` itself is a run of
`R`. -/
theorem elRec_fold {R A B C D : Prog} (hR : R = elRec A B C D)
    (hal : R.allowedC okc all = true) {x y : Tree}
    (h : elOrc okc R A B C D (RunC okc all R) x y) : RunC okc all R x y := by
  obtain ⟨u, v, hA, hT, hD⟩ := h
  subst hR
  rcases hT with ⟨r, rfl, rfl⟩ | ⟨t, r, t', r', rfl, rfl, c, w, e, hB, hE, hC⟩
  · exact .seq hA (.seq (.triL (fragIdR _)) hD)
  · have hev : RunC okc all (.atom .eval) (fork c w) e := by
      rcases hE with ⟨rfl, w', hw, rfl⟩ | ⟨_, h⟩
      · exact .eval rfl (decode_code _) hal hw
      · exact h
    exact .seq hA (.seq (.triS (.seq hB (.seq hev hC))) hD)

end Rec

/-! ## Calling a program through a helper in the data -/

section Call
variable {okc : Con → Bool}

/-- The helper for `R`, on `(flag, W)`: with flag `△` it pushes the code of `R`
onto `W`; with flag `△△` it pops the code of `R.rev` from `W`; with a fork flag it
does nothing (as `fragX` does for `fragD`). -/
def elHelper (R : Prog) : Prog :=
  .tri (.on idP (pushConst (code R))) (.on idP (popConst (code R.rev))) idP

/-- `(X, h) ↦ (code R, (X, h))` when `h` is the code of `elHelper R`. -/
def elCallPre : Prog :=
  .seq (.atom .swap) <| .seq (.on idP (.atom .unit)) <| .seq (.atom .eval) <|
  .seq fragFlip <| .seq (.atom .swap) (.atom .assoc)

/-- `(code R.rev, (Y, h)) ↦ (Y, h)` when `h` is the code of `elHelper R`. -/
def elCallPost : Prog :=
  .seq (.atom .assocInv) <| .seq (.atom .swap) <| .seq (.on idP (.atom .unit)) <|
  .seq (.on idP (.on (.atom .stem) idP)) <| .seq (.atom .eval) <|
  .seq (.on idP (.on (.atom .stemInv) idP)) <| .seq fragFlip (.atom .swap)

/-- After a recursive call returning `((k, z), h)`: drop the returned code, and
put back the stem the caller took: `(△k, (z, h))`. -/
def elRet : Prog := .seq elCallPost (.seq (.atom .assoc) (.on (.atom .stem) idP))

/-- `X ↦ Y` when `R` maps `(X, h)` to `(Y, h)`, `h` the code of `elHelper R`: push
the helper's code and the code of `R`, evaluate, pop both. -/
def elRun (R : Prog) : Prog :=
  .seq (pushConst (code (elHelper R))) <| .seq (.atom .swap) <| .seq (pushConst (code R)) <|
  .seq (.atom .eval) <| .seq (popConst (code R.rev)) <| .seq (.atom .swap)
    (popConst (code (elHelper R)))

theorem elHelper_allowedC (hf : FragSTO okc) (R : Prog) :
    (elHelper R).allowedC okc all = true := by
  simp [elHelper, Prog.allowedC, idP, all, hf.seq, hf.tri, hf.on,
    allowedC_pushConst hf.seq hf.on, allowedC_popConst hf.seq hf.on]

theorem elCallPre_allowedC (hf : FragSTO okc) : elCallPre.allowedC okc all = true := by
  simp [elCallPre, fragFlip, Prog.allowedC, idP, all, hf.seq, hf.on]

theorem elCallPost_allowedC (hf : FragSTO okc) : elCallPost.allowedC okc all = true := by
  simp [elCallPost, fragFlip, Prog.allowedC, idP, all, hf.seq, hf.on]

theorem elRet_allowedC (hf : FragSTO okc) : elRet.allowedC okc all = true := by
  simp [elRet, Prog.allowedC, idP, all, hf.seq, hf.on, elCallPost_allowedC hf]

theorem elRun_allowedC (hf : FragSTO okc) (R : Prog) : (elRun R).allowedC okc all = true := by
  simp [elRun, Prog.allowedC, all, hf.seq, allowedC_pushConst hf.seq hf.on,
    allowedC_popConst hf.seq hf.on]

/-- The flip turns the code of `(elHelper R).rev` back into the code of
`elHelper R`. -/
theorem elFlip_run (hf : FragSTO okc) (R : Prog) (W : Tree) :
    RunC okc all fragFlip (fork (code (elHelper R).rev) (fork leaf W))
      (fork (code (elHelper R)) W) := by
  have h := RunC.seq (okc := okc) (ok := all)
    (a := .on idP (.on (.atom .unit) idP))
    (.onF (fragIdR _) (.onF (.unit _ rfl) (fragIdR _))) <|
    RunC.seq (.eval rfl (decode_code (elHelper R).rev)
      ((allowedC_rev all_rev _).trans (elHelper_allowedC hf R))
      (.triF (fragIdR (fork (fork leaf leaf) W)))) <|
    RunC.seq (.onF (fragIdR _) (.onF (.unitInv _ rfl) (fragIdR _)))
      (.onF (fragIdR _) (.unitInv _ rfl))
  rw [Prog.rev_rev] at h
  exact h

theorem elCallPre_run (hf : FragSTO okc) (R : Prog) (X : Tree) :
    RunC okc all elCallPre (fork X (code (elHelper R)))
      (fork (code R) (fork X (code (elHelper R)))) :=
  .seq (.swap _ _ rfl) <| .seq (.onF (fragIdR _) (.unit _ rfl)) <|
  .seq (.eval rfl (decode_code _) (elHelper_allowedC hf R)
    (.triL (.onF (fragIdR _) (fragPush _ _)))) <|
  .seq (elFlip_run hf R _) <| .seq (.swap _ _ rfl) (.assoc _ _ _ rfl)

theorem elCallPre_iff (hf : FragSTO okc) (R : Prog) (X V : Tree) :
    RunC okc all elCallPre (fork X (code (elHelper R))) V ↔
      V = fork (code R) (fork X (code (elHelper R))) :=
  elC_iff_of_run (elCallPre_run hf R X) V

theorem elCallPost_run (hf : FragSTO okc) (R : Prog) (Y : Tree) :
    RunC okc all elCallPost (fork (code R.rev) (fork Y (code (elHelper R))))
      (fork Y (code (elHelper R))) :=
  .seq (.assocInv _ _ _ rfl) <| .seq (.swap _ _ rfl) <| .seq (.onF (fragIdR _) (.unit _ rfl)) <|
  .seq (.onF (fragIdR _) (.onF (.stem _ rfl) (fragIdR _))) <|
  .seq (.eval rfl (decode_code _) (elHelper_allowedC hf R)
    (.triS (.onF (fragIdR _) (fragPop _ _)))) <|
  .seq (.onF (fragIdR _) (.onF (.stemInv _ rfl) (fragIdR _))) <|
  .seq (elFlip_run hf R _) (.swap _ _ rfl)

theorem elRet_iff (hf : FragSTO okc) (R : Prog) (Y₁ Y₂ V : Tree) :
    RunC okc all elRet (fork (code R.rev) (fork (fork Y₁ Y₂) (code (elHelper R)))) V ↔
      V = fork (stem Y₁) (fork Y₂ (code (elHelper R))) :=
  elC_iff_of_run (.seq (elCallPost_run hf R _) (.seq (.assoc _ _ _ rfl)
    (.onF (.stem _ rfl) (fragIdR _)))) V

/-- **Calling from the outside.** `elRun R` maps `X` to `Y` exactly when `R` maps
`(X, h)` to `(Y, h)`, where `h` is the code of `elHelper R`. -/
theorem elRun_iff {R : Prog} (hR : R.allowedC okc all = true) (X Y : Tree) :
    RunC okc all (elRun R) X Y ↔
      RunC okc all R (fork X (code (elHelper R))) (fork Y (code (elHelper R))) := by
  constructor
  · intro h
    simp only [elRun, elC_seq] at h
    obtain ⟨y1, h1, y2, h2, y3, h3, y4, h4, y5, h5, y6, h6, h7⟩ := h
    rw [elC_push] at h1 h3
    subst h1 h3
    rw [elC_swap] at h2
    obtain ⟨u, v, e, rfl⟩ := h2
    cases e
    rw [elC_eval_code] at h4
    obtain ⟨-, V, hV, rfl⟩ := h4
    rw [elC_pop] at h5
    cases h5
    rw [elC_swap] at h6
    obtain ⟨u, v, rfl, rfl⟩ := h6
    rw [elC_pop] at h7
    cases h7
    exact hV
  · intro h
    exact .seq (fragPush _ _) <| .seq (.swap _ _ rfl) <| .seq (fragPush _ _) <|
      .seq (.eval rfl (decode_code R) hR h) <| .seq (fragPop _ _) <| .seq (.swap _ _ rfl)
        (fragPop _ _)

end Call

/-! ## The loop test -/

section Class
variable {okc : Con → Bool}

attribute [local simp] elC_seq elC_swap elC_assoc elC_assocInv elC_stem elC_stemInv elC_unit
  elC_unitInv elC_on_leaf elC_on_stem elC_on_fork elC_tri_leaf elC_tri_stem elC_tri_fork elC_idP
  elC_fail and_assoc

/-- On `(l, (r, g))`: `(l, (r, △g))`. -/
def elMid2 : Prog := .on idP (.on idP (.atom .stem))

/-- The left part is `△`: the end tag when `d = true`, the start tag (fail) when
`d = false`. -/
def elLB : Bool → Prog
  | false => elFail
  | true => idP

/-- The left part is `△△`: the end tag when `d = false`, the start tag (fail) when
`d = true`. -/
def elSB : Bool → Prog
  | false => idP
  | true => elFail

/-- **The loop test**, on `(y, △)`: `(y, △)` if `y` carries the end tag,
`(y, △△)` if it carries neither tag, and no output if it carries the start tag.
A nested `tri` tells `△△` from the other stems. -/
def elClass (d : Bool) : Prog :=
  .tri (.on idP (.atom .stem)) (.on idP (.atom .stem)) <|
    .seq (.atom .assoc) <| .seq (.tri (elLB d)
      (.seq (.on (.atom .stemInv) idP) (.seq (.tri (elSB d) elMid2 elMid2) (.on (.atom .stem) idP)))
      elMid2) (.atom .assocInv)

theorem elClass_iff (d : Bool) (y V : Tree) :
    RunC okc all (elClass d) (fork y leaf) V ↔
      (Tagged (endTag d) y ∧ V = fork y leaf) ∨ (Mid d y ∧ V = fork y (stem leaf)) := by
  rcases y with _ | y | ⟨l, r⟩
  · cases d <;> simp [elClass, Mid, Tagged]
  · cases d <;> simp [elClass, Mid, Tagged]
  · rcases l with _ | l | ⟨l₁, l₂⟩
    · cases d <;> simp [elClass, elLB, elSB, elMid2, Mid, Tagged, startTag, endTag]
    · rcases l with _ | l | ⟨l₁, l₂⟩ <;> cases d <;>
        simp [elClass, elLB, elSB, elMid2, Mid, Tagged, startTag, endTag]
    · cases d <;> simp [elClass, elLB, elSB, elMid2, Mid, Tagged, startTag, endTag]

/-- One step of the loop: `y ↦ (f, y')` where `a` maps `y` to `y'` and the flag `f`
is `△` if `y'` carries the end tag and `△△` if it carries neither tag. -/
def elStep (d : Bool) (a : Prog) : Prog :=
  .seq a (.seq (.atom .unit) (.seq (.atom .swap) (.seq (elClass d) (.atom .swap))))

theorem elStep_iff (d : Bool) (a : Prog) (y V : Tree) :
    RunC okc all (elStep d a) y V ↔ ∃ y', RunC okc all a y y' ∧
      ((Tagged (endTag d) y' ∧ V = fork leaf y') ∨ (Mid d y' ∧ V = fork (stem leaf) y')) := by
  constructor
  · intro h
    simp only [elStep, elC_seq] at h
    obtain ⟨y', ha, y2, h2, y3, h3, y4, h4, h5⟩ := h
    rw [elC_unit] at h2
    subst h2
    rw [elC_swap] at h3
    obtain ⟨u, v, e, rfl⟩ := h3
    cases e
    rw [elClass_iff] at h4
    rw [elC_swap] at h5
    obtain ⟨u, v, rfl, rfl⟩ := h5
    refine ⟨y', ha, ?_⟩
    rcases h4 with ⟨ht, e⟩ | ⟨hm, e⟩ <;> cases e
    · exact .inl ⟨ht, rfl⟩
    · exact .inr ⟨hm, rfl⟩
  · rintro ⟨y', ha, hc⟩
    rcases hc with ⟨ht, rfl⟩ | ⟨hm, rfl⟩
    · exact .seq ha <| .seq (.unit _ rfl) <| .seq (.swap _ _ rfl) <|
        .seq ((elClass_iff d y' _).2 (.inl ⟨ht, rfl⟩)) (.swap _ _ rfl)
    · exact .seq ha <| .seq (.unit _ rfl) <| .seq (.swap _ _ rfl) <|
        .seq ((elClass_iff d y' _).2 (.inr ⟨hm, rfl⟩)) (.swap _ _ rfl)

end Class

/-! ## Counting the steps of a loop -/

section Count
variable {okc : Con → Bool}

/-- `(y, H) ↦ (f, (y', H))`: one step of the body, with the flag of `elStep`. -/
def elCntA (d : Bool) (a : Prog) : Prog := .seq (.on (elStep d a) idP) (.atom .assoc)

/-- `(△△, (y', h)) ↦ (code R, (y', h))`: drop the flag and set up the call. -/
def elCntB : Prog := .seq (.on (.atom .stemInv) idP) (.seq (.atom .unitInv) elCallPre)

/-- **The counting loop**, on `(y, h)` with `h` the code of its helper: run the
body once; on the end tag stop with count `0`, on neither tag call itself and add
one to the count; on the start tag fail. It maps `(y, h)` to `((m, z), h)` when the
loop from `y` reaches the end-tagged `z` in `m + 1` steps (`elCnt_iff`). It does
not look at the tag of `y`. -/
def elCnt (d : Bool) (a : Prog) : Prog := elRec (elCntA d a) elCntB elRet (.atom .assocInv)

theorem elCntA_iff (d : Bool) (a : Prog) (y H u : Tree) :
    RunC okc all (elCntA d a) (fork y H) u ↔ ∃ y', RunC okc all a y y' ∧
      ((Tagged (endTag d) y' ∧ u = fork leaf (fork y' H)) ∨
        (Mid d y' ∧ u = fork (stem leaf) (fork y' H))) := by
  constructor
  · intro h
    simp only [elCntA, elC_seq, elC_on_fork, elC_idP, elC_assoc] at h
    obtain ⟨_, ⟨u1, _, hs, rfl, rfl⟩, _, _, _, e, rfl⟩ := h
    cases e
    rw [elStep_iff] at hs
    obtain ⟨y', ha, hc⟩ := hs
    refine ⟨y', ha, ?_⟩
    rcases hc with ⟨ht, e⟩ | ⟨hm, e⟩ <;> cases e
    · exact .inl ⟨ht, rfl⟩
    · exact .inr ⟨hm, rfl⟩
  · rintro ⟨y', ha, hc⟩
    rcases hc with ⟨ht, rfl⟩ | ⟨hm, rfl⟩
    · exact .seq (.onF ((elStep_iff d a y _).2 ⟨y', ha, .inl ⟨ht, rfl⟩⟩) (fragIdR _))
        (.assoc _ _ _ rfl)
    · exact .seq (.onF ((elStep_iff d a y _).2 ⟨y', ha, .inr ⟨hm, rfl⟩⟩) (fragIdR _))
        (.assoc _ _ _ rfl)

theorem elCntB_iff (hf : FragSTO okc) (R : Prog) (y V : Tree) :
    RunC okc all elCntB (fork (stem leaf) (fork y (code (elHelper R)))) V ↔
      V = fork (code R) (fork y (code (elHelper R))) :=
  elC_iff_of_run (.seq (.onF (.stemInv _ rfl) (fragIdR _))
    (.seq (.unitInv _ rfl) (elCallPre_run hf R y))) V

theorem elCnt_allowedC (hf : FragSTO okc) {a : Prog} (ha : a.allowedC okc all = true)
    (d : Bool) : (elCnt d a).allowedC okc all = true := by
  cases d <;> simp [elCnt, elRec, elTri, elCntA, elCntB, elStep, elClass, elLB, elSB, elMid2,
    elFail, Prog.allowedC, idP, all, hf.seq, hf.tri, hf.on, ha, elCallPre_allowedC hf,
    elRet_allowedC hf]

/-- **The counting loop is exact.** On `(y, h)`, `elCnt d a` outputs exactly
`((m, z), h)` for the `m` and `z` with `elPath (RunC okc all a) d y m z`, and has no
output when no such path exists. Unlike `loop`, it does not check that `y` carries
the start tag. -/
theorem elCnt_iff (hf : FragSTO okc) {a : Prog} (ha : a.allowedC okc all = true)
    (d : Bool) (y V : Tree) :
    RunC okc all (elCnt d a) (fork y (code (elHelper (elCnt d a)))) V ↔
      ∃ m z, elPath (RunC okc all a) d y m z ∧
        V = fork (fork (tag m) z) (code (elHelper (elCnt d a))) := by
  constructor
  · intro hr
    refine elRec_induct (R := elCnt d a) (A := elCntA d a) (B := elCntB) (C := elRet)
      (D := .atom .assocInv) (S := fun x V => ∀ y, x = fork y (code (elHelper (elCnt d a))) →
        ∃ m z, elPath (RunC okc all a) d y m z ∧
          V = fork (fork (tag m) z) (code (elHelper (elCnt d a)))) rfl ?_ hr y rfl
    rintro x V ⟨u, v, hA, hT, hD⟩ y rfl
    rw [elCntA_iff] at hA
    obtain ⟨y', hy', hc⟩ := hA
    rcases hT with ⟨r, rfl, rfl⟩ | ⟨t, r, t', r', rfl, rfl, c, w, e, hB, hE, hC⟩
    · rcases hc with ⟨hend, hu⟩ | ⟨_, hu⟩
      · cases hu
        rw [elC_assocInv] at hD
        obtain ⟨_, _, _, e1, rfl⟩ := hD
        cases e1
        exact ⟨0, y', ⟨hy', hend⟩, rfl⟩
      · cases hu
    · rcases hc with ⟨_, hu⟩ | ⟨hm, hu⟩
      · cases hu
      · cases hu
        rw [elCntB_iff hf] at hB
        cases hB
        rcases hE with ⟨-, w', hw', rfl⟩ | ⟨hne, -⟩
        · obtain ⟨m, z, hp, rfl⟩ := hw' y' rfl
          rw [elRet_iff hf] at hC
          cases hC
          rw [elC_assocInv] at hD
          obtain ⟨_, _, _, e1, rfl⟩ := hD
          cases e1
          exact ⟨m + 1, z, ⟨⟨y', hy', hm, hp.1⟩, hp.2⟩, rfl⟩
        · exact absurd rfl hne
  · rintro ⟨m, z, hp, rfl⟩
    induction m generalizing y with
    | zero =>
      obtain ⟨hz, hend⟩ := hp
      exact elRec_fold rfl (elCnt_allowedC hf ha d)
        ⟨_, _, (elCntA_iff d a y _ _).2 ⟨z, hz, .inl ⟨hend, rfl⟩⟩, .inl ⟨_, rfl, rfl⟩,
          .assocInv _ _ _ rfl⟩
    | succ m ih =>
      obtain ⟨⟨y1, h1, hm, hw⟩, hend⟩ := hp
      exact elRec_fold rfl (elCnt_allowedC hf ha d)
        ⟨_, _, (elCntA_iff d a y _ _).2 ⟨y1, h1, .inr ⟨hm, rfl⟩⟩,
          .inr ⟨leaf, _, tag m, _, rfl, rfl, _, _, _, (elCntB_iff hf _ _ _).2 rfl,
            .inl ⟨rfl, _, ih y1 ⟨hw, hend⟩, rfl⟩, (elRet_iff hf _ _ _ _).2 rfl⟩,
          .assocInv _ _ _ rfl⟩

/-! ## Repeating a program a counted number of times -/

/-- `(△t, (y, h)) ↦ (code R, ((t, y₁), h))` where `b` maps `y` to `y₁`. -/
def elRepB (b : Prog) : Prog :=
  .seq (.on (.atom .stemInv) idP) (.seq (.on idP (.on b idP)) (.seq (.atom .assocInv) elCallPre))

/-- **Counted repetition**, on `((m, y), h)` with `m` a numeral and `h` the code of
its helper: run `b` `m` times on `y`, keeping `m` (`elRep_iff`). A structural
recursion on `m` through `eval`. -/
def elRep (b : Prog) : Prog := elRec (.atom .assoc) (elRepB b) elRet (.atom .assocInv)

theorem elRepB_iff (hf : FragSTO okc) (R b : Prog) (t y V : Tree) :
    RunC okc all (elRepB b) (fork (stem t) (fork y (code (elHelper R)))) V ↔
      ∃ y₁, RunC okc all b y y₁ ∧ V = fork (code R) (fork (fork t y₁) (code (elHelper R))) := by
  constructor
  · intro h
    simp only [elRepB, elC_seq] at h
    obtain ⟨_, h1, _, h2, _, h3, h4⟩ := h
    rw [elC_on_fork] at h1
    obtain ⟨_, _, h11, h12, rfl⟩ := h1
    rw [elC_stemInv] at h11
    cases h11
    rw [elC_idP] at h12
    subst h12
    rw [elC_on_fork] at h2
    obtain ⟨_, _, h21, h22, rfl⟩ := h2
    rw [elC_idP] at h21
    subst h21
    rw [elC_on_fork] at h22
    obtain ⟨y₁, _, hb, h32, rfl⟩ := h22
    rw [elC_idP] at h32
    subst h32
    rw [elC_assocInv] at h3
    obtain ⟨_, _, _, e, rfl⟩ := h3
    cases e
    rw [elCallPre_iff hf] at h4
    exact ⟨y₁, hb, h4⟩
  · rintro ⟨y₁, hb, rfl⟩
    exact .seq (.onF (.stemInv _ rfl) (fragIdR _)) <|
      .seq (.onF (fragIdR _) (.onF hb (fragIdR _))) <|
      .seq (.assocInv _ _ _ rfl) (elCallPre_run hf R _)

theorem elRep_allowedC (hf : FragSTO okc) {b : Prog} (hb : b.allowedC okc all = true) :
    (elRep b).allowedC okc all = true := by
  simp [elRep, elRec, elTri, elRepB, elFail, Prog.allowedC, idP, all, hf.seq, hf.tri, hf.on,
    hb, elCallPre_allowedC hf, elRet_allowedC hf]

/-- **Counted repetition is exact.** -/
theorem elRep_iff (hf : FragSTO okc) {b : Prog} (hb : b.allowedC okc all = true) (X V : Tree) :
    RunC okc all (elRep b) (fork X (code (elHelper (elRep b)))) V ↔
      ∃ m y z, X = fork (tag m) y ∧ elPowR (RunC okc all b) m y z ∧
        V = fork (fork (tag m) z) (code (elHelper (elRep b))) := by
  constructor
  · intro hr
    refine elRec_induct (R := elRep b) (A := .atom .assoc) (B := elRepB b) (C := elRet)
      (D := .atom .assocInv) (S := fun x V => ∀ X, x = fork X (code (elHelper (elRep b))) →
        ∃ m y z, X = fork (tag m) y ∧ elPowR (RunC okc all b) m y z ∧
          V = fork (fork (tag m) z) (code (elHelper (elRep b)))) rfl ?_ hr X rfl
    rintro x V ⟨u, v, hA, hT, hD⟩ X rfl
    rw [elC_assoc] at hA
    obtain ⟨X₁, y, _, e, rfl⟩ := hA
    cases e
    rcases hT with ⟨r, e, rfl⟩ | ⟨t, r, t', r', e, rfl, c, w, e', hB, hE, hC⟩
    · cases e
      rw [elC_assocInv] at hD
      obtain ⟨_, _, _, e1, rfl⟩ := hD
      cases e1
      exact ⟨0, y, y, rfl, rfl, rfl⟩
    · cases e
      rw [elRepB_iff hf] at hB
      obtain ⟨y₁, hb₁, e2⟩ := hB
      cases e2
      rcases hE with ⟨-, w', hw', rfl⟩ | ⟨hne, -⟩
      · obtain ⟨m, y₂, z, e3, hp, rfl⟩ := hw' _ rfl
        cases e3
        rw [elRet_iff hf] at hC
        cases hC
        rw [elC_assocInv] at hD
        obtain ⟨_, _, _, e1, rfl⟩ := hD
        cases e1
        exact ⟨m + 1, y, z, rfl, ⟨y₁, hb₁, hp⟩, rfl⟩
      · exact absurd rfl hne
  · rintro ⟨m, y, z, rfl, hp, rfl⟩
    induction m generalizing y with
    | zero =>
      cases hp
      exact elRec_fold rfl (elRep_allowedC hf hb)
        ⟨_, _, .assoc _ _ _ rfl, .inl ⟨_, rfl, rfl⟩, .assocInv _ _ _ rfl⟩
    | succ m ih =>
      obtain ⟨y₁, hb₁, hp⟩ := hp
      exact elRec_fold rfl (elRep_allowedC hf hb)
        ⟨_, _, .assoc _ _ _ rfl,
          .inr ⟨tag m, _, tag m, _, rfl, rfl, _, _, _, (elRepB_iff hf _ b _ _ _).2 ⟨y₁, hb₁, rfl⟩,
            .inl ⟨rfl, _, ih y₁ hp, rfl⟩, (elRet_iff hf _ _ _ _).2 rfl⟩,
          .assocInv _ _ _ rfl⟩

end Count

/-! ## The loop -/

section Loop
variable {okc : Con → Bool}

/-- **`loop d a` without `loop`.** Count the steps of the loop from `x`
(`(m, z)`, `z` the end state), go back `m + 1` steps with `a.rev` (to `(m, x)`), and
undo the count of the reversed loop from `z`, which uses up `m` and `x` exactly
when `x` carries the start tag. -/
def elLoop (d : Bool) (a : Prog) : Prog :=
  .seq (elRun (elCnt d a)) <| .seq (elRun (elRep a.rev)) <|
    .seq (.on idP a.rev) (elRun (elCnt (!d) a.rev)).rev

theorem elLoop_allowedC (hf : FragSTO okc) {a : Prog} (ha : a.allowedC okc all = true)
    (d : Bool) : (elLoop d a).allowedC okc all = true := by
  simp [elLoop, Prog.allowedC, hf.seq, hf.on, elRun_allowedC hf, allowedC_rev all_rev, ha, idP,
    all]

/-- **The compiled loop is exact**: in every constructor fragment with `seq`, `tri`
and `on`, `elLoop d a` runs from `x` to `y` exactly when `x` carries the start
tag and iterating `a` from `x` reaches the end-tagged `y` through states carrying
neither tag. The body `a` may contain `eval` (and must be in the fragment). -/
theorem elLoop_iff (hf : FragSTO okc) {a : Prog} (ha : a.allowedC okc all = true)
    (d : Bool) (x y : Tree) :
    RunC okc all (elLoop d a) x y ↔
      Tagged (startTag d) x ∧ Chain (RunC okc all a) (Mid d) x y ∧ Tagged (endTag d) y := by
  have har : a.rev.allowedC okc all = true := (allowedC_rev all_rev a).trans ha
  rw [← elPath_iff, ← elLoop_logic (R' := RunC okc all a.rev) (fun _ _ => elC_rev_iff all_rev)
    elC_det elC_det]
  simp only [elLoop, elC_seq]
  constructor
  · rintro ⟨V1, h1, V2, h2, V3, h3, h4⟩
    rw [elRun_iff (elCnt_allowedC hf ha d), elCnt_iff hf ha] at h1
    obtain ⟨m, z, hp, e1⟩ := h1
    cases e1
    rw [elRun_iff (elRep_allowedC hf har), elRep_iff hf har] at h2
    obtain ⟨m2, y2, z2, e2, hpow, e3⟩ := h2
    cases e3
    injection e2 with e2a e2b
    cases elTag_inj e2a
    subst e2b
    rw [elC_on_fork] at h3
    obtain ⟨u', z3, hu', h3', rfl⟩ := h3
    rw [elC_idP] at hu'
    subst hu'
    rw [elC_rev_iff all_rev, elRun_iff (elCnt_allowedC hf har (!d)), elCnt_iff hf har] at h4
    obtain ⟨m', w, hp', e4⟩ := h4
    injection e4 with e4a
    injection e4a with e5 e6
    cases elTag_inj e5
    subst e6
    exact ⟨m, z, z2, z3, hp, hpow, h3', hp'⟩
  · rintro ⟨m, z, z2, z3, hp, hpow, h3, hp'⟩
    refine ⟨_, (elRun_iff (elCnt_allowedC hf ha d) _ _).2 ((elCnt_iff hf ha d _ _).2
      ⟨m, z, hp, rfl⟩), _, (elRun_iff (elRep_allowedC hf har) _ _).2
      ((elRep_iff hf har _ _).2 ⟨m, z, z2, rfl, hpow, rfl⟩), _, .onF (fragIdR _) h3, ?_⟩
    rw [elC_rev_iff all_rev, elRun_iff (elCnt_allowedC hf har _), elCnt_iff hf har]
    exact ⟨m, z3, hp', rfl⟩

end Loop

/-! ## The compiler -/

/-- **Remove every `loop`**: each `loop d a` becomes `elLoop d` of the compiled body. -/
def elCompile : Prog → Prog
  | .atom a => .atom a
  | .seq a b => .seq (elCompile a) (elCompile b)
  | .tri a b c => .tri (elCompile a) (elCompile b) (elCompile c)
  | .on a b => .on (elCompile a) (elCompile b)
  | .loop d a => elLoop d (elCompile a)

section Compile
variable {okc : Con → Bool}

theorem elCompile_allowedC (hf : FragSTO okc) : ∀ P : Prog, (elCompile P).allowedC okc all = true
  | .atom _ => rfl
  | .seq a b => by
    simp [elCompile, Prog.allowedC, hf.seq, elCompile_allowedC hf a, elCompile_allowedC hf b]
  | .tri a b c => by
    simp [elCompile, Prog.allowedC, hf.tri, elCompile_allowedC hf a, elCompile_allowedC hf b,
      elCompile_allowedC hf c]
  | .on a b => by
    simp [elCompile, Prog.allowedC, hf.on, elCompile_allowedC hf a, elCompile_allowedC hf b]
  | .loop d a => elLoop_allowedC hf (elCompile_allowedC hf a) d

/-- The compiled program has no `loop`. -/
theorem elCompile_loopFree (P : Prog) : (elCompile P).loopFree = true :=
  loopFree_of_allowedC (okc := fragNoLoop) rfl _ (elCompile_allowedC ⟨rfl, rfl, rfl⟩ P)

/-- On a loop-free program the compiler is the identity. -/
theorem elCompile_of_loopFree : ∀ P : Prog, P.loopFree = true → elCompile P = P
  | .atom _, _ => rfl
  | .seq a b, h => by
    simp only [Prog.loopFree, Bool.and_eq_true] at h
    simp [elCompile, elCompile_of_loopFree a h.1, elCompile_of_loopFree b h.2]
  | .tri a b c, h => by
    simp only [Prog.loopFree, Bool.and_eq_true] at h
    simp [elCompile, elCompile_of_loopFree a h.1.1, elCompile_of_loopFree b h.1.2,
      elCompile_of_loopFree c h.2]
  | .on a b, h => by
    simp only [Prog.loopFree, Bool.and_eq_true] at h
    simp [elCompile, elCompile_of_loopFree a h.1, elCompile_of_loopFree b h.2]
  | .loop _ _, h => by simp [Prog.loopFree] at h

/-- **The compiler is exact** on eval-free programs: in every constructor fragment
with `seq`, `tri` and `on` (with or without `loop`), the compiled program has
exactly the runs of the original in the full calculus. -/
theorem elCompile_iff (hf : FragSTO okc) :
    ∀ P : Prog, P.allowed okNoEval = true → ∀ x y : Tree,
      RunC okc all (elCompile P) x y ↔ Run all P x y
  | .atom a, hP, x, y => by
    refine ⟨RunC.toRun, fun h => ?_⟩
    cases h with
    | swap u v h => exact .swap u v h
    | assoc u v w h => exact .assoc u v w h
    | assocInv u v w h => exact .assocInv u v w h
    | stem _ h => exact .stem _ h
    | stemInv _ h => exact .stemInv _ h
    | unit _ h => exact .unit _ h
    | unitInv _ h => exact .unitInv _ h
    | eval => simp [Prog.allowed, okNoEval] at hP
  | .seq a b, hP, x, y => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP
    have ha := elCompile_iff hf a hP.1
    have hb := elCompile_iff hf b hP.2
    constructor
    · intro h
      cases h with | seq h1 h2 => exact .seq ((ha _ _).1 h1) ((hb _ _).1 h2)
    · intro h
      cases h with | seq h1 h2 => exact .seq ((ha _ _).2 h1) ((hb _ _).2 h2)
  | .tri a b c, hP, x, y => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP
    have ha := elCompile_iff hf a hP.1.1
    have hb := elCompile_iff hf b hP.1.2
    have hc := elCompile_iff hf c hP.2
    constructor
    · intro h
      cases h with
      | triL h => exact .triL ((ha _ _).1 h)
      | triS h => exact .triS ((hb _ _).1 h)
      | triF h => exact .triF ((hc _ _).1 h)
    · intro h
      cases h with
      | triL h => exact .triL ((ha _ _).2 h)
      | triS h => exact .triS ((hb _ _).2 h)
      | triF h => exact .triF ((hc _ _).2 h)
  | .on a b, hP, x, y => by
    simp only [Prog.allowed, Bool.and_eq_true] at hP
    have ha := elCompile_iff hf a hP.1
    have hb := elCompile_iff hf b hP.2
    constructor
    · intro h
      cases h with
      | onL => exact .onL
      | onS h => exact .onS ((ha _ _).1 h)
      | onF h h' => exact .onF ((ha _ _).1 h) ((hb _ _).1 h')
    · intro h
      cases h with
      | onL => exact .onL
      | onS h => exact .onS ((ha _ _).2 h)
      | onF h h' => exact .onF ((ha _ _).2 h) ((hb _ _).2 h')
  | .loop d a, hP, x, y => by
    have e : RunC okc all (elCompile a) = Run all a :=
      funext fun u => funext fun v => propext (elCompile_iff hf a hP u v)
    rw [elCompile, elLoop_iff hf (elCompile_allowedC hf a), e]
    constructor
    · rintro ⟨hx, hc, hy⟩
      exact .loop hx (iter_iff_chain.2 ⟨hc, hy⟩)
    · intro h
      cases h with | loop hx hi => exact ⟨hx, iter_iff_chain.1 hi⟩

end Compile

/-- **`loop` is definable from `eval`.** For every eval-free program `P` (loops
allowed), `elCompile P` is in the fragment with every atom and every constructor
except `loop`, and has exactly the runs of `P`. -/
theorem loop_definable_from_eval (P : Prog) (hP : P.allowed okNoEval = true) :
    (elCompile P).allowedC fragNoLoop all = true ∧
      ∀ x y, RunC fragNoLoop all (elCompile P) x y ↔ Run all P x y :=
  ⟨elCompile_allowedC ⟨rfl, rfl, rfl⟩ P, elCompile_iff ⟨rfl, rfl, rfl⟩ P hP⟩

/-- **One loop, exactly.** For a body without `loop` and `eval`, `elLoop d a` (no
`loop`; it evaluates codes without `loop`) has exactly the runs of `loop d a`. -/
theorem elLoop_exact {a : Prog} (hl : a.loopFree = true) (he : a.allowed okNoEval = true)
    (d : Bool) (x y : Tree) :
    RunC fragNoLoop all (elLoop d a) x y ↔ Run all (.loop d a) x y := by
  have h := elCompile_iff (okc := fragNoLoop) ⟨rfl, rfl, rfl⟩ (.loop d a) he x y
  rwa [elCompile, elCompile_of_loopFree a hl] at h

/-- **Universality without `loop`.** If a reversible Turing machine in standard
form computes `f` on codes of trees, the loop-free program
`elCompile (tapeProg M)` computes `f` exactly in the fragment without `loop`
(with `eval`, `seq`, `tri`, `on` and every atom). -/
theorem el_universal (M : Rtm) (hM : M.WF) (f : Tree → Option Tree) (hf : M.Computes f) :
    (elCompile (tapeProg M)).allowedC fragNoLoop all = true ∧
      ∀ t y, RunC fragNoLoop all (elCompile (tapeProg M)) t y ↔ f t = some y :=
  ⟨elCompile_allowedC ⟨rfl, rfl, rfl⟩ _, fun t y =>
    (elCompile_iff ⟨rfl, rfl, rfl⟩ _ (allowed_tapeProg M) t y).trans
      (tape_universal (ok := all) M hM f hf t y)⟩

end RevCore
end TreeCalculus

/-
# The two-way tree calculus: dropping constructors

The fragments of `RevCore` drop atoms only, so `seq`, `tri`, `on` and `loop` are
always there, and `eval` can run any coded program whose atoms are allowed. This
module adds fragments that drop constructors and asks which of the four are
needed.

**Constructor fragments.** `RunC okc ok` is `Run ok` except that `eval` runs only
decoded programs whose atoms are allowed by `ok` and whose constructors are
allowed by `okc` (`Prog.allowedC`). Static programs are restricted in the
statements by `P.allowedC okc ok = true`. With every constructor allowed, `RunC`
is `Run` (`runC_true_iff`), and every `RunC` run is a `Run` run (`RunC.toRun`),
so results about `Run` transfer.

**`loop` is not necessary once `eval` is present.** The conjecture was that
without `loop` a program adds a bounded number of stems to numerals even with
`eval`. It is false. `fragDouble` doubles every numeral in the fragment without
`loop` (`loop_not_necessary_with_eval`); no program it evaluates contains `loop`
either. The recursion: `fragD` runs on `(m, h)`, where `h` is the code of a
helper `fragX`. On `△` it is the identity (a `tri` branch). On `△m'` it evaluates
the helper, which pushes a fresh copy of the code of `fragD`; evaluates that copy
on `(m', h)`; deletes the returned code of `fragD.rev` with the helper; and adds
two stems. A program cannot see its own code, but a helper in the data can make
a copy of a fixed code each time it is called. `eval` returns the helper's code
reversed; evaluating it once more on a fork flag, where both the helper and its
reversal are the identity, turns it back (`fragFlip_run`). So no bound in terms
of the program holds (`fragNoLoop_unbounded`). Without `eval` the old bound
holds in these fragments too (`loop_necessary_noEval`).

**`on` is necessary.** Without `on`, atoms act at the root of the current state,
and `eval` acts on the right part of a fork whose left part is a code. Call a
maximal subtree `tag k` with `k ≥ 5` a long numeral; codes have none
(`fragLong_code`). If a state has at least two long numerals, the current state
of every nested run has both (only codes are set aside), so neither is ever the
whole current state and no atom changes its length: the number of long numerals
and their total length are invariant (`runC_fragLong`). So no `on`-free program
maps `(△⁵△, △⁵△)` to `(△⁶△, △⁵△)` (`on_necessary`), with `loop` and `eval`
present.

**`seq` is necessary.** Without `seq` a program is a single atom, `tri`, `on` or
`loop` at the top, and on `△` the only outputs are `△`, `△△` and `(△, △)`
(`runC_leaf_of_noSeq`). So nothing maps `△` to `△△△` (`seq_necessary`), with every
other piece present.

**`tri`, without `loop`.** `fragSF x x'` says that `x'` is `x` with some stems
`△u` turned into forks `(u', w)` with `u, u'` related. Without `tri` and `loop`,
related inputs give related outputs, with `eval` present (`runC_fragSF`): `on`
treats a stem and a fork alike on the first child, atoms that need a fork fail on
the stem side, and a tree related to a code that decodes is that code
(`fragSF_code`). So no program without `tri` and `loop` swaps the right part when
the left part is `△△` and keeps it when the left part is `(△, △)`
(`tri_necessary_without_loop`). By `loop_not_necessary_with_eval`, the fragment
without `loop` still recurses through `eval`; this says that it needs `tri` for
the branch.

* `Con`, `Prog.allowedC`, `RunC`, `IterC`   constructor fragments
* `runC_true_iff`, `RunC.toRun`   **the bridge: all constructors give `Run`; every
                                  `RunC` run is a `Run` run**
* `runC_of_run_noEval`, `allowedC_rev`, `loopFree_of_allowedC`   transfer lemmas
* `fragD`, `fragX`, `fragFlip`, `fragDouble`   the recursion through `eval`
* `fragD_run`, `fragDouble_run`   **`fragDouble` doubles numerals in every fragment with
                                  `seq`, `tri`, `on` and all atoms (`FragSTO`)**
* `loop_not_necessary_with_eval`, `fragNoLoop_unbounded`   **without `loop`, with
                                  `eval`: doubling, so no stem bound**
* `loop_necessary_noEval`         without `loop` and `eval`, no doubling
* `fragLC`, `fragLS`, `runC_fragLong`   **without `on`, long numerals are frozen once
                                  there are two**
* `on_necessary`, `on_necessary_numerals`, `on_necessary_pairs`, `on_sufficient`
                                  **`(u, v) ↦ (△u, v)` needs `on`**
* `runC_leaf_of_noSeq`, `seq_necessary`, `seq_sufficient`   **`△ ↦ △△△` needs `seq`**
* `fragSF`, `fragSF_code`, `runC_fragSF`   **without `tri` and `loop`, a stem and a
                                  fork look alike**
* `tri_necessary_without_loop`, `tri_sufficient`   **without `loop`, a test on the
                                  shape of the left part needs `tri`**

**Not proved here.** Whether `tri` is needed when `loop` is present: a loop's exit
test is a branch (on whether the left part is exactly `△` or `△△`), and the
iteration count can steer what happens to the rest of the state, but every
tri-free construction I tried left the outcome of the test behind in the output,
and I found no invariant either. Whether the fragment without `loop` but with
`eval` is universal is not settled here: `fragDouble` is one recursion, not a
compilation of `loop` into recursion through `eval`; `RevEvalLoop` does that. The necessity results exhibit one injection each
fragment misses; they do not describe what the fragments compute. They are about
fragments that drop one constructor and keep everything else (`fragSF` also
drops `loop`).
-/
import TreeCalculus.RevTape

namespace TreeCalculus
namespace RevCore
open Tree

/-! ## Constructor fragments -/

/-- The four constructors. -/
inductive Con where
  | seq | tri | on | loop
  deriving DecidableEq, Repr

/-- Every atom of `P` is allowed by `ok` and every constructor by `okc`. -/
def Prog.allowedC (okc : Con → Bool) (ok : Atom → Bool) : Prog → Bool
  | .atom a => ok a
  | .seq a b => okc .seq && a.allowedC okc ok && b.allowedC okc ok
  | .tri a b c => okc .tri && a.allowedC okc ok && b.allowedC okc ok && c.allowedC okc ok
  | .on a b => okc .on && a.allowedC okc ok && b.allowedC okc ok
  | .loop _ a => okc .loop && a.allowedC okc ok

mutual
/-- `RunC okc ok P x y`: as `Run ok P x y`, except that `eval` runs only decoded
programs whose atoms are allowed by `ok` and whose constructors are allowed by
`okc`. The static program `P` is not checked; theorems restrict it with
`P.allowedC okc ok = true`. -/
inductive RunC (okc : Con → Bool) (ok : Atom → Bool) : Prog → Tree → Tree → Prop where
  | swap (u v) (h : ok .swap = true) : RunC okc ok (.atom .swap) (fork u v) (fork v u)
  | assoc (u v w) (h : ok .assoc = true) :
      RunC okc ok (.atom .assoc) (fork (fork u v) w) (fork u (fork v w))
  | assocInv (u v w) (h : ok .assocInv = true) :
      RunC okc ok (.atom .assocInv) (fork u (fork v w)) (fork (fork u v) w)
  | stem (x) (h : ok .stem = true) : RunC okc ok (.atom .stem) x (stem x)
  | stemInv (x) (h : ok .stemInv = true) : RunC okc ok (.atom .stemInv) (stem x) x
  | unit (x) (h : ok .unit = true) : RunC okc ok (.atom .unit) x (fork leaf x)
  | unitInv (x) (h : ok .unitInv = true) : RunC okc ok (.atom .unitInv) (fork leaf x) x
  | eval {c x y : Tree} {P : Prog} (h : ok .eval = true) (hd : decode c = some P)
      (ha : P.allowedC okc ok = true) (hr : RunC okc ok P x y) :
      RunC okc ok (.atom .eval) (fork c x) (fork (code P.rev) y)
  | seq {a b x y z} : RunC okc ok a x y → RunC okc ok b y z → RunC okc ok (.seq a b) x z
  | triL {a b c r r'} : RunC okc ok a (fork leaf r) (fork leaf r') →
      RunC okc ok (.tri a b c) (fork leaf r) (fork leaf r')
  | triS {a b c t r t' r'} : RunC okc ok b (fork (stem t) r) (fork (stem t') r') →
      RunC okc ok (.tri a b c) (fork (stem t) r) (fork (stem t') r')
  | triF {a b c t₁ t₂ r s₁ s₂ r'} :
      RunC okc ok c (fork (fork t₁ t₂) r) (fork (fork s₁ s₂) r') →
      RunC okc ok (.tri a b c) (fork (fork t₁ t₂) r) (fork (fork s₁ s₂) r')
  | onL {a b} : RunC okc ok (.on a b) leaf leaf
  | onS {a b u u'} : RunC okc ok a u u' → RunC okc ok (.on a b) (stem u) (stem u')
  | onF {a b u v u' v'} : RunC okc ok a u u' → RunC okc ok b v v' →
      RunC okc ok (.on a b) (fork u v) (fork u' v')
  | loop {d a x z} : Tagged (startTag d) x → IterC okc ok d a x z → RunC okc ok (.loop d a) x z

/-- `IterC okc ok d a x z`: the loop iteration of `RunC`. -/
inductive IterC (okc : Con → Bool) (ok : Atom → Bool) : Bool → Prog → Tree → Tree → Prop where
  | done {d a x z} : RunC okc ok a x z → Tagged (endTag d) z → IterC okc ok d a x z
  | step {d a x y z} : RunC okc ok a x y → ¬ Tagged (endTag d) y → ¬ Tagged (startTag d) y →
      IterC okc ok d a y z → IterC okc ok d a x z
end

theorem allowedC_true (ok : Atom → Bool) :
    ∀ P : Prog, P.allowedC (fun _ => true) ok = P.allowed ok
  | .atom _ => rfl
  | .seq a b => by simp [Prog.allowedC, Prog.allowed, allowedC_true ok a, allowedC_true ok b]
  | .tri a b c => by
      simp [Prog.allowedC, Prog.allowed, allowedC_true ok a, allowedC_true ok b,
        allowedC_true ok c, Bool.and_assoc]
  | .on a b => by simp [Prog.allowedC, Prog.allowed, allowedC_true ok a, allowedC_true ok b]
  | .loop _ a => by simp [Prog.allowedC, Prog.allowed, allowedC_true ok a]

theorem allowed_of_allowedC {okc : Con → Bool} {ok : Atom → Bool} :
    ∀ P : Prog, P.allowedC okc ok = true → P.allowed ok = true
  | .atom _, h => h
  | .seq a b, h => by
      simp only [Prog.allowedC, Prog.allowed, Bool.and_eq_true] at h ⊢
      exact ⟨allowed_of_allowedC a h.1.2, allowed_of_allowedC b h.2⟩
  | .tri a b c, h => by
      simp only [Prog.allowedC, Prog.allowed, Bool.and_eq_true] at h ⊢
      exact ⟨⟨allowed_of_allowedC a h.1.1.2, allowed_of_allowedC b h.1.2⟩,
        allowed_of_allowedC c h.2⟩
  | .on a b, h => by
      simp only [Prog.allowedC, Prog.allowed, Bool.and_eq_true] at h ⊢
      exact ⟨allowed_of_allowedC a h.1.2, allowed_of_allowedC b h.2⟩
  | .loop _ a, h => by
      simp only [Prog.allowedC, Prog.allowed, Bool.and_eq_true] at h ⊢
      exact allowed_of_allowedC a h.2

private theorem run_of_runC_aux {okc : Con → Bool} {ok : Atom → Bool} {P x y}
    (h : RunC okc ok P x y) : Run ok P x y := by
  induction h using RunC.rec (motive_2 := fun d a x z _ => Iter ok d a x z) with
  | swap u v h => exact .swap u v h
  | assoc u v w h => exact .assoc u v w h
  | assocInv u v w h => exact .assocInv u v w h
  | stem x h => exact .stem x h
  | stemInv x h => exact .stemInv x h
  | unit x h => exact .unit x h
  | unitInv x h => exact .unitInv x h
  | eval h hd ha _ ih => exact .eval h hd (allowed_of_allowedC _ ha) ih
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

/-- **A constructor fragment is a fragment of `Run`.** -/
theorem RunC.toRun {okc : Con → Bool} {ok : Atom → Bool} {P : Prog} {x y : Tree}
    (h : RunC okc ok P x y) : Run ok P x y :=
  run_of_runC_aux h

private theorem runC_of_run_aux {ok : Atom → Bool} {P x y}
    (h : Run ok P x y) : RunC (fun _ => true) ok P x y := by
  induction h using Run.rec (motive_2 := fun d a x z _ => IterC (fun _ => true) ok d a x z) with
  | swap u v h => exact .swap u v h
  | assoc u v w h => exact .assoc u v w h
  | assocInv u v w h => exact .assocInv u v w h
  | stem x h => exact .stem x h
  | stemInv x h => exact .stemInv x h
  | unit x h => exact .unit x h
  | unitInv x h => exact .unitInv x h
  | eval h hd ha _ ih => exact .eval h hd ((allowedC_true ok _).trans ha) ih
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

/-- **The bridge.** With every constructor allowed, `RunC` is `Run`. -/
theorem runC_true_iff {ok : Atom → Bool} {P : Prog} {x y : Tree} :
    RunC (fun _ => true) ok P x y ↔ Run ok P x y :=
  ⟨RunC.toRun, runC_of_run_aux⟩


/-- Runs of an eval-free fragment are runs of every constructor fragment with at
least those atoms. -/
theorem runC_of_run_noEval {ok' ok : Atom → Bool} (okc : Con → Bool)
    (hle : ∀ a, ok' a = true → ok a = true) (he : ok' .eval = false) {P : Prog} {x y : Tree}
    (h : Run ok' P x y) : RunC okc ok P x y := by
  induction h using Run.rec (motive_2 := fun d a x z _ => IterC okc ok d a x z) with
  | swap u v h => exact .swap u v (hle _ h)
  | assoc u v w h => exact .assoc u v w (hle _ h)
  | assocInv u v w h => exact .assocInv u v w (hle _ h)
  | stem x h => exact .stem x (hle _ h)
  | stemInv x h => exact .stemInv x (hle _ h)
  | unit x h => exact .unit x (hle _ h)
  | unitInv x h => exact .unitInv x (hle _ h)
  | eval h => rw [he] at h; cases h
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

/-- Reversal keeps a program in a constructor fragment whose atoms are closed
under inverses. -/
theorem allowedC_rev {okc : Con → Bool} {ok : Atom → Bool} (hok : ∀ a, ok a.rev = ok a)
    (P : Prog) : P.rev.allowedC okc ok = P.allowedC okc ok := by
  induction P with
  | atom a => exact hok a
  | seq a b iha ihb =>
    simp only [Prog.rev, Prog.allowedC, iha, ihb]
    cases okc .seq <;> simp [Bool.and_comm]
  | tri a b c iha ihb ihc => simp only [Prog.rev, Prog.allowedC, iha, ihb, ihc]
  | on a b iha ihb => simp only [Prog.rev, Prog.allowedC, iha, ihb]
  | loop d a ih => simp only [Prog.rev, Prog.allowedC, ih]

/-- A program of a fragment without `loop` is loop-free. -/
theorem loopFree_of_allowedC {okc : Con → Bool} {ok : Atom → Bool} (hl : okc .loop = false) :
    ∀ P : Prog, P.allowedC okc ok = true → P.loopFree = true
  | .atom _, _ => rfl
  | .seq a b, h => by
      simp only [Prog.allowedC, Prog.loopFree, Bool.and_eq_true] at h ⊢
      exact ⟨loopFree_of_allowedC hl a h.1.2, loopFree_of_allowedC hl b h.2⟩
  | .tri a b c, h => by
      simp only [Prog.allowedC, Prog.loopFree, Bool.and_eq_true] at h ⊢
      exact ⟨⟨loopFree_of_allowedC hl a h.1.1.2, loopFree_of_allowedC hl b h.1.2⟩,
        loopFree_of_allowedC hl c h.2⟩
  | .on a b, h => by
      simp only [Prog.allowedC, Prog.loopFree, Bool.and_eq_true] at h ⊢
      exact ⟨loopFree_of_allowedC hl a h.1.2, loopFree_of_allowedC hl b h.2⟩
  | .loop _ _, h => by simp [Prog.allowedC, hl] at h

/-- `loop_necessary` in constructor fragments: without `loop` and without `eval`,
no program of the fragment doubles numerals. -/
theorem loop_necessary_noEval {okc : Con → Bool} {ok : Atom → Bool} (hl : okc .loop = false)
    (he : ok .eval = false) {P : Prog} (hP : P.allowedC okc ok = true) :
    ¬ ∀ n, RunC okc ok P (tag n) (tag (2 * n)) := fun h =>
  not_double_of_loopFree he (loopFree_of_allowedC hl P hP) fun n => (h n).toRun

/-! ## `loop` is not necessary when `eval` is present -/

/-- Every constructor except `loop`. -/
def fragNoLoop : Con → Bool
  | .loop => false
  | _ => true

/-- `(c, (△, R)) ↦ (c', R)`: evaluate the code on the left against the fork flag
`(△, △)` and drop the flag. -/
def fragFlip : Prog :=
  .seq (.on idP (.on (.atom .unit) idP)) (.seq (.atom .eval)
    (.seq (.on idP (.on (.atom .unitInv) idP)) (.on idP (.atom .unitInv))))

/-- One level of the recursion, on `(△m, h)` where `h` is the code of the helper
`fragX`: push the code of `fragD` with the helper, call it on `(m, h)`, delete the
code of `fragD.rev` with the helper, and add two stems. -/
def fragRec : Prog :=
  .seq (.on (.atom .stemInv) idP) <| .seq (.atom .swap) <| .seq (.on idP (.atom .unit)) <|
  .seq (.atom .eval) <| .seq fragFlip <| .seq (.atom .swap) <| .seq (.atom .assoc) <|
  .seq (.atom .eval) <| .seq (.atom .assocInv) <| .seq (.atom .swap) <|
  .seq (.on idP (.atom .unit)) <| .seq (.on idP (.on (.atom .stem) idP)) <|
  .seq (.atom .eval) <| .seq (.on idP (.on (.atom .stemInv) idP)) <|
  .seq fragFlip <| .seq (.atom .swap) (.on (.seq (.atom .stem) (.atom .stem)) idP)

/-- The recursive doubler, on `(m, h)`: the identity when `m = △`, `fragRec` when
`m` is a stem. -/
def fragD : Prog := .tri idP fragRec idP

/-- The helper, on `(flag, R)`: with flag `△` it pushes the code of `fragD` onto
`R`; with flag `△△` it pops the code of `fragD.rev` from `R`; with a fork flag it
does nothing. -/
def fragX : Prog :=
  .tri (.on idP (pushConst (code fragD))) (.on idP (popConst (code fragD.rev))) idP

/-- Doubling with `eval` and without `loop`. -/
def fragDouble : Prog :=
  .seq (pushConst (code fragX)) <| .seq (.atom .swap) <| .seq (pushConst (code fragD)) <|
  .seq (.atom .eval) <| .seq (popConst (code fragD.rev)) <| .seq (.atom .swap)
    (popConst (code fragX))

section evalRec
variable {okc : Con → Bool}

theorem allowedC_pushConst (hseq : okc .seq = true) (hon : okc .on = true) (C : Tree) :
    (pushConst C).allowedC okc all = true := by
  induction C <;> simp [pushConst, Prog.allowedC, idP, all, *]

theorem allowedC_popConst (hseq : okc .seq = true) (hon : okc .on = true) (C : Tree) :
    (popConst C).allowedC okc all = true := by
  induction C <;> simp [popConst, Prog.allowedC, idP, all, *]

/-- `seq`, `tri` and `on` are allowed. -/
structure FragSTO (okc : Con → Bool) : Prop where
  seq : okc .seq = true
  tri : okc .tri = true
  on : okc .on = true

theorem allowedC_fragD (h : FragSTO okc) : fragD.allowedC okc all = true := by
  simp [fragD, fragRec, fragFlip, Prog.allowedC, idP, all, h.seq, h.tri, h.on]

theorem allowedC_fragX (h : FragSTO okc) : fragX.allowedC okc all = true := by
  simp [fragX, Prog.allowedC, idP, all, h.seq, h.tri, h.on, allowedC_pushConst h.seq h.on,
    allowedC_popConst h.seq h.on]

theorem allowedC_fragX_rev (h : FragSTO okc) : fragX.rev.allowedC okc all = true := by
  rw [allowedC_rev all_rev]; exact allowedC_fragX h

theorem allowedC_fragDouble (h : FragSTO okc) : fragDouble.allowedC okc all = true := by
  simp [fragDouble, Prog.allowedC, all, h.seq, allowedC_pushConst h.seq h.on,
    allowedC_popConst h.seq h.on]

theorem fragIdR (t : Tree) : RunC okc all idP t t := .seq (.stem _ rfl) (.stemInv _ rfl)

theorem fragPush (C x : Tree) : RunC okc all (pushConst C) x (fork C x) :=
  runC_of_run_noEval okc (fun _ _ => rfl) rfl (run_pushConst (fun _ h => h) C x)

theorem fragPop (C x : Tree) : RunC okc all (popConst C) (fork C x) x :=
  runC_of_run_noEval okc (fun _ _ => rfl) rfl (run_popConst (fun _ h => h) C x)

/-- The flip turns the code of `fragX.rev` back into the code of `fragX`. -/
theorem fragFlip_run (hf : FragSTO okc) (R : Tree) :
    RunC okc all fragFlip (fork (code fragX.rev) (fork leaf R)) (fork (code fragX) R) := by
  have h := RunC.seq (okc := okc) (ok := all)
    (a := .on idP (.on (.atom .unit) idP))
    (.onF (fragIdR _) (.onF (.unit _ rfl) (fragIdR _))) <|
    RunC.seq (.eval rfl (decode_code fragX.rev) (allowedC_fragX_rev hf)
      (.triF (fragIdR (fork (fork leaf leaf) R)))) <|
    RunC.seq (.onF (fragIdR _) (.onF (.unitInv _ rfl) (fragIdR _)))
      (.onF (fragIdR _) (.unitInv _ rfl))
  rw [Prog.rev_rev] at h
  exact h

/-- The helper pushes the code of `fragD`. -/
theorem fragX_push (R : Tree) :
    RunC okc all fragX (fork leaf R) (fork leaf (fork (code fragD) R)) :=
  .triL (.onF (fragIdR _) (fragPush _ _))

/-- The helper pops the code of `fragD.rev`. -/
theorem fragX_pop (R : Tree) :
    RunC okc all fragX (fork (stem leaf) (fork (code fragD.rev) R)) (fork (stem leaf) R) :=
  .triS (.onF (fragIdR _) (fragPop _ _))

/-- **The recursion.** `fragD` doubles the numeral on the left, keeping the
helper's code on the right. -/
theorem fragD_run (hf : FragSTO okc) (n : Nat) :
    RunC okc all fragD (fork (tag n) (code fragX)) (fork (tag (2 * n)) (code fragX)) := by
  induction n with
  | zero => exact .triL (fragIdR _)
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    refine .triS ?_
    exact .seq (.onF (.stemInv _ rfl) (fragIdR _)) <| .seq (.swap _ _ rfl) <|
      .seq (.onF (fragIdR _) (.unit _ rfl)) <|
      .seq (.eval rfl (decode_code fragX) (allowedC_fragX hf) (fragX_push _)) <|
      .seq (fragFlip_run hf _) <| .seq (.swap _ _ rfl) <| .seq (.assoc _ _ _ rfl) <|
      .seq (.eval rfl (decode_code fragD) (allowedC_fragD hf) ih) <|
      .seq (.assocInv _ _ _ rfl) <| .seq (.swap _ _ rfl) <|
      .seq (.onF (fragIdR _) (.unit _ rfl)) <|
      .seq (.onF (fragIdR _) (.onF (.stem _ rfl) (fragIdR _))) <|
      .seq (.eval rfl (decode_code fragX) (allowedC_fragX hf) (fragX_pop _)) <|
      .seq (.onF (fragIdR _) (.onF (.stemInv _ rfl) (fragIdR _))) <|
      .seq (fragFlip_run hf _) <| .seq (.swap _ _ rfl)
        (.onF (.seq (.stem _ rfl) (.stem _ rfl)) (fragIdR _))

/-- **`fragDouble` doubles every numeral** in every constructor fragment with
`seq`, `tri`, `on` and all atoms, whether or not it allows `loop`. -/
theorem fragDouble_run (hf : FragSTO okc) (n : Nat) :
    RunC okc all fragDouble (tag n) (tag (2 * n)) :=
  .seq (fragPush _ _) <| .seq (.swap _ _ rfl) <| .seq (fragPush _ _) <|
    .seq (.eval rfl (decode_code fragD) (allowedC_fragD hf) (fragD_run hf n)) <|
    .seq (fragPop _ _) <| .seq (.swap _ _ rfl) (fragPop _ _)

end evalRec

theorem fragDouble_loopFree : fragDouble.loopFree = true := by
  simp [fragDouble, Prog.loopFree, pushConst_loopFree, popConst_loopFree]

/-- **With `eval`, `loop` is not necessary.** In the fragment with every atom and
every constructor except `loop`, `fragDouble` (which contains no `loop`, and
evaluates only codes of programs without `loop`) doubles every numeral. So no
bound `nStems y ≤ nStems x + B P` holds for the loop-free fragment with `eval`,
not even on numerals. -/
theorem loop_not_necessary_with_eval :
    fragDouble.allowedC fragNoLoop all = true ∧
      ∀ n, RunC fragNoLoop all fragDouble (tag n) (tag (2 * n)) :=
  ⟨allowedC_fragDouble ⟨rfl, rfl, rfl⟩, fragDouble_run ⟨rfl, rfl, rfl⟩⟩

/-- No bound on added stems in terms of the program holds without `loop`, once
`eval` is present. -/
theorem fragNoLoop_unbounded (B : Nat) :
    ∃ n y, RunC fragNoLoop all fragDouble (tag n) y ∧ nStems (tag n) + B < nStems y :=
  ⟨B + 1, _, fragDouble_run ⟨rfl, rfl, rfl⟩ (B + 1), by simp only [nStems_tag]; omega⟩

/-! ## `on` is necessary

Without `on`, atoms act at the root of the current state, and `eval` acts on the
right part of a fork whose left part is a code. A *long numeral* is a maximal
subtree `tag k` with `k ≥ 5`. Codes contain none. Once a state contains two long
numerals, the current state of every nested run contains both (the only parts
set aside are codes), so neither is ever the whole current state, and no atom
changes its length. -/

/-- `fragNumLen t = some k` when `t = tag k`. -/
def fragNumLen : Tree → Option Nat
  | leaf => some 0
  | stem t => (fragNumLen t).map (· + 1)
  | fork _ _ => none

/-- The number of long numerals (maximal subtrees `tag k`, `k ≥ 5`). -/
def fragLC : Tree → Nat
  | leaf => 0
  | stem t => match fragNumLen t with
    | some k => if 4 ≤ k then 1 else 0
    | none => fragLC t
  | fork a b => fragLC a + fragLC b

/-- The number of stems in long numerals. -/
def fragLS : Tree → Nat
  | leaf => 0
  | stem t => match fragNumLen t with
    | some k => if 4 ≤ k then k + 1 else 0
    | none => fragLS t
  | fork a b => fragLS a + fragLS b

theorem fragNumLen_tag (n : Nat) : fragNumLen (tag n) = some n := by
  induction n <;> simp [tag, fragNumLen, *]

theorem fragLC_le_one_of_numLen {t : Tree} {k : Nat} (h : fragNumLen t = some k) :
    fragLC t ≤ 1 := by
  cases t with
  | leaf => simp [fragLC]
  | stem t =>
    cases ht : fragNumLen t with
    | none => simp [fragNumLen, ht] at h
    | some j => simp only [fragLC, ht]; split <;> omega
  | fork => simp [fragNumLen] at h

theorem fragNumLen_eq_none {t : Tree} (h : 2 ≤ fragLC t) : fragNumLen t = none := by
  cases ht : fragNumLen t with
  | none => rfl
  | some k => have := fragLC_le_one_of_numLen ht; omega

theorem fragLC_stem {t : Tree} (h : fragNumLen t = none) : fragLC (stem t) = fragLC t := by
  simp [fragLC, h]

theorem fragLS_stem {t : Tree} (h : fragNumLen t = none) : fragLS (stem t) = fragLS t := by
  simp [fragLS, h]

/-- Codes contain no long numeral. -/
theorem fragLong_code (P : Prog) : fragLC (code P) = 0 ∧ fragLS (code P) = 0 := by
  induction P with
  | atom a => cases a <;> decide
  | seq a b iha ihb => simp [code, fragLC, fragLS, tag, fragNumLen, iha, ihb]
  | tri a b c iha ihb ihc => simp [code, fragLC, fragLS, tag, fragNumLen, iha, ihb, ihc]
  | on a b iha ihb => simp [code, fragLC, fragLS, tag, fragNumLen, iha, ihb]
  | loop d a ih =>
    cases d <;> simp [code, fragLC, fragLS, tag, fragNumLen, boolCode, pairF, pairB, ih]

mutual
/-- **Without `on`, long numerals are frozen.** If the input has at least two long
numerals, a run of an `on`-free program keeps their number and their total
length. This holds with `loop` and `eval`. -/
theorem runC_fragLong {okc : Con → Bool} {ok : Atom → Bool} (hon : okc .on = false) :
    ∀ {P : Prog} {x y : Tree}, P.allowedC okc ok = true → RunC okc ok P x y →
      2 ≤ fragLC x → fragLC y = fragLC x ∧ fragLS y = fragLS x
  | _, _, _, _, .swap u v _, _ => by simp only [fragLC, fragLS]; omega
  | _, _, _, _, .assoc u v w _, _ => by simp only [fragLC, fragLS]; omega
  | _, _, _, _, .assocInv u v w _, _ => by simp only [fragLC, fragLS]; omega
  | _, _, _, _, .stem x _, h2 => by
      have h := fragNumLen_eq_none h2
      exact ⟨fragLC_stem h, fragLS_stem h⟩
  | _, _, _, _, .stemInv x _, h2 => by
      have h : fragNumLen x = none := by
        cases hx : fragNumLen x with
        | none => rfl
        | some k =>
          have := fragLC_le_one_of_numLen (t := stem x) (k := k + 1) (by simp [fragNumLen, hx])
          omega
      exact ⟨(fragLC_stem h).symm, (fragLS_stem h).symm⟩
  | _, _, _, _, .unit x _, _ => by simp [fragLC, fragLS]
  | _, _, _, _, .unitInv x _, _ => by simp [fragLC, fragLS]
  | _, _, _, _, .eval (P := Q) _ hd ha hr, h2 => by
      have hc := code_decode hd
      subst hc
      obtain ⟨c1, c2⟩ := fragLong_code Q
      obtain ⟨c3, c4⟩ := fragLong_code Q.rev
      simp only [fragLC, fragLS, c1, c2, c3, c4, Nat.zero_add] at h2 ⊢
      exact runC_fragLong hon ha hr h2
  | _, _, _, hP, .seq h₁ h₂, hx => by
      simp only [Prog.allowedC, Bool.and_eq_true] at hP
      obtain ⟨e1, f1⟩ := runC_fragLong hon hP.1.2 h₁ hx
      obtain ⟨e2, f2⟩ := runC_fragLong hon hP.2 h₂ (by omega)
      omega
  | _, _, _, hP, .triL h, hx => by
      simp only [Prog.allowedC, Bool.and_eq_true] at hP
      exact runC_fragLong hon hP.1.1.2 h hx
  | _, _, _, hP, .triS h, hx => by
      simp only [Prog.allowedC, Bool.and_eq_true] at hP
      exact runC_fragLong hon hP.1.2 h hx
  | _, _, _, hP, .triF h, hx => by
      simp only [Prog.allowedC, Bool.and_eq_true] at hP
      exact runC_fragLong hon hP.2 h hx
  | _, _, _, hP, .onL, _ => by simp [Prog.allowedC, hon] at hP
  | _, _, _, hP, .onS _, _ => by simp [Prog.allowedC, hon] at hP
  | _, _, _, hP, .onF _ _, _ => by simp [Prog.allowedC, hon] at hP
  | _, _, _, hP, .loop _ hi, hx => by
      simp only [Prog.allowedC, Bool.and_eq_true] at hP
      exact iterC_fragLong hon hP.2 hi hx

theorem iterC_fragLong {okc : Con → Bool} {ok : Atom → Bool} (hon : okc .on = false) :
    ∀ {d : Bool} {a : Prog} {x z : Tree}, a.allowedC okc ok = true → IterC okc ok d a x z →
      2 ≤ fragLC x → fragLC z = fragLC x ∧ fragLS z = fragLS x
  | _, _, _, _, ha, .done h _, hx => runC_fragLong hon ha h hx
  | _, _, _, _, ha, .step h _ _ hi, hx => by
      obtain ⟨e1, f1⟩ := runC_fragLong hon ha h hx
      obtain ⟨e2, f2⟩ := iterC_fragLong hon ha hi (by omega)
      omega
end

/-- **`on` is necessary.** Without `on` (with every other piece, `loop` and `eval`
included), no program maps `(△⁵△, △⁵△)` to `(△⁶△, △⁵△)`. -/
theorem on_necessary {okc : Con → Bool} {ok : Atom → Bool} (hon : okc .on = false)
    {P : Prog} (hP : P.allowedC okc ok = true) :
    ¬ RunC okc ok P (fork (tag 5) (tag 5)) (fork (tag 6) (tag 5)) := fun h => by
  have := (runC_fragLong hon hP h (by decide)).2
  revert this; decide

/-- Without `on`, no program adds a stem to the left part of every pair of
numerals. -/
theorem on_necessary_numerals {okc : Con → Bool} {ok : Atom → Bool} (hon : okc .on = false)
    {P : Prog} (hP : P.allowedC okc ok = true) :
    ¬ ∀ i j, RunC okc ok P (fork (tag i) (tag j)) (fork (tag (i + 1)) (tag j)) :=
  fun h => on_necessary hon hP (h 5 5)

/-- Without `on`, no program maps `(u, v)` to `(△u, v)` for all `u`, `v`. -/
theorem on_necessary_pairs {okc : Con → Bool} {ok : Atom → Bool} (hon : okc .on = false)
    {P : Prog} (hP : P.allowedC okc ok = true) :
    ¬ ∀ u v, RunC okc ok P (fork u v) (fork (stem u) v) :=
  fun h => on_necessary hon hP (h _ _)

/-- With `on`, `stem` and `idP`, it is one program. -/
theorem on_sufficient {okc : Con → Bool} (u v : Tree) :
    RunC okc all (.on (.atom .stem) idP) (fork u v) (fork (stem u) v) :=
  .onF (.stem _ rfl) (fragIdR _)

/-! ## `seq` is necessary

A program without `seq` is an atom, a `tri`, an `on` or a `loop` at the top. On
`△`, `tri` and `loop` have no run (a loop's input must be a fork), `on` gives `△`,
and among the atoms only `stem` and `unit` apply. -/

/-- Without `seq`, the only outputs on `△` are `△`, `△△` and `(△, △)`. -/
theorem runC_leaf_of_noSeq {okc : Con → Bool} {ok : Atom → Bool} (hs : okc .seq = false)
    {P : Prog} (hP : P.allowedC okc ok = true) {y : Tree} (h : RunC okc ok P leaf y) :
    y = leaf ∨ y = stem leaf ∨ y = fork leaf leaf := by
  cases h with
  | stem => exact .inr (.inl rfl)
  | unit => exact .inr (.inr rfl)
  | onL => exact .inl rfl
  | seq => simp [Prog.allowedC, hs] at hP
  | loop hx => exact hx.elim

/-- **`seq` is necessary.** Without `seq` (with every other piece), no program
maps `△` to `△△△`. -/
theorem seq_necessary {okc : Con → Bool} {ok : Atom → Bool} (hs : okc .seq = false)
    {P : Prog} (hP : P.allowedC okc ok = true) : ¬ RunC okc ok P leaf (stem (stem leaf)) :=
  fun h => by
    rcases runC_leaf_of_noSeq hs hP h with h | h | h <;> cases h

theorem seq_sufficient {okc : Con → Bool} :
    RunC okc all (.seq (.atom .stem) (.atom .stem)) leaf (stem (stem leaf)) :=
  .seq (.stem _ rfl) (.stem _ rfl)

/-! ## `tri`, in the fragments without `loop`

`fragSF x x'` says that `x'` is `x` with some stem nodes `△u` replaced by forks
`(u', w)`, where `u` and `u'` are again related and `w` is arbitrary. Without
`tri` and `loop`, nothing tells such a stem from such a fork: `on` treats both
alike on the first child, atoms that need a fork fail on the stem side, and
`eval` fails on one side whenever a code is involved (`fragSF_code`). -/

/-- `x'` is `x` with some stems turned into forks with an extra right part. -/
inductive fragSF : Tree → Tree → Prop where
  | leaf : fragSF leaf leaf
  | stem {a a' : Tree} : fragSF a a' → fragSF (stem a) (stem a')
  | fork {a a' b b' : Tree} : fragSF a a' → fragSF b b' → fragSF (fork a b) (fork a' b')
  | sf {u u' : Tree} (w : Tree) : fragSF u u' → fragSF (stem u) (fork u' w)

theorem fragSF.refl : ∀ t : Tree, fragSF t t
  | .leaf => fragSF.leaf
  | .stem t => fragSF.stem (fragSF.refl t)
  | .fork a b => fragSF.fork (fragSF.refl a) (fragSF.refl b)

/-- The trees related to `t`, listed. -/
def fragSFPre : Tree → List Tree
  | leaf => [leaf]
  | stem t => (fragSFPre t).map stem
  | fork a b => ((fragSFPre a).flatMap fun x => (fragSFPre b).map (fork x)) ++
      (fragSFPre a).map stem

theorem fragSF_mem {x t : Tree} (h : fragSF x t) : x ∈ fragSFPre t := by
  induction h with
  | leaf => simp [fragSFPre]
  | stem _ ih => simp only [fragSFPre, List.mem_map]; exact ⟨_, ih, rfl⟩
  | fork _ _ iha ihb => simp only [fragSFPre, List.mem_append, List.mem_flatMap, List.mem_map]
                        exact .inl ⟨_, iha, _, ihb, rfl⟩
  | sf w _ ih => simp only [fragSFPre, List.mem_append, List.mem_map]; exact .inr ⟨_, ih, rfl⟩

theorem fragSF_tag {x : Tree} {k : Nat} (h : fragSF x (tag k)) : x = tag k := by
  induction k generalizing x with
  | zero => cases h; rfl
  | succ k ih => cases h with | stem h => rw [ih h]; rfl

theorem fragSF_atomCode {x : Tree} {a : Atom} (h : fragSF x (atomCode a))
    (hb : (decAtom x).isSome = true) : x = atomCode a := by
  have key : ∀ y ∈ fragSFPre (atomCode a), (decAtom y).isSome = true → y = atomCode a := by
    cases a <;> decide
  exact key x (fragSF_mem h) hb

theorem fragSF_boolCode {x : Tree} {d : Bool} (h : fragSF x (boolCode d))
    (he : (decBool x).isSome = true) : x = boolCode d := by
  have key : ∀ y ∈ fragSFPre (boolCode d), (decBool y).isSome = true → y = boolCode d := by
    cases d <;> decide
  exact key x (fragSF_mem h) he

/-- **A code related to a code is that code**: if `c` decodes and is related to
`code Q'`, it is `code Q'`. -/
theorem fragSF_code : ∀ (Q' : Prog) {c : Tree} {Q : Prog}, fragSF c (code Q') →
    decode c = some Q → c = code Q'
  | .atom a, c, Q, h, hd => by
    simp only [code] at h
    cases h with
    | fork h1 h2 =>
      rename_i c1 c2
      rw [fragSF_tag h1] at hd ⊢
      have hs : (decAtom c2).isSome = true := by
        cases e : decAtom c2 <;> simp_all [tag, decode]
      rw [fragSF_atomCode h2 hs]; rfl
    | sf w h1 => simp [decode] at hd
  | .seq a b, c, Q, h, hd => by
    simp only [code] at h
    cases h with
    | fork h1 h2 =>
      rw [fragSF_tag h1] at hd ⊢
      cases h2 with
      | @fork d1 _ d2 _ g1 g2 =>
        rcases e1 : decode d1 with _ | p <;> rcases e2 : decode d2 with _ | q <;>
          simp [tag, decode, e1, e2] at hd
        rw [fragSF_code a g1 e1, fragSF_code b g2 e2]; rfl
      | sf w g => simp [tag, decode] at hd
    | sf w h1 => simp [decode] at hd
  | .tri a b c', c, Q, h, hd => by
    simp only [code] at h
    cases h with
    | fork h1 h2 =>
      rw [fragSF_tag h1] at hd ⊢
      cases h2 with
      | @fork d1 _ _ _ g1 g2 =>
        cases g2 with
        | @fork d2 _ d3 _ g2 g3 =>
          rcases e1 : decode d1 with _ | p <;> rcases e2 : decode d2 with _ | q <;>
            rcases e3 : decode d3 with _ | r <;> simp [tag, decode, e1, e2, e3] at hd
          rw [fragSF_code a g1 e1, fragSF_code b g2 e2, fragSF_code c' g3 e3]; rfl
        | sf w g => simp [tag, decode] at hd
      | sf w g => simp [tag, decode] at hd
    | sf w h1 => simp [decode] at hd
  | .on a b, c, Q, h, hd => by
    simp only [code] at h
    cases h with
    | fork h1 h2 =>
      rw [fragSF_tag h1] at hd ⊢
      cases h2 with
      | @fork d1 _ d2 _ g1 g2 =>
        rcases e1 : decode d1 with _ | p <;> rcases e2 : decode d2 with _ | q <;>
          simp [tag, decode, e1, e2] at hd
        rw [fragSF_code a g1 e1, fragSF_code b g2 e2]; rfl
      | sf w g => simp [tag, decode] at hd
    | sf w h1 => simp [decode] at hd
  | .loop d a, c, Q, h, hd => by
    simp only [code] at h
    cases h with
    | fork h1 h2 =>
      rw [fragSF_tag h1] at hd ⊢
      cases h2 with
      | @fork d1 _ d2 _ g1 g2 =>
        rcases e1 : decBool d1 with _ | p <;> rcases e2 : decode d2 with _ | q <;>
          simp [tag, decode, e1, e2] at hd
        rw [fragSF_boolCode g1 (by simp [e1]), fragSF_code a g2 e2]; rfl
      | sf w g => simp [tag, decode] at hd
    | sf w h1 => simp [decode] at hd

private theorem runC_fragSF_aux {okc : Con → Bool} {ok : Atom → Bool}
    (htri : okc .tri = false) (hloop : okc .loop = false) {P : Prog} {x y : Tree}
    (h : RunC okc ok P x y) : P.allowedC okc ok = true →
      ∀ x' y', RunC okc ok P x' y' → fragSF x x' → fragSF y y' := by
  induction h using RunC.rec (motive_2 := fun _ _ _ _ _ => True) with
  | swap u v _ =>
    intro _ x' y' h' hR
    cases hR with | fork g1 g2 => cases h'; exact .fork g2 g1
  | assoc u v w _ =>
    intro _ x' y' h' hR
    cases hR with
    | fork g1 g3 => cases g1 with | fork g1 g2 => cases h'; exact .fork g1 (.fork g2 g3)
  | assocInv u v w _ =>
    intro _ x' y' h' hR
    cases hR with
    | fork g1 g2 => cases g2 with | fork g2 g3 => cases h'; exact .fork (.fork g1 g2) g3
  | stem x _ => intro _ x' y' h' hR; cases h'; exact .stem hR
  | stemInv x _ =>
    intro _ x' y' h' hR
    cases hR with
    | stem g => cases h'; exact g
    | sf w g => cases h'
  | unit x _ => intro _ x' y' h' hR; cases h'; exact .fork .leaf hR
  | unitInv x _ =>
    intro _ x' y' h' hR
    cases hR with | fork g1 g2 => cases g1; cases h'; exact g2
  | eval _ hd _ _ ih =>
    intro _ x' y' h' hR
    cases hR with
    | fork g1 g2 =>
      cases h' with
      | eval _ hd' ha' hr' =>
        have e' := code_decode hd'
        subst e'
        have e := fragSF_code _ g1 hd
        rw [e, decode_code] at hd
        cases hd
        exact .fork (fragSF.refl _) (ih ha' _ _ hr' g2)
  | seq _ _ ih ih' =>
    intro hP x' y' h' hR
    simp only [Prog.allowedC, Bool.and_eq_true] at hP
    cases h' with
    | seq h1' h2' => exact ih' hP.2 _ _ h2' (ih hP.1.2 _ _ h1' hR)
  | triL => intro hP; simp [Prog.allowedC, htri] at hP
  | triS => intro hP; simp [Prog.allowedC, htri] at hP
  | triF => intro hP; simp [Prog.allowedC, htri] at hP
  | onL => intro _ x' y' h' hR; cases hR; cases h'; exact .leaf
  | onS _ ih =>
    intro hP x' y' h' hR
    simp only [Prog.allowedC, Bool.and_eq_true] at hP
    cases hR with
    | stem g => cases h' with | onS h' => exact .stem (ih hP.1.2 _ _ h' g)
    | sf w g => cases h' with | onF h1' _ => exact .sf _ (ih hP.1.2 _ _ h1' g)
  | onF _ _ ih ih' =>
    intro hP x' y' h' hR
    simp only [Prog.allowedC, Bool.and_eq_true] at hP
    cases hR with
    | fork g1 g2 =>
      cases h' with | onF h1' h2' => exact .fork (ih hP.1.2 _ _ h1' g1) (ih' hP.2 _ _ h2' g2)
  | loop => intro hP; simp [Prog.allowedC, hloop] at hP
  | done => trivial
  | step => trivial

/-- **Without `tri` and `loop`, a stem and a fork look alike**: related inputs give
related outputs. This holds with `eval` (whose codes are again `tri`- and
`loop`-free) and every atom. -/
theorem runC_fragSF {okc : Con → Bool} {ok : Atom → Bool}
    (htri : okc .tri = false) (hloop : okc .loop = false) {P : Prog}
    (hP : P.allowedC okc ok = true) {x y x' y' : Tree} (h : RunC okc ok P x y)
    (h' : RunC okc ok P x' y') (hR : fragSF x x') : fragSF y y' :=
  runC_fragSF_aux htri hloop h hP x' y' h' hR

/-- **Without `loop`, `tri` is necessary.** No program without `tri` and `loop`
(with `eval` and every atom) swaps the right part when the left part is `△△` and
leaves it alone when the left part is `(△, △)`. -/
theorem tri_necessary_without_loop {okc : Con → Bool} {ok : Atom → Bool}
    (htri : okc .tri = false) (hloop : okc .loop = false) {P : Prog}
    (hP : P.allowedC okc ok = true) :
    ¬ (RunC okc ok P (fork (stem leaf) (fork leaf (stem leaf)))
          (fork (stem leaf) (fork (stem leaf) leaf)) ∧
        RunC okc ok P (fork (fork leaf leaf) (fork leaf (stem leaf)))
          (fork (fork leaf leaf) (fork leaf (stem leaf)))) := fun ⟨h, h'⟩ => by
  have := runC_fragSF htri hloop hP h h' (.fork (.sf _ .leaf) (fragSF.refl _))
  cases this with | fork _ g => cases g with | fork g _ => cases g

/-- With `tri` it is one program. -/
theorem tri_sufficient {okc : Con → Bool} :
    RunC okc all (.tri idP (.on idP (.atom .swap)) idP) (fork (stem leaf) (fork leaf (stem leaf)))
        (fork (stem leaf) (fork (stem leaf) leaf)) ∧
      RunC okc all (.tri idP (.on idP (.atom .swap)) idP)
        (fork (fork leaf leaf) (fork leaf (stem leaf)))
        (fork (fork leaf leaf) (fork leaf (stem leaf))) :=
  ⟨.triS (.onF (fragIdR _) (.swap _ _ rfl)), .triF (fragIdR _)⟩

end RevCore
end TreeCalculus

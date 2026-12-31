/-
# What the reversible checker costs

`RevTCHost` runs tree calculus inside the nine-rule reversible calculus and left its
cost open; `RevTCExec` bounds the cost of loop-free compiled programs and left loops
open. This module computes both exactly, in the cost model of `RevTCExec` (rule
applications other than `sym`, `RxEv`), and applies the result to the GAT checker of
`GatRev`.

**Loops** (`gvLoop_cost`). `rtcLoop d A` counts, steps back and uncounts. Take a run
of the body from a start-tagged `x` through untagged states `s₁, …, sₙ` to an
end-tagged `z`, with `B` the total cost of the `n + 1` body runs and `C` the sum of a
classification cost `gvCls` over `s₁, …, sₙ` (`GvPath`; `gvCls` is 53, 86, 24 or, on
the two tags, 79 and 112, by the shape of the state). Then the loop costs exactly

  `3B + 2C + gvCls x + gvCls z + 1341 n + 417`.

The body runs three times per step (forwards to count, backwards to step back, and
forwards again inside the uncount, which reverses a counter whose body is the
reversed body), every untagged state is classified twice, and a
step of the recursion through `eval` costs 1341 in bookkeeping. This is the first
cost theorem for loops in the nine-rule calculus. Its slope agrees with the
measurement `2965 s − 998` of `RevTCExec` for the doubling loop, whose body costs 506
per step: `3 × 506 + 2 × 53 + 1341 = 2965` (not checked here as a theorem about that
loop).

**One host step** (`gvBody_cost`). The body of the host costs a constant on each kind
of machine state, independent of the trees in it (`gvStepC`: 87 at the start, 156 to
662 when evaluating, 165 to 321 when returning). So a host run costs a fixed weight
`gvOmega` per machine state (`GvMW`), and the whole run costs that sum plus 891
(`gvHost_costW`).

**Against tree calculus** (`gvHost_cost`, `gvHost_cost_bounds`). Weight each rule of
`EvalC` (`GvEvalW`): leaf 1915, stem 1921, K 2191, S 7668, triage on a leaf 2911, on a
stem 3433, on a fork 5579 (S and triage on a fork include the returns to their
frames). If `p x` evaluates with total weight `w`, the host runs on `(p, x)` with
exactly `w + 2899` rule applications. So for a run of `k` tree calculus steps the
reversible run costs between `1915 k + 2899` and `7668 k + 2899`: the overhead of
reversibility, with the history kept, is a constant factor, between 1915 and 7668.

**The checker** (`gvCheck_cost`, `gvCheck_teleNil_cost`). The reversible checker
`gvCheck` costs two more. On `⊢ [] tele` in monoids, which tree calculus checks in
3,659 steps, the kernel runs the host's machine with weights (`gvMachW`, proved
sound in `gvMachW_sound`) and the reversible accepting run costs exactly 14,353,064
rule applications, about 3,923 per tree calculus step.

The constants were found by running the evaluator `rxRunC` on each kind of state and
are checked here by proof: each `RxEv` lemma is assembled from the compositional costs
of `RevTCExec` (`RxEv.seq`, `RxEv.on`, `RxEv.xchg`, ...). The `#eval` at the end
compares the formula with the evaluator on five small programs.

* `gvCls`, `gvCls_run`             the cost of classifying a state
* `gvCall`, `gvTop_cost`           a call through `eval` costs 213 plus the call; the
                                   helper costs 4
* `GvPath`, `GvPath.rev`, **`gvCnt_cost`**, **`gvRep_cost`**
                                   counting costs `B + C + gvCls z + 431 n + 136`,
                                   repeating `B + 479 n + 131`
* **`gvLoop_cost`**                **`RxEv (rtcLoop d A) x z (3B + 2C + gvCls x + gvCls z +
                                   1341 n + 417)`**
* `gvStepC`, **`gvBody_cost`**     one step of the host body, per kind of state
* `gvOmega`, `GvMW`, `gvMW_path`, **`gvHost_costW`**
                                   **`GvMW (rhStep (start p x)) (fin r H) w →
                                   RxEv rhTC (p, x) (r, H) (w + 891)`**
* `GvEvalW`, `GvEvalW.path`, **`gvHost_cost`**, **`gvHost_cost_bounds`**
                                   **`EvalC p x r k → ∃ H c, RxEv rhTC (p, x) (r, H) c ∧
                                   1915 k + 2899 ≤ c ∧ c ≤ 7668 k + 2899`**
* `gvHost_K_cost`, `gvHost_SKK_cost`   K costs 5090, `S K K` 16600
* `gvMachW`, `gvMachW_sound`       the weighted machine, executably
* **`gvCheck_cost`**, **`gvCheck_teleNil_cost`**   the reversible checker on every code,
                                   and on `teleNil` exactly

**Not proved here.**

* The cost model is `RevTCExec`'s: rule applications. The backward `push` compares a
  tree with the left part of the data, which takes time in its size; the history
  makes the data large. No bound on time is claimed.
* The weights are exact for this host and these derived programs; nothing is claimed
  to be optimal, and the factor 1915 to 7668 says only that this embedding costs a
  constant factor in rule applications.
* Fuel: `RxEv` hides the fuel (the depth of nested runs), which grows with the number
  of steps because the loop recurses through `eval`; it is not bounded here.
* The number 14,353,064 is for one input, computed by the kernel through `gvMachW`; the
  evaluator `rxRunC` was not run on the checker (only on the small programs of the
  `#eval`).

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.GatRev
import TreeCalculus.RevTCExec

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (Tagged startTag endTag tag Mid)

/-! ## Classifying a state -/

/-- The cost of `rtcCls` on a state, by its shape: 79 on `(△, q)` (the end tag of the
backward loop), 112 on `(△△, q)` (the end tag of the forward loop), 86 on other stems,
53 on forks, 24 on leaves and stems. -/
def gvCls : Tree → Nat
  | fork leaf _ => 79
  | fork (stem leaf) _ => 112
  | fork (stem _) _ => 86
  | fork (fork _ _) _ => 53
  | _ => 24

theorem gvSetEnd {t q : Tree} :
    RxEv rtcSetEnd (fork t (fork q (stem leaf))) (fork t (fork q leaf)) 29 :=
  (RxEv.on RxEv.id (RxEv.on RxEv.id RxEv.stemInv)).cast rfl

theorem gvCls_fork {d : Bool} {t q f : Tree} {k : Nat}
    (h : RxEv (rtcTri (rtcClsLeaf d) (rtcClsStem d) rtcId) (fork t (fork q (stem leaf)))
      (fork t (fork q f)) k) :
    RxEv (rtcCls d) (fork t q) (fork f (fork t q)) (k + 49) :=
  ((RxEv.push _).seq (RxEv.swap.seq ((RxEv.triF (RxEv.assoc.seq (h.seq RxEv.assocInv))).seq
    RxEv.swap))).cast (by omega)

theorem gvCls_stem {d : Bool} {u q f : Tree} {k : Nat}
    (h : RxEv (rtcTri (rtcClsStemLeaf d) rtcId rtcId) (fork u (fork q (stem leaf)))
      (fork u (fork q f)) k) :
    RxEv (rtcClsStem d) (fork (stem u) (fork q (stem leaf))) (fork (stem u) (fork q f)) (k + 32) :=
  (RxEv.unmk.seq (h.seq RxEv.mk)).cast (by omega)

/-- **Classifying costs `gvCls`**, on every state that has a classification. -/
theorem gvCls_run {d : Bool} {y f : Tree} (hf : rtcClsFlag d y = some f) :
    RxEv (rtcCls d) y (fork f y) (gvCls y) := by
  match y, d with
  | leaf, _ =>
    cases hf
    exact ((RxEv.push _).seq (RxEv.swap.seq ((RxEv.triL RxEv.id).seq RxEv.swap))).cast rfl
  | stem t, _ =>
    cases hf
    exact ((RxEv.push _).seq (RxEv.swap.seq ((RxEv.triS RxEv.id).seq RxEv.swap))).cast rfl
  | fork leaf q, true =>
    cases hf
    exact (gvCls_fork (d := true) (RxEv.triL gvSetEnd)).cast rfl
  | fork leaf q, false => cases hf
  | fork (stem leaf) q, false =>
    cases hf
    exact (gvCls_fork (d := false) (RxEv.triS (gvCls_stem (d := false) (RxEv.triL gvSetEnd)))).cast rfl
  | fork (stem leaf) q, true => cases hf
  | fork (stem (stem s)) q, _ =>
    cases hf
    exact (gvCls_fork (RxEv.triS (gvCls_stem (RxEv.triS RxEv.id)))).cast rfl
  | fork (stem (fork s s')) q, _ =>
    cases hf
    exact (gvCls_fork (RxEv.triS (gvCls_stem (RxEv.triF RxEv.id)))).cast rfl
  | fork (fork a b) q, _ =>
    cases hf
    exact (gvCls_fork (RxEv.triF RxEv.id)).cast rfl

/-! ## Calls and the helper -/

/-- **A call through `eval` costs the call plus 213.** -/
theorem gvCall {P y z : Tree} {k : Nat} (hP : ∃ q, P = fork leaf q)
    (h : RxEv P (fork (rtcHelpB P) y) (fork (rtcHelpB P) z) k) :
    RxEv rtcCall (fork (rtcHelpB P) y) (fork (rtcHelpB P) z) (k + 213) := by
  obtain ⟨q, rfl⟩ := hP
  have pre : RxEv rtcCallPre (fork (rtcHelpB (fork leaf q)) y)
      (fork (fork leaf q) (fork (rtcHelpB (fork leaf q)) y)) 83 :=
    ((RxEv.on RxEv.unmk RxEv.id).seq ((RxEv.eval (RxEv.push _)).seq RxEv.xchg)).cast rfl
  have post : RxEv rtcCallPost (fork (rtcRev (fork leaf q)) (fork (rtcHelpB (fork leaf q)) z))
      (fork (rtcHelpB (fork leaf q)) z) 127 :=
    (RxEv.xchg.seq ((RxEv.on RxEv.id (RxEv.on RxEv.unmk RxEv.id)).seq
      ((RxEv.eval (RxEv.pop _)).seq (RxEv.on RxEv.mk RxEv.id)))).cast rfl
  exact (pre.seq ((RxEv.eval h).seq post)).cast (by omega)

/-- Supplying the helper costs 4. -/
theorem gvTop_cost {P x y : Tree} {k : Nat}
    (h : RxEv P (fork (rtcHelpB P) x) (fork (rtcHelpB P) y) k) :
    RxEv (rtcTop P) x y (k + 4) :=
  ((RxEv.push _).seq (h.seq (RxEv.pop _))).cast (by omega)

/-! ## Paths of the body, with costs -/

/-- `GvPath A M x n z B C`: `A` runs from `x` through `n` states satisfying `M` to `z`
(`n + 1` runs); `B` is the sum of their costs and `C` the sum of `gvCls` over the `n`
intermediate states. -/
inductive GvPath (A : Tree) (M : Tree → Prop) : Tree → Nat → Tree → Nat → Nat → Prop where
  | one {x z : Tree} {k : Nat} : RxEv A x z k → GvPath A M x 0 z k 0
  | cons {x y z : Tree} {n k B C : Nat} : RxEv A x y k → M y → GvPath A M y n z B C →
      GvPath A M x (n + 1) z (k + B) (gvCls y + C)

namespace GvPath
variable {A : Tree} {M : Tree → Prop}

theorem cast {x z : Tree} {n B C B' C' : Nat} (h : GvPath A M x n z B C) (e₁ : B = B')
    (e₂ : C = C') : GvPath A M x n z B' C' := e₁ ▸ e₂ ▸ h

theorem snoc {x y z : Tree} {n B C k : Nat} (h : GvPath A M x n y B C) (hy : M y)
    (hr : RxEv A y z k) : GvPath A M x (n + 1) z (B + k) (C + gvCls y) := by
  induction h with
  | one h₁ => exact (GvPath.cons h₁ hy (.one hr)).cast rfl (by omega)
  | cons h₁ hm _ ih => exact (GvPath.cons h₁ hm (ih hy hr)).cast (by omega) (by omega)

/-- **Reversed, a path of `A` is a path of `rtcRev A` with the same costs.** -/
theorem rev {x z : Tree} {n B C : Nat} (h : GvPath A M x n z B C) :
    GvPath (rtcRev A) M z n x B C := by
  induction h with
  | one h₁ => exact .one h₁.rev
  | cons h₁ hm _ ih => exact (ih.snoc hm h₁.rev).cast (by omega) (by omega)

theorem mono {M' : Tree → Prop} {x z : Tree} {n B C : Nat} (h : GvPath A M x n z B C)
    (hM : ∀ u, M u → M' u) : GvPath A M' x n z B C := by
  induction h with
  | one h₁ => exact .one h₁
  | cons h₁ hm _ ih => exact .cons h₁ (hM _ hm) ih

end GvPath

/-! ## The loop -/

/-- **Counting costs `B + C + gvCls z + 431 n + 136`.** -/
theorem gvCnt_cost {d : Bool} {A x z : Tree} {n B C : Nat} (h : GvPath A (Mid d) x n z B C)
    (hz : Tagged (endTag d) z) :
    RxEv (rtcCnt d A) (fork (rtcHelpB (rtcCnt d A)) x)
      (fork (rtcHelpB (rtcCnt d A)) (fork (tag n) z)) (B + C + gvCls z + 431 * n + 136) := by
  induction h with
  | one hA =>
    have hc := gvCls_run ((rtcClsFlag_spec d _ leaf).mpr (.inl ⟨hz, rfl⟩))
    exact ((RxEv.on RxEv.id hA).seq ((RxEv.on RxEv.id hc).seq (RxEv.xchg.seq
      ((RxEv.triL RxEv.id).seq RxEv.xchg)))).cast (by omega)
  | cons hA hm _ ih =>
    have hc := gvCls_run ((rtcClsFlag_spec d _ (stem leaf)).mpr (.inr ⟨hm, rfl⟩))
    have mid := RxEv.unmk.seq ((RxEv.pop leaf).seq ((gvCall ⟨_, rfl⟩ (ih hz)).seq
      (RxEv.xchg.seq RxEv.mk)))
    exact ((RxEv.on RxEv.id hA).seq ((RxEv.on RxEv.id hc).seq (RxEv.xchg.seq
      ((RxEv.triS (b := rtcCntMid) mid).seq RxEv.xchg)))).cast (by omega)

/-- **Repeating costs `B + 479 n + 131`.** -/
theorem gvRep_cost {Bp z z' : Tree} {M : Tree → Prop} {n S C : Nat} (h : GvPath Bp M z n z' S C) :
    RxEv (rtcRep Bp) (fork (rtcHelpB (rtcRep Bp)) (fork (tag n) z))
      (fork (rtcHelpB (rtcRep Bp)) (fork (tag n) z')) (S + 479 * n + 131) := by
  induction h with
  | one hB =>
    exact (RxEv.xchg.seq ((RxEv.triL (RxEv.on RxEv.id (RxEv.on RxEv.id hB))).seq
      RxEv.xchg)).cast (by omega)
  | cons hB _ _ ih =>
    have step := RxEv.unmk.seq ((RxEv.on RxEv.id (RxEv.on RxEv.id hB)).seq (RxEv.xchg.seq
      ((gvCall ⟨_, rfl⟩ ih).seq (RxEv.xchg.seq RxEv.mk))))
    exact (RxEv.xchg.seq ((RxEv.triS (b := rtcRepStep Bp) step).seq RxEv.xchg)).cast (by omega)

/-- **The cost of a loop.** A run of the body from a start-tagged `x` through `n`
untagged states to an end-tagged `z`, of total cost `B`, makes the loop cost
`3B + 2C + gvCls x + gvCls z + 1341 n + 417`, where `C` sums `gvCls` over the untagged
states. -/
theorem gvLoop_cost {d : Bool} {A x z : Tree} {n B C : Nat} (hx : Tagged (startTag d) x)
    (h : GvPath A (Mid d) x n z B C) (hz : Tagged (endTag d) z) :
    RxEv (rtcLoop d A) x z (3 * B + 2 * C + gvCls x + gvCls z + 1341 * n + 417) := by
  have c1 := gvTop_cost (gvCnt_cost h hz)
  have c2 := gvTop_cost (gvRep_cost h.rev)
  have hx' : Tagged (endTag (!d)) x := by rw [RevCore.endTag_not]; exact hx
  have c3 := (gvTop_cost (gvCnt_cost (h.rev.mono fun _ hm => RevCore.mid_not.mpr hm) hx')).rev
  exact (c1.seq (c2.seq c3)).cast (by omega)

/-! ## One step of the host -/

/-- The cost of one step of the host body, by the kind of state. -/
def gvStepC : RhSt → Nat
  | .start _ _ => 87
  | .ev leaf _ _ _ => 156
  | .ev (stem _) _ _ _ => 158
  | .ev (fork leaf _) _ _ _ => 248
  | .ev (fork (stem _) _) _ _ _ => 451
  | .ev (fork (fork _ _) _) leaf _ _ => 488
  | .ev (fork (fork _ _) _) (stem _) _ _ => 662
  | .ev (fork (fork _ _) _) (fork _ _) _ _ => 625
  | .ret _ [] _ => 165
  | .ret _ (.f1 _ _ :: _) _ => 321
  | .ret _ (.f2 _ :: _) _ => 293
  | .ret _ (.f3 _ :: _) _ => 248
  | .fin _ _ => 0

set_option hygiene false in
/-- Assemble an `RxEv` goal from the compositional costs of `RevTCExec`, following
the program's structure; the cost is left to unification. -/
macro "gv_rx" : tactic => `(tactic| repeat' (first
  | exact RxEv.xchg | exact RxEv.copy | exact RxEv.assoc | exact RxEv.assocInv
  | exact RxEv.swap | exact RxEv.id | exact RxEv.stemP | exact RxEv.stemInv
  | exact RxEv.mk | exact RxEv.unmk | exact RxEv.push _ | exact RxEv.pop _
  | apply RxEv.on | apply RxEv.triL | apply RxEv.triS | apply RxEv.triF | apply RxEv.seq))

/-- **One step of the host costs `gvStepC`**, whatever the trees in the state. -/
theorem gvBody_cost (s : RhSt) (hs : ∀ r H, s ≠ .fin r H) :
    RxEv rhBody (rhEnc s) (rhEnc (rhStep s)) (gvStepC s) := by
  rcases s with ⟨p, x⟩ | ⟨a, b, K, H⟩ | ⟨v, K, H⟩ | ⟨r, H⟩
  · apply RxEv.cast
    · simp only [rhBody, rhEnc, rhStep, rhStart]; gv_rx
    · rfl
  · rcases a with _ | u | ⟨_ | x | ⟨w, x⟩, y⟩
    · apply RxEv.cast
      · simp only [rhBody, rhEnc, rhStep, rhEv, rhEL]; gv_rx
      · rfl
    · apply RxEv.cast
      · simp only [rhBody, rhEnc, rhStep, rhEv, rhES]; gv_rx
      · rfl
    · apply RxEv.cast
      · simp only [rhBody, rhEnc, rhStep, rhEv, rhEF, rhEK]; gv_rx
      · rfl
    · apply RxEv.cast
      · simp only [rhBody, rhEnc, rhStep, rhEv, rhEF, rhESS]; gv_rx
      · rfl
    · rcases b with _ | u | ⟨u, v⟩
      · apply RxEv.cast
        · simp only [rhBody, rhEnc, rhStep, rhEv, rhEF, rhET, rhETL]; gv_rx
        · rfl
      · apply RxEv.cast
        · simp only [rhBody, rhEnc, rhStep, rhEv, rhEF, rhET, rhETS]; gv_rx
        · rfl
      · apply RxEv.cast
        · simp only [rhBody, rhEnc, rhStep, rhEv, rhEF, rhET, rhETF]; gv_rx
        · rfl
  · rcases K with _ | ⟨f | f | f, K⟩
    · apply RxEv.cast
      · simp only [rhBody, rhEnc, rhStep, rhK, rhRet, rhRN]; gv_rx
      · rfl
    · apply RxEv.cast
      · simp only [rhBody, rhEnc, rhStep, rhK, rhRet, rhRF, rhRF1]; gv_rx
      · rfl
    · apply RxEv.cast
      · simp only [rhBody, rhEnc, rhStep, rhK, rhRet, rhRF, rhRF2]; gv_rx
      · rfl
    · apply RxEv.cast
      · simp only [rhBody, rhEnc, rhStep, rhK, rhRet, rhR3]; gv_rx
      · rfl
  · exact absurd rfl (hs r H)

/-- Leaving the loop costs 19. -/
theorem gvPost (r H : Tree) : RxEv rhPost (rhEnc (.fin r H)) (fork r H) 19 :=
  ((RxEv.pop _).seq (RxEv.on (RxEv.stemInv.seq (RxEv.pop _)) RxEv.id)).cast rfl

/-! ## The host, state by state -/

/-- The weight of a machine state: three body runs, two classifications of the state,
and one step of loop bookkeeping. -/
def gvOmega (s : RhSt) : Nat := 3 * gvStepC s + 2 * gvCls (rhEnc s) + 1341

/-- `GvMW s t w`: the machine goes from `s` to `t` through live states whose weights
add up to `w` (`t` itself not counted). -/
inductive GvMW : RhSt → RhSt → Nat → Prop where
  | refl (s : RhSt) : GvMW s s 0
  | step {s t : RhSt} {w : Nat} : s.Live → GvMW (rhStep s) t w → GvMW s t (gvOmega s + w)

namespace GvMW

theorem cast {s t : RhSt} {w w' : Nat} (h : GvMW s t w) (e : w = w') : GvMW s t w' := e ▸ h

theorem trans {s t u : RhSt} {w w' : Nat} (h : GvMW s t w) (h' : GvMW t u w') :
    GvMW s u (w + w') := by
  induction h with
  | refl => exact h'.cast (by omega)
  | step hs _ ih => exact (GvMW.step hs (ih h')).cast (by omega)

theorem oneW {s : RhSt} {c : Nat} (hs : s.Live) (e : gvOmega s = c) : GvMW s (rhStep s) c :=
  (GvMW.step hs (.refl _)).cast (by omega)

theorem from_fin {r H r' H' : Tree} {w : Nat} (h : GvMW (.fin r' H') (.fin r H) w) :
    r' = r ∧ H' = H ∧ w = 0 := by
  cases h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step hs _ => exact absurd hs id

theorem not_start {p x r H : Tree} {w : Nat} (h : GvMW (.start p x) (.fin r H) w) : False := by
  cases h with
  | step hs _ => exact absurd hs id

end GvMW

/-- A weighted machine run from a live state to the end is a costed path of the body. -/
theorem gvMW_path {s t : RhSt} {w : Nat} (h : GvMW s t w) : ∀ r H, t = .fin r H → s.Live →
    ∃ n B C, GvPath rhBody (Mid false) (rhEnc s) n (rhEnc (.fin r H)) B C ∧
      w = 3 * B + 2 * C + 2 * gvCls (rhEnc s) + 1341 * n + 1341 := by
  induction h with
  | refl s =>
    intro r H e hs
    subst e
    exact absurd hs id
  | @step s t w hs hrest ih =>
    intro r H e _
    subst e
    have hb := gvBody_cost s (rhLive_not_fin hs)
    rcases hst : rhStep s with ⟨p, x⟩ | ⟨a, b, K, H'⟩ | ⟨v, K, H'⟩ | ⟨r', H'⟩
    · rw [hst] at hrest
      exact hrest.not_start.elim
    · have hl : (rhStep s).Live := by rw [hst]; trivial
      obtain ⟨n, B, C, hp, hw⟩ := ih r H rfl hl
      refine ⟨n + 1, gvStepC s + B, gvCls (rhEnc (rhStep s)) + C, .cons hb (rhLive_mid hl) hp, ?_⟩
      simp only [gvOmega]
      omega
    · have hl : (rhStep s).Live := by rw [hst]; trivial
      obtain ⟨n, B, C, hp, hw⟩ := ih r H rfl hl
      refine ⟨n + 1, gvStepC s + B, gvCls (rhEnc (rhStep s)) + C, .cons hb (rhLive_mid hl) hp, ?_⟩
      simp only [gvOmega]
      omega
    · rw [hst] at hrest
      obtain ⟨rfl, rfl, rfl⟩ := hrest.from_fin
      rw [hst] at hb
      refine ⟨0, gvStepC s, 0, .one hb, ?_⟩
      simp only [gvOmega]
      omega

/-- **The host's cost, state by state.** If the machine started on `p x` reaches the
end `(r, H)` through live states of total weight `w`, the host maps `(p, x)` to
`(r, H)` with exactly `w + 891` rule applications. -/
theorem gvHost_costW {p x r H : Tree} {w : Nat} (h : GvMW (rhStep (.start p x)) (.fin r H) w) :
    RxEv rhTC (fork p x) (fork r H) (w + 891) := by
  have hl : (rhStep (.start p x)).Live := trivial
  obtain ⟨n, B, C, hp, hw⟩ := gvMW_path h r H rfl hl
  have hp' := GvPath.cons (gvBody_cost (.start p x) (by simp)) (rhLive_mid hl) hp
  have hlp := gvLoop_cost (d := false) (show Tagged (startTag false) (rhEnc (.start p x)) from rfl)
    hp' (show Tagged (endTag false) (rhEnc (.fin r H)) from rfl)
  have e₁ : gvStepC (.start p x) = 87 := rfl
  have e₂ : gvCls (rhEnc (.start p x)) = 79 := rfl
  have e₃ : gvCls (rhEnc (.fin r H)) = 112 := rfl
  exact ((RxEv.push leaf).seq (hlp.seq (gvPost r H))).cast (by omega)

/-! ## Against tree calculus -/

/-- `EvalC` with a weight per rule: what the rule costs the host. -/
inductive GvEvalW : Tree → Tree → Tree → Nat → Nat → Prop where
  | leaf (z) : GvEvalW leaf z (stem z) 1 1915
  | stem (u z) : GvEvalW (stem u) z (fork u z) 1 1921
  | k (y z) : GvEvalW (fork leaf y) z y 1 2191
  | s {x y z xz yz r k₁ k₂ k₃ w₁ w₂ w₃} : GvEvalW x z xz k₁ w₁ → GvEvalW y z yz k₂ w₂ →
      GvEvalW xz yz r k₃ w₃ →
      GvEvalW (fork (stem x) y) z r (k₁ + k₂ + k₃ + 1) (w₁ + w₂ + w₃ + 7668)
  | tleaf (a b c) : GvEvalW (fork (fork a b) c) leaf a 1 2911
  | tstem {a b c u r k w} : GvEvalW b u r k w →
      GvEvalW (fork (fork a b) c) (stem u) r (k + 1) (w + 3433)
  | tfork {a b c u v cu r k₁ k₂ w₁ w₂} : GvEvalW c u cu k₁ w₁ → GvEvalW cu v r k₂ w₂ →
      GvEvalW (fork (fork a b) c) (fork u v) r (k₁ + k₂ + 1) (w₁ + w₂ + 5579)

namespace GvEvalW

theorem evalC {a b r : Tree} {k w : Nat} (h : GvEvalW a b r k w) : EvalC a b r k := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih₁ ih₂ ih₃ => exact .s ih₁ ih₂ ih₃
  | tleaf a b c => exact .tleaf a b c
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih₁ ih₂ => exact .tfork ih₁ ih₂

/-- Each rule weighs between 1915 and 7668. -/
theorem bounds {a b r : Tree} {k w : Nat} (h : GvEvalW a b r k w) :
    1915 * k ≤ w ∧ w ≤ 7668 * k := by
  induction h with
  | leaf => omega
  | stem => omega
  | k => omega
  | s _ _ _ ih₁ ih₂ ih₃ => omega
  | tleaf => omega
  | tstem _ ih => omega
  | tfork _ _ ih₁ ih₂ => omega

/-- **The machine's weighted path for a weighted evaluation.** -/
theorem path {a b r : Tree} {k w : Nat} (h : GvEvalW a b r k w) :
    ∀ K H, ∃ hs, RhEval a b r hs ∧ GvMW (.ev a b K H) (.ret r K (rhPush hs H)) w := by
  induction h with
  | leaf z => intro K H; exact ⟨_, .leaf z, GvMW.oneW trivial rfl⟩
  | stem u z => intro K H; exact ⟨_, .stem u z, GvMW.oneW trivial rfl⟩
  | k y z => intro K H; exact ⟨_, .k y z, GvMW.oneW trivial rfl⟩
  | tleaf a b c => intro K H; exact ⟨_, .tleaf a b c, GvMW.oneW trivial rfl⟩
  | @s x y z xz yz r k₁ k₂ k₃ w₁ w₂ w₃ _ _ _ ih₁ ih₂ ih₃ =>
    intro K H
    obtain ⟨h₁, e₁, p₁⟩ := ih₁ (.f1 y z :: K) (fork rhRecS H)
    obtain ⟨h₂, e₂, p₂⟩ := ih₂ (.f2 xz :: K) (fork rhRecF1 (rhPush h₁ (fork rhRecS H)))
    obtain ⟨h₃, e₃, p₃⟩ := ih₃ K (fork rhRecF2 (rhPush h₂ (fork rhRecF1 (rhPush h₁ (fork rhRecS H)))))
    refine ⟨_, .s e₁ e₂ e₃, ?_⟩
    have e : rhPush (h₃ ++ rhRecF2 :: h₂ ++ rhRecF1 :: h₁ ++ [rhRecS]) H =
        rhPush h₃ (fork rhRecF2 (rhPush h₂ (fork rhRecF1 (rhPush h₁ (fork rhRecS H))))) := by
      simp [rhPush_append, rhPush]
    rw [e]
    exact ((GvMW.oneW (s := .ev (fork (Tree.stem x) y) z K H) (c := 2800) trivial rfl).trans
      (p₁.trans ((GvMW.oneW (s := .ret xz (.f1 y z :: K) _) (c := 2476) trivial rfl).trans
      (p₂.trans ((GvMW.oneW (s := .ret yz (.f2 xz :: K) _) (c := 2392) trivial rfl).trans
      p₃))))).cast (by omega)
  | @tstem a b c u r k w _ ih =>
    intro K H
    obtain ⟨h₁, e₁, p₁⟩ := ih K (fork (rhRecTS a c) H)
    refine ⟨_, .tstem e₁, ?_⟩
    have e : rhPush (h₁ ++ [rhRecTS a c]) H = rhPush h₁ (fork (rhRecTS a c) H) := by
      simp [rhPush_append, rhPush]
    rw [e]
    exact ((GvMW.oneW (s := .ev (fork (fork a b) c) (Tree.stem u) K H) (c := 3433) trivial rfl).trans
      p₁).cast (by omega)
  | @tfork a b c u v cu r k₁ k₂ w₁ w₂ _ _ ih₁ ih₂ =>
    intro K H
    obtain ⟨h₁, e₁, p₁⟩ := ih₁ (.f3 v :: K) (fork (rhRecTF a b) H)
    obtain ⟨h₂, e₂, p₂⟩ := ih₂ K (fork rhRecF3 (rhPush h₁ (fork (rhRecTF a b) H)))
    refine ⟨_, .tfork e₁ e₂, ?_⟩
    have e : rhPush (h₂ ++ rhRecF3 :: h₁ ++ [rhRecTF a b]) H =
        rhPush h₂ (fork rhRecF3 (rhPush h₁ (fork (rhRecTF a b) H))) := by
      simp [rhPush_append, rhPush]
    rw [e]
    exact ((GvMW.oneW (s := .ev (fork (fork a b) c) (fork u v) K H) (c := 3322) trivial rfl).trans
      (p₁.trans ((GvMW.oneW (s := .ret cu (.f3 v :: K) _) (c := 2257) trivial rfl).trans
      p₂))).cast (by omega)

end GvEvalW

/-- Every evaluation has a weight. -/
theorem gvEvalW_of {a b r : Tree} {k : Nat} (h : EvalC a b r k) : ∃ w, GvEvalW a b r k w := by
  induction h with
  | leaf z => exact ⟨_, .leaf z⟩
  | stem u z => exact ⟨_, .stem u z⟩
  | k y z => exact ⟨_, .k y z⟩
  | s _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, h₁⟩ := ih₁; obtain ⟨_, h₂⟩ := ih₂; obtain ⟨_, h₃⟩ := ih₃
    exact ⟨_, .s h₁ h₂ h₃⟩
  | tleaf a b c => exact ⟨_, .tleaf a b c⟩
  | tstem _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .tstem h⟩
  | tfork _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁; obtain ⟨_, h₂⟩ := ih₂
    exact ⟨_, .tfork h₁ h₂⟩

/-- **The host's cost, exactly.** If `p x` evaluates with weight `w`, the host maps
`(p, x)` to the result and the history with exactly `w + 2899` rule applications. -/
theorem gvHost_cost {p x r : Tree} {k w : Nat} (h : GvEvalW p x r k w) :
    ∃ hs, RhEval p x r hs ∧ RxEv rhTC (fork p x) (fork r (rhHist hs)) (w + 2899) := by
  obtain ⟨hs, e, hp⟩ := h.path [] (fork leaf leaf)
  refine ⟨hs, e, ?_⟩
  have h₂ : GvMW (rhStep (.start p x)) (.fin r (rhHist hs)) (w + 2008) :=
    hp.trans (GvMW.oneW (s := .ret r [] (rhPush hs (fork leaf leaf))) trivial rfl)
  exact (gvHost_costW h₂).cast (by omega)

/-- **Reversibility costs a constant factor.** A tree calculus run of `k` steps is run
by the host with between `1915 k + 2899` and `7668 k + 2899` rule applications. -/
theorem gvHost_cost_bounds {p x r : Tree} {k : Nat} (h : EvalC p x r k) :
    ∃ H c, RxEv rhTC (fork p x) (fork r H) c ∧ 1915 * k + 2899 ≤ c ∧ c ≤ 7668 * k + 2899 := by
  obtain ⟨w, hw⟩ := gvEvalW_of h
  obtain ⟨hs, -, hc⟩ := gvHost_cost hw
  have := hw.bounds
  exact ⟨_, _, hc, by omega, by omega⟩

/-- K costs 5090. -/
theorem gvHost_K_cost (y z : Tree) : RxEv rhTC (fork (fork leaf y) z) (fork y (rhHist [rhRecK z])) 5090 := by
  obtain ⟨hs, e, hc⟩ := gvHost_cost (.k y z)
  cases (RhEval.det e (.k y z)).2
  exact hc

/-- `S K K` costs 16600: S, two stems and K. -/
theorem gvHost_SKK_cost (z : Tree) :
    ∃ H, RxEv rhTC (fork rhSKK z) (fork z H) 16600 := by
  obtain ⟨hs, -, hc⟩ := gvHost_cost (.s (.stem leaf z) (.stem leaf z) (.k z (fork leaf z)))
  exact ⟨_, hc⟩

/-! ## The weighted machine, executably -/

/-- Run the host's machine with fuel, adding up the weights of the live states. -/
def gvMachW : Nat → RhSt → Nat → Option (Tree × Tree × Nat)
  | _, .fin r H, w => some (r, H, w)
  | _, .start _ _, _ => none
  | 0, .ev .., _ => none
  | 0, .ret .., _ => none
  | n + 1, .ev a b K H, w => gvMachW n (rhStep (.ev a b K H)) (w + gvOmega (.ev a b K H))
  | n + 1, .ret v K H, w => gvMachW n (rhStep (.ret v K H)) (w + gvOmega (.ret v K H))

theorem gvMachW_sound : ∀ (n : Nat) (s : RhSt) (w₀ : Nat) {r H : Tree} {w : Nat},
    gvMachW n s w₀ = some (r, H, w) → ∃ w', GvMW s (.fin r H) w' ∧ w = w₀ + w'
  | _, .fin r' H', w₀, r, H, w, h => by
    simp only [gvMachW, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨0, .refl _, rfl⟩
  | _, .start _ _, _, _, _, _, h => by simp [gvMachW] at h
  | 0, .ev .., _, _, _, _, h => by simp [gvMachW] at h
  | 0, .ret .., _, _, _, _, h => by simp [gvMachW] at h
  | n + 1, .ev a b K H₀, w₀, r, H, w, h => by
    have h' : gvMachW n (rhStep (.ev a b K H₀)) (w₀ + gvOmega (.ev a b K H₀)) = some (r, H, w) := h
    obtain ⟨w', hp, rfl⟩ := gvMachW_sound n _ _ h'
    exact ⟨_, .step trivial hp, by omega⟩
  | n + 1, .ret v K H₀, w₀, r, H, w, h => by
    have h' : gvMachW n (rhStep (.ret v K H₀)) (w₀ + gvOmega (.ret v K H₀)) = some (r, H, w) := h
    obtain ⟨w', hp, rfl⟩ := gvMachW_sound n _ _ h'
    exact ⟨_, .step trivial hp, by omega⟩

/-- **A run of the weighted machine gives the host's exact cost.** -/
theorem gvMachW_host {n : Nat} {p x r H : Tree} {w : Nat}
    (h : gvMachW n (rhStep (.start p x)) 0 = some (r, H, w)) :
    RxEv rhTC (fork p x) (fork r H) (w + 891) := by
  obtain ⟨w', hp, rfl⟩ := gvMachW_sound n _ 0 h
  exact (gvHost_costW hp).cast (by omega)

end RevTC

/-! ## The reversible checker -/

namespace Gat
open RevTC
open Examples

/-- **The reversible checker's cost on every code.** With `k` the tree calculus cost of
the check, the reversible run (which returns the verdict and the history) costs between
`1915 k + 2901` and `7668 k + 2901` rule applications. -/
theorem gvCheck_cost (P : Pres) (J : Judgement) (d : Deriv) :
    ∃ k c H, Tree.EvalC gxCheckT (gtEnc P J d) (gtBool (check P J d)) k ∧
      RxEv gvCheck (gtEnc P J d) (Tree.fork (gtBool (check P J d)) H) c ∧
      1915 * k + 2901 ≤ c ∧ c ≤ 7668 * k + 2901 := by
  obtain ⟨k, hk⟩ := (gxCheckT_total P J d).cost
  obtain ⟨H, c, hc, h₁, h₂⟩ := gvHost_cost_bounds hk
  exact ⟨k, c + 2, H, hk, ((RxEv.push _).seq hc).cast (by omega), by omega, by omega⟩

/-- The kernel runs the weighted machine on the checker and `⊢ [] tele`. -/
theorem gvRun_teleNil :
    (gvMachW 10000 (rhStep (.start gxCheckT (gtEnc Mon.pres (.tele [] []) .teleNil))) 0).map
      (fun t => (t.1, t.2.2)) = some (Tree.tt, 14352171) := by
  decide +kernel

/-- **The reversible checker accepts `⊢ [] tele` with exactly 14,353,064 rule
applications** (tree calculus: 3,659 steps). -/
theorem gvCheck_teleNil_cost :
    ∃ H, RxEv gvCheck (gtEnc Mon.pres (.tele [] []) .teleNil) (Tree.fork Tree.tt H) 14353064 := by
  have h := gvRun_teleNil
  cases hm : gvMachW 10000 (rhStep (.start gxCheckT (gtEnc Mon.pres (.tele [] []) .teleNil))) 0 with
  | none => rw [hm] at h; cases h
  | some t =>
    obtain ⟨r, H, w⟩ := t
    rw [hm] at h
    simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨H, ((RxEv.push _).seq (gvMachW_host hm)).cast rfl⟩

end Gat

/-! ## The formula against the evaluator

The evaluator `rxRunC` of `RevTCExec` on five small programs, next to the formula
`w + 2899` (K: `2191`; `not ff`: `2911`; `not tt`: `3433 + 2191`; triage on a fork:
`5579 + 1915 + 1921`; `S K K`: `7668 + 2 × 1921 + 2191`). -/

namespace RevTC
open Tree

#eval IO.println s!"{[rxCost 3000 rhTC (fork (fork leaf leaf) leaf),
  rxCost 3000 rhTC (fork notT ff), rxCost 3000 rhTC (fork notT tt),
  rxCost 3000 rhTC (fork (fork (fork leaf leaf) leaf) (fork leaf leaf)),
  rxCost 3000 rhTC (fork rhSKK leaf)]} vs {[2191 + 2899, 2911 + 2899, 3433 + 2191 + 2899,
  5579 + 1915 + 1921 + 2899, 7668 + 2 * 1921 + 2191 + 2899]}"

#eval IO.println s!"teleNil: {(gvMachW 10000 (rhStep (.start Gat.gxCheckT
  (Gat.gtEnc Gat.Examples.Mon.pres (.tele [] []) .teleNil))) 0).map (fun t => (t.1 == Tree.tt, t.2.2 + 893))}"

end RevTC
end TreeCalculus

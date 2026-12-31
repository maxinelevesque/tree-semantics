/-
# One fixed runtime-k query loop and preparation driver, with exact counts

Source draft (Item06 lane 3, 16 November 2026). NOT YET COMPILED.

The accepted amortization module repeats a query with a host-generated family
`irpRepeatQuery k q`: a different tree for every `k`. Here the repetition count
is DATA. One fixed tree `irnLoop q`, built with the accepted explicit fixed
point `fxFix` and bracket abstraction, receives `fork k s`, triages the actual
tree `k`, and on each stem invokes the actual query `q` on state `s`, builds one
result node and recurses through its own fixed point. `irnDriver prep q`
first runs an actual preparation tree on `fork s0 rcv`, then runs the loop on
the state that preparation RETURNED, all within one `EvalC` derivation.

Every rule is counted: triage dispatch, closure construction for the step,
fixed-point unfolding, projections, result-node construction and the routing
of the driver. The counts are exact (`EvalC` is deterministic), for every raw
tree `k`, not only numerals:

* `irnLoopC`: `irnLoopCost E k` with 134 at a leaf, `E + 268` per stem and 136
  at a fork, whose output records the malformed tail as `stem leaf`.
* `irnOutC`: the preinstalled baseline wrapper, `+23`, also returns its state.
* `irnDriverC`: preparation count `P` plus the loop plus `53`.
* `irnLoopCost_num`: `134 + k * (E + 268)` on `num k`.
* `irnBreakEven`: the exact whole-run comparison of the paid driver against
  the preinstalled wrapper, an equivalence, not a subtraction of upper bounds.

Not proved here. The query is assumed to return on the state it is given; the
loop does not test that state. No physical time, allocation or peak-space
claim. The per-iteration dispatch (268) is much larger than the host-unrolled
family's 17; that is the honest price of a fixed loop in this compiler.
-/
import TreeCalculus.IntRecPushAmortized

namespace TreeCalculus
open Tree Expr

/-! ## Exact cost of the accepted explicit fixed point -/

/-- Running `fxFix (λself. λx. B)` on `v` costs the body's count plus a static
overhead determined by `B`: abstraction of `B`, unfolding `ω ω`, entry. -/
theorem irnFixC {B : Expr (Option (Option Empty))} {v r : Tree} {n : Nat}
    (h : EvC (ext (ext ρ0 (fxFix (lam ρ0 (Expr.abs B)))) v) B r n) :
    EvalC (fxFix (lam ρ0 (Expr.abs B))) v r
      (n + overhead B + gcAbsCost B + overhead (Expr.abs B) + 41) := by
  have hF : EvalC (lam ρ0 (Expr.abs B)) (fxFix (lam ρ0 (Expr.abs B)))
      (lam (ext ρ0 (fxFix (lam ρ0 (Expr.abs B)))) B) (gcAbsCost B + overhead (Expr.abs B)) :=
    lam_cost (gcAbs_cost (ext ρ0 (fxFix (lam ρ0 (Expr.abs B)))) B)
  have hω : EvalC (fxOmega (lam ρ0 (Expr.abs B))) (fxOmega (lam ρ0 (Expr.abs B)))
      (lam (ext ρ0 (fxFix (lam ρ0 (Expr.abs B)))) B)
      (gcAbsCost B + overhead (Expr.abs B) + 33) :=
    (lam_cost (EvC.app (EvC.const _)
      (gcAbs_cost (ext ρ0 (fxOmega (lam ρ0 (Expr.abs B)))) fxInner) hF)).cast
      (by simp only [gcAbsCost, overhead, Expr.abs, fxInner] <;> omega)
  have hb : EvalC (lam (ext ρ0 (fxFix (lam ρ0 (Expr.abs B)))) B) v r (n + overhead B) :=
    lam_cost h
  have he : EvC (ext (ext ρ0 (fxOmega (lam ρ0 (Expr.abs B)))) v) fxInner r
      (0 + 0 + (gcAbsCost B + overhead (Expr.abs B) + 33) + 0 + (n + overhead B)) :=
    EvC.app (EvC.app (EvC.var (some none)) (EvC.var (some none)) hω) (EvC.var none) hb
  exact (lam_cost he).cast (by simp only [overhead, fxInner] <;> omega)

/-! ## The fixed loop -/

/-- Leaf count: stop with the empty observation list. -/
def irnStop : Tree := .fork .leaf .leaf
/-- Fork count (not a numeral): stop with the visible marker `stem leaf`. -/
def irnBad : Tree := .fork .leaf (.fork .leaf (.fork .leaf (.stem .leaf)))

/-- Stem count `k'` (variable `some none`) on `p = fork self s` (variable
`none`): query the actual state, then recur on `fork k' s` through `self`. -/
def irnStepBody (q : Tree) : Expr (Option (Option Empty)) :=
  r15CodeForkE (.app (.const q) (.app (.const sndT) (.var none)))
    (.app (.app (.const fstT) (.var none))
      (r15CodeForkE (.var (some none)) (.app (.const sndT) (.var none))))

def irnStep (q : Tree) : Tree := lam ρ0 (Expr.abs (irnStepBody q))
def irnTri (q : Tree) : Tree := .fork (.fork irnStop (irnStep q)) irnBad

/-- `self` is `some none`; the input `fork k s` is `none`. The triage of the
actual count tree selects a branch, which is applied to `fork self s`. -/
def irnLoopBody (q : Tree) : Expr (Option (Option Empty)) :=
  .app (.app (.const (irnTri q)) (.app (.const fstT) (.var none)))
    (r15CodeForkE (.var (some none)) (.app (.const sndT) (.var none)))

/-- ONE tree for every count: the count is read from the input at runtime. -/
def irnLoop (q : Tree) : Tree := fxFix (lam ρ0 (Expr.abs (irnLoopBody q)))

theorem irnLoopBody_overhead (q : Tree) : overhead (irnLoopBody q) = 19 := by
  first | rfl | (simp [irnLoopBody, r15CodeForkE, overhead, gcAbsCost, Expr.abs]; done)
theorem irnLoopBody_absCost (q : Tree) : gcAbsCost (irnLoopBody q) = 19 := by
  first | rfl | (simp [irnLoopBody, r15CodeForkE, overhead, gcAbsCost, Expr.abs]; done)
theorem irnLoopBody_absOverhead (q : Tree) : overhead (Expr.abs (irnLoopBody q)) = 42 := by
  first | rfl | (simp [irnLoopBody, r15CodeForkE, overhead, gcAbsCost, Expr.abs]; done)
theorem irnStepBody_overhead (q : Tree) : overhead (irnStepBody q) = 28 := by
  first | rfl | (simp [irnStepBody, r15CodeForkE, overhead, gcAbsCost, Expr.abs]; done)
theorem irnStepBody_absCost (q : Tree) : gcAbsCost (irnStepBody q) = 28 := by
  first | rfl | (simp [irnStepBody, r15CodeForkE, overhead, gcAbsCost, Expr.abs]; done)
theorem irnStepBody_absOverhead (q : Tree) : overhead (Expr.abs (irnStepBody q)) = 60 := by
  first | rfl | (simp [irnStepBody, r15CodeForkE, overhead, gcAbsCost, Expr.abs]; done)

/-- Output for an arbitrary raw count tree: one copy of the observation per
stem; a numeral ends in `leaf`, any other tree ends in `stem leaf`. -/
def irnObs (r : Tree) : Tree → Tree
  | .leaf => .leaf
  | .stem k => .fork r (irnObs r k)
  | .fork _ _ => .stem .leaf

/-- Exact rule count for an arbitrary raw count tree and query count `E`. -/
def irnLoopCost (E : Nat) : Tree → Nat
  | .leaf => 134
  | .stem k => irnLoopCost E k + E + 268
  | .fork _ _ => 136

/-- A leaf count stops after the dispatch, whatever the state; no query runs. -/
theorem irnLoopC_leaf (q s : Tree) : EvalC (irnLoop q) (.fork .leaf s) .leaf 134 := by
  have c1 := irnLoopBody_overhead q
  have c2 := irnLoopBody_absCost q
  have c3 := irnLoopBody_absOverhead q
  have hb : EvC (ext (ext ρ0 (irnLoop q)) (.fork .leaf s)) (irnLoopBody q) .leaf _ :=
    EvC.app
      (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
        (EvalC.tleaf _ _ _))
      (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
      (EvalC.k _ _)
  exact (irnFixC (B := irnLoopBody q) hb).cast (by omega)

/-- A fork count is not a numeral: stop with the marker, whatever the state. -/
theorem irnLoopC_fork (q u v s : Tree) :
    EvalC (irnLoop q) (.fork (.fork u v) s) (.stem .leaf) 136 := by
  have c1 := irnLoopBody_overhead q
  have c2 := irnLoopBody_absCost q
  have c3 := irnLoopBody_absOverhead q
  have hb : EvC (ext (ext ρ0 (irnLoop q)) (.fork (.fork u v) s)) (irnLoopBody q)
      (.stem .leaf) _ :=
    EvC.app
      (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
        (EvalC.tfork (EvalC.k _ _) (EvalC.k _ _)))
      (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
      (EvalC.k _ _)
  exact (irnFixC (B := irnLoopBody q) hb).cast (by omega)

/-- **Exact runtime loop.** For EVERY raw count tree `k`, the one fixed loop
returns the observation list in exactly `irnLoopCost E k` rules, including the
dispatch, fixed point, projections and result construction. -/
theorem irnLoopC {q s r : Tree} {E : Nat} (h : EvalC q s r E) (k : Tree) :
    EvalC (irnLoop q) (.fork k s) (irnObs r k) (irnLoopCost E k) := by
  have c1 := irnLoopBody_overhead q
  have c2 := irnLoopBody_absCost q
  have c3 := irnLoopBody_absOverhead q
  have c4 := irnStepBody_overhead q
  have c5 := irnStepBody_absCost q
  have c6 := irnStepBody_absOverhead q
  induction k with
  | leaf => exact irnLoopC_leaf q s
  | stem k ih =>
      have hs : EvC (ext (ext ρ0 k) (.fork (irnLoop q) s)) (irnStepBody q)
          (.fork r (irnObs r k)) _ :=
        irpForkEC
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) h)
          (EvC.app (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
            ih)
      have hb : EvC (ext (ext ρ0 (irnLoop q)) (.fork (.stem k) s)) (irnLoopBody q)
          (.fork r (irnObs r k)) _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tstem (lam_cost (gcAbs_cost (ext ρ0 k) (irnStepBody q)))))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (lam_cost hs)
      exact (irnFixC (B := irnLoopBody q) hb).cast (by simp only [irnLoopCost] <;> omega)
  | fork u v _ _ => exact irnLoopC_fork q u v s

theorem irnLoopCost_num (E k : Nat) : irnLoopCost E (num k) = 134 + k * (E + 268) := by
  induction k with
  | zero => simp [num, irnLoopCost]
  | succ k ih =>
      simp only [num, irnLoopCost, ih, Nat.add_mul, Nat.one_mul] <;> omega

/-! ## Baseline wrapper and paid driver -/

/-- Preinstalled baseline: on `fork k s` return `fork s (loop k s)`. -/
def irnOutBody (q : Tree) : Expr (Option Empty) :=
  r15CodeForkE (.app (.const sndT) (.var none)) (.app (.const (irnLoop q)) (.var none))
def irnOut (q : Tree) : Tree := lam ρ0 (irnOutBody q)

theorem irnOutC {q s r : Tree} {E : Nat} (h : EvalC q s r E) (k : Tree) :
    EvalC (irnOut q) (.fork k s) (.fork s (irnObs r k)) (irnLoopCost E k + 23) := by
  have hb : EvC (ext ρ0 (.fork k s)) (irnOutBody q) (.fork s (irnObs r k)) _ :=
    irpForkEC (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _))
      (EvC.app (EvC.const _) (EvC.var none) (irnLoopC h k))
  exact (lam_cost hb).cast (by simp only [irnOutBody, r15CodeForkE, overhead] <;> omega)

/-- Paid driver: on `fork k (fork s0 rcv)` run the actual preparation on
`fork s0 rcv` ONCE, then the same loop on the returned state. -/
def irnDriverBody (prep q : Tree) : Expr (Option Empty) :=
  .app (.const (irnOut q))
    (r15CodeForkE (.app (.const fstT) (.var none))
      (.app (.const prep) (.app (.const sndT) (.var none))))
def irnDriver (prep q : Tree) : Tree := lam ρ0 (irnDriverBody prep q)

/-- **Reusable runtime fold/cost contract.** Any preparation tree with an exact
count, followed by any query with an exact count on the RETURNED state, gives
one execution with exact total `P + irnLoopCost E k + 53`. -/
theorem irnDriverC {prep q s0 rcv s' r : Tree} {P E : Nat}
    (hp : EvalC prep (.fork s0 rcv) s' P) (hq : EvalC q s' r E) (k : Tree) :
    EvalC (irnDriver prep q) (.fork k (.fork s0 rcv)) (.fork s' (irnObs r k))
      (P + irnLoopCost E k + 53) := by
  have hb : EvC (ext ρ0 (.fork k (.fork s0 rcv))) (irnDriverBody prep q)
      (.fork s' (irnObs r k)) _ :=
    EvC.app (EvC.const _)
      (irpForkEC (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
        (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) hp))
      (irnOutC hq k)
  exact (lam_cost hb).cast (by simp only [irnDriverBody, r15CodeForkE, overhead] <;> omega)

/-- The counts above are THE counts: evaluation and its count are unique. -/
theorem irnDriver_unique {prep q s0 rcv s' r out : Tree} {P E m : Nat}
    (hp : EvalC prep (.fork s0 rcv) s' P) (hq : EvalC q s' r E) (k : Tree)
    (h : EvalC (irnDriver prep q) (.fork k (.fork s0 rcv)) out m) :
    out = .fork s' (irnObs r k) ∧ m = P + irnLoopCost E k + 53 := by
  obtain ⟨h1, h2⟩ := (irnDriverC hp hq k).det h
  exact ⟨h1.symm, h2.symm⟩

theorem irnOut_unique {q s r out : Tree} {E m : Nat} (hq : EvalC q s r E) (k : Tree)
    (h : EvalC (irnOut q) (.fork k s) out m) :
    out = .fork s (irnObs r k) ∧ m = irnLoopCost E k + 23 := by
  obtain ⟨h1, h2⟩ := (irnOutC hq k).det h
  exact ⟨h1.symm, h2.symm⟩

/-- **Exact break-even law** for `k` uses, preinstalled baseline query count
`E0` versus prepared query count `E1` after preparation `P`. The driver's own
routing costs 30 rules more than the baseline wrapper. -/
theorem irnBreakEven (P E0 E1 k : Nat) :
    P + irnLoopCost E1 (num k) + 53 < irnLoopCost E0 (num k) + 23 ↔
      P + 30 + k * E1 < k * E0 := by
  rw [irnLoopCost_num, irnLoopCost_num]
  have h0 := Nat.mul_add k E0 268
  have h1 := Nat.mul_add k E1 268
  constructor <;> intro h <;> omega

end TreeCalculus

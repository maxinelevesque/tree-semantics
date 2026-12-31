/-
# A fixed message-stream agent: repeated code change on actual evolving state

Source draft (Item06 lane 3 continuation, 16 November 2026). NOT YET COMPILED.
Outside the frozen first target (`IntRecNextLoop` + `IntRecNextRuntime`).
Imports only `IntRecNextLoop` and accepted modules.

`irnAgent prep q` is ONE tree. Its input is `fork msgs s`. The message tree is
data: `leaf` ends the stream and returns the current state; `stem rest` queries
the CURRENT state with `q` and continues; `fork rcv rest` runs the preparation
`prep` on `fork s rcv` and continues with the state `prep` RETURNED. Updates and
queries interleave in any order, in one `EvalC`.

* `irnAgentRun`: the operational trajectory, built only from actual `EvalC`
  runs of `prep` and `q` on the states actually reached. It fixes no outcome:
  a preparation that rejects simply returns its old state.
* `irnAgentC`: every trajectory is executed by the fixed agent in exactly its
  count: 139 at the end, `E + 268` per query, `P + 492` per update.
* `irnAgent_unique`: these are THE output and count.
* `irnAgentRun_queries`: `num k` queries cost `139 + k*(E+268)`.
* `irnAgent_twoInstalls`: with the accepted product receiver, ONE run installs
  the source in environment `[2]`, queries twice (head 5), installs the same
  source again in environment `[8]` over the state it just produced, queries
  twice (head 11), and returns the second package; exact total count.

Not proved here. The agent does not inspect messages beyond their shape; a
malformed message is just another update payload for `prep`. No claim about
queries that diverge, no physical time or allocation.
-/
import TreeCalculus.IntRecNextLoop

namespace TreeCalculus
open Tree Expr

/-- Update arm: `rcv` is `some (some none)`, `rest` is `some none`, and
`p = fork self s` is `none`. Run `prep` on `fork s rcv`, then recur. -/
def irnUpdBody (prep : Tree) : Expr (Option (Option (Option Empty))) :=
  .app (.app (.const fstT) (.var none))
    (r15CodeForkE (.var (some none))
      (.app (.const prep)
        (r15CodeForkE (.app (.const sndT) (.var none)) (.var (some (some none))))))

def irnUpd (prep : Tree) : Tree := lam ρ0 (Expr.abs (Expr.abs (irnUpdBody prep)))

def irnAgentTri (prep q : Tree) : Tree := .fork (.fork sndT (irnStep q)) (irnUpd prep)

def irnAgentBody (prep q : Tree) : Expr (Option (Option Empty)) :=
  .app (.app (.const (irnAgentTri prep q)) (.app (.const fstT) (.var none)))
    (r15CodeForkE (.var (some none)) (.app (.const sndT) (.var none)))

def irnAgent (prep q : Tree) : Tree := fxFix (lam ρ0 (Expr.abs (irnAgentBody prep q)))

theorem irnAgentBody_overhead (prep q : Tree) : overhead (irnAgentBody prep q) = 19 := by
  first | rfl | (simp [irnAgentBody, r15CodeForkE, overhead]; done)
theorem irnAgentBody_absCost (prep q : Tree) : gcAbsCost (irnAgentBody prep q) = 19 := by
  first | rfl | (simp [irnAgentBody, r15CodeForkE, gcAbsCost]; done)
theorem irnAgentBody_absOverhead (prep q : Tree) :
    overhead (Expr.abs (irnAgentBody prep q)) = 42 := by
  first | rfl | (simp [irnAgentBody, r15CodeForkE, overhead, Expr.abs]; done)
theorem irnUpdBody_overhead (prep : Tree) : overhead (irnUpdBody prep) = 23 := by
  first | rfl | (simp [irnUpdBody, r15CodeForkE, overhead]; done)
theorem irnUpdBody_absCost (prep : Tree) : gcAbsCost (irnUpdBody prep) = 26 := by
  first | rfl | (simp [irnUpdBody, r15CodeForkE, gcAbsCost]; done)
theorem irnUpdBody_absOverhead (prep : Tree) : overhead (Expr.abs (irnUpdBody prep)) = 56 := by
  first | rfl | (simp [irnUpdBody, r15CodeForkE, overhead, Expr.abs]; done)
theorem irnUpdBody_absAbsCost (prep : Tree) : gcAbsCost (Expr.abs (irnUpdBody prep)) = 79 := by
  first | rfl | (simp [irnUpdBody, r15CodeForkE, gcAbsCost, Expr.abs]; done)
theorem irnUpdBody_absAbsOverhead (prep : Tree) :
    overhead (Expr.abs (Expr.abs (irnUpdBody prep))) = 162 := by
  first | rfl | (simp [irnUpdBody, r15CodeForkE, overhead, Expr.abs]; done)

/-- The trajectory of a message stream, made only of actual runs of `prep` and
`q` on the states actually reached, with its exact total count. -/
inductive irnAgentRun (prep q : Tree) : Tree → Tree → Tree → Nat → Prop where
  | done (s : Tree) : irnAgentRun prep q .leaf s s 139
  | query {rest s r out : Tree} {E c : Nat} :
      EvalC q s r E → irnAgentRun prep q rest s out c →
      irnAgentRun prep q (.stem rest) s (.fork r out) (c + E + 268)
  | update {rcv rest s s' out : Tree} {P c : Nat} :
      EvalC prep (.fork s rcv) s' P → irnAgentRun prep q rest s' out c →
      irnAgentRun prep q (.fork rcv rest) s out (c + P + 492)

theorem irnAgentRun.cast {prep q m s o : Tree} {c c' : Nat}
    (h : irnAgentRun prep q m s o c) (e : c = c') : irnAgentRun prep q m s o c' := e ▸ h

/-- **Exact stream execution.** The fixed agent executes every trajectory in
exactly its count, all dispatch, closure building and output included. -/
theorem irnAgentC {prep q msgs s out : Tree} {c : Nat} (h : irnAgentRun prep q msgs s out c) :
    EvalC (irnAgent prep q) (.fork msgs s) out c := by
  have c1 := irnAgentBody_overhead prep q
  have c2 := irnAgentBody_absCost prep q
  have c3 := irnAgentBody_absOverhead prep q
  have c4 := irnStepBody_overhead q
  have c5 := irnStepBody_absCost q
  have c6 := irnStepBody_absOverhead q
  have u1 := irnUpdBody_overhead prep
  have u2 := irnUpdBody_absCost prep
  have u3 := irnUpdBody_absOverhead prep
  have u4 := irnUpdBody_absAbsCost prep
  have u5 := irnUpdBody_absAbsOverhead prep
  induction h with
  | done s =>
      have hb : EvC (ext (ext ρ0 (irnAgent prep q)) (.fork .leaf s)) (irnAgentBody prep q) s _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tleaf _ _ _))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (gcSnd _ _)
      exact (irnFixC (B := irnAgentBody prep q) hb).cast (by omega)
  | @query rest s r out E c hq _ ih =>
      have hs : EvC (ext (ext ρ0 rest) (.fork (irnAgent prep q) s)) (irnStepBody q)
          (.fork r out) _ :=
        irpForkEC
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)) hq)
          (EvC.app (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
            ih)
      have hb : EvC (ext (ext ρ0 (irnAgent prep q)) (.fork (.stem rest) s)) (irnAgentBody prep q)
          (.fork r out) _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tstem (lam_cost (gcAbs_cost (ext ρ0 rest) (irnStepBody q)))))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (lam_cost hs)
      exact (irnFixC (B := irnAgentBody prep q) hb).cast (by omega)
  | @update rcv rest s s' out P c hp _ ih =>
      have hU : EvC (ext (ext (ext ρ0 rcv) rest) (.fork (irnAgent prep q) s)) (irnUpdBody prep)
          out _ :=
        EvC.app (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
          (irpForkEC (EvC.var (some none))
            (EvC.app (EvC.const _)
              (irpForkEC (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _))
                (EvC.var (some (some none))))
              hp))
          ih
      have hb : EvC (ext (ext ρ0 (irnAgent prep q)) (.fork (.fork rcv rest) s))
          (irnAgentBody prep q) out _ :=
        EvC.app
          (EvC.app (EvC.const _) (EvC.app (EvC.const _) (EvC.var none) (gcFst _ _))
            (EvalC.tfork
              (lam_cost (gcAbs_cost (ext ρ0 rcv) (Expr.abs (irnUpdBody prep))))
              (lam_cost (gcAbs_cost (ext (ext ρ0 rcv) rest) (irnUpdBody prep)))))
          (irpForkEC (EvC.var (some none)) (EvC.app (EvC.const _) (EvC.var none) (gcSnd _ _)))
          (lam_cost hU)
      exact (irnFixC (B := irnAgentBody prep q) hb).cast (by omega)

theorem irnAgent_unique {prep q msgs s out out' : Tree} {c m : Nat}
    (h : irnAgentRun prep q msgs s out c)
    (h' : EvalC (irnAgent prep q) (.fork msgs s) out' m) : out' = out ∧ m = c := by
  obtain ⟨e1, e2⟩ := (irnAgentC h).det h'
  exact ⟨e1.symm, e2.symm⟩

/-- `k` queries of one state, ending with that state. -/
def irnRep (r : Tree) : Nat → Tree → Tree
  | 0, s => s
  | k + 1, s => .fork r (irnRep r k s)

theorem irnAgentRun_queries {prep q s r : Tree} {E : Nat} (hq : EvalC q s r E) (k : Nat) :
    irnAgentRun prep q (num k) s (irnRep r k s) (139 + k * (E + 268)) := by
  induction k with
  | zero => exact (irnAgentRun.done s).cast (by simp)
  | succ k ih =>
      exact (irnAgentRun.query hq ih).cast (by simp only [Nat.add_mul, Nat.one_mul] <;> omega)

/-- One update then `k` queries of the returned state, as a stream. -/
theorem irnAgentRun_prepare {prep q s0 rcv s' r : Tree} {P E : Nat}
    (hp : EvalC prep (.fork s0 rcv) s' P) (hq : EvalC q s' r E) (k : Nat) :
    EvalC (irnAgent prep q) (.fork (.fork rcv (num k)) s0) (irnRep r k s') (P + 631 + k * (E + 268)) :=
  irnAgentC ((irnAgentRun.update hp (irnAgentRun_queries hq k)).cast (by omega))

/-! ## Two actual installations in one run -/

/-- The accepted product source in environment `ns`, as a received message. -/
def irnMsg (ns : List Nat) (n : Nat) : Tree :=
  .fork (irpEnvBytes ns) (irs14TmCode (.pair (irpNatSource irpUsedFamily) (irpNatSource (irpActiveFold n))))

/-- **Repeated code change in one execution.** Starting from an arbitrary
`fork p old`, one run of the fixed agent installs the product source under
`[2]`, queries twice, re-installs it under `[8]` over the state it produced,
queries twice, and returns the second package. -/
theorem irnAgent_twoInstalls (p old : Tree) (n : Nat) :
    ∃ P₂ E₂ P₈ E₈ V₂ V₈,
      EvalC (irnAgent irpProductReceiver irpProductQuery)
        (.fork (.fork (irnMsg [2] n) (.stem (.stem (.fork (irnMsg [8] n) (.stem (.stem .leaf))))))
          (.fork p old))
        (.fork (.fork (num 5) (num V₂)) (.fork (.fork (num 5) (num V₂))
          (.fork (.fork (num 11) (num V₈)) (.fork (.fork (num 11) (num V₈))
            (.fork p (irpProductPacket [8] irpUsedFamily (irpActiveFold n)))))))
        (P₂ + P₈ + 2 * E₂ + 2 * E₈ + 2195) := by
  have ha₂ : irpNatNeed irpUsedFamily ≤ [2].length := by decide
  have ha₈ : irpNatNeed irpUsedFamily ≤ [8].length := by decide
  have hb₂ : irpNatNeed (irpActiveFold n) ≤ [2].length := by simp [irpActiveFold, irpNatNeed]
  have hb₈ : irpNatNeed (irpActiveFold n) ≤ [8].length := by simp [irpActiveFold, irpNatNeed]
  have hv₂ := irpProductReceive_valid p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂
  have hv₈ := irpProductReceive_valid p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈
  obtain ⟨P₂, hP₂⟩ := hv₂.cost
  obtain ⟨P₈, hP₈⟩ := hv₈.cost
  have hq₂ := (irpProductReturned_query p old [2] irpUsedFamily (irpActiveFold n) ha₂ hb₂ hv₂).2
  have hq₈ := (irpProductReturned_query p (irpProductPacket [2] irpUsedFamily (irpActiveFold n))
    [8] irpUsedFamily (irpActiveFold n) ha₈ hb₈ hv₈).2
  rw [irpUsedFamily_values.1] at hq₂
  rw [irpUsedFamily_values.2] at hq₈
  obtain ⟨E₂, hE₂⟩ := hq₂.cost
  obtain ⟨E₈, hE₈⟩ := hq₈.cost
  refine ⟨P₂, E₂, P₈, E₈, irpNatValue (irpCloseValues [2] (fun _ => 0)) (irpActiveFold n),
    irpNatValue (irpCloseValues [8] (fun _ => 0)) (irpActiveFold n), irnAgentC ?_⟩
  refine (irnAgentRun.update hP₂ (irnAgentRun.query hE₂ (irnAgentRun.query hE₂
    (irnAgentRun.update hP₈ (irnAgentRun.query hE₈ (irnAgentRun.query hE₈
      (irnAgentRun.done _))))))).cast ?_
  omega

end TreeCalculus

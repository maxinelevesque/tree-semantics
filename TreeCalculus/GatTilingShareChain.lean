/-
# Exact linear lengths for the shared finite-call certificate design

The certificate grammar and checker are `GatTilingShare`'s. A seed proof
and its input data are stored once; each forwarding instruction adds one
stored tree node. Budgets below charge this complete shared certificate,
not an expanded `gpwPrv` proof and not the running time of validation.

**`gtlCost_code`** states the exact additive recurrence: a certificate for
`n` hops costs `gtlBaseCost + n`. **`gtlLength_iff`** gives matching existence
and necessity, over every well-formed accepted instruction stream with the
fixed seed: an `n`-hop certificate fits `K` iff `gtlBaseCost + n ≤ K`.
**`gtlChain_actions`** proves every materialized call returns the same safe
action from the actual checked seed. **`gtlChain_licensed`** proves each
parent can be statically installed from the checked prefix at its additive
budget, with the certified child call as its input. No licensed or safe
chain is an assumption. **`gtlLength_max`** attains `K - gtlBaseCost` hops
when the seed fits, and **`gtlLength_upper`** bounds every accepted stream
of this grammar, not merely the constructed stream.

Not proved here. The exact matching bound is for the new static closed-call
certificate grammar, not arbitrary proof systems or original `gtiAg`
runtime-search chains. A different grammar with compressed iteration could
change the bound. Materializing inputs grows with chain length; repeated
materializations are not stored inside the certificate, and their time and
space are not the certificate measure. Multi-level towers, a checker tree,
and any small bound on the expanded old-system proofs remain open.
-/
import TreeCalculus.GatTilingShare

namespace TreeCalculus
namespace Gat

/-- Full cost of the seed and the stream terminator. -/
def gtlBaseCost (G B x p : Tree) : Nat := gtlCost G B x p .leaf

/-- The exact additive storage cost, including all seed data. -/
theorem gtlCost_code (G B x p : Tree) (n : Nat) :
    gtlCost G B x p (gtlCode n) = gtlBaseCost G B x p + n := by
  simp only [gtlCost, gtlBaseCost, gtlCode_size, Tree.size]
  omega

/-- Stream length is an exact, not merely sufficient, storage charge. -/
theorem gtlCost_count {G B x p ops : Tree} {n : Nat}
    (hn : gtlCount ops = some n) :
    gtlCost G B x p ops = gtlBaseCost G B x p + n := by
  have hs := gtlCount_size ops n hn
  simp only [gtlCost, gtlBaseCost, Tree.size]
  omega

theorem gtlCheck_code {P : GtiSch} {G B x p : Tree}
    (hs : gtlSeedCheck P G B x p = true) (n : Nat) :
    gtlCheck P G B x p (gtlCode n) = true := by
  simp [gtlCheck, hs]

/-- Budgeted licensing in this certificate design. The result is the cached
state obtained by the checked stream, as specified by `gtlCheck_sound`. -/
def gtlBudgeted (P : GtiSch) (G B x p ops : Tree) (K : Nat) : Prop :=
  gtlCheck P G B x p ops = true ∧ gtlCost G B x p ops ≤ K

/-- Necessary upper bound for every accepted stream at this fixed seed. -/
theorem gtlLength_upper {P : GtiSch} {G B x p ops : Tree} {K n : Nat}
    (h : gtlBudgeted P G B x p ops K) (hn : gtlCount ops = some n) :
    gtlBaseCost G B x p + n ≤ K := by
  rw [← gtlCost_count hn]
  exact h.2

/-- Exact characterization of achievable lengths; no safety assumption is used. -/
theorem gtlLength_iff {P : GtiSch} {G B x p : Tree} {K n : Nat}
    (hs : gtlSeedCheck P G B x p = true) :
    (∃ ops, gtlCount ops = some n ∧ gtlBudgeted P G B x p ops K) ↔
      gtlBaseCost G B x p + n ≤ K := by
  constructor
  · rintro ⟨ops, hn, h⟩
    exact gtlLength_upper h hn
  · intro h
    exact ⟨gtlCode n, gtlCount_code n, gtlCheck_code hs n, by rwa [gtlCost_code]⟩

/-- The largest length is attained whenever the seed itself fits. -/
theorem gtlLength_max {P : GtiSch} {G B x p : Tree} {K : Nat}
    (hs : gtlSeedCheck P G B x p = true) (hk : gtlBaseCost G B x p ≤ K) :
    ∃ ops, gtlCount ops = some (K - gtlBaseCost G B x p) ∧
      gtlBudgeted P G B x p ops K := by
  apply (gtlLength_iff hs).2
  omega

/-- Reuse forwards the actual base result unchanged. -/
theorem gtlIter_run {B x r : Tree} (hr : Tree.Eval B x r) (n : Nat) :
    Tree.Eval (gtlIter (B, x) n).1 (gtlIter (B, x) n).2 r := by
  induction n with
  | zero => exact hr
  | succ n ih => exact gtlCall_run ih

/-- All calls in every finite prefix terminate with the same safe action. -/
theorem gtlChain_actions {P : GtiSch} {G B x p : Tree}
    (hs : gtlSeedCheck P G B x p = true) (n : Nat) :
    ∃ r, Tree.Eval G r Tree.tt ∧ ∀ i, i ≤ n →
      Tree.Eval (gtlIter (B, x) i).1 (gtlIter (B, x) i).2 r := by
  obtain ⟨r, hr, hG⟩ := (gtiSafe_true (P := P)).1 (gtlSeed_sound hs)
  exact ⟨r, hG, fun i _ => gtlIter_run hr i⟩

/-- Every possible returned action at every materialized chain position is safe. -/
theorem gtlChain_safe {P : GtiSch} {G B x p r : Tree}
    (hs : gtlSeedCheck P G B x p = true) (i : Nat)
    (hr : Tree.Eval (gtlIter (B, x) i).1 (gtlIter (B, x) i).2 r) :
    Tree.Eval G r Tree.tt := by
  obtain ⟨v, hG, hv⟩ := gtlChain_actions hs i
  have he := Tree.Eval.det hr (hv i (Nat.le_refl _))
  simpa [he] using hG

/-- A checked prefix installs the forwarding code at precisely its own cost. -/
theorem gtlDeploy_code {P : GtiSch} {G d B x p : Tree}
    (hs : gtlSeedCheck P G B x p = true) (i : Nat) :
    gtlDeploy P G d B x p (gtlCode i) (gtlBaseCost G B x p + i) i = gtlCall := by
  simp [gtlDeploy, gtlCheck_code hs, gtlCost_code]

/-- Every hop has a checked child licence at an additive budget below the top
certificate budget, and its installed parent forwards the certified action. -/
theorem gtlChain_licensed {P : GtiSch} {G d B x p : Tree} {K n : Nat}
    (hs : gtlSeedCheck P G B x p = true)
    (hk : gtlBaseCost G B x p + n ≤ K) :
    ∃ r, Tree.Eval G r Tree.tt ∧ ∀ i, i < n →
      gtlBudgeted P G B x p (gtlCode i) (gtlBaseCost G B x p + i) ∧
      gtlBaseCost G B x p + i ≤ K ∧
      Tree.Eval
        (gtlDeploy P G d B x p (gtlCode i) (gtlBaseCost G B x p + i) i)
        (.fork (gtlIter (B, x) i).1 (gtlIter (B, x) i).2) r := by
  obtain ⟨r, hG, hr⟩ := gtlChain_actions hs n
  refine ⟨r, hG, ?_⟩
  intro i hi
  refine ⟨⟨gtlCheck_code hs i, ?_⟩, by omega, ?_⟩
  · rw [gtlCost_code]
    exact Nat.le_refl _
  · rw [gtlDeploy_code hs i]
    exact gtlCall_run (hr i (by omega))

/-- A concrete checked seed and chains of every length: both base program and
safety test are constant trees. This is an existence witness, not a general
solution to choosing interesting safe actions. -/
theorem gtlConcrete (P : GtiSch) (d : Tree) (n : Nat) :
    ∃ p, gtlBudgeted P (.fork .leaf Tree.tt) (.fork .leaf d) .leaf p
      (gtlCode n)
      (gtlBaseCost (.fork .leaf Tree.tt) (.fork .leaf d) .leaf p + n) := by
  obtain ⟨p, hp⟩ := gtlSeed_exists (P := P)
    (Tree.Eval.k d .leaf) (Tree.Eval.k Tree.tt d)
  exact ⟨p, gtlCheck_code hp n, by rw [gtlCost_code]; exact Nat.le_refl _⟩

end Gat
end TreeCalculus

/-
# Adaptive causal probes and the grounding dilemma

A well-founded adaptive policy may stop or probe the opponent against the bot.
Each probe observes either a timeout or the exact result and cost of a run;
later budgets and outputs may depend on all observations. Its execution charges
at least the observed cost plus one, or the timeout budget plus one.

**`gad_self_timeouts`** shows any cost-adequate self execution has only
timeouts. **`gad_replay`** replays that execution against `garE`:
a successful self probe would cost at least one more than the entire self run.
All remaining probes time out against `garE` as well. **`gad_dilemma`** says a
self-cooperating realization cooperates with this explicit exploiter, which
defects. **`gad_not_both`** excludes simultaneous self-cooperation and
unexploitability. **`gad_gs_realizes`** embeds every `garGS d b`, showing the
class is inhabited; **`gad_cq_not_realizable`** excludes CliqueBot.

Realization is a semantic, cost-adequate relation between a policy and a tree,
not a compiler. It requires that every actual tree run has a no-more-expensive
policy execution and every policy execution yields the tree's answer. It does
not assume self-play times out. These are Lean metatheorems about deterministic
operational semantics, not object-system proofs.

Not proved here. Executions are finite, but a higher-order policy need not
have a finite or computable presentation; its continuations are arbitrary
functions. No uniform policy compiler or characterization of all simulation
programs is claimed. Randomization, parallel or shared simulation, code
inspection, and proof search are outside this causal cost model.
-/
import TreeCalculus.GatArenaBots

namespace TreeCalculus
namespace Gat

/-- Well-founded adaptive policies, with full result and cost observations. -/
inductive gadPolicy where
  | stop : Tree → gadPolicy
  | probe : Nat → (Option (Tree × Nat) → gadPolicy) → gadPolicy

/-- A finite policy execution, charging each probe separately. -/
inductive gadExec (A Y : Tree) : gadPolicy → Tree → Nat → Prop where
  | stop (r : Tree) : gadExec A Y (.stop r) r 0
  | hit {b j c : Nat} {s r : Tree} {k : Option (Tree × Nat) → gadPolicy}
      (h : Tree.EvalC Y A s j) (hj : j ≤ b)
      (rest : gadExec A Y (k (some (s, j))) r c) :
      gadExec A Y (.probe b k) r (j + 1 + c)
  | timeout {b c : Nat} {r : Tree} {k : Option (Tree × Nat) → gadPolicy}
      (h : ∀ s j, Tree.EvalC Y A s j → b < j)
      (rest : gadExec A Y (k none) r c) :
      gadExec A Y (.probe b k) r (b + 1 + c)

/-- Operational adequacy, in both directions, with a cost lower bound. -/
def gadRealizes (A : Tree) (p : gadPolicy) : Prop :=
  (∀ Y r n, Tree.EvalC A Y r n → ∃ c, c ≤ n ∧ gadExec A Y p r c) ∧
  (∀ Y r c, gadExec A Y p r c → Tree.Eval A Y r)

/-- An execution trace with no successful probes. -/
inductive gadTimeoutExec (A Y : Tree) : gadPolicy → Tree → Nat → Prop where
  | stop (r : Tree) : gadTimeoutExec A Y (.stop r) r 0
  | timeout {b c : Nat} {r : Tree} {k : Option (Tree × Nat) → gadPolicy}
      (h : ∀ s j, Tree.EvalC Y A s j → b < j)
      (rest : gadTimeoutExec A Y (k none) r c) :
      gadTimeoutExec A Y (.probe b k) r (b + 1 + c)

/-- A cost-adequate self execution cannot contain a successful probe. -/
theorem gad_self_timeouts {A s r : Tree} {n c : Nat} {p : gadPolicy}
    (self : Tree.EvalC A A s n) (h : gadExec A A p r c) (bound : c ≤ n) :
    gadTimeoutExec A A p r c := by
  induction h with
  | stop r => exact .stop r
  | hit h hj rest ih =>
    have eq := (Tree.EvalC.det h self).2
    omega
  | timeout h rest ih =>
    exact .timeout h (ih (by omega))

/-- An execution within the self-run cost replays against the exploiter. -/
theorem gad_replay {A s r : Tree} {n c : Nat} {p : gadPolicy}
    (self : Tree.EvalC A A s n) (h : gadExec A A p r c) (bound : c ≤ n) :
    gadExec A garE p r c := by
  induction h with
  | stop r => exact .stop r
  | hit h hj rest ih =>
    have eq := (Tree.EvalC.det h self).2
    omega
  | timeout h rest ih =>
    apply gadExec.timeout
    · intro s' j hj
      have eq := (Tree.EvalC.det hj (garE_run self)).2
      omega
    · exact ih (by omega)

/-- A self-cooperator in the class is exploited by `garE`. -/
theorem gad_dilemma {A : Tree} {p : gadPolicy} (real : gadRealizes A p)
    (self : Tree.Eval A A Tree.tt) :
    Tree.Eval A garE Tree.tt ∧ Tree.Eval garE A Tree.ff := by
  obtain ⟨n, hn⟩ := self.cost
  obtain ⟨c, hc, run⟩ := real.1 A Tree.tt n hn
  exact ⟨real.2 garE Tree.tt c (gad_replay hn run hc), (garE_run hn).eval⟩

/-- No realization is both self-cooperative and unexploitable. -/
theorem gad_not_both {A : Tree} {p : gadPolicy} (real : gadRealizes A p) :
    ¬ (Tree.Eval A A Tree.tt ∧
       ∀ Y, Tree.Eval A Y Tree.tt → Tree.Eval Y A Tree.tt) := by
  rintro ⟨self, safe⟩
  obtain ⟨h1, h2⟩ := gad_dilemma real self
  have eq := Tree.Eval.det h2 (safe garE h1)
  simp [Tree.tt, Tree.ff] at eq

/-- The one-probe policy corresponding to grounded simulation. -/
def gadGS (d : Tree) (b : Nat) : gadPolicy :=
  .probe b (fun o => .stop (match o with | none => d | some (r, _) => r))

/-- Every existing grounded simulator realizes its one-probe policy. -/
theorem gad_gs_realizes (d : Tree) (b : Nat) : gadRealizes (garGS d b) (gadGS d b) := by
  constructor
  · intro Y r n h
    by_cases hs : ∃ s j, Tree.EvalC Y (garGS d b) s j ∧ j ≤ b
    · obtain ⟨s, j, hj, hb⟩ := hs
      obtain ⟨m, hm, hl, _⟩ := garGS_copy hj hb
      obtain ⟨er, en⟩ := Tree.EvalC.det hm h
      subst er
      have cost : j + 1 ≤ n := by omega
      exact ⟨j + 1 + 0, by omega, gadExec.hit hj hb (gadExec.stop s)⟩
    · have ht : ∀ s j, Tree.EvalC Y (garGS d b) s j → b < j := by
        intro s j hj
        exact Nat.lt_of_not_le (fun hb => hs ⟨s, j, hj, hb⟩)
      obtain ⟨m, hm, hl, _⟩ := garGS_default ht
      obtain ⟨er, en⟩ := Tree.EvalC.det hm h
      subst er
      exact ⟨b + 1 + 0, by omega, gadExec.timeout ht (gadExec.stop d)⟩
  · intro Y r c h
    cases h with
    | hit hj hb rest =>
      cases rest
      exact (garGS_iff d b Y _).2 (Or.inl ⟨_, hb, hj⟩)
    | timeout ht rest =>
      cases rest
      exact (garGS_iff d b Y _).2 (Or.inr ⟨rfl, ht⟩)

/-- CliqueBot lies outside this class: it inspects code. -/
theorem gad_cq_not_realizable (τ : Tree) (p : gadPolicy) : ¬ gadRealizes (garCQ τ) p := by
  intro real
  apply gad_not_both real
  exact ⟨(garCQ_coop_iff τ _).2 rfl, garCQ_unexpl τ⟩

end Gat
end TreeCalculus

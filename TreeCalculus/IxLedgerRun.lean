/-
# Run ledgers, uniform burn, and the combinator table

`Run` records the actual fired rules and the total context-created socket
loops, erasing to `Steps` with exactly the rule-list length. **`Steps.traced`**
recovers such a record for every finite run. **`Run.count_law`** sums rule
increments; **`Run.loops_law`** adds RHS loops and the actual socket loops.
**`uniform_length`** computes any run length from endpoint counts whenever
every table entry has the same nonzero signed burn; **`uniform_order`**
compares lengths without a normality or determinism assumption.

`comb_agent_increments`, `comb_port_increments`, and
`comb_footprint_increments` kernel-check all six combinator rules.
The telescope generalizes the accounting shape of `Tree.Rev.EvalT.ledger`
and `Ltc.Run.size_law`: those term ledgers also track copied and erased
volumes. Neither is literally an instance before a term-to-net simulation
identifies those volumes and the net weights. LTC's copy/drop-free burn is
three; the eager tree table will need its own increment check and simulation
in phase b. No uniform burn is claimed for `combTable`.

Not proved here. An eager-tree-table instance, evaluator cost comparison,
connected-component footprint law, and schedule-independent rule multisets
are not supplied. Loop totals can depend on outside wiring, even though the
weighted agent increment is determined solely by the rule.
-/
import TreeCalculus.IxLedgerFire

namespace TreeCalculus.Ix.Ledger

/-- A run records rule labels and the sum of socket-composition loop terms. -/
inductive Run {S : Signature} (T : Table S) : Net S → List (Rule S) → Nat → Net S → Prop where
  | refl (N) : Run T N [] 0 N
  | step {N M : Net S} {r : Rule S} {a b : Name} {rs : List (Rule S)} {l : Nat} :
      r ∈ T → N.agents a = some r.left → N.agents b = some r.right →
      N.wire (.principal a) = some (.principal b) → Oriented r a b →
      Run T (fire N r a b) rs l M →
      Run T N (r :: rs) ((Wire.compose (initialWire N r a b) (r.joins a b)).2 + l) M

/-- Erasing a trace retains its exact number of interactions. -/
theorem Run.steps {S : Signature} {T : Table S} {N M : Net S}
    {rs : List (Rule S)} {l : Nat} (h : Run T N rs l M) : Steps T N rs.length M := by
  induction h with
  | refl => exact .refl _
  | step hr ha hb hj ho _ ih => exact .step (.fire hr ha hb hj ho) ih

/-- Every finite unlabelled run has an actual rule-and-loop trace. -/
theorem Steps.traced {S : Signature} {T : Table S} {N M : Net S} {n : Nat}
    (h : Steps T N n M) : ∃ rs l, Run T N rs l M ∧ rs.length = n := by
  induction h with
  | refl => exact ⟨[], 0, .refl _, rfl⟩
  | step hs _ ih =>
    obtain ⟨rs, l, ht, hl⟩ := ih
    cases hs with
    | fire hr ha hb hj ho => exact ⟨_, _, .step hr ha hb hj ho ht, by simp [hl]⟩

/-- The final weighted count is the initial count plus all fired increments. -/
theorem Run.count_law {S : Signature} {T : Table S} (w : S.Kind → Int)
    (ht : WellFormed T) {N M : Net S} {rs : List (Rule S)} {l : Nat}
    (hw : WF N) (h : Run T N rs l M) :
    count w M = count w N + (rs.map (increment w)).sum := by
  induction h with
  | refl => simp
  | @step N' M' r a b rs l hr ha hb hj ho htail ih =>
    have hs := Step.fire hr ha hb hj ho
    have hi := ih (hs.wf ht hw)
    have hab := ActivePair.ne hw.wiring ⟨by simp [ha], by simp [hb], hj⟩
    have hc := fire_count w hw ha hb hab
    have hc' : count w (fire N' r a b) = count w N' + increment w r := by
      unfold increment
      omega
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Closed loops telescope, including the actual context-dependent terms. -/
theorem Run.loops_law {S : Signature} {T : Table S} {N M : Net S}
    {rs : List (Rule S)} {l : Nat} (h : Run T N rs l M) :
    M.loops = N.loops + (rs.map (fun r => r.rhs.loops)).sum + l := by
  induction h with
  | refl => simp
  | step _ _ _ _ _ _ ih =>
    rw [fire_loops] at ih
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The accumulated context-created loops are bounded by all eliminated slots. -/
theorem Run.socket_bound {S : Signature} {T : Table S} {N M : Net S}
    {rs : List (Rule S)} {l : Nat} (h : Run T N rs l M) :
    l ≤ (rs.map (fun r => S.arity r.left + S.arity r.right)).sum := by
  induction h with
  | refl => simp
  | @step N' M' r a b rs l _ _ _ _ _ _ ih =>
    have hb := Wire.compose_loop_bound (initialWire N' r a b) (r.joins a b)
    have hl : (r.joins a b).length = S.arity r.left + S.arity r.right := by
      simp only [Rule.joins, List.length_map, List.length_range]
    rw [hl] at hb
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Every unlabelled run admits a single trace witnessing both exact ledgers. -/
theorem steps_ledger {S : Signature} {T : Table S} (w : S.Kind → Int)
    (ht : WellFormed T) {N M : Net S} {n : Nat} (hw : WF N) (h : Steps T N n M) :
    ∃ rs l, Run T N rs l M ∧ rs.length = n ∧
      count w M = count w N + (rs.map (increment w)).sum ∧
      M.loops = N.loops + (rs.map (fun r => r.rhs.loops)).sum + l ∧
      l ≤ (rs.map (fun r => S.arity r.left + S.arity r.right)).sum := by
  obtain ⟨rs, l, hr, hl⟩ := Steps.traced h
  exact ⟨rs, l, hr, hl, hr.count_law w ht hw, hr.loops_law, hr.socket_bound⟩

/-- Every entry has exactly the same weighted burn. Decidable for finite tables. -/
def UniformBurn {S : Signature} (w : S.Kind → Int) (T : Table S) (c : Int) : Prop :=
  ∀ r ∈ T, increment w r = -c

instance {S : Signature} (w : S.Kind → Int) (T : Table S) (c : Int) :
    Decidable (UniformBurn w T c) :=
  inferInstanceAs (Decidable (∀ r ∈ T, increment w r = -c))

private theorem Run.burn_sum {S : Signature} {T : Table S} {w : S.Kind → Int} {c : Int}
    (hb : UniformBurn w T c) {N M : Net S} {rs : List (Rule S)} {l : Nat}
    (h : Run T N rs l M) : (rs.map (increment w)).sum = -c * (rs.length : Int) := by
  induction h with
  | refl => simp
  | step hr _ _ _ _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.mul_add, Int.mul_one, hb _ hr, ih]
    omega

/-- A uniform burn turns the weighted ledger into an endpoint size law. -/
theorem uniform_size_law {S : Signature} {T : Table S} {w : S.Kind → Int} {c : Int}
    (ht : WellFormed T) (hb : UniformBurn w T c) {N M : Net S} {n : Nat}
    (hw : WF N) (h : Steps T N n M) :
    count w N - count w M = c * (n : Int) := by
  obtain ⟨rs, l, hr, hl⟩ := Steps.traced h
  have hc := hr.count_law w ht hw
  have hs := hr.burn_sum hb
  rw [hl] at hs
  rw [hs] at hc
  rw [Int.neg_mul] at hc
  omega

/-- Division requires nonzero burn; the length is an integer-valued quotient. -/
theorem uniform_length {S : Signature} {T : Table S} {w : S.Kind → Int} {c : Int}
    (ht : WellFormed T) (hb : UniformBurn w T c) (hc : c ≠ 0)
    {N M : Net S} {n : Nat} (hw : WF N) (h : Steps T N n M) :
    (n : Int) = (count w N - count w M) / c := by
  exact (Int.ediv_eq_of_eq_mul_right hc (uniform_size_law ht hb hw h)).symm

/-- Between fixed endpoints all orders have the same length under nonzero burn. -/
theorem uniform_order {S : Signature} {T : Table S} {w : S.Kind → Int} {c : Int}
    (ht : WellFormed T) (hb : UniformBurn w T c) (hc : c ≠ 0)
    {N M : Net S} {n m : Nat} (hw : WF N) (h : Steps T N n M) (g : Steps T N m M) :
    n = m := by
  have hn := uniform_length ht hb hc hw h
  have hm := uniform_length ht hb hc hw g
  omega

/-- Agent-count increments, in the six entries' declared order. -/
theorem comb_agent_increments : combTable.map (increment (fun _ => 1)) =
    [-2, -2, -2, 2, 0, 0] := by decide

/-- Cell-port-count increments, including principal ports. -/
theorem comb_port_increments :
    combTable.map (increment (fun k => (combSignature.arity k : Int) + 1)) =
    [-6, -6, -2, 6, -2, -2] := by decide

/-- [disp] Footprint increments; no connected-component conclusion is implied. -/
theorem comb_footprint_increments :
    combTable.map (increment (fun k => (combSignature.arity k : Int) - 1)) =
    [-2, -2, 2, 2, -2, -2] := by decide

/-- A nonempty annihilation table has uniform unit-weight burn two. -/
theorem gamma_uniform_burn : UniformBurn (fun _ => 1) [combGammaGamma] 2 := by decide

/-- The full combinator table has both increasing and decreasing agent counts. -/
theorem comb_no_uniform_burn (c : Int) : ¬ UniformBurn (fun _ => 1) combTable c := by
  intro h
  have h₁ := h combGammaGamma (by simp [combTable])
  have h₂ := h combGammaDelta (by simp [combTable])
  change (-2 : Int) = -c at h₁
  change (2 : Int) = -c at h₂
  omega

end TreeCalculus.Ix.Ledger

/-
# No scalar loops are created by the six textual constructor rules

**`nets_fire_loops`** proves that every enabled firing of `netsTable` on a
well-formed Ix net preserves the scalar loop count. Each RHS boundary is
attached to a fresh principal, so socket elimination cannot close a scalar
loop, even when old auxiliaries of the active pair are directly connected.
**`nets_steps_loops`** extends the statement to all finite runs.

Not proved here. Scalar preservation is only one component of a simulation.
Occurrence transport, reduct naming and exact textual wire correspondence
are not consequences of this result.
-/
import TreeCalculus.IxPolarSimRedex

namespace TreeCalculus.Ix.Polar

private theorem join_ends {P : Type} {e : P × P} {js : List (P × P)} (he : e ∈ js) :
    e.1 ∈ wireEnds js ∧ e.2 ∈ wireEnds js := by
  induction js with
  | nil => cases he
  | cons f fs ih =>
    rcases List.mem_cons.mp he with rfl | he
    · simp [wireEnds]
    · obtain ⟨h₁, h₂⟩ := ih he
      exact ⟨by simp [wireEnds, h₁], by simp [wireEnds, h₂]⟩

/-- Boundary sockets with partners outside the entire join list cannot
contribute scalar loops. Old first endpoints may be adjacent to each other. -/
theorem compose_loops_zero_of_boundary_partners {P : Type} [DecidableEq P]
    {w : Wire P} (hw : Wire.Valid w) (js : List (P × P)) (hd : (wireEnds js).Nodup)
    (hb : ∀ e ∈ js, ∃ q, w e.2 = some q ∧ ∀ f ∈ js, q ≠ f.1 ∧ q ≠ f.2) :
    (Wire.compose w js).2 = 0 := by
  induction js generalizing w with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨x, y⟩
    obtain ⟨hx, hd'⟩ := List.nodup_cons.mp hd
    obtain ⟨hy, hdt⟩ := List.nodup_cons.mp hd'
    obtain ⟨q, hq, hqout⟩ := hb (x, y) (by simp)
    have hqx := (hqout (x, y) (by simp)).1
    have hxy : x ≠ y := fun he => hx (by simp [he])
    have hz : (Wire.glue w x y).2 = 0 := by
      cases hwx : w x with
      | none => simp [Wire.glue, hxy, hwx]
      | some p =>
        have hpy : p ≠ y := by
          intro he
          subst p
          have eq : x = q := Option.some.inj ((hw.reverse hwx).symm.trans hq)
          exact hqx eq.symm
        simp [Wire.glue, hxy, hwx, hq, hpy]
    have hbt : ∀ e ∈ es, ∃ q, (Wire.glue w x y).1 e.2 = some q ∧
        ∀ f ∈ es, q ≠ f.1 ∧ q ≠ f.2 := by
      intro e he
      obtain ⟨v, hv, hvout⟩ := hb e (by simp [he])
      have hem := (join_ends he).2
      have hey : e.2 ≠ y := fun eq => hy (eq ▸ hem)
      have hex : e.2 ≠ x := fun eq => hx (by simp [← eq, hem])
      have hvo := hvout (x, y) (by simp)
      exact ⟨v, Wire.glue_preserves hw hv hex hey hvo.1 hvo.2,
        fun f hf => hvout f (by simp [hf])⟩
    have ht := ih (Wire.glue_valid hw x y) hdt hbt
    simp only [Wire.compose, hz, ht, Nat.zero_add]

private theorem nets_boundary_partner {r : Rule netsSignature} (hr : r ∈ netsTable)
    (i : Nat) (hi : i < netsSignature.arity r.left + netsSignature.arity r.right) :
    ∃ k, wireOf r.rhs.links (.boundary i) = some (.cell k 0) := by
  simp only [netsTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · change i < 2 at hi
    cases i with
    | zero => exact ⟨0, rfl⟩
    | succ i => cases i with
      | zero => exact ⟨1, rfl⟩
      | succ i => omega
  · change i < 3 at hi
    cases i with
    | zero => exact ⟨0, rfl⟩
    | succ i => cases i with
      | zero => exact ⟨1, rfl⟩
      | succ i => cases i with
        | zero => exact ⟨2, rfl⟩
        | succ i => omega
  · change i < 4 at hi
    cases i with
    | zero => exact ⟨0, rfl⟩
    | succ i => cases i with
      | zero => exact ⟨1, rfl⟩
      | succ i => cases i with
        | zero => exact ⟨2, rfl⟩
        | succ i => cases i with
          | zero => exact ⟨3, rfl⟩
          | succ i => omega
  · exact False.elim (Nat.not_lt_zero i hi)
  · change i < 1 at hi
    have he : i = 0 := by omega
    subst i
    exact ⟨0, rfl⟩
  · change i < 2 at hi
    cases i with
    | zero => exact ⟨0, rfl⟩
    | succ i => cases i with
      | zero => exact ⟨1, rfl⟩
      | succ i => omega

private theorem nets_rhs_loops {r : Rule netsSignature} (hr : r ∈ netsTable) :
    r.rhs.loops = 0 := by
  simp only [netsTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- None of the six rules creates scalar loops, including on internally
connected active pairs of a well-formed general Ix net. -/
theorem nets_fire_loops {M : Net netsSignature} (hm : WF M)
    {r : Rule netsSignature} {a b : Name} (hr : r ∈ netsTable) (he : Enabled M r a b) :
    (fire M r a b).loops = M.loops := by
  have hwr := netsTable_wellFormed r hr
  have hw := initialWire_valid hm hwr (b := b) he.active.left
  have hd := r.joins_linear (he.active.ne hm.wiring)
  have hb : ∀ e ∈ r.joins a b, ∃ q, initialWire M r a b e.2 = some q ∧
      ∀ f ∈ r.joins a b, q ≠ f.1 ∧ q ≠ f.2 := by
    intro e hem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hem
    obtain ⟨k, hk⟩ := nets_boundary_partner hr i (List.mem_range.mp hi)
    refine ⟨.port (.principal (.made a b k)), ?_, ?_⟩
    · simp [initialWire, hk, Rule.embed, Port.cell]
    · intro f hfm
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hfm
      constructor
      · by_cases hj : j < netsSignature.arity r.left <;> simp [Rule.oldAux, hj]
      · intro h; cases h
  have hz := compose_loops_zero_of_boundary_partners hw (r.joins a b) hd hb
  simp only [fire, nets_rhs_loops hr, hz, Nat.add_zero]

/-- An individual constructor-fragment interaction preserves its scalar count. -/
theorem nets_step_loops {M M' : Net netsSignature} (hm : WF M)
    (hs : Step netsTable M M') : M'.loops = M.loops := by
  cases hs with
  | fire hr hl hr' hj ho => exact nets_fire_loops hm hr ⟨hl, hr', hj, ho⟩

/-- Scalar counts are unchanged along every finite well-formed fragment-table run. -/
theorem nets_steps_loops {M M' : Net netsSignature} {k : Nat} (hm : WF M)
    (hs : Steps netsTable M k M') : M'.loops = M.loops := by
  induction hs with
  | refl => rfl
  | step hs ht ih => exact (ih (hs.wf netsTable_wellFormed hm)).trans (nets_step_loops hm hs)

end TreeCalculus.Ix.Polar

/-
# Local layouts for contextual dispatcher firings

`Cut` records an enabled firing whose auxiliary partners all survive outside
the pair. **`Cut.link`** interprets every RHS connection in the containing
net; **`Cut.change`** retains an arbitrary list of old cells in the exact
replacement. **`RegionShape.retarget_change`** transports a surviving
constructor interior through a replacement with a separately supplied root
wire. This avoids assuming a free-port substitution theorem.

Not proved here. A layout is one actual firing, not a source evaluation.
The external-partner condition is sufficient for preserving scalar loops;
it is not claimed necessary for arbitrary interaction systems.
-/
import TreeCalculus.IxRegionSurgery
import TreeCalculus.IxRegionCircuit

namespace TreeCalculus.Ix.Region

variable {S : Signature}

/-- An actual cut with explicitly identified surviving boundary partners. -/
structure Cut (N : Net S) (r : Rule S) (a b : Name) : Type where
  wf : WF N
  rule : r.WellFormed
  enabled : Enabled N r a b
  ends : Nat → Port
  boundary : ∀ i, i < S.arity r.left + S.arity r.right →
    N.wire (r.oldAux a b i) = some (ends i)
  outside : ∀ i, i < S.arity r.left + S.arity r.right →
    ¬ ((ends i).owner = some a ∨ (ends i).owner = some b)
  zero : r.rhs.loops = 0

namespace Cut

variable {N : Net S} {r : Rule S} {a b : Name}

/-- The genuine named reduct of a contextual cut. -/
abbrev result (_h : Cut N r a b) : Net S := fire N r a b

/-- Interpret the RHS cells and its eliminated boundary sockets. -/
def port (h : Cut N r a b) : RPort → Port
  | .cell k j => Port.cell (.made a b k) j
  | .boundary i => h.ends i

/-- Boundary indices must be in arity; cell indices are checked by the link. -/
abbrev bounded (r : Rule S) : RPort → Prop
  | .cell _ _ => True
  | .boundary i => i < S.arity r.left + S.arity r.right

theorem wellFormed (h : Cut N r a b) : WF h.result :=
  fire_wf h.wf h.rule h.enabled.left h.enabled.right h.enabled.joined

/-- Every specified RHS wire is realized by actual socket elimination. -/
theorem link (h : Cut N r a b) {p q : RPort}
    (hp : bounded r p) (hq : bounded r q)
    (he : wireOf r.rhs.links p = some q) :
    h.result.wire (h.port p) = some (h.port q) := by
  cases p with
  | boundary i =>
    cases q with
    | cell k j =>
      exact Lazy.boundary_to_cell h.wf h.rule h.enabled hp
        (h.boundary i hp) he (h.outside i hp)
    | boundary j =>
      exact boundary_to_boundary h.wf h.rule h.enabled hp hq
        (h.boundary i hp) (h.boundary j hq) he (h.outside i hp) (h.outside j hq)
  | cell k j =>
    cases q with
    | cell l i => exact Lazy.cell_to_cell h.wf h.rule h.enabled.active.left he
    | boundary i =>
      exact h.wellFormed.wiring.reverse (Lazy.boundary_to_cell h.wf h.rule h.enabled hq
        (h.boundary i hq) ((wireOf_valid h.rule.1).reverse he) (h.outside i hq))

theorem loops (h : Cut N r a b) : h.result.loops = N.loops :=
  Lazy.no_loops_external h.wf h.rule h.enabled h.zero
    (fun i hi => ⟨h.ends i, h.boundary i hi, h.outside i hi⟩)

theorem old (h : Cut N r a b) {c : Name} {k : S.Kind}
    (hc : N.agents c = some k) (ha : c ≠ a) (hb : c ≠ b) :
    h.result.agents c = some k :=
  (fire_agents_old h.wf h.enabled.active.left (by rw [hc]; rfl) ha hb).trans hc

theorem wire (h : Cut N r a b) {p q : Port} (he : N.wire p = some q)
    (hp : ¬ (p.owner = some a ∨ p.owner = some b))
    (hq : ¬ (q.owner = some a ∨ q.owner = some b)) :
    h.result.wire p = some q :=
  fire_preserves_old_wire h.wf h.rule h.enabled.active.left he hp hq

theorem fresh_ne (h : Cut N r a b) {c : Name}
    (hc : (N.agents c).isSome) (i : Nat) : c ≠ .made a b i := by
  intro he
  rw [he, h.wf.fresh h.enabled.active.left i] at hc
  cases hc

/-- Retained old cells extend the exact firing certificate. -/
theorem change (h : Cut N r a b) (kept : List Name)
    (hp : ∀ c ∈ kept, (N.agents c).isSome)
    (hn : ∀ c ∈ kept, c ≠ a ∧ c ≠ b) :
    LocalChange N h.result (a :: b :: kept) (Lazy.allocated r a b ++ kept) := by
  apply (Lazy.fire_local_change h.wf h.rule h.enabled h.loops).keep
  intro c hc
  rw [fire_agents_old h.wf h.enabled.active.left (hp c hc) (hn c hc).1 (hn c hc).2]
  exact hp c hc

/-- Fresh creations and a distinct surviving support have no repeated names. -/
theorem distinct (h : Cut N r a b) (kept : List Name)
    (hp : ∀ c ∈ kept, (N.agents c).isSome) (hn : kept.Nodup) :
    (Lazy.allocated r a b ++ kept).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_, hn, ?_⟩
  · exact List.Pairwise.map (Name.made a b)
      (fun (i j : Nat) (hn : i ≠ j) he => hn (Name.made.inj he).2.2)
      List.nodup_range
  · intro c hc d hd he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact h.fresh_ne (hp d hd) i he.symm

end Cut

/-- A tail cell is apart from either of the first two distinct names. -/
theorem pair_apart {a b c : Name} {ns : List Name}
    (h : (a :: b :: ns).Nodup) (hc : c ∈ ns) : c ≠ a ∧ c ≠ b := by
  have h₁ := List.nodup_cons.mp h
  have h₂ := List.nodup_cons.mp h₁.2
  exact ⟨fun he => h₁.1 (by simp [← he, hc]), fun he => h₂.1 (he ▸ hc)⟩

/-- An endpoint owned in the tail survives a cut on the first two names. -/
theorem pair_port_apart {a b c : Name} {ns : List Name} {p : Port}
    (h : (a :: b :: ns).Nodup) (hc : c ∈ ns) (hp : p.owner = some c) :
    ¬ (p.owner = some a ∨ p.owner = some b) := by
  simpa only [hp, Option.some.injEq, not_or] using pair_apart h hc

/-- Preserve a constructor interior while independently replacing its root edge. -/
theorem RegionShape.retarget_change {C : Constructors S} {N G : Net S}
    {q q' : Port} {t : Tree} {ns bs as : List Name}
    (h : RegionShape C N q t ns) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ ns, c ∉ bs)
    (hroot : ∀ c, N.wire q = some (.principal c) → G.wire q' = some (.principal c)) :
    RegionShape C G q' t ns := by
  cases h with
  | @leaf q c hw hk =>
    exact .leaf (hroot c hw) (hc.preserve_agent hk (hn c (by simp)))
  | @stem q c t cs hw hk ht =>
    refine .stem (hroot c hw) (hc.preserve_agent hk (hn c (by simp))) ?_
    apply ht.frame_change hc (fun d hd => hn d (by simp [hd]))
    intro d hd he
    exact hn c (by simp) ((Option.some.inj he).symm ▸ hd)
  | @fork q c t u cs ds hw hk ht hu =>
    refine .fork (hroot c hw) (hc.preserve_agent hk (hn c (by simp))) ?_ ?_
    · apply ht.frame_change hc (fun d hd => hn d (by simp [hd]))
      intro d hd he
      exact hn c (by simp) ((Option.some.inj he).symm ▸ hd)
    · apply hu.frame_change hc (fun d hd => hn d (by simp [hd]))
      intro d hd he
      exact hn c (by simp) ((Option.some.inj he).symm ▸ hd)

/-- A specified old root and new root edge determine the retargeting equation. -/
theorem RegionShape.retarget_known {C : Constructors S} {N G : Net S}
    {q q' : Port} {t : Tree} {ns bs as : List Name} {root : Name}
    (h : RegionShape C N q t ns) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ ns, c ∉ bs) (hold : N.wire q = some (.principal root))
    (hnew : G.wire q' = some (.principal root)) : RegionShape C G q' t ns := by
  apply h.retarget_change hc hn
  intro c he
  have eq : c = root := Port.principal.inj (Option.some.inj (he.symm.trans hold))
  exact eq.symm ▸ hnew

end TreeCalculus.Ix.Region

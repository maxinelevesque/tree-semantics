/-
# Realizing body criteria as free-interface collisions

**`bodyClash_collision`** realizes every well-formed `BodyClash` witness
by well-formed, nonisomorphic single-redex sources with isomorphic reducts.
`openPair_iso_samePlacement` detects complete unordered LHS placement;
**`body_reduct_iso`** transports the body wiring. Internal principal
connections and scalar loops in the bodies are allowed.
**`self_body_iso_collision`** gives a self-collision whenever a body
automorphism changes the complete LHS placement modulo pair exchange.

Not proved here. Salikhmetov's textual clash (arXiv:1806.07275v4, Definition 3:
nonempty equation multisets before indirection), its graph correspondence,
Propositions 6 and 7, and reversible iff strongly upward confluent are planned
for W3. The expected sufficiency of `BodyClash` for textual clashes is unproved.
A converse from arbitrary whole-net collisions to `BodyClash` is false:
`unary_collision` admits disjoint inverse insertions outside this finite test.
-/
import TreeCalculus.IxRevOpenFire

namespace TreeCalculus.Ix.Rev

/-- Rename exactly the creations of the canonical free source. -/
def creationMap (f : Nat → Nat) (n : Name) : Name :=
  match createdIndex (.base 0) (.base 1) n with
  | some k => .made (.base 0) (.base 1) (f k)
  | none => n

theorem creationMap_made (f : Nat → Nat) (k : Nat) :
    creationMap f (.made (.base 0) (.base 1) k) = .made (.base 0) (.base 1) (f k) := by
  simp [creationMap, createdIndex]

theorem Iso.mem_ports {S : Signature} {r s : Rule S} {sigma tau : List Nat}
    (h : Iso r s sigma tau) {q : RPort} (hq : q ∈ r.ports) :
    renamePort sigma tau q ∈ s.ports := by
  cases q with
  | boundary i =>
    apply (s.boundary_mem_ports _).mpr
    change index sigma i < boundarySize s
    rw [← h.1]
    exact index_lt h.2.2.1 ((r.boundary_mem_ports i).mp hq)
  | cell k j =>
    obtain ⟨a, ha, hj⟩ := (r.cell_mem_ports k j).mp hq
    have hk : k < r.rhs.kinds.length := (List.getElem?_eq_some_iff.mp ha).1
    exact (s.cell_mem_ports _ j).mpr
      ⟨a, (h.2.2.2.2.2.1 k (List.mem_range.mpr hk)).trans ha, hj⟩

/-- **Any well-formed body isomorphism gives isomorphic free-source reducts.** -/
theorem body_reduct_iso {S : Signature} {r s : Rule S} {sigma tau : List Nat}
    (hr : r.WellFormed) (hs : s.WellFormed) (h : Iso r s sigma tau) :
    NetIso
      (fire (openPair r (finitePermOfList h.2.2.1)) r (.base 0) (.base 1))
      (fire (openPair s (FinitePerm.refl _)) s (.base 0) (.base 1)) := by
  let bp := finitePermOfList h.2.2.1
  let cp := finitePermOfList h.2.2.2.1
  let f := creationMap cp.forward
  let g := creationMap cp.backward
  have sourceWF := openPair_wf r bp
  have firing := openPair_singleRedex r bp (by simp : r ∈ [r])
  have normWF := fire_wf sourceWF hr firing.left firing.right firing.joined
  have mapped (q : RPort) : mapPort f (livePort bp q) =
      livePort (FinitePerm.refl (boundarySize s)) (renamePort sigma tau q) := by
    cases q with
    | boundary i => rfl
    | cell k j => cases j <;> simp [livePort, renamePort, mapPort, f, cp, creationMap_made, Port.cell] <;> rfl
  refine ⟨NetRenaming.of_forward normWF f g ?_ ?_ ?_ ?_ ?_ h.1 ?_⟩
  · intro n hn
    obtain ⟨k, rfl, hk⟩ := openPair_fire_present r bp hn
    simp only [f, g, creationMap_made, cp.left_inv]
  · intro n hn
    obtain ⟨k, rfl, hk⟩ := openPair_fire_present s (FinitePerm.refl _) hn
    simp only [f, g, creationMap_made, cp.right_inv]
  · intro n hn
    obtain ⟨k, rfl, hk⟩ := openPair_fire_present r bp hn
    simp only [f, creationMap_made, fire_agents_created]
    exact h.2.2.2.2.2.1 k (List.mem_range.mpr hk)
  · intro n hn
    obtain ⟨k, rfl, hk⟩ := openPair_fire_present s (FinitePerm.refl _) hn
    simp only [g, creationMap_made, fire_agents_created]
    have bound : k < r.rhs.kinds.length := by rw [h.2.1]; exact hk
    have he := h.2.2.2.2.2.1 (cp.backward k) (List.mem_range.mpr (cp.backward_lt k bound))
    change s.rhs.kinds[cp.forward (cp.backward k)]? = r.rhs.kinds[cp.backward k]? at he
    rw [cp.right_inv] at he
    exact he.symm
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := openPair_fire_port r bp hq
    rw [mapped, openPair_fire_wire s (FinitePerm.refl _) hs (h.mem_ports hu),
      h.2.2.2.2.2.2 u hu, openPair_fire_wire r bp hr hu]
    simp only [Option.map_map, Function.comp_def, mapped]
  · rw [openPair_fire_loops r bp hr, openPair_fire_loops s (FinitePerm.refl _) hs]
    exact h.2.2.2.2.1

/-- Free labels detect precisely the complete LHS placement modulo exchange. -/
theorem openPair_iso_samePlacement {S : Signature} {r s : Rule S} {sigma : List Nat}
    (hp : sigma.Perm (List.range (boundarySize r)))
    (iso : NetIso (openPair r (finitePermOfList hp)) (openPair s (FinitePerm.refl _))) :
    SamePlacement r s sigma := by
  obtain ⟨e⟩ := iso
  let bp := finitePermOfList hp
  have ha : ((openPair r bp).agents (.base 0)).isSome := by simp [openPair]
  have hb : ((openPair r bp).agents (.base 1)).isSome := by simp [openPair]
  have fa : e.forward (.base 0) = .base 0 ∨ e.forward (.base 0) = .base 1 := by
    apply (openPair_present s (FinitePerm.refl _) _).mp
    rw [e.kinds _ ha]
    exact ha
  have fb : e.forward (.base 1) = .base 0 ∨ e.forward (.base 1) = .base 1 := by
    apply (openPair_present s (FinitePerm.refl _) _).mp
    rw [e.kinds _ hb]
    exact hb
  have ne : e.forward (.base 0) ≠ e.forward (.base 1) := by
    intro he
    have eq := congrArg e.backward he
    rw [e.left_inv _ ha, e.left_inv _ hb] at eq
    cases eq
  have edge (i : Nat) (hi : i < boundarySize r) :
      (openPair s (FinitePerm.refl _)).wire
        (mapPort e.forward (r.oldAux (.base 0) (.base 1) i)) =
      some (.free (index sigma i)) := by
    have valid : HasPort (openPair r bp) (r.oldAux (.base 0) (.base 1) i) :=
      ((openPair_wf r bp).coverage _).mp (by rw [openPair_oldAux r bp hi]; rfl)
    have he := e.wiring _ valid
    rw [openPair_oldAux r bp hi] at he
    exact he
  rcases fa with fa | fa <;> rcases fb with fb | fb
  · exact False.elim (ne (fa.trans fb.symm))
  · have ka := e.kinds (.base 0) ha
    have kb := e.kinds (.base 1) hb
    simp only [fa, fb, openPair, ite_true] at ka kb
    have hl : r.left = s.left := (Option.some.inj ka).symm
    have hr : r.right = s.right := (Option.some.inj kb).symm
    refine .inl ⟨hl, hr, ?_⟩
    intro i hi
    have hi' := List.mem_range.mp hi
    have he := edge i hi'
    have bound : i < boundarySize s := by simpa [boundarySize, hl, hr] using hi'
    have mp : mapPort e.forward (r.oldAux (.base 0) (.base 1) i) =
        s.oldAux (.base 0) (.base 1) i := by
      unfold Rule.oldAux
      by_cases hlt : i < S.arity s.left <;> simp [mapPort, fa, fb, hl, hlt]
    rw [mp, openPair_oldAux s (FinitePerm.refl _) bound] at he
    exact (Port.free.inj (Option.some.inj he)).symm
  · have ka := e.kinds (.base 0) ha
    have kb := e.kinds (.base 1) hb
    simp only [fa, fb, openPair, ite_true] at ka kb
    have hl : r.left = s.right := (Option.some.inj ka).symm
    have hr : r.right = s.left := (Option.some.inj kb).symm
    refine .inr ⟨hl, hr, ?_⟩
    intro i hi
    have hi' := List.mem_range.mp hi
    have he := edge i hi'
    by_cases hlt : i < S.arity r.left
    · have aux : i < S.arity s.right := by rw [← hl]; exact hlt
      have output : index sigma i = S.arity s.left + i := by
        simp [Rule.oldAux, hlt, mapPort, fa, openPair, aux, FinitePerm.refl] at he
        exact he.symm
      simpa [hlt] using output
    · have aux : i - S.arity r.left < S.arity s.left := by
        unfold boundarySize at hi'
        rw [← hr]
        omega
      have output : index sigma i = i - S.arity r.left := by
        simp [Rule.oldAux, hlt, mapPort, fb, openPair, aux, FinitePerm.refl] at he
        exact he.symm
      simpa [hlt] using output
  · exact False.elim (ne (fa.trans fb.symm))

/-- **Every well-formed body-clash witness gives a single-redex collision**,
including arbitrary cell permutations, self-witnesses, and internal redexes. -/
theorem bodyClash_collision {S : Signature} {T : Table S} {r s : Rule S}
    (hrT : r ∈ T) (hsT : s ∈ T) (hr : r.WellFormed) (hs : s.WellFormed)
    (h : BodyClash r s) : SingleRedexCollision T r s := by
  obtain ⟨_, sigma, tau, hi, hd⟩ := (bodyClash_iff_witness r s).mp h
  let bp := finitePermOfList hi.2.2.1
  refine ⟨_, _, _, _, _, _, openPair_wf r bp, openPair_wf s (FinitePerm.refl _),
    openPair_singleRedex r bp hrT, openPair_singleRedex s (FinitePerm.refl _) hsT,
    fun e => hd (openPair_iso_samePlacement hi.2.2.1 e), body_reduct_iso hr hs hi⟩

/-- A boundary automorphism gives a single-redex self-collision whenever its
complete LHS placement differs modulo kind-preserving pair exchange. -/
theorem self_body_iso_collision {S : Signature} {T : Table S} {r : Rule S}
    (hrT : r ∈ T) (hr : r.WellFormed) (positive : 0 < boundarySize r)
    {sigma tau : List Nat} (hi : Iso r r sigma tau)
    (hd : DifferentPlacement r r sigma) : SingleRedexCollision T r r :=
  bodyClash_collision hrT hrT hr hr
    ((bodyClash_iff_witness r r).mpr ⟨positive, sigma, tau, hi, hd⟩)

end TreeCalculus.Ix.Rev

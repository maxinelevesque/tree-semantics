/-
# Constructor regions and structural readback

**`RegionShape N q t names`** follows constructor wires from attachment `q`,
recording exactly the visited agents in preorder. **`Region`** additionally
requires distinct names and an external attachment. **`readback`** follows
wires with finite fuel, treating names solely as opaque store keys.
`RegionShape.readback` proves completeness with sufficient depth fuel;
**`RegionShape.functional`** proves that the read tree is unique.
**`RegionShape.frame`** preserves a constructor region under an unrelated
firing, including regions whose names have the canonical `made` form.

Not proved here. Constructor-region existence for compiled values, local
copy/erase normalization, and application simulation are separate obligations.
The region predicate does not claim that the rest of a net is empty.
-/
import TreeCalculus.IxTreeCompile

namespace TreeCalculus.Ix.TC

/-- Follow only constructor principals, recording exactly the visited cells. -/
inductive RegionShape (N : Net treeSig) : Port → Tree → List Name → Prop where
  | leaf {q a} : N.wire q = some (.principal a) → N.agents a = some .L →
      RegionShape N q .leaf [a]
  | stem {q a t ns} : N.wire q = some (.principal a) → N.agents a = some .S →
      RegionShape N (.auxiliary a 0) t ns → RegionShape N q (.stem t) (a :: ns)
  | fork {q a t u ns ms} : N.wire q = some (.principal a) → N.agents a = some .F →
      RegionShape N (.auxiliary a 0) t ns → RegionShape N (.auxiliary a 1) u ms →
      RegionShape N q (.fork t u) (a :: (ns ++ ms))

/-- A linear constructor region with an attachment outside its own agents. -/
structure Region (N : Net treeSig) (q : Port) (t : Tree) (names : List Name) : Prop where
  shape : RegionShape N q t names
  distinct : names.Nodup
  external : ∀ a ∈ names, q.owner ≠ some a

/-- Depth of a constructor tree, with a leaf at depth zero. -/
def treeDepth : Tree → Nat
  | .leaf => 0
  | .stem t => treeDepth t + 1
  | .fork t u => max (treeDepth t) (treeDepth u) + 1

/-- Fuel-bounded structural readback. No name ordering or name decoding occurs. -/
def readback (N : Net treeSig) : Nat → Port → Option Tree
  | 0, _ => none
  | fuel + 1, q =>
    match N.wire q with
    | some (.principal a) =>
      match N.agents a with
      | some .L => some .leaf
      | some .S => (readback N fuel (.auxiliary a 0)).map Tree.stem
      | some .F => do
        let t ← readback N fuel (.auxiliary a 0)
        let u ← readback N fuel (.auxiliary a 1)
        pure (.fork t u)
      | _ => none
    | _ => none

/-- A region reads back its denoted tree with any fuel exceeding its depth. -/
theorem RegionShape.readback {N : Net treeSig} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape N q t ns) (fuel : Nat) (hf : treeDepth t < fuel) :
    readback N fuel q = some t := by
  induction h generalizing fuel with
  | leaf hw hk =>
    cases fuel with
    | zero => simp [treeDepth] at hf
    | succ fuel => simp [TC.readback, hw, hk]
  | @stem q a t ns hw hk ht ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hd : treeDepth t < fuel := by simp only [treeDepth] at hf; omega
      simp [TC.readback, hw, hk, ih fuel hd]
  | @fork q a t u ns ms hw hk ht hu iht ihu =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hdt : treeDepth t < fuel := by simp only [treeDepth] at hf; omega
      have hdu : treeDepth u < fuel := by simp only [treeDepth] at hf; omega
      simp [TC.readback, hw, hk, iht fuel hdt, ihu fuel hdu]

/-- The constructor tree denoted at an attachment is unique, without `WF`. -/
theorem RegionShape.functional {N : Net treeSig} {q : Port} {t u : Tree}
    {ns ms : List Name} (ht : RegionShape N q t ns) (hu : RegionShape N q u ms) : t = u := by
  have h₁ := ht.readback (max (treeDepth t) (treeDepth u) + 1) (by omega)
  have h₂ := hu.readback (max (treeDepth t) (treeDepth u) + 1) (by omega)
  exact Option.some.inj (h₁.symm.trans h₂)

/-- A constructor region's exact agent list has one entry per tree node. -/
def treeSize : Tree → Nat
  | .leaf => 1
  | .stem t => treeSize t + 1
  | .fork t u => treeSize t + treeSize u + 1

theorem RegionShape.length {N : Net treeSig} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape N q t ns) : ns.length = treeSize t := by
  induction h with
  | leaf => rfl
  | stem _ _ _ ih => simp [treeSize, ih, Nat.add_comm]
  | fork _ _ _ _ iht ihu => simp [treeSize, iht, ihu, Nat.add_comm]

/-- **Frame lemma:** firing outside the listed agents and attachment preserves
the whole constructor region. The context and the names are unrestricted. -/
theorem RegionShape.frame {N : Net treeSig} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape N q t ns) (hwf : WF N) {r : Rule treeSig} (hr : r.WellFormed)
    {a b : Name} (ha : (N.agents a).isSome)
    (hn : ∀ c ∈ ns, c ≠ a ∧ c ≠ b)
    (hq : ¬ (q.owner = some a ∨ q.owner = some b)) :
    RegionShape (fire N r a b) q t ns := by
  induction h with
  | @leaf q c hw hk =>
    have hc := hn c (by simp)
    refine .leaf (fire_preserves_old_wire hwf hr ha hw hq ?_) ?_
    · simpa [Port.owner, not_or] using hc
    · rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
      exact hk
  | @stem q c t cs hw hk ht ih =>
    have hc := hn c (by simp)
    refine .stem (fire_preserves_old_wire hwf hr ha hw hq ?_) ?_ ?_
    · simpa [Port.owner, not_or] using hc
    · rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
      exact hk
    · exact ih (fun d hd => hn d (by simp [hd])) (by simpa [Port.owner, not_or] using hc)
  | @fork q c t u cs ds hw hk ht hu iht ihu =>
    have hc := hn c (by simp)
    refine .fork (fire_preserves_old_wire hwf hr ha hw hq ?_) ?_ ?_ ?_
    · simpa [Port.owner, not_or] using hc
    · rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
      exact hk
    · exact iht (fun d hd => hn d (by simp [hd])) (by simpa [Port.owner, not_or] using hc)
    · exact ihu (fun d hd => hn d (by simp [hd])) (by simpa [Port.owner, not_or] using hc)

/-- The constructor facing the attachment is one of the region's listed agents. -/
theorem RegionShape.root_mem {N : Net treeSig} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape N q t ns) {c : Name} (hc : N.wire q = some (.principal c)) : c ∈ ns := by
  cases h with
  | leaf hw hk =>
    have he := Port.principal.inj (Option.some.inj (hc.symm.trans hw))
    simp [he]
  | stem hw hk ht =>
    have he := Port.principal.inj (Option.some.inj (hc.symm.trans hw))
    simp [he]
  | fork hw hk ht hu =>
    have he := Port.principal.inj (Option.some.inj (hc.symm.trans hw))
    simp [he]

/-- Preserve the interior of a region under an unrelated firing while moving
its attachment. Only the new root connection must be supplied separately. -/
theorem RegionShape.frame_retarget {N : Net treeSig} {q q' : Port} {t : Tree} {ns : List Name}
    (h : RegionShape N q t ns) (hwf : WF N) {r : Rule treeSig} (hr : r.WellFormed)
    {a b : Name} (ha : (N.agents a).isSome)
    (hn : ∀ c ∈ ns, c ≠ a ∧ c ≠ b)
    (hroot : ∀ c, N.wire q = some (.principal c) →
      (fire N r a b).wire q' = some (.principal c)) :
    RegionShape (fire N r a b) q' t ns := by
  cases h with
  | @leaf q c hw hk =>
    have hc := hn c (by simp)
    refine .leaf (hroot c hw) ?_
    rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
    exact hk
  | @stem q c t cs hw hk ht =>
    have hc := hn c (by simp)
    refine .stem (hroot c hw) ?_ ?_
    · rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
      exact hk
    · exact ht.frame hwf hr ha (fun d hd => hn d (by simp [hd]))
        (by simpa [Port.owner, not_or] using hc)
  | @fork q c t u cs ds hw hk ht hu =>
    have hc := hn c (by simp)
    refine .fork (hroot c hw) ?_ ?_ ?_
    · rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
      exact hk
    · exact ht.frame hwf hr ha (fun d hd => hn d (by simp [hd]))
        (by simpa [Port.owner, not_or] using hc)
    · exact hu.frame hwf hr ha (fun d hd => hn d (by simp [hd]))
        (by simpa [Port.owner, not_or] using hc)

/-- Every region has a constructor principal at its root attachment. -/
theorem RegionShape.root_exists {N : Net treeSig} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape N q t ns) : ∃ c, N.wire q = some (.principal c) ∧ c ∈ ns := by
  cases h with
  | leaf hw hk => exact ⟨_, hw, by simp⟩
  | stem hw hk ht => exact ⟨_, hw, by simp⟩
  | fork hw hk ht hu => exact ⟨_, hw, by simp⟩

end TreeCalculus.Ix.TC

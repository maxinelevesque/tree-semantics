/-
# Constructor regions over an arbitrary interaction signature

`Constructors` selects a nullary, unary and binary kind by their arities.
**`RegionShape`** follows exactly these constructors, recording their names
in preorder; **`Region`** adds linear support and an external attachment.
**`RegionShape.functional`** proves unique structural readback, and
`RegionShape.length` identifies the support length with constructor volume.
The representation retains arbitrary surrounding agents and canonical names.

Not proved here. A region need not exhaust the net. Framing, resource-rule
shapes, copying, erasure and whole-program normalization are separate results.
-/
import TreeCalculus.IxLazyFrame

namespace TreeCalculus.Ix.Region

/-- Three constructor kinds; their different arities force them to be distinct. -/
structure Constructors (S : Signature) where
  leaf : S.Kind
  stem : S.Kind
  fork : S.Kind
  arity_leaf : S.arity leaf = 0
  arity_stem : S.arity stem = 1
  arity_fork : S.arity fork = 2

variable {S : Signature}

theorem Constructors.leaf_ne_stem (C : Constructors S) : C.leaf ≠ C.stem := by
  intro h
  have h' := congrArg S.arity h
  rw [C.arity_leaf, C.arity_stem] at h'
  cases h'

theorem Constructors.leaf_ne_fork (C : Constructors S) : C.leaf ≠ C.fork := by
  intro h
  have h' := congrArg S.arity h
  rw [C.arity_leaf, C.arity_fork] at h'
  cases h'

theorem Constructors.stem_ne_fork (C : Constructors S) : C.stem ≠ C.fork := by
  intro h
  have h' := congrArg S.arity h
  rw [C.arity_stem, C.arity_fork] at h'
  cases h'

/-- Constructor-only shape, with no condition on the surrounding signature. -/
inductive RegionShape (C : Constructors S) (N : Net S) :
    Port → Tree → List Name → Prop where
  | leaf {q a} : N.wire q = some (.principal a) → N.agents a = some C.leaf →
      RegionShape C N q .leaf [a]
  | stem {q a t ns} : N.wire q = some (.principal a) → N.agents a = some C.stem →
      RegionShape C N (.auxiliary a 0) t ns → RegionShape C N q (.stem t) (a :: ns)
  | fork {q a t u ns ms} : N.wire q = some (.principal a) → N.agents a = some C.fork →
      RegionShape C N (.auxiliary a 0) t ns → RegionShape C N (.auxiliary a 1) u ms →
      RegionShape C N q (.fork t u) (a :: (ns ++ ms))

/-- A linear constructor region, attached outside all its own names. -/
structure Region (C : Constructors S) (N : Net S) (q : Port) (t : Tree)
    (names : List Name) : Prop where
  shape : RegionShape C N q t names
  distinct : names.Nodup
  external : ∀ a ∈ names, q.owner ≠ some a

/-- Constructor volume, independent of the signature's other kinds. -/
abbrev volume := TC.treeSize

/-- Constructor depth; one extra unit of fuel suffices for readback. -/
abbrev depth := TC.treeDepth

/-- Finite structural readback distinguishes the three selected kinds. -/
def readback (C : Constructors S) (N : Net S) : Nat → Port → Option Tree
  | 0, _ => none
  | fuel + 1, q =>
    match N.wire q with
    | some (.principal a) =>
      if N.agents a = some C.leaf then some .leaf
      else if N.agents a = some C.stem then
        (readback C N fuel (.auxiliary a 0)).map Tree.stem
      else if N.agents a = some C.fork then do
        let t ← readback C N fuel (.auxiliary a 0)
        let u ← readback C N fuel (.auxiliary a 1)
        pure (.fork t u)
      else none
    | _ => none

variable {C : Constructors S}

/-- Readback is complete for every region with enough depth fuel. -/
theorem RegionShape.readback {N : Net S} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N q t ns) (fuel : Nat) (hf : depth t < fuel) :
    readback C N fuel q = some t := by
  induction h generalizing fuel with
  | leaf hw hk =>
    cases fuel with
    | zero => simp [depth, TC.treeDepth] at hf
    | succ fuel => simp [Region.readback, hw, hk]
  | @stem q a t ns hw hk ht ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hd : depth t < fuel := by simp only [depth, TC.treeDepth] at hf ⊢; omega
      simp [Region.readback, hw, hk, Ne.symm C.leaf_ne_stem, ih fuel hd]
  | @fork q a t u ns ms hw hk ht hu iht ihu =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hdt : depth t < fuel := by simp only [depth, TC.treeDepth] at hf ⊢; omega
      have hdu : depth u < fuel := by simp only [depth, TC.treeDepth] at hf ⊢; omega
      simp [Region.readback, hw, hk, Ne.symm C.leaf_ne_fork,
        Ne.symm C.stem_ne_fork, iht fuel hdt, ihu fuel hdu]

/-- The value at an attachment is unique even without net well-formedness. -/
theorem RegionShape.functional {N : Net S} {q : Port} {t u : Tree}
    {ns ms : List Name} (ht : RegionShape C N q t ns) (hu : RegionShape C N q u ms) : t = u := by
  have h₁ := ht.readback (max (depth t) (depth u) + 1) (by omega)
  have h₂ := hu.readback (max (depth t) (depth u) + 1) (by omega)
  exact Option.some.inj (h₁.symm.trans h₂)

/-- The exact support has one entry per constructor node. -/
theorem RegionShape.length {N : Net S} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N q t ns) : ns.length = volume t := by
  induction h with
  | leaf => rfl
  | stem _ _ _ ih => simp [volume, TC.treeSize, ih, Nat.add_comm]
  | fork _ _ _ _ iht ihu => simp [volume, TC.treeSize, iht, ihu, Nat.add_comm]

/-- All recorded names carry one of the selected constructors. -/
theorem RegionShape.kinds {N : Net S} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N q t ns) :
    ∀ a ∈ ns, ∃ k, N.agents a = some k ∧ (k = C.leaf ∨ k = C.stem ∨ k = C.fork) := by
  induction h with
  | leaf hw hk =>
    intro a ha
    have he : a = _ := List.mem_singleton.mp ha
    subst a
    exact ⟨_, hk, .inl rfl⟩
  | @stem q c t ns hw hk ht ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he | hm
    · subst a; exact ⟨_, hk, .inr (.inl rfl)⟩
    · exact ih a hm
  | @fork q c t u ns ms hw hk ht hu iht ihu =>
    intro a ha
    rcases List.mem_cons.mp ha with he | hm
    · subst a; exact ⟨_, hk, .inr (.inr rfl)⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact iht a hm
      · exact ihu a hm

/-- Every recorded name is present in the store. -/
theorem RegionShape.present {N : Net S} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N q t ns) {a : Name} (ha : a ∈ ns) : (N.agents a).isSome := by
  obtain ⟨k, hk, _⟩ := h.kinds a ha
  rw [hk]
  rfl

/-- A region always exposes a principal at its root. -/
theorem RegionShape.root_exists {N : Net S} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N q t ns) : ∃ c, N.wire q = some (.principal c) ∧ c ∈ ns := by
  cases h with
  | leaf hw hk => exact ⟨_, hw, by simp⟩
  | stem hw hk ht => exact ⟨_, hw, by simp⟩
  | fork hw hk ht hu => exact ⟨_, hw, by simp⟩

/-- A known root principal is already in the region support. -/
theorem RegionShape.root_mem {N : Net S} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N q t ns) {c : Name} (hc : N.wire q = some (.principal c)) : c ∈ ns := by
  obtain ⟨d, hd, hm⟩ := h.root_exists
  have he : c = d := Port.principal.inj (Option.some.inj (hc.symm.trans hd))
  exact he.symm ▸ hm

/-- Future event names cannot already occur in a stored region. -/
theorem RegionShape.fresh_not_mem {N : Net S} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape C N q t ns) (hw : WF N) {a b : Name} (ha : (N.agents a).isSome)
    (k : Nat) : .made a b k ∉ ns := by
  intro hm
  have hp := h.present hm
  rw [hw.fresh ha k] at hp
  cases hp

end TreeCalculus.Ix.Region

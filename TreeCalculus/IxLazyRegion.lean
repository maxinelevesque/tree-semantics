/-
# Nested suspended syntax regions and their frames

`Syntax` is a tree of constructors and inert suspended applications; its
binary tag distinguishes F from P. **`RegionShape N q t ns`** records the
exact preorder support of such syntax in an arbitrary `lazySig` context.
**`RegionShape.functional`** identifies the syntax at an attachment, and
**`RegionShape.frame`** preserves it under any unrelated well-formed firing.
**`RegionShape.frame_change`** transports it through a whole certified local
replacement. `RegionShape.frame_retarget` and `RegionShape.reconnect_frame`
also move the attachment across actual rule surgery. `RegionShape.of_eager`
reuses the existing constructor regions.

Not proved here. Structural syntax readback is not evaluation of a suspension.
No termination or soundness theorem for arbitrary nested suspended programs
follows from these frames; demand and application simulations are separate.
-/
import TreeCalculus.IxLazyFrame
import TreeCalculus.IxLazySeparation

namespace TreeCalculus.Ix.Lazy

/-- Constructor syntax with an inert application at every `binary true` node. -/
inductive Syntax where
  | leaf : Syntax
  | stem : Syntax → Syntax
  | binary : Bool → Syntax → Syntax → Syntax
  deriving DecidableEq, Repr

/-- An ordinary binary constructor, with possibly suspended children. -/
def Syntax.fork (f x : Syntax) : Syntax := .binary false f x

/-- Stored application syntax; its children may themselves contain P. -/
def Syntax.susp (f x : Syntax) : Syntax := .binary true f x

/-- Embed a fully evaluated tree into suspended syntax. -/
def Syntax.ofTree : Tree → Syntax
  | .leaf => .leaf
  | .stem t => .stem (ofTree t)
  | .fork f x => .binary false (ofTree f) (ofTree x)

/-- The number of cells in the stored syntax, including suspension cells. -/
def Syntax.size : Syntax → Nat
  | .leaf => 1
  | .stem t => t.size + 1
  | .binary _ f x => f.size + x.size + 1

/-- Structural depth, without forcing any stored application. -/
def Syntax.depth : Syntax → Nat
  | .leaf => 0
  | .stem t => t.depth + 1
  | .binary _ f x => max f.depth x.depth + 1

/-- The F/P distinction is local to a binary node, not to its frame. -/
def binaryKind (suspended : Bool) : Kind := if suspended then .P else .old .F

/-- A producer tree containing arbitrary nested suspensions, in any context. -/
inductive RegionShape (N : Net lazySig) : Port → Syntax → List Name → Prop where
  | leaf {q a} : N.wire q = some (.principal a) → N.agents a = some (.old .L) →
      RegionShape N q .leaf [a]
  | stem {q a t ns} : N.wire q = some (.principal a) → N.agents a = some (.old .S) →
      RegionShape N (.auxiliary a 0) t ns → RegionShape N q (.stem t) (a :: ns)
  | binary {q a tag f x fs xs} : N.wire q = some (.principal a) →
      N.agents a = some (binaryKind tag) →
      RegionShape N (.auxiliary a 0) f fs → RegionShape N (.auxiliary a 1) x xs →
      RegionShape N q (.binary tag f x) (a :: (fs ++ xs))

/-- Linear stored syntax with its attachment outside the stored agents. -/
structure Region (N : Net lazySig) (q : Port) (t : Syntax) (ns : List Name) : Prop where
  shape : RegionShape N q t ns
  distinct : ns.Nodup
  external : ∀ a ∈ ns, q.owner ≠ some a

/-- Read stored syntax, retaining P as a syntax node rather than running it. -/
def readSyntax (N : Net lazySig) : Nat → Port → Option Syntax
  | 0, _ => none
  | fuel + 1, q =>
    match N.wire q with
    | some (.principal a) =>
      match N.agents a with
      | some (.old .L) => some .leaf
      | some (.old .S) => (readSyntax N fuel (.auxiliary a 0)).map Syntax.stem
      | some (.old .F) => do
        let f ← readSyntax N fuel (.auxiliary a 0)
        let x ← readSyntax N fuel (.auxiliary a 1)
        pure (.binary false f x)
      | some .P => do
        let f ← readSyntax N fuel (.auxiliary a 0)
        let x ← readSyntax N fuel (.auxiliary a 1)
        pure (.binary true f x)
      | _ => none
    | _ => none

/-- Sufficient fuel recovers all stored syntax, without evaluating P. -/
theorem RegionShape.readSyntax {N : Net lazySig} {q : Port} {t : Syntax} {ns : List Name}
    (h : RegionShape N q t ns) (fuel : Nat) (hf : t.depth < fuel) :
    readSyntax N fuel q = some t := by
  induction h generalizing fuel with
  | leaf hw hk =>
    cases fuel with
    | zero => simp [Syntax.depth] at hf
    | succ fuel => simp [Lazy.readSyntax, hw, hk]
  | @stem q a t ns hw hk ht ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hd : t.depth < fuel := by simp only [Syntax.depth] at hf; omega
      simp [Lazy.readSyntax, hw, hk, ih fuel hd]
  | @binary q a tag f x fs xs hw hk ht hu iht ihu =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hdf : f.depth < fuel := by simp only [Syntax.depth] at hf; omega
      have hdx : x.depth < fuel := by simp only [Syntax.depth] at hf; omega
      cases tag <;> simp [Lazy.readSyntax, hw, hk, binaryKind,
        iht fuel hdf, ihu fuel hdx]

/-- Stored syntax at an attachment is unique, even without a WF premise. -/
theorem RegionShape.functional {N : Net lazySig} {q : Port} {t u : Syntax}
    {ns ms : List Name} (ht : RegionShape N q t ns) (hu : RegionShape N q u ms) : t = u := by
  have h₁ := ht.readSyntax (max t.depth u.depth + 1) (by omega)
  have h₂ := hu.readSyntax (max t.depth u.depth + 1) (by omega)
  exact Option.some.inj (h₁.symm.trans h₂)

/-- The support length is exactly the size of the stored syntax. -/
theorem RegionShape.length {N : Net lazySig} {q : Port} {t : Syntax} {ns : List Name}
    (h : RegionShape N q t ns) : ns.length = t.size := by
  induction h with
  | leaf => rfl
  | stem _ _ _ ih => simp [Syntax.size, ih, Nat.add_comm]
  | binary _ _ _ _ iht ihu => simp [Syntax.size, iht, ihu, Nat.add_comm]

/-- Every listed cell is present and has a source principal. -/
theorem RegionShape.producers {N : Net lazySig} {q : Port} {t : Syntax} {ns : List Name}
    (h : RegionShape N q t ns) :
    ∀ a ∈ ns, ∃ k, N.agents a = some k ∧ lazyPolarity.principal k = true := by
  induction h with
  | @leaf q c hw hk =>
    intro a ha
    have he : a = c := by simpa using ha
    subst a
    exact ⟨.old .L, hk, rfl⟩
  | @stem q c t cs hw hk ht ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ht
    · subst a; exact ⟨.old .S, hk, rfl⟩
    · exact ih a ht
  | @binary q c tag f x fs xs hw hk ht hu iht ihu =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ht
    · subst a
      refine ⟨binaryKind tag, hk, ?_⟩
      cases tag <;> rfl
    · rcases List.mem_append.mp ht with hl | hr
      · exact iht a hl
      · exact ihu a hr

/-- Every region exposes its root principal, among the listed agents. -/
theorem RegionShape.root_exists {N : Net lazySig} {q : Port} {t : Syntax} {ns : List Name}
    (h : RegionShape N q t ns) : ∃ c, N.wire q = some (.principal c) ∧ c ∈ ns := by
  cases h with
  | leaf hw hk => exact ⟨_, hw, by simp⟩
  | stem hw hk ht => exact ⟨_, hw, by simp⟩
  | binary hw hk ht hu => exact ⟨_, hw, by simp⟩

/-- A known root wire identifies a name already in the region's support. -/
theorem RegionShape.root_mem {N : Net lazySig} {q : Port} {t : Syntax} {ns : List Name}
    (h : RegionShape N q t ns) {c : Name} (hc : N.wire q = some (.principal c)) : c ∈ ns := by
  obtain ⟨d, hd, hm⟩ := h.root_exists
  have he : c = d := Port.principal.inj (Option.some.inj (hc.symm.trans hd))
  exact he.symm ▸ hm

/-- Stored syntax contains no consumer at any depth. -/
theorem RegionShape.consumer_not_mem {N : Net lazySig} {q : Port} {t : Syntax}
    {ns : List Name} (h : RegionShape N q t ns) {c : Name} {k : lazySig.Kind}
    (hk : N.agents c = some k) (hc : lazyPolarity.principal k = false) : c ∉ ns := by
  intro hm
  obtain ⟨j, hj, hp⟩ := h.producers c hm
  have he : k = j := Option.some.inj (hk.symm.trans hj)
  rw [← he, hc] at hp
  cases hp

/-- None of a present pair's future names is already inside stored syntax. -/
theorem RegionShape.fresh_not_mem {N : Net lazySig} {q : Port} {t : Syntax} {ns : List Name}
    (h : RegionShape N q t ns) (hw : WF N) {a b : Name} (ha : (N.agents a).isSome)
    (k : Nat) : .made a b k ∉ ns := by
  intro hm
  obtain ⟨j, hj, _⟩ := h.producers _ hm
  rw [hw.fresh ha k] at hj
  cases hj

/-- A common transport lemma handles all region nodes and both binary labels. -/
theorem RegionShape.transport {N G : Net lazySig} {q : Port} {t : Syntax} {ns : List Name}
    (h : RegionShape N q t ns)
    (ha : ∀ c ∈ ns, G.agents c = N.agents c)
    (hw : ∀ p c, N.wire p = some (.principal c) → c ∈ ns →
      (p = q ∨ ∃ d ∈ ns, p.owner = some d) → G.wire p = some (.principal c)) :
    RegionShape G q t ns := by
  induction h with
  | @leaf q c hop hk =>
    exact .leaf (hw q c hop (by simp) (.inl rfl)) ((ha c (by simp)).trans hk)
  | @stem q c t cs hop hk ht ih =>
    refine .stem (hw q c hop (by simp) (.inl rfl)) ((ha c (by simp)).trans hk) ?_
    apply ih (fun d hd => ha d (by simp [hd]))
    intro p d hp hd hown
    apply hw p d hp (by simp [hd])
    rcases hown with rfl | ⟨e, he, ho⟩
    · exact .inr ⟨c, by simp, rfl⟩
    · exact .inr ⟨e, by simp [he], ho⟩
  | @binary q c tag f x fs xs hop hk ht hu iht ihu =>
    refine .binary (hw q c hop (by simp) (.inl rfl)) ((ha c (by simp)).trans hk) ?_ ?_
    · apply iht (fun d hd => ha d (by simp [hd]))
      intro p d hp hd hown
      apply hw p d hp (by simp [hd])
      rcases hown with rfl | ⟨e, he, ho⟩
      · exact .inr ⟨c, by simp, rfl⟩
      · exact .inr ⟨e, by simp [he], ho⟩
    · apply ihu (fun d hd => ha d (by simp [hd]))
      intro p d hp hd hown
      apply hw p d hp (by simp [hd])
      rcases hown with rfl | ⟨e, he, ho⟩
      · exact .inr ⟨c, by simp, rfl⟩
      · exact .inr ⟨e, by simp [he], ho⟩

/-- Any unrelated well-formed firing frames nested suspensions and constructors. -/
theorem RegionShape.frame {N : Net lazySig} {q : Port} {t : Syntax} {ns : List Name}
    (h : RegionShape N q t ns) (hwf : WF N) {r : Rule lazySig} (hr : r.WellFormed)
    {a b : Name} (ha : (N.agents a).isSome)
    (hn : ∀ c ∈ ns, c ≠ a ∧ c ≠ b)
    (hq : ¬ (q.owner = some a ∨ q.owner = some b)) :
    RegionShape (fire N r a b) q t ns := by
  apply h.transport
  · intro c hc
    obtain ⟨k, hk, _⟩ := h.producers c hc
    exact fire_agents_old hwf ha (by rw [hk]; rfl) (hn c hc).1 (hn c hc).2
  · intro p c hp hc hown
    apply fire_preserves_old_wire hwf hr ha hp
    · rcases hown with rfl | ⟨d, hd, ho⟩
      · exact hq
      · simpa only [ho, Option.some.injEq, not_or] using hn d hd
    · simpa only [Port.owner, Option.some.injEq, not_or] using hn c hc

/-- Moving the root wire frames all of the untouched stored interior. -/
theorem RegionShape.frame_retarget {N : Net lazySig} {q q' : Port} {t : Syntax}
    {ns : List Name} (h : RegionShape N q t ns) (hwf : WF N) {r : Rule lazySig}
    (hr : r.WellFormed) {a b : Name} (ha : (N.agents a).isSome)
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
        (by simpa only [Port.owner, Option.some.injEq, not_or] using hc)
  | @binary q c tag f x fs xs hw hk ht hu =>
    have hc := hn c (by simp)
    refine .binary (hroot c hw) ?_ ?_ ?_
    · rw [fire_agents_old hwf ha (by rw [hk]; rfl) hc.1 hc.2]
      exact hk
    · exact ht.frame hwf hr ha (fun d hd => hn d (by simp [hd]))
        (by simpa only [Port.owner, Option.some.injEq, not_or] using hc)
    · exact hu.frame hwf hr ha (fun d hd => hn d (by simp [hd]))
        (by simpa only [Port.owner, Option.some.injEq, not_or] using hc)

/-- The generalized boundary surgery reconnects an arbitrary nested P region. -/
theorem RegionShape.reconnect_frame {N : Net lazySig} (hw : WF N) {r : Rule lazySig}
    (hr : r.WellFormed) {a b : Name} (hen : Enabled N r a b)
    {t : Syntax} {ns : List Name} {i k j : Nat}
    (h : RegionShape N (r.oldAux a b i) t ns)
    (hn : ∀ c ∈ ns, c ≠ a ∧ c ≠ b)
    (hi : i < lazySig.arity r.left + lazySig.arity r.right)
    (hlink : wireOf r.rhs.links (.boundary i) = some (.cell k j)) :
    RegionShape (fire N r a b) (Port.cell (.made a b k) j) t ns := by
  have hfw := fire_wf hw hr hen.left hen.right hen.joined
  apply h.frame_retarget hw hr hen.active.left hn
  intro c hc
  have hca := hn c (h.root_mem hc)
  have cAway : ¬ ((Port.principal c).owner = some a ∨ (Port.principal c).owner = some b) := by
    simpa only [Port.owner, Option.some.injEq, not_or] using hca
  exact hfw.wiring.reverse (boundary_to_cell hw hr hen hi hc hlink cAway)

/-- Exact local replacements also frame nested syntax, with no run premise. -/
theorem RegionShape.frame_change {N G : Net lazySig} {q : Port} {t : Syntax}
    {ns bs as : List Name} (h : RegionShape N q t ns) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ ns, c ∉ bs) (hq : ∀ c ∈ bs, q.owner ≠ some c) :
    RegionShape G q t ns := by
  apply h.transport
  · intro c hm
    obtain ⟨k, hk, _⟩ := h.producers c hm
    exact hc.agents c (hn c hm) (hc.disjoint_after (by rw [hk]; rfl) (hn c hm))
  · intro p c hp hm hown
    apply hc.wires p (.principal c) hp
    · rcases hown with rfl | ⟨d, hd, ho⟩
      · exact hq
      · intro e he heq
        rw [ho] at heq
        exact hn d hd ((Option.some.inj heq).symm ▸ he)
    · intro e he heq
      exact hn c hm ((Option.some.inj heq).symm ▸ he)

/-- Eager constructor shapes embed without changing their support or wires. -/
theorem RegionShape.of_eager {N : Net TC.treeSig} {q : Port} {t : Tree} {ns : List Name}
    (h : TC.RegionShape N q t ns) :
    RegionShape (eagerEmbedding.toMorphism.net N) q (Syntax.ofTree t) ns := by
  induction h with
  | leaf hw hk =>
    exact .leaf hw (congrArg (Option.map Kind.old) hk)
  | stem hw hk ht ih =>
    exact .stem hw (congrArg (Option.map Kind.old) hk) ih
  | fork hw hk ht hu iht ihu =>
    exact .binary (tag := false) hw (congrArg (Option.map Kind.old) hk) iht ihu

/-- Framing a region preserves linearity and its original external attachment. -/
theorem Region.frame_change {N G : Net lazySig} {q : Port} {t : Syntax}
    {ns bs as : List Name} (h : Region N q t ns) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ ns, c ∉ bs) (hq : ∀ c ∈ bs, q.owner ≠ some c) : Region G q t ns :=
  ⟨h.shape.frame_change hc hn hq, h.distinct, h.external⟩

end TreeCalculus.Ix.Lazy

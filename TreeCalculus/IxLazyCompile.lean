/-
# A checked syntax compiler for arbitrarily nested suspensions

`Syntax.kinds` retains F/P tags in a consecutive base-named store. Its
wiring is reused from the eager constructor compiler after erasing tags.
**`syntax_region`** certifies exactly the stored nested syntax.
**`spine_compile_wf`** checks a two-output demand compiler for every spine;
its D is the new call-by-need duplicator after `dispatchTranslation`.

Not proved here. Compiling syntax is not itself evaluation. The soundness
and work theorems for this compiler are in the next module; general recursive
fork application is outside the spine fragment.
-/
import TreeCalculus.IxLazySpineOpen
import TreeCalculus.IxTreeComonoidCompile

namespace TreeCalculus.Ix.Lazy

/-- Arity-preserving erasure of kind tags. -/
def skeletonKind : Kind → TC.Kind
  | .old k => k | .P => .F | .N => .S

/-- Forget suspension tags, preserving each cell's arity and all graph data. -/
def skeleton : Polar.Morphism lazySig TC.treeSig where
  kind := skeletonKind
  arity := by intro k; cases k <;> rfl

/-- Arity maps also reflect the substrate invariants; injectivity is unnecessary. -/
theorem wf_reflect {S U : Signature} (f : Polar.Morphism S U) {N : Net S}
    (hw : WF (f.net N)) : WF N := by
  constructor
  · obtain ⟨ns, hn⟩ := hw.finite
    exact ⟨ns, fun a => by simpa [Polar.Morphism.net] using hn a⟩
  · exact hw.wiring
  · intro p
    exact (hw.coverage p).trans (f.hasPort_iff N p)
  · intro a b ha hb hab
    exact hw.tidy a b (by simpa [Polar.Morphism.net] using ha)
      (by simpa [Polar.Morphism.net] using hb) hab

/-- Consecutive store, generalized from the eager compiler to lazy kinds. -/
def syntaxStore : List Kind → Nat → Name → Option Kind
  | [], _, _ => none
  | k :: ks, i, a => if a = .base i then some k else syntaxStore ks (i + 1) a

theorem syntaxStore_skeleton (ks : List Kind) (i : Nat) (a : Name) :
    (syntaxStore ks i a).map skeletonKind = TC.baseStore (ks.map skeletonKind) i a := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih => by_cases h : a = .base i <;>
      simp [syntaxStore, TC.baseStore, List.map_cons, h, ih]

theorem syntaxStore_bound {ks : List Kind} {start : Nat} {n : Name} {k : Kind}
    (h : syntaxStore ks start n = some k) :
    ∃ i, n = .base i ∧ start ≤ i ∧ i < start + ks.length := by
  induction ks generalizing start with
  | nil => cases h
  | cons c cs ih =>
    simp only [syntaxStore] at h
    split at h
    · rename_i he
      exact ⟨start, he, Nat.le_refl _, by simp⟩
    · obtain ⟨i, hn, hl, hu⟩ := ih h
      exact ⟨i, hn, by omega, by simp only [List.length_cons]; omega⟩

theorem syntaxStore_support (ks : List Kind) (start : Nat) (n : Name) :
    (syntaxStore ks start n).isSome ↔
      n ∈ (List.range' start ks.length).map Name.base := by
  induction ks generalizing start with
  | nil => simp [syntaxStore]
  | cons k ks ih =>
    by_cases he : n = .base start
    · simp [syntaxStore, he, List.range'_succ]
    · simpa [syntaxStore, he, List.range'_succ] using ih (start + 1)

theorem syntaxStore_append_left {ks ls : List Kind} {i : Nat} {a : Name} {k : Kind}
    (h : syntaxStore ks i a = some k) : syntaxStore (ks ++ ls) i a = some k := by
  induction ks generalizing i with
  | nil => cases h
  | cons c cs ih =>
    by_cases he : a = .base i
    · simpa [syntaxStore, he] using h
    · simp only [List.cons_append, syntaxStore, ite_eq_right he] at h ⊢
      exact ih h

theorem syntaxStore_append_right {ks ls : List Kind} {i : Nat} {a : Name} {k : Kind}
    (h : syntaxStore ls (i + ks.length) a = some k) : syntaxStore (ks ++ ls) i a = some k := by
  induction ks generalizing i with
  | nil => simpa using h
  | cons c cs ih =>
    have he : a ≠ .base i := by
      intro he
      obtain ⟨j, hj, hl, _⟩ := syntaxStore_bound h
      rw [he] at hj
      simp only [Name.base.injEq] at hj
      simp only [List.length_cons] at hl
      omega
    simp only [List.cons_append, syntaxStore, ite_eq_right he]
    apply ih
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem syntaxStore_cons_tail {ks : List Kind} {i : Nat} {a : Name} {k c : Kind}
    (h : syntaxStore ks (i + 1) a = some k) : syntaxStore (c :: ks) i a = some k := by
  have he : a ≠ .base i := by
    intro he
    obtain ⟨j, hj, hl, _⟩ := syntaxStore_bound h
    rw [he] at hj
    simp only [Name.base.injEq] at hj
    omega
  simpa [syntaxStore, he] using h

/-- Constructor erasure used only to reuse the eager compiler's wiring proofs. -/
def Syntax.erasure : Syntax → Tree
  | .leaf => .leaf
  | .stem s => .stem s.erasure
  | .binary _ s t => .fork s.erasure t.erasure

/-- Store P at suspended binary nodes and F at constructor binary nodes. -/
def Syntax.kinds : Syntax → List Kind
  | .leaf => [.old .L]
  | .stem s => .old .S :: s.kinds
  | .binary tag s t => binaryKind tag :: (s.kinds ++ t.kinds)

theorem Syntax.kinds_skeleton (s : Syntax) :
    s.kinds.map skeletonKind = (TC.ofTree s.erasure).kinds := by
  induction s with
  | leaf => rfl
  | stem s ih => simp [Syntax.kinds, Syntax.erasure, TC.ofTree, TC.Code.kinds, List.map_cons, ih, skeletonKind]
  | binary tag s t ihs iht =>
    cases tag <;> simp [Syntax.kinds, Syntax.erasure, TC.ofTree, TC.Code.kinds,
      List.map_cons, List.map_append, ihs, iht, skeletonKind, binaryKind]

theorem Syntax.kinds_length (s : Syntax) :
    s.kinds.length = (TC.ofTree s.erasure).kinds.length := by
  exact (List.length_map skeletonKind).symm.trans (congrArg List.length s.kinds_skeleton)

/-- Exact preorder support of stored syntax. -/
def Syntax.names (s : Syntax) (i : Nat) : List Name :=
  (List.range' i s.kinds.length).map Name.base

/-- The actual edges are the eager constructor edges with identical port slots. -/
def Syntax.links (s : Syntax) (i : Nat) (q : Port) : List (Port × Port) :=
  TC.ofTreeLinks s.erasure i q

/-- Build a nested suspended region from the finite store and eager edge list. -/
theorem syntax_region (s : Syntax) (i : Nat) (q : Port) (N : Net lazySig)
    (hs : ∀ a k, syntaxStore s.kinds i a = some k → N.agents a = some k)
    (hw : ∀ p r, (p, r) ∈ s.links i q → N.wire p = some r) :
    RegionShape N q s (s.names i) := by
  induction s generalizing i q with
  | leaf =>
    exact .leaf (hw _ _ (by simp [Syntax.links, Syntax.erasure, TC.ofTreeLinks,
      TC.ofTree, TC.Code.links])) (hs _ _ (by simp [Syntax.kinds, syntaxStore]))
  | stem s ih =>
    have hp := hw q (.principal (.base i)) (by
      simp [Syntax.links, Syntax.erasure, TC.ofTreeLinks, TC.ofTree, TC.Code.links])
    have hk := hs (.base i) (.old .S) (by simp [Syntax.kinds, syntaxStore])
    have ht := ih (i + 1) (.auxiliary (.base i) 0)
      (fun a k ha => hs a k (syntaxStore_cons_tail ha))
      (fun p r hpr => hw p r (by
        simpa [Syntax.links, Syntax.erasure, TC.ofTreeLinks, TC.ofTree, TC.Code.links]
          using Or.inr hpr))
    simpa [Syntax.names, Syntax.kinds, List.length_cons, List.length_append, List.range'_succ] using RegionShape.stem hp hk ht
  | binary tag s t ihs iht =>
    have hp := hw q (.principal (.base i)) (by
      simp [Syntax.links, Syntax.erasure, TC.ofTreeLinks, TC.ofTree, TC.Code.links])
    have hk := hs (.base i) (binaryKind tag) (by simp [Syntax.kinds, syntaxStore])
    have tail : ∀ a k, syntaxStore (s.kinds ++ t.kinds) (i + 1) a = some k →
        N.agents a = some k := fun a k ha => hs a k (syntaxStore_cons_tail ha)
    have ht := ihs (i + 1) (.auxiliary (.base i) 0)
      (fun a k ha => tail a k (syntaxStore_append_left ha))
      (fun p r hpr => hw p r (by
        simp only [Syntax.links, Syntax.erasure, TC.ofTreeLinks, TC.ofTree, TC.Code.links,
          List.mem_cons, List.mem_append] at hpr ⊢
        exact .inr (.inl hpr)))
    have hu := iht (i + 1 + s.kinds.length) (.auxiliary (.base i) 1)
      (fun a k ha => tail a k (syntaxStore_append_right ha))
      (fun p r hpr => hw p r (by
        simp only [Syntax.links, Syntax.erasure, TC.ofTreeLinks, TC.ofTree, TC.Code.links,
          List.mem_cons, List.mem_append, ← s.kinds_length] at hpr ⊢
        exact .inr (.inr hpr)))
    simpa [Syntax.names, Syntax.kinds, List.length_cons, List.length_append, List.range'_succ, List.range'_append_1,
      ← List.map_append] using RegionShape.binary hp hk ht hu

/-- A suspended syntax tree at D, with both value copies exposed as outputs. -/
def spineCompile (s : Spine) : Net lazySig where
  agents := syntaxStore (.old .D :: s.syntax.kinds) 0
  wire := wireOf ([((.free 0 : Port), .auxiliary (.base 0) 0),
    (.free 1, .auxiliary (.base 0) 1)] ++ s.syntax.links 1 (.principal (.base 0)))
  interface := 2
  loops := 0

/-- Erasing tags yields the established, well-formed eager duplication graph. -/
theorem spineCompile_skeleton (s : Spine) :
    skeleton.net (spineCompile s) = TC.Comonoid.duplicateTm (.value s.syntax.erasure) := by
  apply Net.ext'
  · intro a
    change (syntaxStore (.old .D :: s.syntax.kinds) 0 a).map skeletonKind = _
    rw [syntaxStore_skeleton]
    simp only [List.map_cons, Syntax.kinds_skeleton]
    rfl
  · intro p; rfl
  · rfl
  · rfl

/-- The nested suspended compiler meets every substrate invariant. -/
theorem spine_compile_wf (s : Spine) : WF (spineCompile s) := by
  apply wf_reflect skeleton
  rw [spineCompile_skeleton]
  exact TC.Comonoid.duplicateTm_wf _

/-- Exact original support, including its demand duplicator. -/
theorem spine_compile_support (s : Spine) (a : Name) :
    ((spineCompile s).agents a).isSome ↔ a ∈ .base 0 :: s.syntax.names 1 := by
  change (syntaxStore (.old .D :: s.syntax.kinds) 0 a).isSome ↔ _
  rw [syntaxStore_support]
  change a ∈ (.base 0 :: s.syntax.names 1) ↔ a ∈ (.base 0 :: s.syntax.names 1)
  rfl

/-- The stored syntax at the compiler's D includes every nested suspension. -/
theorem spine_compile_region (s : Spine) :
    Region (spineCompile s) (.principal (.base 0)) s.syntax (s.syntax.names 1) := by
  have edges : ∀ p q, (p, q) ∈ s.syntax.links 1 (.principal (.base 0)) →
      (spineCompile s).wire p = some q := by
    intro p q hpq
    apply TC.wireOf_edge _ (List.mem_append_right _ hpq)
    have lin := TC.Comonoid.duplicateTm_ports (.value s.syntax.erasure)
    apply lin.nodup_iff.mpr
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨by decide, ?_⟩
      intro hm
      obtain ⟨i, hi, _, _⟩ := TC.basePorts_owner hm
      cases hi
    · refine List.nodup_cons.mpr ⟨?_, TC.basePorts_nodup _ _⟩
      intro hm
      obtain ⟨i, hi, _, _⟩ := TC.basePorts_owner hm
      cases hi
  have shape := syntax_region s.syntax 1 (.principal (.base 0)) (spineCompile s)
    (fun a k ha => syntaxStore_cons_tail ha) edges
  apply shape.at_sink _ (show (spineCompile s).agents (.base 0) = some (.old .D) from rfl) rfl rfl
  exact List.Pairwise.map Name.base (fun _ _ hn he => hn (Name.base.inj he)) List.nodup_range'

/-- The same syntax compiler uses the new call-by-need dispatcher plane. -/
def Need.compileSpine (s : Spine) : Net Need.needSig := Need.dispatchTranslation.net (spineCompile s)

end TreeCalculus.Ix.Lazy

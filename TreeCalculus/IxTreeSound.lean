/-
# Eager results, run consequences, and explicit local simulation obligations

**`Output`** requires a distinct constructor region at free zero, exact agent
support, and zero scalar loops. **`output_normal`** proves that such a result
is normal, and `output_readback` proves its readback. `finishing_run_bound`,
`finishing_run_unique`, and `finishing_run_no_infinite` state the full
schedule consequences once a finishing run has been constructed.

`LocalChange` records exact agent replacement, untouched external wires, and
loop preservation. **`CopySoundness`**, **`EraseSoundness`**, and
**`LocalApplicationSoundness`** state the context-general local simulation
contracts, without postulating proofs of them.

Not proved here. The local simulation contracts receive their proofs in
`IxTreeCopyAll`, `IxTreeEraseAll`, and `IxTreeApplication`. The run consequences
below reduce compiled soundness to local simulation; `IxTreeEager` assembles
the unconditional theorem, including S.
-/
import TreeCalculus.IxTreeInputs

namespace TreeCalculus.Ix.TC

/-- A result has only its read-back region, and no scalar garbage. -/
def Output (N : Net treeSig) (t : Tree) : Prop :=
  ∃ ns, Region N (.free 0) t ns ∧
    (∀ a, (N.agents a).isSome ↔ a ∈ ns) ∧ N.loops = 0

theorem RegionShape.producers {N : Net treeSig} {q : Port} {t : Tree} {ns : List Name}
    (h : RegionShape N q t ns) :
    ∀ a ∈ ns, ∃ k, N.agents a = some k ∧ producer k = true := by
  induction h with
  | @leaf q c hw hk =>
    intro a ha
    have he : a = c := by simpa using ha
    subst a
    exact ⟨.L, hk, rfl⟩
  | @stem q c t cs hw hk ht ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ht
    · subst a; exact ⟨.S, hk, rfl⟩
    · exact ih a ht
  | @fork q c t u cs ds hw hk ht hu iht ihu =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ht
    · subst a; exact ⟨.F, hk, rfl⟩
    · rcases List.mem_append.mp ht with hl | hr
      · exact iht a hl
      · exact ihu a hr

theorem eagerTable_left_consumer {r : Rule treeSig} (hr : r ∈ eagerTable) :
    consumer r.left = true := by
  have h : ∀ r ∈ eagerTable, consumer r.left = true := by decide
  exact h r hr

/-- A net containing constructor agents only has no eager interaction. -/
theorem normal_of_producers {N : Net treeSig}
    (hp : ∀ a k, N.agents a = some k → producer k = true) : Normal eagerTable N := by
  intro M hs
  cases hs with
  | fire hr ha hb hw ho =>
    have hc := eagerTable_left_consumer hr
    have hh := hp _ _ ha
    simp [consumer, hh] at hc

/-- No garbage plus constructor readback implies normality; `WF` is unnecessary. -/
theorem output_normal {N : Net treeSig} {t : Tree} (h : Output N t) : Normal eagerTable N := by
  obtain ⟨ns, hr, he, _⟩ := h
  apply normal_of_producers
  intro a k ha
  have hp : (N.agents a).isSome := by rw [ha]; rfl
  obtain ⟨c, hc, hpc⟩ := hr.shape.producers a ((he a).mp hp)
  have hkc : k = c := Option.some.inj (ha.symm.trans hc)
  simpa only [hkc] using hpc

/-- A no-garbage result reads back at any sufficient depth fuel. -/
theorem output_readback {N : Net treeSig} {t : Tree} (h : Output N t)
    (fuel : Nat) (hf : treeDepth t < fuel) : readback N fuel (.free 0) = some t := by
  obtain ⟨ns, hr, _, _⟩ := h
  exact hr.shape.readback fuel hf

/-- Value compilation itself contains precisely the result tree and no garbage. -/
theorem ofTree_output (t : Tree) : Output (ofTree t).net t :=
  ⟨ofTreeNames t 0, ofTree_net_region t, ofTree_net_agents t, rfl⟩

/-- Every run from compiled inputs is bounded by any constructed finishing run
and extends to that same literal named result in the remaining number of steps. -/
theorem finishing_run_bound {f x v : Tree} {G C : Net treeSig} {n k : Nat}
    (h : Steps eagerTable (compile f x) n G) (ho : Output G v)
    (g : Steps eagerTable (compile f x) k C) :
    k ≤ n ∧ Steps eagerTable C (n - k) G :=
  eager_bound (compile_wf f x) h (output_normal ho) g

/-- All finishing runs from the same compiled inputs have the same length,
the same named net, and the same read-back value. -/
theorem finishing_run_unique {f x v w : Tree} {G H : Net treeSig} {n k : Nat}
    (h : Steps eagerTable (compile f x) n G) (ho : Output G v)
    (g : Steps eagerTable (compile f x) k H) (go : Output H w) :
    k = n ∧ H = G ∧ w = v := by
  obtain ⟨he, hn⟩ := eager_unique (compile_wf f x) h (output_normal ho) g (output_normal go)
  refine ⟨he, hn, ?_⟩
  subst H
  obtain ⟨ns, hr, _, _⟩ := ho
  obtain ⟨ms, hs, _, _⟩ := go
  exact hs.shape.functional hr.shape

/-- Once a no-garbage result is reached, infinite eager runs are impossible. -/
theorem finishing_run_no_infinite {f x v : Tree} {G : Net treeSig} {n : Nat}
    (h : Steps eagerTable (compile f x) n G) (ho : Output G v) :
    ¬ ∃ s : Nat → Net treeSig, s 0 = compile f x ∧
      ∀ i, Step eagerTable (s i) (s (i + 1)) :=
  eager_no_infinite_run (compile_wf f x) h (output_normal ho)

/-- Exact local replacement: old cells outside the result vanish; result cells
are present; genuinely new cells were absent; other stores and external wires
are unchanged. Loops and the external interface are preserved. -/
structure LocalChange (N G : Net treeSig) (before after : List Name) : Prop where
  removed : ∀ a ∈ before, a ∉ after → G.agents a = none
  present : ∀ a ∈ after, (G.agents a).isSome
  fresh : ∀ a ∈ after, a ∉ before → N.agents a = none
  agents : ∀ a, a ∉ before → a ∉ after → G.agents a = N.agents a
  wires : ∀ p q, N.wire p = some q →
    (∀ a ∈ before, p.owner ≠ some a) →
    (∀ a ∈ before, q.owner ≠ some a) → G.wire p = some q
  interface : G.interface = N.interface
  loops : G.loops = N.loops

/-- Local contract: D on a linear value region copies it in exactly its size,
leaves two disjoint regions, and changes nothing outside that local region. -/
def CopySoundness : Prop :=
  ∀ (N : Net treeSig) (d : Name) (t : Tree) (ns : List Name) (q₀ q₁ : Port),
    WF N → N.agents d = some .D → Region N (.principal d) t ns →
    (d :: ns).Nodup → q₀ ≠ q₁ →
    N.wire q₀ = some (.auxiliary d 0) → N.wire q₁ = some (.auxiliary d 1) →
    (∀ a ∈ d :: ns, q₀.owner ≠ some a ∧ q₁.owner ≠ some a) →
    ∃ G ns₀ ns₁, Steps eagerTable N (treeSize t) G ∧
      Region G q₀ t ns₀ ∧ Region G q₁ t ns₁ ∧ (ns₀ ++ ns₁).Nodup ∧
      LocalChange N G (d :: ns) (ns₀ ++ ns₁)

/-- Local contract: E on a linear value region removes exactly that region
and the eraser in exactly one interaction per constructor, without new loops. -/
def EraseSoundness : Prop :=
  ∀ (N : Net treeSig) (e : Name) (t : Tree) (ns : List Name),
    WF N → N.agents e = some .E → Region N (.principal e) t ns →
    (e :: ns).Nodup →
    ∃ G, Steps eagerTable N (treeSize t) G ∧ LocalChange N G (e :: ns) []

/-- Local contract: simulate any `Tree.Eval` derivation at an application cell
in any context, with exact support replacement and unchanged scalar loops.
The target need not be globally normal because the context may still reduce. -/
def LocalApplicationSoundness : Prop :=
  ∀ (N : Net treeSig) (a : Name) (f x v : Tree) (fs xs : List Name) (q : Port),
    WF N → N.agents a = some .A → Tree.Eval f x v →
    Region N (.principal a) f fs → Region N (.auxiliary a 0) x xs →
    (a :: (fs ++ xs)).Nodup → N.wire q = some (.auxiliary a 1) →
    (∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) →
    ∃ n G vs, Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (a :: (fs ++ xs)) vs

/-- Reducing the general eager soundness problem to its explicitly stated local
application obligation. No local simulation proof is supplied by this theorem. -/
theorem eager_sound_of_localApplication (localApp : LocalApplicationSoundness)
    {f x v : Tree} (he : Tree.Eval f x v) :
    ∃ n G, Steps eagerTable (compile f x) n G ∧ Normal eagerTable G ∧
      Output G v ∧ readback G (treeDepth v + 1) (.free 0) = some v := by
  obtain ⟨hf, hx, hn⟩ := compile_regions f x
  obtain ⟨n, G, vs, hrun, hv, hc⟩ := localApp (compile f x) (.base 0) f x v
    (ofTreeNames f 1) (ofTreeNames x (1 + (ofTree f).kinds.length)) (.free 0)
    (compile_wf f x) (compile_application f x) he hf hx hn (compile_result_wire f x)
    (by intro c _; simp [Port.owner])
  have hs : ∀ a, (G.agents a).isSome ↔ a ∈ vs := by
    intro a
    constructor
    · intro ha
      by_cases hv' : a ∈ vs
      · exact hv'
      · exfalso
        by_cases ho : a ∈ .base 0 :: (ofTreeNames f 1 ++
            ofTreeNames x (1 + (ofTree f).kinds.length))
        · rw [hc.removed a ho hv'] at ha
          cases ha
        · rw [hc.agents a ho hv'] at ha
          exact ho ((compile_agents f x a).mp ha)
    · exact hc.present a
  have hout : Output G v := ⟨vs, hv, hs, hc.loops.trans rfl⟩
  exact ⟨n, G, hrun, output_normal hout, hout, output_readback hout _ (by omega)⟩

end TreeCalculus.Ix.TC

/-
# Soundness of a nested-suspension fragment in the need table

**`Need.spine_sound`** constructs a finishing run of the new-dispatcher
`compileSpine` compiler, with two complete copies of the strict source value,
no additional agents, and zero loops. Its exact cost is twice the number of
stored applications plus the size of the value. **`Need.spine_every_run`**
extends every prefix to that same named output, identifies every finishing
length and result, and excludes infinite runs. Both outputs read back fully.

Not proved here. This compiler has two outputs to expose sharing. General
soundness of `Need.compile f x`, recursive fork/S/triage, and completeness
for programs lacking a strict evaluation remain open. A finite S example is
verified separately; it does not discharge those general obligations.
-/
import TreeCalculus.IxLazyCompile
import TreeCalculus.IxLazyOutput

namespace TreeCalculus.Ix.Lazy.Need

/-- Forget which dispatcher plane a consumer belongs to. -/
def forgetKind : Kind → Lazy.Kind
  | .old k => k
  | .A => .old .A | .T => .old .T | .Sel => .old .Sel | .D => .old .D | .N => .N

/-- The view retains all producer labels and all graph data. -/
def forget : Polar.Morphism needSig lazySig where
  kind := forgetKind
  arity := by intro k; cases k <;> rfl

theorem forget_dispatch (k : Lazy.Kind) : forgetKind (dispatchTranslation.kind k) = k := by
  cases k with
  | old k => cases k <;> rfl
  | P => rfl
  | N => rfl

/-- Unlike arbitrary signature morphisms, this translation is injective. -/
def dispatchEmbedding : Polar.Embedding lazySig needSig where
  toMorphism := dispatchTranslation
  injective := by
    intro a b he
    have h := congrArg forgetKind he
    exact (forget_dispatch a).symm.trans (h.trans (forget_dispatch b))

theorem forget_dispatch_net (N : Net lazySig) : forget.net (dispatchTranslation.net N) = N := by
  apply Net.ext'
  · intro a
    change ((N.agents a).map dispatchTranslation.kind).map forgetKind = N.agents a
    cases N.agents a with
    | none => rfl
    | some k => exact congrArg some (forget_dispatch k)
  · intro p; rfl
  · rfl
  · rfl

/-- Complete two-output value support, with no agents or scalar garbage. -/
def Outputs (N : Net needSig) (v : Tree) : Prop :=
  ∃ us ws, Region (forget.net N) (.free 0) (Syntax.ofTree v) us ∧
    Region (forget.net N) (.free 1) (Syntax.ofTree v) ws ∧
    (∀ a, (N.agents a).isSome ↔ a ∈ us ++ ws) ∧ N.loops = 0

/-- Actual constructor readback on the need signature. -/
def readback (N : Net needSig) (fuel : Nat) (q : Port) : Option Tree :=
  Lazy.readback (forget.net N) fuel q

theorem needTable_left_sink {r : Rule needSig} (hr : r ∈ needTable) :
    lazyPolarity.principal (forgetKind r.left) = false := by
  have h : ∀ r ∈ needTable, lazyPolarity.principal (forgetKind r.left) = false := by decide
  exact h r hr

/-- Exact producer-only output support excludes every rule's left consumer. -/
theorem outputs_normal {N : Net needSig} {v : Tree} (h : Outputs N v) : Normal needTable N := by
  obtain ⟨us, ws, hu, hv, exacts, _⟩ := h
  intro M hs
  cases hs with
  | @fire r a b hr ha hb hw ho =>
    have hm := (exacts _).mp (by rw [ha]; rfl)
    have hp : ∃ k, (forget.net N).agents a = some k ∧ lazyPolarity.principal k = true := by
      rcases List.mem_append.mp hm with hm | hm
      · exact hu.shape.producers _ hm
      · exact hv.shape.producers _ hm
    obtain ⟨k, hk, hpk⟩ := hp
    have he : forgetKind r.left = k := Option.some.inj
      ((congrArg (Option.map forgetKind) ha).symm.trans hk)
    have sink := needTable_left_sink hr
    rw [he] at sink
    rw [sink] at hpk
    cases hpk

/-- Both exposed outputs are fully normalized values. -/
theorem outputs_readback {N : Net needSig} {v : Tree} (h : Outputs N v)
    (fuel : Nat) (hf : TC.treeDepth v < fuel) :
    readback N fuel (.free 0) = some v ∧ readback N fuel (.free 1) = some v := by
  obtain ⟨_, _, hu, hv, _, _⟩ := h
  exact ⟨hu.shape.readback fuel hf, hv.shape.readback fuel hf⟩

/-- An infinite, explicitly defined fragment of the actual need table is sound.
The copy driver returns two copies and pays for evaluating its input once. -/
theorem spine_sound (s : Spine) :
    ∃ G, Steps needTable (compileSpine s) (2 * s.apps + s.value.size) G ∧
      Outputs G s.value ∧ Normal needTable G ∧
      readback G (TC.treeDepth s.value + 1) (.free 0) = some s.value ∧
      readback G (TC.treeDepth s.value + 1) (.free 1) = some s.value := by
  have hr := spine_compile_region s
  have hw := spine_compile_wf s
  have hd : (spineCompile s).agents (.base 0) = some (.old .D) := rfl
  obtain ⟨G, us, ws, hRun, hu, hv, _, hc⟩ := copy_spine s (spineCompile s) (.base 0)
    (s.syntax.names 1) (.free 0) (.free 1) hw hd hr
    (List.nodup_cons.mpr ⟨hr.shape.consumer_not_mem hd rfl, hr.distinct⟩)
    (by decide) rfl rfl (by intro a _; exact ⟨by simp [Port.owner], by simp [Port.owner]⟩)
  have exacts (a : Name) : (G.agents a).isSome ↔ a ∈ us ++ ws := by
    constructor
    · intro ha
      by_cases hn : a ∈ us ++ ws
      · exact hn
      · exfalso
        by_cases hb : a ∈ .base 0 :: s.syntax.names 1
        · rw [hc.removed a hb hn] at ha
          cases ha
        · rw [hc.agents a hb hn] at ha
          exact hb ((spine_compile_support s a).mp ha)
    · exact hc.present a
  have out : Outputs (dispatchTranslation.net G) s.value := by
    refine ⟨us, ws, ?_, ?_, ?_, hc.loops⟩
    · rw [forget_dispatch_net]; exact hu
    · rw [forget_dispatch_net]; exact hv
    · intro a
      simpa [Polar.Morphism.net] using exacts a
  have hs := dispatchEmbedding.steps_map (fun _ hr => spineTable_need hr) hRun.steps
  have read := outputs_readback out (TC.treeDepth s.value + 1) (by omega)
  exact ⟨dispatchTranslation.net G,
    by
      have he : s.apps + s.apps + s.value.size = 2 * s.apps + s.value.size := by omega
      rw [he] at hs
      exact hs,
    out, outputs_normal out, read.1, read.2⟩

/-- Every scheduling order finishes with complete value support and the same
body-once cost; no evaluation hypothesis is hidden in the fragment. -/
theorem spine_every_run (s : Spine) :
    ∃ G, Steps needTable (compileSpine s) (2 * s.apps + s.value.size) G ∧ Outputs G s.value ∧
      (∀ k C, Steps needTable (compileSpine s) k C →
        k ≤ 2 * s.apps + s.value.size ∧
          Steps needTable C (2 * s.apps + s.value.size - k) G) ∧
      (∀ k H, Steps needTable (compileSpine s) k H → Normal needTable H →
        k = 2 * s.apps + s.value.size ∧ H = G) ∧
      ¬ ∃ f : Nat → Net needSig, f 0 = compileSpine s ∧
        ∀ i, Step needTable (f i) (f (i + 1)) := by
  obtain ⟨G, hs, ho, hn, _, _⟩ := spine_sound s
  have hw := dispatchTranslation.wf (spine_compile_wf s)
  exact ⟨G, hs, ho,
    fun _ _ hr => Steps.bound needTable_wellFormed needTable_deterministic hw hs hn hr,
    fun _ _ hr hnormal => Steps.unique needTable_wellFormed needTable_deterministic hw hs hn hr hnormal,
    Ix.no_infinite_run needTable_wellFormed needTable_deterministic hw hs hn⟩

end TreeCalculus.Ix.Lazy.Need

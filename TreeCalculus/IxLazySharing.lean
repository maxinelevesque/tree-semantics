/-
# Operational attribution of body work and constructor-copy work

`SpineAudit` records a charge and the actual F3 label for every step;
the charge is checked against the rule fired. **`SpineRun.audit`** exhibits
exactly the recorded numbers of D/P, A/L, and constructor-copy events.
`attribution` credits D/P to the consumed suspension and A/L to the P parent
of its newly created A. **`Need.spine_sharing`** gives a body-work
theorem, positive when apps > 0, for arbitrarily nested applications: two demanded value copies cost
2*apps + size(value), with apps forcings, rather than two evaluations.
The certified body labels retain their work in every finishing schedule.

Not proved here. The arbitrary-k interface `sharing_with_copy_tail` requires
an actual copy-only tail certificate. Construction of arbitrary S fanout
contexts and general recursive S soundness remain open. The unconditional
compiler theorem here exposes two copies. No application-key memoization or
Lévy-family optimality is claimed. The call-by-name counterexample is separate.
-/
import TreeCalculus.IxLazySpineSound
import TreeCalculus.IxLazyEvents

namespace TreeCalculus.Ix.Lazy

local instance : DecidableEq lazySig.Kind := lazySig.kindDecEq

/-- Operational classes, determined by the fired rule. -/
inductive SpineCharge where
  | forcing | applying | copying
  deriving DecidableEq, Repr

abbrev SpineAudit := List (SpineCharge × Event.Label)

/-- Count actual labelled events in one of the three operational classes. -/
def auditCount (c : SpineCharge) (log : SpineAudit) : Nat :=
  (log.filter (fun e => e.1 == c)).length

/-- Each charged event carries a real enabled interaction of that class. -/
inductive AuditedSpineRun : Net lazySig → SpineAudit → Net lazySig → Prop where
  | nil (N) : AuditedSpineRun N [] N
  | force {N d p G es} : Enabled N spineForce d p →
      AuditedSpineRun (fire N spineForce d p) es G →
      AuditedSpineRun N ((.forcing, (d, p)) :: es) G
  | apply {N a l G es} : Enabled N spineAL a l →
      AuditedSpineRun (fire N spineAL a l) es G →
      AuditedSpineRun N ((.applying, (a, l)) :: es) G
  | copy {N r d p G es} : r ∈ [spineDL, spineDS] → Enabled N r d p →
      AuditedSpineRun (fire N r d p) es G →
      AuditedSpineRun N ((.copying, (d, p)) :: es) G

theorem AuditedSpineRun.append {N M G : Net lazySig} {es fs : SpineAudit}
    (h : AuditedSpineRun N es M) (g : AuditedSpineRun M fs G) :
    AuditedSpineRun N (es ++ fs) G := by
  induction h with
  | nil => exact g
  | force he _ ih => exact .force he (ih g)
  | apply he _ ih => exact .apply he (ih g)
  | copy hr he _ ih => exact .copy hr he (ih g)

/-- Tags erase to the original event semantics. -/
theorem AuditedSpineRun.events {N G : Net lazySig} {es : SpineAudit}
    (h : AuditedSpineRun N es G) : Event.Run spineTable N (es.map Prod.snd) G := by
  induction h with
  | nil => exact .nil _
  | force he _ ih => exact .cons (.fire (by simp [spineTable]) he) ih
  | apply he _ ih => exact .cons (.fire (by simp [spineTable]) he) ih
  | @copy N r d p G es hr he _ ih =>
    have hm : r ∈ spineTable := by
      simpa [spineTable] using (List.mem_append_left [spineAL, spineForce] hr)
    exact .cons (.fire hm he) ih

/-- Checked aggregate counts can always be expanded to actual labelled steps. -/
theorem SpineRun.audit {N G : Net lazySig} {f a c : Nat} (h : SpineRun N f a c G) :
    ∃ es, AuditedSpineRun N es G ∧ auditCount .forcing es = f ∧
      auditCount .applying es = a ∧ auditCount .copying es = c := by
  induction h with
  | refl => exact ⟨[], .nil _, rfl, rfl, rfl⟩
  | force he => exact ⟨[(_, _)], .force he (.nil _), rfl, rfl, rfl⟩
  | apply he => exact ⟨[(_, _)], .apply he (.nil _), rfl, rfl, rfl⟩
  | copy hr he => exact ⟨[(_, _)], .copy hr he (.nil _), rfl, rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨es, he, hef, hea, hec⟩ := ih₁
    obtain ⟨fs, hf, hff, hfa, hfc⟩ := ih₂
    exact ⟨es ++ fs, he.append hf,
      by simp [auditCount, List.filter_append, ← hef, ← hff],
      by simp [auditCount, List.filter_append, ← hea, ← hfa],
      by simp [auditCount, List.filter_append, ← hec, ← hfc]⟩

/-- Body work is credited to the suspension consumed by D/P, or to the
suspension parent of the fresh application created by that interaction. -/
def attribution : SpineCharge × Event.Label → Option Name
  | (.forcing, (_, p)) => some p
  | (.applying, (.made _ p 0, _)) => some p
  | _ => none

/-- A/L on the A just created by D/P has the same suspension attribution. -/
theorem forced_application_attribution (d p l : Name) :
    attribution (.applying, (.made d p 0, l)) = some p := rfl

/-- The rules used for a copy-only tail create neither A nor P. -/
theorem copy_rules_create_no_body {r : Rule lazySig} (hr : r ∈ [spineDL, spineDS]) :
    .P ∉ r.rhs.kinds ∧ .old .A ∉ r.rhs.kinds := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · change (Kind.P ∉ ([.old .L, .old .L] : List Kind)) ∧
      Kind.old .A ∉ ([.old .L, .old .L] : List Kind)
    decide
  · change (Kind.P ∉ ([.old .S, .old .S, .old .D] : List Kind)) ∧
      Kind.old .A ∉ ([.old .S, .old .S, .old .D] : List Kind)
    decide

/-- An explicit arbitrary-k composition interface. Each additional complete
value copy costs size(value); the body's forcing/application work is unchanged. -/
theorem sharing_with_copy_tail {N C G : Net lazySig} {s : Spine} {k : Nat}
    (h : SpineRun N s.apps s.apps s.value.size C)
    (tail : SpineRun C 0 0 (k * s.value.size) G) :
    SpineRun N s.apps s.apps ((k + 1) * s.value.size) G ∧
      Steps spineTable N (2 * s.apps + (k + 1) * s.value.size) G := by
  have all := SpineRun.seq h tail
  have h' : SpineRun N s.apps s.apps ((k + 1) * s.value.size) G := by
    simpa [Nat.add_mul, Nat.add_comm] using all
  exact ⟨h', by simpa [Nat.two_mul] using h'.steps⟩

namespace Need

/-- Preserve actual event labels when moving a fragment run to the need table. -/
theorem spine_event_map {N G : Net lazySig} {es : List Event.Label}
    (h : Event.Run spineTable N es G) :
    Event.Run needTable (dispatchTranslation.net N) es (dispatchTranslation.net G) := by
  induction h with
  | nil => exact .nil _
  | @cons N M G e es hs _ ih =>
    cases hs with
    | @fire r a b hr he =>
      rw [dispatchTranslation.fire_map] at ih
      exact .cons (.fire (spineTable_need hr)
        ⟨congrArg (Option.map dispatchTranslation.kind) he.left,
          congrArg (Option.map dispatchTranslation.kind) he.right, he.joined,
          dispatchEmbedding.oriented he.oriented⟩) ih

/-- Two demanded copies of any nontrivial nested spine perform its body once.
The audit witnesses the rules, labels, forcings, applications, and copy volume. -/
theorem spine_sharing (s : Spine) :
    ∃ G log, AuditedSpineRun (spineCompile s) log G ∧
      auditCount .forcing log = s.apps ∧ auditCount .applying log = s.apps ∧
      auditCount .copying log = s.value.size ∧
      Event.Run needTable (compileSpine s) (log.map Prod.snd) (dispatchTranslation.net G) ∧
      Outputs (dispatchTranslation.net G) s.value := by
  have hr := spine_compile_region s
  have hd : (spineCompile s).agents (.base 0) = some (.old .D) := rfl
  obtain ⟨G, us, ws, hrun, hu, hv, _, hc⟩ := copy_spine s (spineCompile s) (.base 0)
    (s.syntax.names 1) (.free 0) (.free 1) (spine_compile_wf s) hd hr
    (List.nodup_cons.mpr ⟨hr.shape.consumer_not_mem hd rfl, hr.distinct⟩)
    (by decide) rfl rfl (by intro a _; exact ⟨by simp [Port.owner], by simp [Port.owner]⟩)
  obtain ⟨log, audit, hf, ha, hcop⟩ := hrun.audit
  refine ⟨G, log, audit, hf, ha, hcop, spine_event_map audit.events, us, ws, ?_, ?_, ?_, hc.loops⟩
  · rw [forget_dispatch_net]; exact hu
  · rw [forget_dispatch_net]; exact hv
  · intro a
    simp only [Polar.Morphism.net, Option.isSome_map]
    change (G.agents a).isSome ↔ a ∈ us ++ ws
    constructor
    · intro hp
      by_cases hn : a ∈ us ++ ws
      · exact hn
      · exfalso
        by_cases hb : a ∈ .base 0 :: s.syntax.names 1
        · rw [hc.removed a hb hn] at hp
          cases hp
        · rw [hc.agents a hb hn] at hp
          exact hb ((spine_compile_support s a).mp hp)
    · exact hc.present a

/-- Body work is a set of actual event labels from the checked audit. -/
def bodyLabels (log : SpineAudit) : List Event.Label :=
  (log.filter (fun e => e.1 != .copying)).map Prod.snd

/-- Charge any schedule only for the body labels in the witnessed evaluation. -/
def attributedWork (body es : List Event.Label) : Nat :=
  (es.filter (fun e => decide (e ∈ body))).length

/-- Filtering a duplicate-free event list by a sublist charges that sublist
exactly once. The sublist consists of actual events, not an assumed cost. -/
theorem attributedWork_sublist {body es : List Event.Label} (hn : es.Nodup)
    (hs : body.Sublist es) : attributedWork body es = body.length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (hn.filter _) (hn.sublist hs)).mpr
  intro e
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hs.subset h, h⟩⟩

theorem bodyLabels_length (log : SpineAudit) :
    (bodyLabels log).length = auditCount .forcing log + auditCount .applying log := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨tag, label⟩
    simp only [bodyLabels, auditCount, List.length_map] at ih
    cases tag <;> simp [bodyLabels, auditCount, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Event-permutation invariance makes attributed work schedule independent. -/
theorem attributedWork_invariant {N G H : Net needSig} {es fs : List Event.Label}
    (hw : WF N) (h : Event.Run needTable N es G) (hg : Normal needTable G)
    (g : Event.Run needTable N fs H) (hh : Normal needTable H) (body : List Event.Label) :
    attributedWork body es = attributedWork body fs := by
  exact ((h.perm needTable_wellFormed needTable_deterministic hw hg g hh).filter _).length_eq

/-- The same body work and total work occur in every finishing order.
The source fragment has arbitrarily many nested suspensions, while the
coefficient of its body work is one for two exposed copies. The audit
certificate is exported, so the charges in `log` are tied to the rules fired. -/
theorem spine_sharing_every_schedule (s : Spine) :
    ∃ G log, Outputs G s.value ∧
      (∃ C, G = dispatchTranslation.net C ∧ AuditedSpineRun (spineCompile s) log C) ∧
      auditCount .forcing log = s.apps ∧ auditCount .applying log = s.apps ∧
      auditCount .copying log = s.value.size ∧
      Event.Run needTable (compileSpine s) (log.map Prod.snd) G ∧
      (∀ H es, Event.Run needTable (compileSpine s) es H → Normal needTable H →
        cost es = 2 * s.apps + s.value.size ∧ attributedWork (bodyLabels log) es = 2 * s.apps) := by
  obtain ⟨C, log, audit, hf, ha, hc, run, out⟩ := spine_sharing s
  have hw := dispatchTranslation.wf (spine_compile_wf s)
  have normal := outputs_normal out
  have nd := run.nodup needTable_wellFormed hw
  have sub : (bodyLabels log).Sublist (log.map Prod.snd) :=
    List.Sublist.map Prod.snd List.filter_sublist
  have bodyWork := attributedWork_sublist nd sub
  have bodyCount : (bodyLabels log).length = 2 * s.apps := by
    rw [bodyLabels_length, hf, ha]
    omega
  obtain ⟨G, hs, _, hn, _, _⟩ := spine_sound s
  refine ⟨dispatchTranslation.net C, log, out, ⟨C, rfl, audit⟩, hf, ha, hc, run, ?_⟩
  intro H es hr hnormal
  constructor
  · exact cost_eq_finishing_steps hw hr hnormal hs hn
  · have equal := attributedWork_invariant hw run normal hr hnormal (bodyLabels log)
    exact equal.symm.trans (bodyWork.trans bodyCount)

end Need

end TreeCalculus.Ix.Lazy

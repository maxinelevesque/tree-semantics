/-
# Record-labelled forward steps and the remaining loop obligation

`RecordedStep` labels an actual history interaction by the residual it
creates. `every_step_recorded` supplies this label for every `Ix.Step`, and
`RecordedStep.record_present` checks that it denotes a genuine residual.
**`LabelledLoopOn`** states the corrected global injectivity specification:
the reduct isomorphism must send the chosen new record to the chosen new
record. **`compiled_first_loop`** proves it for initial compiled circuits
in arbitrary compiled context; `paired_local_loop` retains the freely
framed, externally paired local result.

Not proved here. `LabelledLoopOn` for arbitrary intermediate reachable
states is an explicit open obligation. The cap-label invariant recovers
the compiled input, but has not been shown to reconstruct every intermediate
ordinary wire. Unlabelled predecessor uniqueness is false; a concurrent
history does not select a unique last event. RevTC is deferred.
-/
import TreeCalculus.IxRevHistRecover

namespace TreeCalculus.Ix.Rev.Hist

/-- Label a firing by its newly created residual, rather than its schedule. -/
inductive RecordedStep : Net historySig → Net historySig → Name → Prop where
  | fire {N : Net historySig} {t : Tag} {a b : Name} :
      N.agents a = some t.rule.left → N.agents b = some t.rule.right →
      N.wire (.principal a) = some (.principal b) → Oriented t.rule a b →
      RecordedStep N (fire N t.rule a b) (.made a b 0)

theorem RecordedStep.step {N G : Net historySig} {rho : Name}
    (h : RecordedStep N G rho) : Step historyTable N G := by
  cases h with
  | @fire t _ _ ha hb hj ho => exact .fire t.mem_table ha hb hj ho

theorem every_step_recorded {N G : Net historySig} (h : Step historyTable N G) :
    ∃ rho, RecordedStep N G rho := by
  cases h with
  | fire hr ha hb hj ho =>
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, .fire ha hb hj ho⟩

theorem RecordedStep.record_present {N G : Net historySig} {rho : Name}
    (h : RecordedStep N G rho) : ∃ t, G.agents rho = some (.record t) := by
  cases h with
  | @fire t a b _ _ _ _ => exact ⟨t, fire_agents_created _ _ _ _ 0⟩

/-- The reversible-concurrency loop lemma, with the event to undo selected. -/
def LabelledLoopOn (admissible : Net historySig → Prop) : Prop :=
  ∀ (N M G H : Net historySig) (rho sigma : Name),
    admissible N → admissible M → WF N → WF M →
    RecordedStep N G rho → RecordedStep M H sigma →
    (∃ e : NetRenaming G H, e.forward rho = sigma) → NetIso N M

/-- An initial circuit may have many redexes; this theorem concerns its first
step, before any earlier history records exist. -/
theorem compiled_first_loop : LabelledLoopOn (fun N => ∃ c, N = compileCode c) := by
  intro N M G H rho sigma hn hm _ _ hs ht hi
  obtain ⟨c, rfl⟩ := hn
  obtain ⟨d, rfl⟩ := hm
  obtain ⟨e, _⟩ := hi
  exact compiled_inputs_recovered (.step hs.step (.refl _))
    (.step ht.step (.refl _)) ⟨e⟩

/-- The local loop needs the explicit paired boundary hypothesis from round a. -/
theorem paired_local_loop {s t : Tag}
    {p : FinitePerm (boundarySize s.rule)} {q : FinitePerm (boundarySize t.rule)}
    {G H : Net historySig} {rho sigma : Name}
    (hp : PairedFraming s p) (hq : PairedFraming t q)
    (hs : RecordedStep (framedSource s p) G rho)
    (ht : RecordedStep (framedSource t q) H sigma)
    (hi : ∃ e : NetRenaming G H, e.forward rho = sigma) :
    NetIso (framedSource s p) (framedSource t q) := by
  obtain ⟨e, _⟩ := hi
  exact paired_steps_injective hp hq hs.step ht.step ⟨e⟩

end TreeCalculus.Ix.Rev.Hist

/-
# Structural recovery of freely framed archive interactions

**`framedResult_iso_tag`** recovers the fired rule from a `NetIso` of two
local reducts, by locating the unique kind-labelled residual. No inspection
of a name's ancestry is used to identify a rule. **`framedResult_iso_archive`**
recovers every consumed archive attachment from the numbered ports of that
residual. **`framed_step_injective`** then recovers the source, up to
`NetIso`, when ordinary and archive free-boundary permutations are paired.
**`paired_steps_injective`** gives the same conclusion for any two actual
`Step historyTable` derivations from such sources. These recover exactly the
tag and complete boundary permutation. `PairedFraming` is an external
hypothesis, not yet a preserved invariant of arbitrary runs.
`canonicalFrame_paired` supplies such a framing for every one of the fifteen
rules; these hypotheses have concrete well-formed instances.

Not proved here. The sources have precisely one active pair and distinct
free boundary cables. This is not recovery in an arbitrary surrounding net,
nor a backwards interaction table. Preservation of a global pairing
invariant, seams for ordinary wire joins, and arbitrary-run projection
remain open. Whole compiled inputs are recovered separately, from the
archive cap, in `IxRevHistRecover`.
-/
import TreeCalculus.IxRevHist
import TreeCalculus.IxRevOpenFire

namespace TreeCalculus.Ix.Rev.Hist

/-- The old boundary port retained at a particular residual slot. -/
def Tag.archiveBoundary (t : Tag) (i : Nat) : Nat :=
  if i < t.leftArity + 1 then t.leftArity + i
  else 2 * t.leftArity + 1 + t.rightArity + (i - (t.leftArity + 1))

/-- Ordinary boundary indexing in the archive signature. -/
def Tag.ordinaryBoundary (t : Tag) (i : Nat) : Nat :=
  if i < t.leftArity then i else 2 * t.leftArity + 1 + (i - t.leftArity)

/-- Archive copy of an ordinary auxiliary boundary. -/
def Tag.shadowBoundary (t : Tag) (i : Nat) : Nat :=
  t.archiveBoundary (if i < t.leftArity then i + 1 else i + 2)

/-- Ordinary cables and their archive copies undergo the same permutation. -/
def PairedFraming (t : Tag) (p : FinitePerm (boundarySize t.rule)) : Prop :=
  ∀ i ∈ List.range (t.leftArity + t.rightArity),
    p.forward (t.shadowBoundary i) =
      t.leftArity + t.rightArity + p.forward (t.ordinaryBoundary i)

/-- A concrete pairing: ordinary cables first, then their copies, then the
two principal archive cables. -/
def Tag.frameList (t : Tag) : List Nat :=
  let m := t.leftArity + t.rightArity
  List.range t.leftArity ++ [2 * m] ++
    (List.range t.leftArity).map (fun i => m + i) ++
    (List.range t.rightArity).map (fun i => t.leftArity + i) ++ [2 * m + 1] ++
    (List.range t.rightArity).map (fun i => m + t.leftArity + i)

theorem Tag.frameList_perm (t : Tag) : t.frameList.Perm (List.range (boundarySize t.rule)) := by
  cases t <;> decide

/-- A total finite permutation with the indicated paired cable placement. -/
def canonicalFrame (t : Tag) : FinitePerm (boundarySize t.rule) :=
  finitePermOfList t.frameList_perm

/-- Every rule has a paired framing, including nullary erasure. -/
theorem canonicalFrame_paired (t : Tag) : PairedFraming t (canonicalFrame t) := by
  unfold PairedFraming
  cases t <;> decide

/-- Local freely cabled source. Its support and wiring are well formed. -/
abbrev framedSource (t : Tag) (p : FinitePerm (boundarySize t.rule)) : Net historySig :=
  openPair t.rule p

/-- The result of the specified single local interaction. -/
def framedResult (t : Tag) (p : FinitePerm (boundarySize t.rule)) : Net historySig :=
  fire (framedSource t p) t.rule (.base 0) (.base 1)

/-- The distinguished residual's name in these concrete representatives. -/
def residualName : Name := .made (.base 0) (.base 1) 0

theorem framedSource_wf (t : Tag) (p : FinitePerm (boundarySize t.rule)) :
    WF (framedSource t p) := openPair_wf t.rule p

/-- Every local source actually performs the recorded rule. -/
theorem framedSource_step (t : Tag) (p : FinitePerm (boundarySize t.rule)) :
    Step historyTable (framedSource t p) (framedResult t p) :=
  .fire t.mem_table (by simp [framedSource, openPair])
    (by simp [framedSource, openPair]) (by simp [framedSource, openPair]) (.inr (by decide))

theorem framedResult_wf (t : Tag) (p : FinitePerm (boundarySize t.rule)) :
    WF (framedResult t p) :=
  (framedSource_step t p).wf historyTable_wellFormed (framedSource_wf t p)

/-- The local source has only one unordered active pair, so every possible
table step has the specified reduct. No scheduling premise is added. -/
theorem framedSource_step_result {t : Tag} {p : FinitePerm (boundarySize t.rule)}
    {M : Net historySig} (h : Step historyTable (framedSource t p) M) :
    M = framedResult t p := by
  have hs := openPair_singleRedex t.rule p t.mem_table
  cases h with
  | fire hr ha hb hj ho =>
    have he : Enabled (framedSource t p) _ _ _ := ⟨ha, hb, hj, ho⟩
    exact same_pair_reduct historyTable_deterministic hr t.mem_table he
      ⟨hs.left, hs.right, hs.joined, hs.oriented⟩ (hs.only _ _ he.active)

/-- Exactly one newly created cell carries the fired tag. -/
theorem framedResult_record (t : Tag) (p : FinitePerm (boundarySize t.rule)) :
    (framedResult t p).agents residualName = some (.record t) := by
  exact fire_agents_created (framedSource t p) t.rule (.base 0) (.base 1) 0

/-- Record recognition uses the kind store, independently of the spelling
of the name supplied to it. -/
theorem framedResult_record_unique (s : Tag) (p : FinitePerm (boundarySize s.rule))
    {n : Name} {t : Tag} (h : (framedResult s p).agents n = some (.record t)) :
    t = s ∧ n = residualName := by
  have hn : ((framedResult s p).agents n).isSome := by rw [h]; rfl
  obtain ⟨k, rfl, _⟩ := openPair_fire_present s.rule p hn
  change (fire (openPair s.rule p) s.rule (.base 0) (.base 1)).agents _ = _ at h
  rw [fire_agents_created] at h
  have hks : s.rule.rhs.kinds = Kind.record s :: s.eager.rhs.kinds.map Kind.live := rfl
  rw [hks] at h
  cases k with
  | zero =>
    have he : s = t := Kind.record.inj (Option.some.inj h)
    exact ⟨he.symm, rfl⟩
  | succ k =>
    rw [List.getElem?_cons_succ, List.getElem?_map] at h
    obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.mp h
    cases hv

/-- Structural output isomorphism determines which of the fifteen rules fired. -/
theorem framedResult_iso_tag {s t : Tag}
    {p : FinitePerm (boundarySize s.rule)} {q : FinitePerm (boundarySize t.rule)}
    (h : NetIso (framedResult s p) (framedResult t q)) : s = t := by
  obtain ⟨e⟩ := h
  have hk := e.kinds residualName (by rw [framedResult_record]; rfl)
  rw [framedResult_record] at hk
  exact (framedResult_record_unique t q hk).1

/-- All consumed archive connections occupy declared numbered residual ports. -/
theorem Tag.archive_wire (t : Tag) :
    ∀ i ∈ List.range t.oldCount,
      wireOf t.rule.rhs.links (.cell 0 i) = some (.boundary (t.archiveBoundary i)) := by
  cases t <;> decide

theorem Tag.archive_port (t : Tag) :
    ∀ i ∈ List.range t.oldCount, RPort.cell 0 i ∈ t.rule.ports := by
  cases t <;> decide

/-- Firing keeps the complete ordered consumed archive interface visible. -/
theorem framedResult_archive (t : Tag) (p : FinitePerm (boundarySize t.rule))
    {i : Nat} (hi : i < t.oldCount) :
    (framedResult t p).wire (Port.cell residualName i) =
      some (.free (p.forward (t.archiveBoundary i))) := by
  have him := List.mem_range.mpr hi
  have hw := openPair_fire_wire t.rule p
    (historyTable_wellFormed t.rule t.mem_table) (t.archive_port i him)
  rw [t.archive_wire i him] at hw
  exact hw

/-- A reduct isomorphism preserves every consumed archive attachment.
The proof follows residual ports, rather than decoding canonical names. -/
theorem framedResult_iso_archive {t : Tag}
    {p q : FinitePerm (boundarySize t.rule)}
    (h : NetIso (framedResult t p) (framedResult t q)) {i : Nat} (hi : i < t.oldCount) :
    p.forward (t.archiveBoundary i) = q.forward (t.archiveBoundary i) := by
  obtain ⟨e⟩ := h
  have hk := e.kinds residualName (by rw [framedResult_record]; rfl)
  rw [framedResult_record] at hk
  have he := (framedResult_record_unique t q hk).2
  have hp : HasPort (framedResult t p) (Port.cell residualName i) :=
    ((framedResult_wf t p).coverage _).mp (by rw [framedResult_archive t p hi]; rfl)
  have hw := e.wiring _ hp
  have hm : mapPort e.forward (Port.cell residualName i) = Port.cell residualName i := by
    cases i <;> simp [Port.cell, mapPort, he]
  rw [hm, framedResult_archive t p hi, framedResult_archive t q hi] at hw
  exact (Port.free.inj (Option.some.inj hw)).symm

private theorem local_boundary_cases (t : Tag) :
    ∀ i ∈ List.range (boundarySize t.rule),
      (∃ j ∈ List.range t.oldCount, i = t.archiveBoundary j) ∨
      ∃ j ∈ List.range (t.leftArity + t.rightArity), i = t.ordinaryBoundary j := by
  cases t <;> decide

private theorem local_shadow_slot (t : Tag) :
    ∀ i ∈ List.range (t.leftArity + t.rightArity),
      (if i < t.leftArity then i + 1 else i + 2) < t.oldCount := by
  cases t <;> decide

private theorem local_paired_forward_eq {t : Tag} {p q : FinitePerm (boundarySize t.rule)}
    (hp : PairedFraming t p) (hq : PairedFraming t q)
    (h : NetIso (framedResult t p) (framedResult t q)) :
    ∀ i, i < boundarySize t.rule → p.forward i = q.forward i := by
  intro i hi
  rcases local_boundary_cases t i (List.mem_range.mpr hi) with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · exact framedResult_iso_archive h (List.mem_range.mp hj)
  · have hs := framedResult_iso_archive h (local_shadow_slot t j hj)
    change p.forward (t.shadowBoundary j) = q.forward (t.shadowBoundary j) at hs
    rw [hp j hj, hq j hj] at hs
    omega

/-- A source's free framing depends only on the permutation within its boundary. -/
theorem openPair_eq_of_forward {S : Signature} (r : Rule S)
    (p q : FinitePerm (boundarySize r))
    (h : ∀ i, i < boundarySize r → p.forward i = q.forward i) :
    openPair r p = openPair r q := by
  apply Net.ext'
  · intro n; rfl
  · intro x
    cases x with
    | principal n => rfl
    | auxiliary n i =>
      by_cases hl : n = .base 0 ∧ i < S.arity r.left
      · rw [show (openPair r p).wire (.auxiliary n i) = some (.free (p.forward i)) by
          simp [openPair, hl],
          show (openPair r q).wire (.auxiliary n i) = some (.free (q.forward i)) by
          simp [openPair, hl], h i (by unfold boundarySize; omega)]
      · by_cases hr : n = .base 1 ∧ i < S.arity r.right
        · simp only [openPair, ite_eq_right hl, ite_eq_left hr]
          rw [h _ (by unfold boundarySize; omega)]
        · simp [openPair, hl, hr]
    | free i =>
      by_cases hi : i < boundarySize r
      · have he : p.backward i = q.backward i := by
          have hp := h _ (p.backward_lt i hi)
          rw [p.right_inv] at hp
          have he := congrArg q.backward hp
          simpa only [q.left_inv] using he.symm
        simp [openPair, hi, he]
      · simp [openPair, hi]
  · rfl
  · rfl

/-- **Paired local steps are injective modulo structural net isomorphism.**
Both the rule tag and the complete ordinary boundary placement are recovered. -/
theorem framed_step_injective {s t : Tag}
    {p : FinitePerm (boundarySize s.rule)} {q : FinitePerm (boundarySize t.rule)}
    (hp : PairedFraming s p) (hq : PairedFraming t q)
    (h : NetIso (framedResult s p) (framedResult t q)) :
    NetIso (framedSource s p) (framedSource t q) := by
  have he := framedResult_iso_tag h
  subst t
  have hs := openPair_eq_of_forward s.rule p q (local_paired_forward_eq hp hq h)
  rw [show framedSource s p = framedSource s q from hs]
  exact NetIso.refl _

/-- **Any two actual steps from paired freely framed sources recover
isomorphic sources whenever their reducts are isomorphic.** -/
theorem paired_steps_injective {s t : Tag}
    {p : FinitePerm (boundarySize s.rule)} {q : FinitePerm (boundarySize t.rule)}
    {G H : Net historySig} (hp : PairedFraming s p) (hq : PairedFraming t q)
    (hs : Step historyTable (framedSource s p) G)
    (ht : Step historyTable (framedSource t q) H) (hi : NetIso G H) :
    NetIso (framedSource s p) (framedSource t q) := by
  rw [framedSource_step_result hs, framedSource_step_result ht] at hi
  exact framed_step_injective hp hq hi

end TreeCalculus.Ix.Rev.Hist

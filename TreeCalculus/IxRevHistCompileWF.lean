/-
# Well-formed archive compilation

**`closeArchive_wf`** verifies finite support, exact port coverage, involutive
wiring, and the ancestry antichain for an eager net with an archive frame.
**`compileTm_wf`** and **`compile_wf`** specialize it to closed programs and
tree applications. `compiled_records` starts the exact record ledger at zero.

Not proved here. Well-formed compilation alone does not prove eager
projection, global labelled predecessor recovery, or termination. RevTC is
deferred.
-/
import TreeCalculus.IxRevHistCompile

namespace TreeCalculus.Ix.Rev.Hist

private theorem compileWF_getElem_some {A : Type} (xs : List A) (i : Nat) :
    (xs[i]?).isSome ↔ i < xs.length := by
  cases he : xs[i]? with
  | none =>
    have hl : xs.length ≤ i := List.getElem?_eq_none_iff.mp he
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    omega
  | some a =>
    have hl := (List.getElem?_eq_some_iff.mp he).1
    simp [hl]

private theorem compileWF_aux_iff {S : Signature} {N : Net S} {n : Name}
    {k : S.Kind} (hk : N.agents n = some k) (i : Nat) :
    HasPort N (.auxiliary n i) ↔ i < S.arity k := by
  constructor
  · rintro ⟨v, hv, hi⟩
    have he : k = v := Option.some.inj (hk.symm.trans hv)
    subst v
    exact hi
  · intro hi; exact ⟨k, hk, hi⟩

theorem closeArchive_coverage {N : Net TC.treeSig} (hw : WF N)
    (f : ArchiveFrame N) (p : Port) :
    ((closeArchive N f).wire p).isSome ↔ HasPort (closeArchive N f) p := by
  cases p with
  | principal n =>
    by_cases hn : n = .base f.capIndex
    · subst n
      simp [closeArchive, Port.owner, HasPort, f.positive]
    · simpa [closeArchive, Port.owner, hn, archiveDecode, HasPort] using
        hw.coverage (.principal n)
  | auxiliary n i =>
    by_cases hn : n = .base f.capIndex
    · subst n
      have hk : (closeArchive N f).agents (.base f.capIndex) = some (.cap f.ports.length) := by
        simp [closeArchive]
      rw [compileWF_aux_iff hk]
      have hw' : ((closeArchive N f).wire (.auxiliary (.base f.capIndex) i)).isSome ↔
          i + 1 < f.ports.length := by
        simp [closeArchive, Port.owner]
      rw [hw']
      change i + 1 < f.ports.length ↔ i < f.ports.length - 1
      omega
    · cases he : N.agents n with
      | none =>
        have hnop : ¬ HasPort N (.auxiliary n i) := by simp [HasPort, he]
        have hnone := hw.wire_none_of_noPort _ hnop
        simp [closeArchive, Port.owner, hn, archiveDecode, he, hnone, HasPort]
      | some k =>
        have hc := (hw.coverage (.auxiliary n i)).trans (compileWF_aux_iff he i)
        have hk : (closeArchive N f).agents n = some (.live k) := by
          simp [closeArchive, hn, he]
        rw [compileWF_aux_iff hk]
        change ((closeArchive N f).wire (.auxiliary n i)).isSome ↔ i < 2 * TC.treeSig.arity k + 1
        by_cases hi : TC.treeSig.arity k ≤ i ∧ i ≤ 2 * TC.treeSig.arity k
        · have hew : (closeArchive N f).wire (.auxiliary n i) =
              some (Port.cell (.base f.capIndex) (f.ports.idxOf (Port.cell n (i - TC.treeSig.arity k)))) := by
            simp [closeArchive, Port.owner, hn, archiveDecode, he, hi]
          rw [hew]
          exact ⟨fun _ => by omega, fun _ => rfl⟩
        · have hew : (closeArchive N f).wire (.auxiliary n i) = N.wire (.auxiliary n i) := by
            simp [closeArchive, Port.owner, hn, archiveDecode, he, hi]
          rw [hew, hc]
          omega
  | free i => simpa [closeArchive, Port.owner, archiveDecode, HasPort] using
      hw.coverage (.free i)

private theorem compileWF_cap_wire {N : Net TC.treeSig} (f : ArchiveFrame N)
    {i : Nat} (hi : i < f.ports.length) :
    ∃ p, (closeArchive N f).wire (Port.cell (.base f.capIndex) i) = some p ∧
      (closeArchive N f).wire p = some (Port.cell (.base f.capIndex) i) ∧
      p ≠ Port.cell (.base f.capIndex) i := by
  let q := f.ports[i]
  have hq : q ∈ f.ports := List.getElem_mem hi
  have hl : f.ports[i]? = some q := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  refine ⟨archivePort N q, ?_, ?_, ?_⟩
  · rw [closeArchive_cap, hl]; rfl
  · rw [closeArchive_archive f hq, f.distinct.idxOf_getElem i hi]
  · intro he
    have ho := congrArg Port.owner he
    have howner : (archivePort N q).owner = q.owner := by cases q <;> rfl
    rw [howner, history_cell_owner] at ho
    exact f.cap_absent ((f.covers q).mp hq).1 ho

/-- Close a finite eager graph without changing any ordinary wire. -/
theorem closeArchive_wf {N : Net TC.treeSig} (hw : WF N) (f : ArchiveFrame N) :
    WF (closeArchive N f) := by
  have paired : ∀ p, ((closeArchive N f).wire p).isSome →
      ∃ q, (closeArchive N f).wire p = some q ∧
        (closeArchive N f).wire q = some p ∧ q ≠ p := by
    intro p hp
    by_cases hcap : p.owner = some (.base f.capIndex)
    · cases p with
      | free i => cases hcap
      | principal n =>
        have eq := Option.some.inj hcap
        subst n
        exact compileWF_cap_wire f f.positive
      | auxiliary n i =>
        have eq := Option.some.inj hcap
        subst n
        have hi : i + 1 < f.ports.length := by
          simpa [closeArchive, Port.owner, compileWF_getElem_some] using hp
        exact compileWF_cap_wire f hi
    · cases hd : archiveDecode N p with
      | some q =>
        obtain ⟨hq, he⟩ := archiveDecode_sound hd
        have hmem := (f.covers q).mpr hq
        have hi := List.idxOf_lt_length_of_mem hmem
        have hl : f.ports[f.ports.idxOf q]? = some q :=
          List.getElem?_eq_some_iff.mpr ⟨hi, List.getElem_idxOf hi⟩
        refine ⟨Port.cell (.base f.capIndex) (f.ports.idxOf q), ?_, ?_, ?_⟩
        · simp [closeArchive, hcap, hd]
        · rw [closeArchive_cap, hl, Option.map_some, he]
        · intro hh
          exact hcap (by rw [← hh, history_cell_owner])
      | none =>
        have hp' : (N.wire p).isSome := by simpa [closeArchive, hcap, hd] using hp
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hp'
        have hqp := hw.wiring.reverse hq
        have hport := (hw.coverage p).mp hp'
        have hqport := (hw.coverage q).mp (by rw [hqp]; rfl)
        exact ⟨q, (closeArchive_ordinary f hport).trans hq,
          (closeArchive_ordinary f hqport).trans hqp,
          fun he => hw.wiring.no_fixed (he ▸ hq)⟩
  constructor
  · obtain ⟨ns, hn⟩ := hw.finite
    refine ⟨.base f.capIndex :: ns, fun n => ?_⟩
    by_cases he : n = .base f.capIndex
    · simp [closeArchive, he]
    · simpa [closeArchive, he] using hn n
  · constructor
    · intro p q hpq
      obtain ⟨r, hr, hrev, _⟩ := paired p (by rw [hpq]; rfl)
      have eq := Option.some.inj (hr.symm.trans hpq)
      exact eq ▸ hrev
    · intro p hpp
      obtain ⟨q, hq, _, hne⟩ := paired p (by rw [hpp]; rfl)
      exact hne (Option.some.inj (hq.symm.trans hpp))
  · exact closeArchive_coverage hw f
  · intro a b ha hb hab
    by_cases hac : a = .base f.capIndex
    · subst a
      by_cases hbc : b = .base f.capIndex
      · exact hbc.symm
      · have hb' : (N.agents b).isSome := by simpa [closeArchive, hbc] using hb
        exact False.elim (f.apart b hb' hab)
    · by_cases hbc : b = .base f.capIndex
      · subst b
        simpa [Name.ancestors] using hab
      · exact hw.tidy a b (by simpa [closeArchive, hac] using ha)
          (by simpa [closeArchive, hbc] using hb) hab

theorem compileCode_wf (c : TC.Code) : WF (compileCode c) :=
  closeArchive_wf c.net_wf (codeFrame c)

theorem compileTm_wf (m : TC.Tm) : WF (compileTm m) := compileCode_wf _

theorem compile_wf (f x : Tree) : WF (compile f x) := compileCode_wf _

/-- All compiler cells have record weight zero, including the archive cap. -/
theorem closeArchive_records {N : Net TC.treeSig} (hw : WF N) (f : ArchiveFrame N) :
    Ledger.count recordWeight (closeArchive N f) = 0 := by
  obtain ⟨ns, hs⟩ := Ledger.support_exists (closeArchive_wf hw f)
  rw [Ledger.count_eq _ hs]
  unfold Ledger.total
  have he : ns.map (fun n => Ledger.cellWeight recordWeight ((closeArchive N f).agents n)) =
      ns.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro n _
    by_cases hn : n = .base f.capIndex
    · simp [closeArchive, hn, Ledger.cellWeight, recordWeight]
    · cases hk : N.agents n <;>
        simp [closeArchive, hn, hk, Ledger.cellWeight, recordWeight]
  rw [he]
  have hz : ∀ xs : List Name, (xs.map (fun _ => (0 : Int))).sum = 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simpa using ih
  exact hz ns

/-- Every compiled run has exactly its interaction count in residual cells. -/
theorem compiled_records {c : TC.Code} {G : Net historySig} {n : Nat}
    (h : Steps historyTable (compileCode c) n G) :
    Ledger.count recordWeight G = (n : Int) := by
  rw [records_steps (compileCode_wf c) h,
    show Ledger.count recordWeight (compileCode c) = 0 from
      closeArchive_records c.net_wf (codeFrame c), Int.zero_add]

end TreeCalculus.Ix.Rev.Hist

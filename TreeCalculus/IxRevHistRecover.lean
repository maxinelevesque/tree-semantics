/-
# Structural input recovery from capped history runs

`InputLabels` describes actual wires from ordered cap ports to the input
labels recognized by `Origin`. **`InputLabels.steps`** preserves this
physical invariant along arbitrary history runs. **`compiled_inputs_equal`**
proves that isomorphic endpoints of two finite compiled runs determine the
same input circuit; **`compiled_inputs_recovered`** gives `NetIso` of the
compiled inputs. Finishing is unnecessary. The cap stores only its arity;
labels are recovered from live and record kinds and numbered ports.

This is a compiled-input result for seam option (b), not an assumption that
the input or its code is a field of the final state. The source compiler is
F2's preorder circuit compiler, whose kind word has structural readback.

Not proved here. This invariant does not yet establish the record-labelled
loop lemma on intermediate nets, nor eager projection of arbitrary runs.
RevTC is deferred.
-/
import TreeCalculus.IxRevHistOrigin
import TreeCalculus.IxRevHistCode

namespace TreeCalculus.Ix.Rev.Hist

/-- Total port labelling; the fallback is unused on covered cell ports. -/
def eagerPortLabel (s : Name → Option TC.Kind) : Port → TC.Kind × Nat
  | .principal n => ((s n).getD .L, 0)
  | .auxiliary n i => ((s n).getD .L, i + 1)
  | .free _ => (.L, 0)

private theorem recover_basePortWord (ks : List TC.Kind) (start : Nat) :
    (TC.basePorts ks start).map (eagerPortLabel (TC.baseStore ks start)) = portWord ks := by
  induction ks generalizing start with
  | nil => rfl
  | cons k ks ih =>
    have head : (TC.cellPorts k start).map (eagerPortLabel (TC.baseStore (k :: ks) start)) =
        (List.range (TC.treeSig.arity k + 1)).map (fun i => (k, i)) := by
      cases k <;> simp [TC.cellPorts, TC.baseStore, eagerPortLabel, Option.getD,
        TC.treeSig, List.range_succ]
    have tail : (TC.basePorts ks (start + 1)).map
        (eagerPortLabel (TC.baseStore (k :: ks) start)) =
        (TC.basePorts ks (start + 1)).map (eagerPortLabel (TC.baseStore ks (start + 1))) := by
      apply List.map_congr_left
      intro p hp
      obtain ⟨i, ho, hi, _⟩ := TC.basePorts_owner hp
      cases p with
      | principal n =>
        have he : n = .base i := Option.some.inj ho
        subst n
        have hn : Name.base i ≠ .base start := by intro h; have := Name.base.inj h; omega
        simp [eagerPortLabel, TC.baseStore, hn]
      | auxiliary n j =>
        have he : n = .base i := Option.some.inj ho
        subst n
        have hn : Name.base i ≠ .base start := by intro h; have := Name.base.inj h; omega
        simp [eagerPortLabel, TC.baseStore, hn]
      | free j => cases ho
    rw [TC.basePorts, List.map_append, head, tail, ih]
    rfl

/-- The cap is wired to every input port label, in its declared order. -/
def InputLabels (N : Net historySig) (cap : Name) (word : List (TC.Kind × Nat)) : Prop :=
  N.agents cap = some (.cap word.length) ∧
    ∀ i k j, word[i]? = some (k, j) → OriginAt N (Port.cell cap i) k j

theorem closeArchive_inputLabels {N : Net TC.treeSig} (f : ArchiveFrame N) :
    InputLabels (closeArchive N f) (.base f.capIndex)
      (f.ports.map (eagerPortLabel N.agents)) := by
  constructor
  · simp [closeArchive]
  · intro i k j hl
    rw [List.getElem?_map] at hl
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hl
    have hcp := (f.covers p).mp (List.mem_of_getElem? hp)
    have hw : (closeArchive N f).wire (Port.cell (.base f.capIndex) i) =
        some (archivePort N p) := by rw [closeArchive_cap, hp]; rfl
    have horigin : Origin (closeArchive N f) (archivePort N p)
        (eagerPortLabel N.agents p).1 (eagerPortLabel N.agents p).2 := by
      have hn : ∀ n k, N.agents n = some k →
          (closeArchive N f).agents n = some (.live k) := by
        intro n k hk
        have hnc : n ≠ .base f.capIndex := by
          intro hh; subst n; rw [f.fresh] at hk; cases hk
        simp [closeArchive, hnc, hk]
      cases p with
      | principal n =>
        cases hk : N.agents n with
        | none => simp [CellPort, HasPort, hk] at hcp
        | some k =>
          simp only [archivePort, eagerPortLabel, hk, Option.getD]
          exact .live (hn n k hk) (j := 0) (by omega)
      | auxiliary n l =>
        obtain ⟨⟨k, hk, hi⟩, _⟩ := hcp
        simp only [archivePort, eagerPortLabel, hk, Option.getD]
        simpa only [Nat.add_assoc] using
          (Origin.live (hn n k hk) (j := l + 1) (by omega))
      | free l => cases hcp.2
    exact ⟨_, hw, by simpa only [he] using horigin⟩

theorem compileCode_inputLabels (c : TC.Code) :
    InputLabels (compileCode c) (.base c.kinds.length) (portWord c.kinds) := by
  have h := closeArchive_inputLabels (codeFrame c)
  change InputLabels (compileCode c) (.base c.kinds.length)
    ((TC.basePorts c.kinds 0).map (eagerPortLabel (TC.baseStore c.kinds 0))) at h
  rw [recover_basePortWord] at h
  exact h

/-- Input labels are an invariant of the actual run, with no scheduling premise. -/
theorem InputLabels.steps {N G : Net historySig} {cap : Name}
    {word : List (TC.Kind × Nat)} (h : InputLabels N cap word)
    (hw : WF N) {l : Nat} (hs : Steps historyTable N l G) : InputLabels G cap word := by
  refine ⟨(cap_steps_iff hw hs cap word.length).mpr h.1, ?_⟩
  intro i k j hl
  exact origin_steps hw hs (.inr ⟨_, h.1⟩) (history_cell_owner _ _) (h.2 i k j hl)

theorem compileCode_cap_unique (c : TC.Code) {n : Name} {i : Nat}
    (h : (compileCode c).agents n = some (.cap i)) :
    n = .base c.kinds.length ∧ i = (codeFrame c).ports.length := by
  by_cases hn : n = .base c.kinds.length
  · subst n
    have hcell : (compileCode c).agents (.base c.kinds.length) =
        some (.cap (codeFrame c).ports.length) := by
      simp [compileCode, closeArchive, codeFrame]
    rw [hcell] at h
    have he : (codeFrame c).ports.length = i :=
      Kind.cap.inj (Option.some.inj h)
    exact ⟨rfl, he.symm⟩
  · change (if n = .base c.kinds.length then _ else _) = _ at h
    rw [ite_eq_right hn] at h
    obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp h
    cases hk

/-- Two compatible label readings at the same cap determine the complete word. -/
theorem inputLabels_unique {N : Net historySig} {cap : Name}
    {xs ys : List (TC.Kind × Nat)} (hx : InputLabels N cap xs) (hy : InputLabels N cap ys) :
    xs = ys := by
  have hl : xs.length = ys.length :=
    Kind.cap.inj (Option.some.inj (hx.1.symm.trans hy.1))
  apply List.ext_getElem hl
  intro i hix hiy
  have hxi : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hix, rfl⟩
  have hyi : ys[i]? = some ys[i] := List.getElem?_eq_some_iff.mpr ⟨hiy, rfl⟩
  have he := (hx.2 i (xs[i]).1 (xs[i]).2 hxi).functional
    (hy.2 i (ys[i]).1 (ys[i]).2 hyi)
  exact Prod.ext he.1 he.2

/-- **Isomorphic finite history endpoints determine the original circuit.**
The proof follows ordered cap ports and residual slots, not canonical names. -/
theorem compiled_inputs_equal {c d : TC.Code} {G H : Net historySig} {n m : Nat}
    (hc : Steps historyTable (compileCode c) n G)
    (hd : Steps historyTable (compileCode d) m H) (hi : NetIso G H) : c = d := by
  obtain ⟨e⟩ := hi
  have wc := (compileCode_inputLabels c).steps (compileCode_wf c) hc
  have wd := (compileCode_inputLabels d).steps (compileCode_wf d) hd
  have wG := hc.wf historyTable_wellFormed (compileCode_wf c)
  have hk := (e.kinds (.base c.kinds.length) (by rw [wc.1]; rfl)).trans wc.1
  have hk' := (cap_steps_iff (compileCode_wf d) hd _ _).mp hk
  have hcap := (compileCode_cap_unique d hk').1
  have mapped : InputLabels H (.base d.kinds.length) (portWord c.kinds) := by
    refine ⟨hcap ▸ hk, ?_⟩
    intro i k j hl
    have h := (wc.2 i k j hl).iso wG e
    rw [mapPort_cell, hcap] at h
    exact h
  exact code_kinds_injective (portWord_injective (inputLabels_unique mapped wd))

/-- Compiled input nets are recovered modulo `NetIso` from any finite endpoints. -/
theorem compiled_inputs_recovered {c d : TC.Code} {G H : Net historySig} {n m : Nat}
    (hc : Steps historyTable (compileCode c) n G)
    (hd : Steps historyTable (compileCode d) m H) (hi : NetIso G H) :
    NetIso (compileCode c) (compileCode d) := by
  rw [compiled_inputs_equal hc hd hi]
  exact NetIso.refl _

/-- Finite runs of compiled closed programs recover their input nets. -/
theorem compileTm_inputs_recovered {s t : TC.Tm} {G H : Net historySig} {n m : Nat}
    (hs : Steps historyTable (compileTm s) n G)
    (ht : Steps historyTable (compileTm t) m H) (hi : NetIso G H) :
    NetIso (compileTm s) (compileTm t) := compiled_inputs_recovered hs ht hi

/-- In particular, any finishing runs of tree applications recover their inputs.
The theorem also applies to prefixes, since it needs no normality premise. -/
theorem compile_inputs_recovered {f x g y : Tree} {G H : Net historySig} {n m : Nat}
    (hf : Steps historyTable (compile f x) n G)
    (hg : Steps historyTable (compile g y) m H) (hi : NetIso G H) :
    NetIso (compile f x) (compile g y) := compiled_inputs_recovered hf hg hi

end TreeCalculus.Ix.Rev.Hist

/-
# Creation names force the positive causal edges of copying

**`creator_causes`** proves a general operational fact: if an agent with a
canonical creation name is absent initially, every event consuming it must
follow its creator in every finishing run. It uses actual store updates, not
an assumption that all causes arise from creation.

`LabelTree.ParentCauses` records the immediate parent-to-child causal edges.
**`traceTree_parentCauses`** proves those edges for a copy trace when all its
labels occur and the initial store has no creation names. **`below_causes`**
then gives every structural ancestor edge. **`height_lower`** extracts the
longest tree chain in any strict causal schedule.

Not proved here. Creation is only a sufficient cause in general: rewiring can
also enable events. Equality with the tree order requires the two executable
traversals, supplied separately for this closed copying example.
-/
import TreeCalculus.IxEventCopyTreeOrder

namespace TreeCalculus.Ix.Event.Copy

open TreeCalculus.Ix.TC

/-- A different event cannot introduce a name belonging to this creator. -/
theorem absent_created_step {S : Signature} {T : Table S} {N M : Net S}
    {e f : Label} {k : Nat} (ha : N.agents (.made e.1 e.2 k) = none)
    (hs : LStep T N f M) (hne : f ≠ e) : M.agents (.made e.1 e.2 k) = none := by
  cases hm : M.agents (.made e.1 e.2 k) with
  | none => rfl
  | some c =>
    have hp : (M.agents (.made e.1 e.2 k)).isSome := by rw [hm]; rfl
    cases hs with
    | @fire r a b hr he =>
      rcases fire_present_cases hp with ⟨_, _, old⟩ | ⟨j, eq, _⟩
      · rw [ha] at old
        cases old
      · have eqs := Name.made.inj eq
        exact False.elim (hne (Prod.ext eqs.1.symm eqs.2.1.symm))

/-- Any consumed creation name was made strictly earlier in this actual run. -/
theorem run_creator_before {S : Signature} {T : Table S} {N F : Net S}
    {es : List Label} (hr : Run T N es F) {creator event : Label} {k : Nat}
    (ha : N.agents (.made creator.1 creator.2 k) = none)
    (he : event.1 = .made creator.1 creator.2 k) (hm : event ∈ es) :
    es.idxOf creator < es.idxOf event := by
  induction hr with
  | nil => simp at hm
  | @cons N M F f fs hs rest ih =>
    have hfe : f ≠ event := by
      intro eq
      subst f
      have hp : (N.agents event.1).isSome := by
        cases hs with
        | fire _ hen => exact hen.active.left
      rw [he, ha] at hp
      cases hp
    have htail : event ∈ fs := (List.mem_cons.mp hm).resolve_left (Ne.symm hfe)
    by_cases hfc : f = creator
    · subst f
      simp only [List.idxOf_cons_self]
      have hne : event ≠ creator := Ne.symm hfe
      simp [List.idxOf_cons, Ne.symm hne]
    · have hh := ih (absent_created_step ha hs hfc) htail
      simpa [List.idxOf_cons, hfc, hfe, Ne.symm hfc, Ne.symm hfe] using Nat.succ_lt_succ hh

/-- Canonical creation is a sufficient operational cause, whenever the created
agent is absent initially and the consuming event actually occurs. -/
theorem creator_causes {S : Signature} {T : Table S} {N : Net S}
    (ht : WellFormed T) (hd : Deterministic T) (hw : WF N)
    {creator event : Label} {k : Nat}
    (ha : N.agents (.made creator.1 creator.2 k) = none)
    (he : event.1 = .made creator.1 creator.2 k) (ho : Occurs T N event) :
    Causes T N creator event := by
  intro es F hr hn
  exact run_creator_before hr ha he ((event_invariance ht hd hw hr hn event).mp ho)

/-- Immediate tree edges, interpreted in the unchanged operational `Causes`. -/
def LabelTree.ParentCauses {S : Signature} (T : Table S) (N : Net S) :
    {t : Tree} → LabelTree t → Prop
  | _, .leaf _ => True
  | _, .stem e c => Causes T N e c.root ∧ c.ParentCauses T N
  | _, .fork e l r =>
      Causes T N e l.root ∧ Causes T N e r.root ∧
        l.ParentCauses T N ∧ r.ParentCauses T N

/-- The root label always consumes the duplicator argument. -/
theorem traceTree_root_fst (t : Tree) (d : Name) (ns : List Name) :
    (traceTree t d ns).root.1 = d := by cases t <;> rfl

/-- Every immediate child is copied by a duplicator created by its parent. -/
theorem traceTree_parentCauses {S : Signature} {T : Table S} {N : Net S}
    (ht : WellFormed T) (hd : Deterministic T) (hw : WF N)
    (absent : ∀ a b k, N.agents (.made a b k) = none)
    (t : Tree) (d : Name) (ns : List Name)
    (occurs : ∀ e ∈ (traceTree t d ns).labels false, Occurs T N e) :
    (traceTree t d ns).ParentCauses T N := by
  induction t generalizing d ns with
  | leaf => trivial
  | stem t ih =>
    let b := ns.headD (.base 0)
    let c := traceTree t (.made d b 2) ns.tail
    change Causes T N (d, b) c.root ∧ c.ParentCauses T N
    have hc : ∀ e ∈ c.labels false, Occurs T N e := by
      intro e he
      apply occurs
      exact List.mem_cons_of_mem _ he
    exact ⟨creator_causes ht hd hw (absent d b 2)
      (traceTree_root_fst t _ _) (hc c.root (c.root_mem false)), ih _ _ hc⟩
  | fork t u iht ihu =>
    let b := ns.headD (.base 0)
    let l := traceTree t (.made d b 2) (ns.tail.take (treeSize t))
    let r := traceTree u (.made d b 3) (ns.tail.drop (treeSize t))
    change Causes T N (d, b) l.root ∧ Causes T N (d, b) r.root ∧
      l.ParentCauses T N ∧ r.ParentCauses T N
    have hl : ∀ e ∈ l.labels false, Occurs T N e := by
      intro e he
      apply occurs
      exact List.mem_cons_of_mem _ (List.mem_append_left _ he)
    have hr : ∀ e ∈ r.labels false, Occurs T N e := by
      intro e he
      apply occurs
      exact List.mem_cons_of_mem _ (List.mem_append_right _ he)
    exact ⟨creator_causes ht hd hw (absent d b 2)
        (traceTree_root_fst t _ _) (hl l.root (l.root_mem false)),
      creator_causes ht hd hw (absent d b 3)
        (traceTree_root_fst u _ _) (hr r.root (r.root_mem false)), iht _ _ hl, ihu _ _ hr⟩

/-- A tree's root causes every other node when its immediate edges do. -/
theorem LabelTree.root_causes {S : Signature} {T : Table S} {N : Net S}
    {t : Tree} (c : LabelTree t) (edges : c.ParentCauses T N) {b : Label}
    (hb : b ∈ c.labels false) (hne : b ≠ c.root) : Causes T N c.root b := by
  induction c with
  | leaf e => exact False.elim (hne (by simpa [labels, root] using hb))
  | stem e c ih =>
    have hc : b ∈ c.labels false := (List.mem_cons.mp hb).resolve_left hne
    by_cases he : b = c.root
    · simpa [root, he] using edges.1
    · exact causes_trans edges.1 (ih edges.2 hc he)
  | fork e l r ihl ihr =>
    have hc := (List.mem_cons.mp hb).resolve_left hne
    rcases List.mem_append.mp hc with hl | hr
    · by_cases he : b = l.root
      · simpa [root, he] using edges.1
      · exact causes_trans edges.1 (ihl edges.2.2.1 hl he)
    · by_cases he : b = r.root
      · simpa [root, he] using edges.2.1
      · exact causes_trans edges.2.1 (ihr edges.2.2.2 hr he)

/-- All strict tree ancestors cause their descendants. -/
theorem LabelTree.below_causes {S : Signature} {T : Table S} {N : Net S}
    {t : Tree} (c : LabelTree t) (hn : (c.labels false).Nodup)
    (edges : c.ParentCauses T N) {a b : Label} (h : c.ancestor a b) : Causes T N a b := by
  induction c with
  | leaf => exact False.elim h
  | stem e c ih =>
    have nd := List.nodup_cons.mp hn
    rcases h with ⟨rfl, hb⟩ | hc
    · apply (LabelTree.stem a c).root_causes edges (List.mem_cons_of_mem _ hb)
      change b ≠ a
      exact fun he => nd.1 (he ▸ hb)
    · exact ih nd.2 edges.2 hc
  | fork e l r ihl ihr =>
    have nd := List.nodup_cons.mp hn
    have nds := List.nodup_append.mp nd.2
    rcases h with ⟨rfl, hb⟩ | hl | hr
    · apply (LabelTree.fork a l r).root_causes edges (List.mem_cons_of_mem _ hb)
      change b ≠ a
      exact fun he => nd.1 (he ▸ hb)
    · exact ihl nds.1 edges.2.2.1 hl
    · exact ihr nds.2.1 edges.2.2.2 hr

/-- A longest branch needs at least its number of nodes many stages. -/
theorem LabelTree.height_lower {S : Signature} {T : Table S} {N : Net S}
    {t : Tree} (c : LabelTree t) (edges : c.ParentCauses T N)
    (weight : Label → Nat) (rounds : Nat)
    (strict : ∀ a ∈ c.labels false, ∀ b ∈ c.labels false,
      Causes T N a b → weight a < weight b)
    (fits : ∀ a ∈ c.labels false, weight a < rounds) :
    weight c.root + treeDepth t < rounds := by
  induction c with
  | leaf e => simpa [root, treeDepth] using fits e (by simp [labels])
  | stem e c ih =>
    have hc := ih edges.2
      (fun a ha b hb => strict a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => fits a (List.mem_cons_of_mem _ ha))
    have he := strict e (by simp [labels]) c.root
      (List.mem_cons_of_mem _ (c.root_mem false)) edges.1
    simp only [root, treeDepth]
    omega
  | fork e l r ihl ihr =>
    have hl := ihl edges.2.2.1
      (fun a ha b hb => strict a (by simp [labels, ha]) b (by simp [labels, hb]))
      (fun a ha => fits a (by simp [labels, ha]))
    have hr := ihr edges.2.2.2
      (fun a ha b hb => strict a (by simp [labels, ha]) b (by simp [labels, hb]))
      (fun a ha => fits a (by simp [labels, ha]))
    have heL := strict e (by simp [labels]) l.root
      (by simp [labels, l.root_mem false]) edges.1
    have heR := strict e (by simp [labels]) r.root
      (by simp [labels, r.root_mem false]) edges.2.1
    simp only [root, treeDepth]
    omega

end TreeCalculus.Ix.Event.Copy

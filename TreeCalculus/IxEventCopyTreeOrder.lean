/-
# Structural ancestor order and levels of labelled trees

`LabelTree.ancestor` is strict descent from a node to a node in one of its
subtrees. **`both_before_below`** says that precedence in both opposite
preorders implies this structural ancestor relation, provided labels are
distinct. **`below_level`** shows that strict ancestors have smaller levels;
**`level_le_depth`** bounds every node level by the constructor tree's depth.

Not proved here. This module is finite tree combinatorics. It does not assume
that either traversal executes or identify this relation with net causality.
The following modules establish those operational statements.
-/
import TreeCalculus.IxEventCopyTrace

namespace TreeCalculus.Ix.Event.Copy

open TreeCalculus.Ix.TC

/-- Strict ancestor relation, with labels as node identifiers. -/
def LabelTree.ancestor : {t : Tree} → LabelTree t → Label → Label → Prop
  | _, .leaf _, _, _ => False
  | _, .stem e c, a, b => (a = e ∧ b ∈ c.labels false) ∨ c.ancestor a b
  | _, .fork e l r, a, b =>
      (a = e ∧ b ∈ l.labels false ++ r.labels false) ∨ l.ancestor a b ∨ r.ancestor a b

/-- Zero-based node level; absent labels have no specified interpretation. -/
def LabelTree.level : {t : Tree} → LabelTree t → Label → Nat
  | _, .leaf _, _ => 0
  | _, .stem e c, a => if a = e then 0 else c.level a + 1
  | _, .fork e l r, a =>
      if a = e then 0 else if a ∈ l.labels false then l.level a + 1 else r.level a + 1

/-- Both preorders contain exactly the same nodes. -/
theorem LabelTree.mem_labels {t : Tree} (c : LabelTree t) (rev : Bool) (a : Label) :
    a ∈ c.labels rev ↔ a ∈ c.labels false := by
  induction c with
  | leaf => rfl
  | stem e c ih => simp only [labels, List.mem_cons, ih]
  | fork e l r ihl ihr =>
    cases rev <;> simp only [labels, Bool.false_eq_true, ite_false, ite_true,
      List.mem_cons, List.mem_append, ihl, ihr]
    exact or_congr_right (Or.comm)

/-- The root occurs in either traversal. -/
theorem LabelTree.root_mem {t : Tree} (c : LabelTree t) (rev : Bool) :
    c.root ∈ c.labels rev := by
  cases c <;> simp [root, labels]

/-- An ancestor and its descendant both belong to the tree. -/
theorem LabelTree.below_mem {t : Tree} (c : LabelTree t) {a b : Label}
    (h : c.ancestor a b) : a ∈ c.labels false ∧ b ∈ c.labels false := by
  induction c with
  | leaf => exact False.elim h
  | stem e c ih =>
    rcases h with ⟨rfl, hb⟩ | hc
    · exact ⟨by simp [labels], by simp [labels, hb]⟩
    · have hh := ih hc
      exact ⟨by simp [labels, hh.1], by simp [labels, hh.2]⟩
  | fork e l r ihl ihr =>
    rcases h with ⟨rfl, hb⟩ | hl | hr
    · exact ⟨by simp [labels], by simpa only [labels, Bool.false_eq_true, ite_false,
        List.mem_cons] using Or.inr hb⟩
    · have hh := ihl hl
      exact ⟨by simp [labels, hh.1], by simp [labels, hh.2]⟩
    · have hh := ihr hr
      exact ⟨by simp [labels, hh.1], by simp [labels, hh.2]⟩

/-- Common precedence in the two opposite traversals excludes separate branches. -/
theorem LabelTree.both_before_below {t : Tree} (c : LabelTree t)
    (hn : (c.labels false).Nodup) {a b : Label}
    (ha : a ∈ c.labels false) (hb : b ∈ c.labels false)
    (hf : (c.labels false).idxOf a < (c.labels false).idxOf b)
    (hr : (c.labels true).idxOf a < (c.labels true).idxOf b) : c.ancestor a b := by
  induction c with
  | leaf e =>
    have hea : a = e := by simpa [labels] using ha
    have heb : b = e := by simpa [labels] using hb
    subst a; subst b
    exact False.elim (Nat.lt_irrefl _ hf)
  | stem e c ih =>
    have nd := List.nodup_cons.mp hn
    by_cases hae : a = e
    · subst a
      by_cases hbe : b = e
      · subst b; exact False.elim (Nat.lt_irrefl _ hf)
      · exact Or.inl ⟨rfl, (List.mem_cons.mp hb).resolve_left hbe⟩
    · have hbe : b ≠ e := by intro he; subst b; simp [labels] at hf
      have hac := (List.mem_cons.mp ha).resolve_left hae
      have hbc := (List.mem_cons.mp hb).resolve_left hbe
      apply Or.inr
      apply ih nd.2 hac hbc
      · simpa [labels, List.idxOf_cons, hae, hbe, Ne.symm hae, Ne.symm hbe] using hf
      · simpa [labels, List.idxOf_cons, hae, hbe, Ne.symm hae, Ne.symm hbe] using hr
  | fork e l r ihl ihr =>
    have nd := List.nodup_cons.mp hn
    have nds := List.nodup_append.mp nd.2
    by_cases hae : a = e
    · subst a
      by_cases hbe : b = e
      · subst b; exact False.elim (Nat.lt_irrefl _ hf)
      · exact Or.inl ⟨rfl, (List.mem_cons.mp hb).resolve_left hbe⟩
    · have hbe : b ≠ e := by intro he; subst b; simp [labels] at hf
      have hab := (List.mem_cons.mp ha).resolve_left hae
      have hbb := (List.mem_cons.mp hb).resolve_left hbe
      have hf' : (l.labels false ++ r.labels false).idxOf a <
          (l.labels false ++ r.labels false).idxOf b := by
        simpa [labels, List.idxOf_cons, hae, hbe, Ne.symm hae, Ne.symm hbe] using hf
      have hr' : (r.labels true ++ l.labels true).idxOf a <
          (r.labels true ++ l.labels true).idxOf b := by
        simpa [labels, List.idxOf_cons, hae, hbe, Ne.symm hae, Ne.symm hbe] using hr
      have disj (x : Label) (hx : x ∈ l.labels false) : x ∉ r.labels false :=
        fun hy => nds.2.2 x hx x hy rfl
      by_cases hal : a ∈ l.labels false
      · have har := disj a hal
        by_cases hbl : b ∈ l.labels false
        · have hbr := disj b hbl
          apply Or.inr ∘ Or.inl
          apply ihl nds.1 hal hbl
          · simpa [List.idxOf_append, hal, hbl] using hf'
          · have har' : a ∉ r.labels true := fun h => har ((r.mem_labels true a).mp h)
            have hbr' : b ∉ r.labels true := fun h => hbr ((r.mem_labels true b).mp h)
            have h := hr'
            simp only [List.idxOf_append, ite_eq_right har', ite_eq_right hbr'] at h
            omega
        · have hbr := (List.mem_append.mp hbb).resolve_left hbl
          have har' : a ∉ r.labels true := fun h => har ((r.mem_labels true a).mp h)
          have hbr' := (r.mem_labels true b).mpr hbr
          have hbnd := List.idxOf_lt_length_of_mem hbr'
          simp only [List.idxOf_append, ite_eq_right har', ite_eq_left hbr'] at hr'
          omega
      · have har := (List.mem_append.mp hab).resolve_left hal
        by_cases hbl : b ∈ l.labels false
        · have hand := List.idxOf_lt_length_of_mem hbl
          simp only [List.idxOf_append, ite_eq_right hal, ite_eq_left hbl] at hf'
          omega
        · have hbr := (List.mem_append.mp hbb).resolve_left hbl
          apply Or.inr ∘ Or.inr
          apply ihr nds.2.1 har hbr
          · have h := hf'
            simp only [List.idxOf_append, ite_eq_right hal, ite_eq_right hbl] at h
            omega
          · have har' := (r.mem_labels true a).mpr har
            have hbr' := (r.mem_labels true b).mpr hbr
            simpa [List.idxOf_append, har', hbr'] using hr'

/-- Every occurring node has level at most the constructor tree's depth. -/
theorem LabelTree.level_le_depth {t : Tree} (c : LabelTree t) {a : Label}
    (ha : a ∈ c.labels false) : c.level a ≤ treeDepth t := by
  induction c with
  | leaf => exact Nat.zero_le _
  | stem e c ih =>
    by_cases he : a = e
    · simp [level, he]
    · have hc := ih ((List.mem_cons.mp ha).resolve_left he)
      simpa [level, he, treeDepth] using Nat.succ_le_succ hc
  | fork e l r ihl ihr =>
    by_cases he : a = e
    · simp [level, he]
    · by_cases hl : a ∈ l.labels false
      · have hc := ihl hl
        simp only [level, ite_eq_right he, ite_eq_left hl, treeDepth]
        omega
      · have hr := (List.mem_append.mp ((List.mem_cons.mp ha).resolve_left he)).resolve_left hl
        have hc := ihr hr
        simp only [level, ite_eq_right he, ite_eq_right hl, treeDepth]
        omega

/-- Strict ancestors lie at strictly smaller node levels. -/
theorem LabelTree.below_level {t : Tree} (c : LabelTree t)
    (hn : (c.labels false).Nodup) {a b : Label} (h : c.ancestor a b) :
    c.level a < c.level b := by
  induction c with
  | leaf => exact False.elim h
  | stem e c ih =>
    have nd := List.nodup_cons.mp hn
    have away (x : Label) (hx : x ∈ c.labels false) : x ≠ e := fun he => nd.1 (he ▸ hx)
    rcases h with ⟨rfl, hb⟩ | hc
    · simp [level, away b hb]
    · have hm := c.below_mem hc
      have hh := ih nd.2 hc
      simpa [level, away a hm.1, away b hm.2] using Nat.succ_lt_succ hh
  | fork e l r ihl ihr =>
    have nd := List.nodup_cons.mp hn
    have nds := List.nodup_append.mp nd.2
    have away (x : Label) (hx : x ∈ l.labels false ++ r.labels false) : x ≠ e :=
      fun he => nd.1 (he ▸ hx)
    have disj (x : Label) (hx : x ∈ r.labels false) : x ∉ l.labels false :=
      fun hy => nds.2.2 x hy x hx rfl
    rcases h with ⟨rfl, hb⟩ | hl | hr
    · by_cases hbl : b ∈ l.labels false <;> simp [level, away b hb, hbl]
    · have hm := l.below_mem hl
      have hh := ihl nds.1 hl
      simpa [level, away a (List.mem_append_left _ hm.1),
        away b (List.mem_append_left _ hm.2), hm.1, hm.2] using Nat.succ_lt_succ hh
    · have hm := r.below_mem hr
      have hh := ihr nds.2.1 hr
      simpa [level, away a (List.mem_append_right _ hm.1),
        away b (List.mem_append_right _ hm.2), disj a hm.1, disj b hm.2] using
        Nat.succ_lt_succ hh

end TreeCalculus.Ix.Event.Copy

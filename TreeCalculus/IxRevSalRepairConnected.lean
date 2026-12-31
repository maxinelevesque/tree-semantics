/-
# Proper overlaps avoiding introduced names force disconnection

This proves a scoped part of our analysis of the case-2 inference in
[Sal18, Proposition 6], A. Salikhmetov, arXiv:1806.07275v4,
https://arxiv.org/html/1806.07275v4 . The strict closing obligations below
use Definition 2 read literally over the textual calculus, with each
interaction or indirection a separate step and W3's fixed-free-name alpha.
Equations are symmetric, as in E. Jiresch, "Extending the Interaction Nets
Calculus by Generic Rules", LINEARITY 2012, EPTCS 101, §2.2,
arXiv:1211.4102. [Sal18] does not specify equation orientation.

**`Repair.Connected.nameless_pattern_disconnected`** shows that a rule of
arity greater than one with a nameless pattern is disconnected.
**`proper_overlap_avoiding_introduced`** derives disconnection when a
nonempty shared part avoids a variant's introduced names and its exclusive
remainder is nonempty. **`proper_overlap_no_mixed_introduced`** gives the
two-rule form. **`shared_crossed_of_disjoint`** classifies shared equations
when the introduced-name supports are disjoint.
**`Repair.TwoSidedOverlapClosure`** and **`OneSidedOverlapClosure`** name
strict alpha-class closing obligations for two nonempty remainders and
for containment, respectively; **`ProperOverlapClosure`** requires both.
The companion obstruction modules refute these uniform strict obligations.
The compound obstruction requires fixed free labels and closes if those
labels may be renamed. `IxRevSalRepairContainmentPlus` checks that the
containment peak closes under `→+` (one interaction then indirections);
`IxRevSalRepairCompoundPlus` proves the compound peak's `→+` closure too.

Not proved here. General mixed introduced-name overlaps and the bridge
from literal no-clash to fresh variants are not classified here; the later
`IxRevSalRepairAligned` handles aligned occurrences at arity two.
Whether Proposition 6 holds for nets or under `→+` remains open in this
development. No sufficient replacement criterion, Propositions 4–5, or
arbitrary-length upward-confluence theorem is proved. The case-2 inference
gap in the paper's proof remains.
-/
import TreeCalculus.IxRevSal

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Connected

variable {S : Signature}

private theorem connected_le_sum (ns : List Nat) (n : Nat) (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => cases h
  | cons a ns ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have hh := ih h
      omega

private theorem connected_boundary_names (ns : List Nat) :
    ((ns.map (Term.name (K := K))).flatMap Term.names) = ns := by
  simp only [List.flatMap_map, Term.names, List.flatMap_singleton']

private theorem connected_zip_right {as bs : List (Term K)}
    (hlen : as.length = bs.length) {v : Term K} (hv : v ∈ bs) :
    ∃ a ∈ as, Equation.mk a v ∈ List.zipWith Equation.mk as bs := by
  induction as generalizing bs with
  | nil =>
    have he : bs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst bs
    cases hv
  | cons a as ih =>
    cases bs with
    | nil => cases hv
    | cons b bs =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨a, List.mem_cons_self, List.mem_cons_self⟩
      · have hl : as.length = bs.length := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨u, hu, he⟩ := ih hl hv
        exact ⟨u, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ he⟩

private theorem connected_zip_member {as bs : List (Term K)} {e : Equation K}
    (h : e ∈ List.zipWith Equation.mk as bs) :
    ∃ a ∈ as, ∃ b ∈ bs, e = Equation.mk a b := by
  induction as generalizing bs with
  | nil => cases h
  | cons a as ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      rcases List.mem_cons.mp h with h | h
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, h⟩
      · obtain ⟨u, hu, v, hv, he⟩ := ih h
        exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, he⟩

/-- A nameless pattern is an isolated equation at fresh distinct boundary
names. With at least one other pattern this witnesses Definition 4 exactly. -/
theorem nameless_pattern_disconnected {r : Rule S}
    (hlen : r.patterns.length = r.arity) (ha : 1 < r.arity)
    {v : Term S.Kind} (hv : v ∈ r.patterns) (hnil : v.names = []) :
    r.Disconnected := by
  let ns := List.range' (r.names.sum + 1) r.arity
  have hns : ns.Nodup := List.nodup_range'
  have hdisj : ∀ n ∈ r.names, n ∉ ns := by
    intro n hn hb
    have hs := connected_le_sum r.names n hn
    have hr := (List.mem_range'_1.mp hb).1
    omega
  let p : Instance r := ⟨ns.map Term.name, by simp only [List.length_map, ns, List.length_range']⟩
  have hpf : p.Fresh := by
    intro n hn hb
    change n ∈ ((ns.map (Term.name (K := S.Kind))).flatMap Term.names) at hb
    rw [connected_boundary_names] at hb
    exact hdisj n hn hb
  obtain ⟨a, hpa, he⟩ := connected_zip_right (p.length_eq.trans hlen.symm) hv
  obtain ⟨n, hnb, han⟩ := List.mem_map.mp hpa
  subst a
  have hn : n ∉ r.names := fun hm => hdisj n hm hnb
  have hpnc : (p.args.flatMap Term.names).count n = 1 := by
    change ((ns.map (Term.name (K := S.Kind))).flatMap Term.names).count n = 1
    rw [connected_boundary_names]
    have hl := List.nodup_iff_count.mp hns n
    have hh := List.count_pos_iff.mpr hnb
    omega
  have hpc : (p.contribution.map (Equation.count n)).sum = 1 := by
    rw [p.contribution_count hlen, p.equation_count, hpnc, List.count_eq_zero.mpr hn]
  obtain ⟨before, after, hsplit⟩ := List.mem_iff_append.mp he
  change p.contribution = before ++ Equation.mk (.name n) v :: after at hsplit
  let tail := before ++ after
  have hperm : p.contribution.Perm (Equation.mk (.name n) v :: tail) := by
    rw [hsplit]
    exact List.perm_middle
  have htail : tail ≠ [] := by
    intro hz
    have hl := hperm.length_eq
    rw [p.contribution_length hlen, hz] at hl
    simp only [List.length_cons, List.length_nil] at hl
    omega
  have hcount : (tail.map (Equation.count n)).sum = 0 := by
    rw [(hperm.map (Equation.count n)).sum_nat] at hpc
    change (Term.name (K := S.Kind) n).names.count n + v.names.count n +
      (tail.map (Equation.count n)).sum = 1 at hpc
    simp only [Term.names, hnil, List.count_cons_self, List.count_nil] at hpc
    omega
  refine ⟨p, ⟨ns, hns, rfl⟩, hpf, [Equation.mk (.name n) v], tail,
    hperm, by simp, htail, ?_⟩
  intro m hm ht
  obtain ⟨e, he, hme⟩ := hm
  have heq : e = Equation.mk (.name n) v := List.mem_singleton.mp he
  rw [heq, Equation.occurs_mk, hnil] at hme
  have hmn : m = n := by simpa only [Term.names, List.mem_singleton, List.not_mem_nil, or_false] using hme
  subst m
  obtain ⟨d, hd, hnd⟩ := ht
  have hp := (Equation.occurs_iff_count_pos d n).mp hnd
  have hl := connected_le_sum (tail.map (Equation.count n)) (d.count n)
    (List.mem_map.mpr ⟨d, hd, rfl⟩)
  omega

/-- Every pattern in a connected rule with more than one auxiliary slot
contains an internal name. Boundary names alone cannot connect equations. -/
theorem pattern_nonempty {r : Rule S} (hr : r.WF) (hc : r.Connected)
    (ha : 1 < r.arity) {v : Term S.Kind} (hv : v ∈ r.patterns) : v.names ≠ [] :=
  fun hn => hc (nameless_pattern_disconnected hr.1 ha hv hn)

/-- A proper contribution overlap avoiding this rule's introduced names
forces the rule to be disconnected. No claim about mixed introduced names
is hidden in the avoidance hypothesis. -/
theorem proper_overlap_avoiding_introduced {r : Rule S} (hr : r.WF) (p : Instance r)
    (shared left : List (Equation S.Kind))
    (hp : p.contribution.Perm (shared ++ left)) (hs : shared ≠ []) (hl : left ≠ [])
    (havoid : ∀ e ∈ shared, ∀ n, e.Occurs n → n ∉ r.names) : r.Disconnected := by
  have hlen := hp.length_eq
  rw [p.contribution_length hr.1, List.length_append] at hlen
  have hsp := List.length_pos_iff.mpr hs
  have hlp := List.length_pos_iff.mpr hl
  have ha : 1 < r.arity := by omega
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil shared hs
  have hec : e ∈ p.contribution := hp.mem_iff.mpr (List.mem_append_left _ he)
  obtain ⟨a, _, v, hv, heq⟩ := connected_zip_member hec
  have hnil : v.names = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro n hn
    have hrn : n ∈ r.names := List.mem_flatMap.mpr ⟨v, hv, hn⟩
    exact havoid e he n (heq ▸ (Equation.occurs_mk n a v).mpr (.inr hn)) hrn
  exact nameless_pattern_disconnected hr.1 ha hv hnil

/-- In a proper overlap of two connected rules, every shared equation must
contain introduced names from both variants. If a shared equation avoids that
mixed support, a nameless pattern witnesses disconnection of one rule. -/
theorem proper_overlap_no_mixed_introduced {r s : Rule S} (hr : r.WF) (hs : s.WF)
    (p : Instance r) (q : Instance s) (shared left right : List (Equation S.Kind))
    (hp : p.contribution.Perm (shared ++ left))
    (hq : q.contribution.Perm (shared ++ right))
    (hl : left ≠ []) (hrr : right ≠ [])
    {e : Equation S.Kind} (he : e ∈ shared)
    (havoid : ¬ ((∃ n ∈ r.names, e.Occurs n) ∧ (∃ n ∈ s.names, e.Occurs n))) :
    r.Disconnected ∨ s.Disconnected := by
  have hne : shared ≠ [] := by intro hz; subst shared; cases he
  have hsp := List.length_pos_iff.mpr hne
  have hlp := List.length_pos_iff.mpr hl
  have hrp := List.length_pos_iff.mpr hrr
  have hpl := hp.length_eq
  have hql := hq.length_eq
  rw [p.contribution_length hr.1, List.length_append] at hpl
  rw [q.contribution_length hs.1, List.length_append] at hql
  have har : 1 < r.arity := by omega
  have has : 1 < s.arity := by omega
  obtain ⟨a, _, v, hv, hev⟩ := connected_zip_member
    (hp.mem_iff.mpr (List.mem_append_left _ he))
  obtain ⟨b, _, w, hw, hew⟩ := connected_zip_member
    (hq.mem_iff.mpr (List.mem_append_left _ he))
  by_cases hvn : v.names = []
  · exact .inl (nameless_pattern_disconnected hr.1 har hv hvn)
  · by_cases hwn : w.names = []
    · exact .inr (nameless_pattern_disconnected hs.1 has hw hwn)
    · obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil v.names hvn
      obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil w.names hwn
      exact (havoid ⟨⟨n, List.mem_flatMap.mpr ⟨v, hv, hn⟩,
        hev ▸ (Equation.occurs_mk n a v).mpr (.inr hn)⟩,
        ⟨m, List.mem_flatMap.mpr ⟨w, hw, hm⟩,
        hew ▸ (Equation.occurs_mk m b w).mpr (.inr hm)⟩⟩).elim

/-- With disjoint introduced-name supports, a connected rule of arity greater
than one can share only crossed equations: each actual side is the other
rule's pattern. Hence every name in a shared equation is introduced by one
of the variants. This statement allows patterns containing agents. -/
theorem shared_crossed_of_disjoint {r s : Rule S} (hr : r.WF) (hc : r.Connected)
    (ha : 1 < r.arity) (p : Instance r) (q : Instance s)
    (hd : ∀ n, n ∈ r.names → n ∈ s.names → False)
    {e : Equation S.Kind} (hp : e ∈ p.contribution) (hq : e ∈ q.contribution) :
    ∃ v ∈ r.patterns, ∃ w ∈ s.patterns,
      w ∈ p.args ∧ v ∈ q.args ∧ e = Equation.mk v w ∧
      (∀ n, e.Occurs n → n ∈ r.names ∨ n ∈ s.names) := by
  obtain ⟨a, hpa, v, hv, he⟩ := connected_zip_member hp
  obtain ⟨b, hqb, w, hw, hf⟩ := connected_zip_member hq
  rcases (Equation.mk_eq_iff ..).mp (he.symm.trans hf) with ⟨_, hvw⟩ | ⟨haw, hvb⟩
  · obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil v.names (pattern_nonempty hr hc ha hv)
    exact (hd n (List.mem_flatMap.mpr ⟨v, hv, hn⟩)
      (List.mem_flatMap.mpr ⟨w, hw, hvw ▸ hn⟩)).elim
  · have heq : e = Equation.mk v w :=
      he.trans ((congrArg (fun t => Equation.mk t v) haw).trans (Equation.mk_comm w v))
    refine ⟨v, hv, w, hw, haw ▸ hpa, hvb.symm ▸ hqb, heq, ?_⟩
    intro n hn
    rw [heq, Equation.occurs_mk] at hn
    rcases hn with hn | hn
    · exact .inl (List.mem_flatMap.mpr ⟨v, hv, hn⟩)
    · exact .inr (List.mem_flatMap.mpr ⟨w, hw, hn⟩)

end Repair.Connected

namespace Repair

/-- The two-sided overlap obligation toward [Sal18, Proposition 6].
Both exclusive remainders must be nonempty. Both closing arms are strict
alpha-class steps, and indirection arms are allowed. -/
def TwoSidedOverlapClosure (T : List (Rule S)) : Prop :=
  ∀ r s : Rule S, (∃ r₀ ∈ T, r₀.Renaming r) → (∃ s₀ ∈ T, s₀.Renaming s) →
    r.WF → s.WF → ∀ p : Instance r, ∀ q : Instance s, p.Fresh → q.Fresh →
    ∀ (f : List (Term S.Kind)) (shared left right rest : List (Equation S.Kind)),
      p.contribution.Perm (shared ++ left) → q.contribution.Perm (shared ++ right) →
      shared ≠ [] → left ≠ [] → right ≠ [] →
      (Configuration.mk f (p.equation :: (right ++ rest))).WF →
      (Configuration.mk f (q.equation :: (left ++ rest))).WF →
      (Configuration.mk f (shared ++ left ++ right ++ rest)).WF →
      ¬ (Configuration.mk f (p.equation :: (right ++ rest))).Alpha
        (Configuration.mk f (q.equation :: (left ++ rest))) →
      ∃ b, AlphaStep T b ⟨f, p.equation :: (right ++ rest)⟩ ∧
        AlphaStep T b ⟨f, q.equation :: (left ++ rest)⟩

/-- The separate containment obligation: the shared contribution is nonempty
and exactly one exclusive remainder is nonempty. Round a's two-sided
obligation did not cover these peaks. Closing arms are strict alpha steps. -/
def OneSidedOverlapClosure (T : List (Rule S)) : Prop :=
  ∀ r s : Rule S, (∃ r₀ ∈ T, r₀.Renaming r) → (∃ s₀ ∈ T, s₀.Renaming s) →
    r.WF → s.WF → ∀ p : Instance r, ∀ q : Instance s, p.Fresh → q.Fresh →
    ∀ (f : List (Term S.Kind)) (shared left right rest : List (Equation S.Kind)),
      p.contribution.Perm (shared ++ left) → q.contribution.Perm (shared ++ right) →
      shared ≠ [] → ((left = [] ∧ right ≠ []) ∨ (left ≠ [] ∧ right = [])) →
      (Configuration.mk f (p.equation :: (right ++ rest))).WF →
      (Configuration.mk f (q.equation :: (left ++ rest))).WF →
      (Configuration.mk f (shared ++ left ++ right ++ rest)).WF →
      ¬ (Configuration.mk f (p.equation :: (right ++ rest))).Alpha
        (Configuration.mk f (q.equation :: (left ++ rest))) →
      ∃ b, AlphaStep T b ⟨f, p.equation :: (right ++ rest)⟩ ∧
        AlphaStep T b ⟨f, q.equation :: (left ++ rest)⟩

/-- All nonempty overlaps with at least one nonempty exclusive remainder.
Full coincident contributions and separate occurrences remain other cases.
No assertion that reversible tables satisfy this proposition is made here. -/
def ProperOverlapClosure (T : List (Rule S)) : Prop :=
  TwoSidedOverlapClosure T ∧ OneSidedOverlapClosure T

end Repair
end TreeCalculus.Ix.Rev.Sal

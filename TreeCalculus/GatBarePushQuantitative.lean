/-
# A quantitative reflection-dependency theorem for the original checker

Without an active original R1/R3 axiom, a certificate of size c can only
certify an execution of fewer than `3^(2*c+1)` ordinary evaluation steps.
This covers the entire original constructor set and arbitrary MP formulas.
The proof does not bound propositional normalization: each positive
evaluation node is supported by an actual certificate leaf, and its exact
ordinary evaluation count strictly decreases along an S-premise edge.
The finite support therefore bounds branch height even when dependencies
are duplicated.

Consequently every original certificate of any execution of `gbsBareP k j`
at grade at most k, for k >= 9, contains an accepted R1 or R3 axiom on an
MP path. A reflected search costing at least `3^k` lies on an actual
S-subexecution route. For the DB query it lies inside the exact negative
first search. This applies in particular to both equal-budget self-play
queries; the sharper first-search focus concerns the second query.

Not proved here. R1-or-R3 necessity is not R3 necessity. The theorem does
not identify the reflected query or extract a same-budget proof of an R3
antecedent. Eventual original equal-budget defection remains open. The
counts are ordinary EvalC steps and stored certificate nodes, not checker
time, allocation, graph size, or peak storage. The finite support below is
an auxiliary proof analysis using the unchanged original checker.
-/
import TreeCalculus.GatBarePushFrontier

namespace TreeCalculus
namespace Gat

/-- An active accepted R1 or R3 axiom; quoted/template interiors are opaque. -/
def gbpHasReflection (t : Tree) : Prop :=
  (∃ kN φ, gbpR1At t kN φ) ∨
    (∃ kN φ, gbpAxAt t (.stem (.fork kN φ)))

/-- A positive reflected evaluation actually enabled by its original box
premise, supported by an accepted original R1 or R3 axiom. -/
def gbpReflected (t kN φ v : Tree) : Prop :=
  (v = Tree.tt ∧ gbpR1At t kN φ ∧ gpwPrv gpbAx (gpwVal kN) φ) ∨
    (v = Tree.ff ∧ gbpAxAt t (.stem (.fork kN φ)) ∧
      ¬ gpwPrv gpbAx (gpwVal kN) φ)

/-- Exact ordinary execution count, used only as a semantic rank. -/
noncomputable def gbpCount (f x v : Tree) : Nat := by
  classical
  exact if h : ∃ m, Tree.EvalC f x v m then Classical.choose h else 0

theorem gbpCount_eq {f x v : Tree} {m : Nat} (h : Tree.EvalC f x v m) :
    gbpCount f x v = m := by
  classical
  unfold gbpCount
  rw [dite_eq_left (show ∃ m, Tree.EvalC f x v m from ⟨m, h⟩)]
  exact (Tree.EvalC.det (Classical.choose_spec (show ∃ m, Tree.EvalC f x v m from ⟨m, h⟩)) h).2

theorem gbpEval_count {t f x v : Tree} (h : gbpEval t f x v) :
    Tree.EvalC f x v (gbpCount f x v) := by
  obtain ⟨m, hm⟩ := (gbpEval_eval h).cost
  rw [gbpCount_eq hm]
  exact hm

/-- A supported reflected search whose actual runtime reaches the ceiling. -/
def gbpExpensiveReflection (t : Tree) (B : Nat) : Prop :=
  ∃ kN φ v, gbpReflected t kN φ v ∧
    3 ^ B ≤ gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v

theorem gbpReflected_count {t kN φ v : Tree} (h : gbpReflected t kN φ v) :
    Tree.EvalC gpwSearchT (.fork gpbAx (.fork kN φ)) v
      (gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v) := by
  rcases h with ⟨rfl, ha, hp⟩ | ⟨rfl, ha, hp⟩
  · exact gbpEval_count (gbpEval.r1 kN φ ha hp)
  · exact gbpEval_count (gbpEval.r3 kN φ ha hp)

theorem gbpExpensiveReflection_hasReflection {t : Tree} {B : Nat}
    (h : gbpExpensiveReflection t B) : gbpHasReflection t := by
  obtain ⟨kN, φ, v, hr, _⟩ := h
  rcases hr with ⟨_, ha, _⟩ | ⟨_, ha, _⟩
  · exact Or.inl ⟨kN, φ, ha⟩
  · exact Or.inr ⟨kN, φ, ha⟩

/-- A route through actual S-evaluation premises. It never follows a
syntactic data subtree or opens a run leaf. Every edge is an original
evaluation rule with all three actual premise evaluations supplied. -/
inductive gbpSRoute : Tree → Tree → Tree → Tree → Tree → Tree → Prop where
  | refl (f x v : Tree) : gbpSRoute f x v f x v
  | left {a b z az bz r f x v : Tree} :
      Tree.Eval a z az → Tree.Eval b z bz → Tree.Eval az bz r →
      gbpSRoute a z az f x v → gbpSRoute (.fork (.stem a) b) z r f x v
  | middle {a b z az bz r f x v : Tree} :
      Tree.Eval a z az → Tree.Eval b z bz → Tree.Eval az bz r →
      gbpSRoute b z bz f x v → gbpSRoute (.fork (.stem a) b) z r f x v
  | right {a b z az bz r f x v : Tree} :
      Tree.Eval a z az → Tree.Eval b z bz → Tree.Eval az bz r →
      gbpSRoute az bz r f x v → gbpSRoute (.fork (.stem a) b) z r f x v

theorem gbpSRoute_trans {F X V f x v g y w : Tree}
    (h1 : gbpSRoute F X V f x v) (h2 : gbpSRoute f x v g y w) :
    gbpSRoute F X V g y w := by
  induction h1 with
  | refl => exact h2
  | left ea eb ec _ ih => exact .left ea eb ec (ih h2)
  | middle ea eb ec _ ih => exact .middle ea eb ec (ih h2)
  | right ea eb ec _ ih => exact .right ea eb ec (ih h2)

/-- Every route follows the same evaluator's actual subexecutions; its
destination count is bounded by its source count. -/
theorem gbpSRoute_count_le {F X V f x v : Tree} (h : gbpSRoute F X V f x v) :
    gbpCount f x v ≤ gbpCount F X V := by
  induction h with
  | refl => exact Nat.le_refl _
  | left h1 h2 h3 _ ih =>
    obtain ⟨m1, hm1⟩ := h1.cost
    obtain ⟨m2, hm2⟩ := h2.cost
    obtain ⟨m3, hm3⟩ := h3.cost
    have he := gbpCount_eq (Tree.EvalC.s hm1 hm2 hm3)
    have hc := gbpCount_eq hm1
    omega
  | middle h1 h2 h3 _ ih =>
    obtain ⟨m1, hm1⟩ := h1.cost
    obtain ⟨m2, hm2⟩ := h2.cost
    obtain ⟨m3, hm3⟩ := h3.cost
    have he := gbpCount_eq (Tree.EvalC.s hm1 hm2 hm3)
    have hc := gbpCount_eq hm2
    omega
  | right h1 h2 h3 _ ih =>
    obtain ⟨m1, hm1⟩ := h1.cost
    obtain ⟨m2, hm2⟩ := h2.cost
    obtain ⟨m3, hm3⟩ := h3.cost
    have he := gbpCount_eq (Tree.EvalC.s hm1 hm2 hm3)
    have hc := gbpCount_eq hm3
    omega

/-- A costly enabled original reflection on the certified execution's actual
S-route, strengthening mere occurrence of an irrelevant axiom in its source. -/
def gbpExpensiveTraceReflection (t F X V : Tree) (B : Nat) : Prop :=
  ∃ kN φ v, gbpReflected t kN φ v ∧
    gbpSRoute F X V gpwSearchT (.fork gpbAx (.fork kN φ)) v ∧
    3 ^ B ≤ gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v

/-- Last consequent, without opening any box or evaluation atom. -/
def gbpTail : Tree → Tree
  | .fork .leaf (.fork _ B) => gbpTail B
  | s => s

/-- Parsing only, with the same evaluation representation as the original. -/
noncomputable def gbpSentenceCount : Tree → Nat
  | .fork (.stem .leaf) (.fork f (.fork x v)) => gbpCount f x v
  | _ => 0

/-- One possible rank per stored subtree. Extra irrelevant ranks are allowed;
successful original evaluation dependencies are among these ranks. -/
noncomputable def gbpLeafRank (u : Tree) : Nat :=
  match gpwChk gpbAx .leaf u with
  | some (s, _) => gbpSentenceCount (gbpTail s)
  | none => 0

def gbpSubterms : Tree → List Tree
  | .leaf => [.leaf]
  | .stem u => .stem u :: gbpSubterms u
  | .fork a b => .fork a b :: (gbpSubterms a ++ gbpSubterms b)

theorem gbpSubterms_length (t : Tree) : (gbpSubterms t).length = t.size := by
  induction t with
  | leaf => rfl
  | stem u ih => simp only [gbpSubterms, List.length_cons, Tree.size, ih]
  | fork a b iha ihb =>
    simp only [gbpSubterms, List.length_cons, List.length_append, Tree.size, iha, ihb]

theorem gbpSubterms_self (t : Tree) : t ∈ gbpSubterms t := by
  cases t <;> exact List.mem_cons_self ..

theorem gbpSubterms_left {u a b : Tree} (h : u ∈ gbpSubterms a) :
    u ∈ gbpSubterms (.fork a b) :=
  List.mem_cons.2 (Or.inr (List.mem_append_left _ h))

theorem gbpSubterms_right {u a b : Tree} (h : u ∈ gbpSubterms b) :
    u ∈ gbpSubterms (.fork a b) :=
  List.mem_cons.2 (Or.inr (List.mem_append_right _ h))

theorem gbpAt_subterm {l t : Tree} (h : gbpAt l t) : l ∈ gbpSubterms t := by
  induction h with
  | refl => exact gbpSubterms_self _
  | left _ ih => exact gbpSubterms_right (gbpSubterms_left ih)
  | right _ ih => exact gbpSubterms_right (gbpSubterms_right ih)

noncomputable def gbpRanks (t : Tree) : List Nat := (gbpSubterms t).map gbpLeafRank

theorem gbpRanks_length (t : Tree) : (gbpRanks t).length = t.size := by
  simp only [gbpRanks, List.length_map, gbpSubterms_length]

theorem gbpAt_rank {l t : Tree} (h : gbpAt l t) : gbpLeafRank l ∈ gbpRanks t :=
  List.mem_map.2 ⟨l, gbpAt_subterm h, rfl⟩

/-- Every positive evaluation rank is named by a stored subtree of the same
certificate. This is the finite dependency cover; its length is exactly size.
No assertion about the number of occurrences in a normalized proof is used. -/
theorem gbpEval_rank_mem {t f x v : Tree} (h : gbpEval t f x v) :
    gbpCount f x v ∈ gbpRanks t := by
  cases h with
  | run u f x v hu hv =>
    have hr : GpwChkR gpbAx .leaf (gpwPRun u f x) (gpwEv f x v) _ := .run hv
    have hc := gpwChk_of_R hr
    have he : gbpLeafRank (gpwPRun u f x) = gbpCount f x v := by
      simp only [gbpLeafRank, hc]
      rfl
    rw [← he]
    exact gbpAt_rank hu
  | r1 kN φ ha _ =>
    obtain ⟨p, hp, hk, hφ⟩ := ha
    obtain ⟨u, hu, hc⟩ := gbpAxAt_checked hp
    have he : gbpLeafRank (gpwPAx u (.stem (.stem p))) =
        gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.tt := by
      simp only [gbpLeafRank, hc, gpbOut, gfbR1, gpwImp, gbpTail, hk, hφ]
      rfl
    rw [← he]
    exact gbpAt_rank hu
  | r3 kN φ ha _ =>
    obtain ⟨u, hu, hc⟩ := gbpAxAt_checked ha
    have he : gbpLeafRank (gpwPAx u (.stem (.fork kN φ))) =
        gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.ff := by
      simp only [gbpLeafRank, hc, gpbOut, gpbR3, gpwImp, gbpTail]
      rfl
    rw [← he]
    exact gbpAt_rank hu
  | step a b _ az bz _ ha _ _ _ =>
    obtain ⟨p, u, hu, hc⟩ := gbpR2At_checked ha
    have he : gbpLeafRank (gpwPAx u (.fork (.fork a b) p)) =
        gbpCount (.fork (.stem a) b) x v := by
      simp only [gbpLeafRank, hc, gfbR2, gpwImp, gbpTail]
      rfl
    rw [← he]
    exact gbpAt_rank hu

/-- Number of entries strictly below a semantic rank, retaining duplicates. -/
def gbpBelow : List Nat → Nat → Nat
  | [], _ => 0
  | n :: ns, m => (if n < m then 1 else 0) + gbpBelow ns m

theorem gbpBelow_le (ns : List Nat) (m : Nat) : gbpBelow ns m ≤ ns.length := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    simp only [gbpBelow, List.length_cons]
    by_cases h : n < m <;> simp only [h, ↓reduceIte] <;> omega

theorem gbpBelow_mono (ns : List Nat) {a b : Nat} (hab : a ≤ b) :
    gbpBelow ns a ≤ gbpBelow ns b := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    simp only [gbpBelow]
    by_cases ha : n < a
    · have hb : n < b := by omega
      simp only [ite_eq_left ha, ite_eq_left hb]
      omega
    · by_cases hb : n < b <;> simp only [ite_eq_right ha, hb, ↓reduceIte] <;> omega

/-- A strictly smaller supported rank consumes at least one support slot. -/
theorem gbpBelow_step {ns : List Nat} {a b : Nat} (ha : a ∈ ns) (hab : a < b) :
    gbpBelow ns a + 1 ≤ gbpBelow ns b := by
  induction ns with
  | nil => simp at ha
  | cons n ns ih =>
    simp only [List.mem_cons] at ha
    rcases ha with he | ha
    · subst n
      have hm := gbpBelow_mono ns (Nat.le_of_lt hab)
      simp only [gbpBelow, Nat.lt_irrefl, ite_false, ite_eq_left hab]
      omega
    · have hh := ih ha
      simp only [gbpBelow]
      by_cases hn : n < a
      · have hnb : n < b := by omega
        simp only [ite_eq_left hn, ite_eq_left hnb]
        omega
      · by_cases hnb : n < b <;> simp only [ite_eq_right hn, hnb, ↓reduceIte] <;> omega

/-- Quantitative invariant: dependency duplication does not increase the
number of distinct decreasing ranks on an evaluation branch. -/
theorem gbpEval_rank_bound_on_trace {t f x v : Tree} (h : gbpEval t f x v)
    {B : Nat} (hsize : t.size ≤ B) :
    ∀ F X V, gbpSRoute F X V f x v →
      (∀ kN φ v, gbpReflected t kN φ v →
        gbpSRoute F X V gpwSearchT (.fork gpbAx (.fork kN φ)) v →
        gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v < 3 ^ B) →
      gbpCount f x v < 3 ^ (B + gbpBelow (gbpRanks t) (gbpCount f x v) + 1) := by
  induction h with
  | run u f x v hu hv =>
    intro F X V hroute hcheap
    obtain ⟨m, hm, hb⟩ := r15BareStretch_ap_cost (gpwFuel u) f x v hv
    have hs := gbpAt_size hu
    have hf := r15BareStretch_fuel_lt_size u
    have he := gbpCount_eq hm
    have hd : gpwFuel u ≤ B := by
      simp only [gpwPRun, Tree.size] at hs
      omega
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show gpwFuel u ≤ B + gbpBelow (gbpRanks t) (gbpCount f x v) + 1 by omega)
    have hc : gbpCount f x v < 3 ^ (gpwFuel u) := by rw [he]; exact hb
    exact Nat.lt_of_lt_of_le hc hp
  | r1 kN φ ha hp =>
    intro F X V hroute hcheap
    have hb := hcheap kN φ Tree.tt (Or.inl ⟨rfl, ha, hp⟩) hroute
    exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
  | r3 kN φ ha hp =>
    intro F X V hroute hcheap
    have hb := hcheap kN φ Tree.ff (Or.inr ⟨rfl, ha, hp⟩) hroute
    exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
  | step a b z az bz r _ h1 h2 h3 ih1 ih2 ih3 =>
    intro F X V hroute hcheap
    have ev1 := gbpEval_eval h1
    have ev2 := gbpEval_eval h2
    have ev3 := gbpEval_eval h3
    have route1 := gbpSRoute_trans hroute (.left ev1 ev2 ev3 (.refl _ _ _))
    have route2 := gbpSRoute_trans hroute (.middle ev1 ev2 ev3 (.refl _ _ _))
    have route3 := gbpSRoute_trans hroute (.right ev1 ev2 ev3 (.refl _ _ _))
    have hc1 := gbpEval_count h1
    have hc2 := gbpEval_count h2
    have hc3 := gbpEval_count h3
    have he := gbpCount_eq (Tree.EvalC.s hc1 hc2 hc3)
    have hl1 : gbpCount a z az < gbpCount (.fork (.stem a) b) z r := by rw [he]; omega
    have hl2 : gbpCount b z bz < gbpCount (.fork (.stem a) b) z r := by rw [he]; omega
    have hl3 : gbpCount az bz r < gbpCount (.fork (.stem a) b) z r := by rw [he]; omega
    have hs1 := gbpBelow_step (gbpEval_rank_mem h1) hl1
    have hs2 := gbpBelow_step (gbpEval_rank_mem h2) hl2
    have hs3 := gbpBelow_step (gbpEval_rank_mem h3) hl3
    have hp1 := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount a z az) + 1 ≤
        B + gbpBelow (gbpRanks t) (gbpCount (.fork (.stem a) b) z r) by omega)
    have hp2 := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount b z bz) + 1 ≤
        B + gbpBelow (gbpRanks t) (gbpCount (.fork (.stem a) b) z r) by omega)
    have hp3 := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount az bz r) + 1 ≤
        B + gbpBelow (gbpRanks t) (gbpCount (.fork (.stem a) b) z r) by omega)
    have hb1 := Nat.lt_of_lt_of_le (ih1 F X V route1 hcheap) hp1
    have hb2 := Nat.lt_of_lt_of_le (ih2 F X V route2 hcheap) hp2
    have hb3 := Nat.lt_of_lt_of_le (ih3 F X V route3 hcheap) hp3
    rw [Nat.pow_succ]
    omega

theorem gbpEval_rank_bound_of_reflection {t f x v : Tree} (h : gbpEval t f x v)
    {B : Nat} (hsize : t.size ≤ B)
    (hcheap : ∀ kN φ v, gbpReflected t kN φ v →
      gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v < 3 ^ B) :
    gbpCount f x v < 3 ^ (B + gbpBelow (gbpRanks t) (gbpCount f x v) + 1) :=
  gbpEval_rank_bound_on_trace h hsize f x v (.refl _ _ _)
    (fun kN φ v hr _ => hcheap kN φ v hr)

/-- Reflected executions enter only through their actual ordinary count;
the remaining amplification is exponential in stored dependency support. -/
theorem gbpEval_bounded_reflection {t f x v : Tree} (h : gbpEval t f x v)
    {B : Nat} (hsize : t.size ≤ B)
    (hcheap : ∀ kN φ v, gbpReflected t kN φ v →
      gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v < 3 ^ B) :
    gbpCount f x v < 3 ^ (B + t.size + 1) := by
  have hb := gbpEval_rank_bound_of_reflection h hsize hcheap
  have hs := gbpBelow_le (gbpRanks t) (gbpCount f x v)
  rw [gbpRanks_length] at hs
  exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))

/-- Reusable original-system proof-length/runtime principle. The excluded
instances are exactly active R1 and R3; every other original rule is allowed. -/
theorem gbpEval_without_reflection {t f x v : Tree} (h : gbpEval t f x v)
    (hn : ¬ gbpHasReflection t) : gbpCount f x v < 3 ^ (2 * t.size + 1) := by
  have hcheap : ∀ kN φ v, gbpReflected t kN φ v →
      gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v < 3 ^ t.size := by
    intro kN φ v hr
    rcases hr with ⟨_, ha, _⟩ | ⟨_, ha, _⟩
    · exact False.elim (hn (Or.inl ⟨kN, φ, ha⟩))
    · exact False.elim (hn (Or.inr ⟨kN, φ, ha⟩))
  simpa only [Nat.two_mul] using gbpEval_bounded_reflection h (Nat.le_refl _) hcheap

/-- Native checked form, with exact accepted grade and an actual execution. -/
theorem gbpChecked_reflection_or_runtime {t f x v : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv f x v, c)) :
    gbpHasReflection t ∨
      ∃ m, Tree.EvalC f x v m ∧ m < 3 ^ (2 * c + 1) := by
  classical
  by_cases hr : gbpHasReflection t
  · exact Or.inl hr
  · have hp := gbpChecked_provenance hc
    have hb := gbpEval_without_reflection hp hr
    have he := gpwR_size (gpwChk_iff.1 hc) rfl
    exact Or.inr ⟨gbpCount f x v, gbpEval_count hp, by simpa only [he] using hb⟩

/-- Full-checker quantitative alternative with an arbitrary run-fuel ceiling.
If no enabled reflection reaches that runtime, stored support limits the
certified execution's amplification by `3^(c+1)`. -/
theorem gbpChecked_expensive_reflection_or_runtime {t f x v : Tree} {c B : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv f x v, c)) (hB : c ≤ B) :
    gbpExpensiveReflection t B ∨
      ∃ m, Tree.EvalC f x v m ∧ m < 3 ^ (B + c + 1) := by
  classical
  by_cases hr : gbpExpensiveReflection t B
  · exact Or.inl hr
  · have he := gpwR_size (gpwChk_iff.1 hc) rfl
    have hsize : t.size ≤ B := by omega
    have hcheap : ∀ kN φ v, gbpReflected t kN φ v →
        gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v < 3 ^ B := by
      intro kN φ v href
      apply Nat.lt_of_not_le
      intro hm
      exact hr ⟨kN, φ, v, href, hm⟩
    have hp := gbpChecked_provenance hc
    have hb := gbpEval_bounded_reflection hp hsize hcheap
    exact Or.inr ⟨gbpCount f x v, gbpEval_count hp, by simpa only [he] using hb⟩

/-- Trace-local version: an enabled but unused off-trace axiom cannot be
selected as the amplification witness. The returned route consists solely
of actual S-evaluation subexecutions of this exact certified call. -/
theorem gbpChecked_expensive_trace_or_runtime {t f x v : Tree} {c B : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv f x v, c)) (hB : c ≤ B) :
    gbpExpensiveTraceReflection t f x v B ∨
      ∃ m, Tree.EvalC f x v m ∧ m < 3 ^ (B + c + 1) := by
  classical
  by_cases hr : gbpExpensiveTraceReflection t f x v B
  · exact Or.inl hr
  · have he := gpwR_size (gpwChk_iff.1 hc) rfl
    have hsize : t.size ≤ B := by omega
    have hcheap : ∀ kN φ w, gbpReflected t kN φ w →
        gbpSRoute f x v gpwSearchT (.fork gpbAx (.fork kN φ)) w →
        gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w < 3 ^ B := by
      intro kN φ w href hroute
      apply Nat.lt_of_not_le
      intro hm
      exact hr ⟨kN, φ, w, href, hroute, hm⟩
    have hp := gbpChecked_provenance hc
    have hb := gbpEval_rank_bound_on_trace hp hsize f x v (.refl _ _ _) hcheap
    have hs := gbpBelow_le (gbpRanks t) (gbpCount f x v)
    rw [gbpRanks_length] at hs
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount f x v) + 1 ≤ B + c + 1 by omega)
    exact Or.inr ⟨gbpCount f x v, gbpEval_count hp, Nat.lt_of_lt_of_le hb hpow⟩

theorem gbpDouble_dominates_linear : ∀ n : Nat, 4 * (n + 9) + 2 ≤ 2 ^ (n + 6)
  | 0 => by decide
  | n + 1 => by
    have ih := gbpDouble_dominates_linear n
    rw [show n + 1 + 6 = (n + 6) + 1 by omega, Nat.pow_succ]
    omega

theorem gbpRuntime_vs_exhaustion {k : Nat} (hk : 9 ≤ k) :
    3 ^ (2 * k + 1) ≤ 2 ^ (2 ^ (k - 3)) := by
  have hl := gbpDouble_dominates_linear (k - 9)
  have he1 : k - 9 + 9 = k := by omega
  have he2 : k - 9 + 6 = k - 3 := by omega
  rw [he1, he2] at hl
  have hb := Nat.pow_le_pow_left (by omega : 3 ≤ 4) (2 * k + 1)
  have hf : 4 ^ (2 * k + 1) = 2 ^ (4 * k + 2) := by
    change (2 ^ 2) ^ (2 * k + 1) = _
    rw [← Nat.pow_mul]
    congr 1
    omega
  rw [hf] at hb
  exact Nat.le_trans hb (Nat.pow_le_pow_right (by omega) hl)

/-- Unbounded original-bot consequence, for every opponent and answer.
Every affordable proof must use original search reflection somewhere below
its MP intermediates; absence of all symbolic reflection is impossible. -/
theorem gbpAffordable_bare_reflection {k j : Nat} (hk : 9 ≤ k) {t Y v : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) Y v, c))
    (hb : c ≤ k) : gbpHasReflection t := by
  rcases gbpChecked_reflection_or_runtime hc with hr | ⟨m, hm, htime⟩
  · exact hr
  · have hl := r15BareStretch_bare_double_exponential (by omega : 3 ≤ k) hm
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3) (show 2 * c + 1 ≤ 2 * k + 1 by omega)
    have hx := gbpRuntime_vs_exhaustion hk
    omega

/-- Stronger necessity: an enabled supported reflected search itself takes
at least `3^k` actual evaluation steps. Both the leaf and its actual original
box premise are present in the extracted evidence. R1 and R3 stay distinct. -/
theorem gbpAffordable_bare_expensive_reflection {k j : Nat} (hk : 9 ≤ k)
    {t Y v : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) Y v, c))
    (hb : c ≤ k) : gbpExpensiveReflection t k := by
  rcases gbpChecked_expensive_reflection_or_runtime hc hb with hr | ⟨m, hm, htime⟩
  · exact hr
  · have hl := r15BareStretch_bare_double_exponential (by omega : 3 ≤ k) hm
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3) (show k + c + 1 ≤ 2 * k + 1 by omega)
    have hx := gbpRuntime_vs_exhaustion hk
    omega

/-- The expensive reflection is on an actual subexecution route of this
original bare call, for every opponent and output and every accepted tree. -/
theorem gbpAffordable_bare_expensive_trace {k j : Nat} (hk : 9 ≤ k)
    {t Y v : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) Y v, c))
    (hb : c ≤ k) : gbpExpensiveTraceReflection t (gbsBareP k j) Y v k := by
  rcases gbpChecked_expensive_trace_or_runtime hc hb with hr | ⟨m, hm, htime⟩
  · exact hr
  · have hl := r15BareStretch_bare_double_exponential (by omega : 3 ≤ k) hm
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3) (show k + c + 1 ≤ 2 * k + 1 by omega)
    have hx := gbpRuntime_vs_exhaustion hk
    omega

/-- Concrete operational residual for ruling out positive reflection in
the second query. This is an unproved property of the literal compiled
program's actual S-subexecutions, independent of proof-certificate syntax. -/
def gbpSecondPositiveTraceFree (k : Nat) : Prop :=
  ∀ kN φ, ¬ gbpSRoute (gbsBareP k k) gfbDB Tree.ff
    gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.tt

/-- Explicit reduction of R3 necessity to the operational residual above.
The guard is not assumed silently and is not established in this module.
Even this conclusion would not extract a same-budget antecedent proof. -/
theorem gbpAffordable_second_R3_of_trace_free {k : Nat} (hk : 9 ≤ k)
    (hfree : gbpSecondPositiveTraceFree k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    ∃ kN φ, gbpAxAt t (.stem (.fork kN φ)) ∧
      (¬ gpwPrv gpbAx (gpwVal kN) φ) ∧
      gbpSRoute (gbsBareP k k) gfbDB Tree.ff
        gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.ff ∧
      3 ^ k ≤ gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) Tree.ff := by
  obtain ⟨kN, φ, v, hr, hroute, hcost⟩ := gbpAffordable_bare_expensive_trace hk hc hb
  rcases hr with ⟨rfl, ha, hp⟩ | ⟨rfl, ha, hp⟩
  · exact False.elim (hfree kN φ hroute)
  · exact ⟨kN, φ, ha, hp, hroute, hcost⟩

/-- Invert a real S-route using determinism to fix its intermediate values. -/
theorem gbpSRoute_s_branches {a b z az bz r F X V : Tree}
    (h1 : Tree.Eval a z az) (h2 : Tree.Eval b z bz) (h3 : Tree.Eval az bz r)
    (hne : (.fork (.stem a) b : Tree) ≠ F)
    (h : gbpSRoute (.fork (.stem a) b) z r F X V) :
    gbpSRoute a z az F X V ∨ gbpSRoute b z bz F X V ∨ gbpSRoute az bz r F X V := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | left ha hb hc hr =>
    have he1 := Tree.Eval.det ha h1
    have he2 := Tree.Eval.det hb h2
    subst he1
    subst he2
    exact Or.inl hr
  | middle ha hb hc hr =>
    have he1 := Tree.Eval.det ha h1
    have he2 := Tree.Eval.det hb h2
    subst he1
    subst he2
    exact Or.inr (Or.inl hr)
  | right ha hb hc hr =>
    have he1 := Tree.Eval.det ha h1
    have he2 := Tree.Eval.det hb h2
    subst he1
    subst he2
    exact Or.inr (Or.inr hr)

/-- The literal first query when the opponent is DB. -/
def gbpFirstDBQuery (k j : Nat) : Tree :=
  gfbQuery gpbAx k (gpwEv gfbDB (gbsBareP k j) Tree.tt)

theorem gbpFirstDBSearch_eval (k j : Nat) :
    Tree.Eval gpwSearchT (gbpFirstDBQuery k j) Tree.ff := by
  apply (gpbSearch1_ff k _).2
  intro hp
  obtain ⟨n, hn⟩ := gpwSound_prv gpbAx_true hp
  exact gpbTT_ne_FF (gpvAp_K hn)

/-- Long reflected subexecutions cannot sit in the unchanged bot's small
identity, selector or query-building stages. They occur inside the exact
negative first search, even if a certificate used arbitrary run shortcuts. -/
theorem gbpBare_DB_route_focus {k j : Nat} {q w : Tree}
    (hroute : gbpSRoute (gbsBareP k j) gfbDB Tree.ff gpwSearchT q w)
    (hlarge : 3000 < gbpCount gpwSearchT q w) :
    gbpSRoute gpwSearchT (gbpFirstDBQuery k j) Tree.ff gpwSearchT q w := by
  have hsearch := gbpFirstDBSearch_eval k j
  obtain ⟨nQ, hnQ, hQ⟩ := gbsBareQ1_run gpwSearchT gpbAx k j gfbDB
  have hC : Tree.Eval (gbsBareC1 gpwSearchT gpbAx k j) gfbDB Tree.ff :=
    gfbComp_eval hQ.eval hsearch
  have hD := gbsBareD_ff gpwSearchT gpbAx j
  have hP1 := gbpBareP1_DB_eval k j
  have hI := gpbI_run gfbDB
  have hDB : Tree.EvalC (.fork .leaf Tree.ff) gfbDB Tree.ff 1 := .k _ _
  have hneP : gbsBareP k j ≠ gpwSearchT := by
    intro he
    have hs := r15BareStretch_source_gt_search k j
    rw [he] at hs
    omega
  have hneP1 : gbsBareP1 gpwSearchT gpbAx k j ≠ gpwSearchT := by
    intro he
    have hs := congrArg Tree.size he
    simp only [gbsBareP1, gbsBareC1, gfbComp, Tree.size] at hs
    omega
  have hneC : gbsBareC1 gpwSearchT gpbAx k j ≠ gpwSearchT := by
    intro he
    have hs := congrArg Tree.size he
    simp only [gbsBareC1, gfbComp, Tree.size] at hs
    omega
  have routeP1 : gbpSRoute (gbsBareP1 gpwSearchT gpbAx k j) gfbDB
      (.fork .leaf Tree.ff) gpwSearchT q w := by
    rcases gbpSRoute_s_branches hP1 hI.eval hDB.eval hneP hroute with hr | hr | hr
    · exact hr
    · have hs := gbpSRoute_count_le hr
      rw [gbpCount_eq hI] at hs
      omega
    · have hs := gbpSRoute_count_le hr
      rw [gbpCount_eq hDB] at hs
      omega
  have routeC : gbpSRoute (gbsBareC1 gpwSearchT gpbAx k j) gfbDB Tree.ff
      gpwSearchT q w := by
    have hK : Tree.EvalC (.fork .leaf (gbsBareD gpwSearchT gpbAx j)) gfbDB
        (gbsBareD gpwSearchT gpbAx j) 1 := .k _ _
    rcases gbpSRoute_s_branches hK.eval hC hD.eval hneP1 routeP1 with hr | hr | hr
    · have hs := gbpSRoute_count_le hr
      rw [gbpCount_eq hK] at hs
      omega
    · exact hr
    · have hs := gbpSRoute_count_le hr
      rw [gbpCount_eq hD] at hs
      omega
  have hK : Tree.EvalC (.fork .leaf gpwSearchT) gfbDB gpwSearchT 1 := .k _ _
  rcases gbpSRoute_s_branches hK.eval hQ.eval hsearch hneC routeC with hr | hr | hr
  · have hs := gbpSRoute_count_le hr
    rw [gbpCount_eq hK] at hs
    omega
  · have hs := gbpSRoute_count_le hr
    rw [gbpCount_eq hQ] at hs
    omega
  · exact hr

/-- Unconditional exact-search focus, for every affordable original DB-query
proof, at all first budgets k >= 9 and every second budget j. The reflected
query is not yet identified with the outer query; possible reentry remains. -/
theorem gbpAffordable_DB_reflection_focus {k j : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    ∃ kN φ w, gbpReflected t kN φ w ∧
      gbpSRoute gpwSearchT (gbpFirstDBQuery k j) Tree.ff
        gpwSearchT (.fork gpbAx (.fork kN φ)) w ∧
      3 ^ k ≤ gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w := by
  obtain ⟨kN, φ, w, hr, hroute, hcost⟩ := gbpAffordable_bare_expensive_trace hk hc hb
  have hsmall : 3000 < 3 ^ k := by
    have h9 : 3000 < 3 ^ 9 := by decide
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3) hk
    omega
  exact ⟨kN, φ, w, hr, gbpBare_DB_route_focus hroute (by omega), hcost⟩

theorem gbpAffordable_second_reflection {k : Nat} (hk : 9 ≤ k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c))
    (hb : c ≤ k) : gbpHasReflection t := gbpAffordable_bare_reflection hk hc hb

theorem gbpAffordable_first_reflection {k : Nat} (hk : 9 ≤ k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt, c))
    (hb : c ≤ k) : gbpHasReflection t := gbpAffordable_bare_reflection hk hc hb

theorem gbpAt_run_only {l u f x : Tree} (h : gbpAt l (gpwPRun u f x)) :
    l = gpwPRun u f x := by
  cases h with
  | refl => rfl

theorem gbpRun_no_reflection (u f x : Tree) : ¬ gbpHasReflection (gpwPRun u f x) := by
  intro h
  rcases h with ⟨kN, φ, p, ⟨n, hn, _⟩, _, _⟩ | ⟨kN, φ, n, hn, _⟩
  · have he := gbpAt_run_only hn
    cases he
  · have he := gbpAt_run_only hn
    cases he

/-- Nonvacuous reflection-free instance of the runtime theorem, accepted by
the actual original checker. No restricted replacement checker is used. -/
theorem gbpReflection_free_DB_witness :
    ∃ t m, gpwChk gpbAx .leaf t = some (gpwEv gfbDB gfbDB Tree.ff, t.size) ∧
      ¬ gbpHasReflection t ∧ Tree.EvalC gfbDB gfbDB Tree.ff m ∧
      m < 3 ^ (2 * t.size + 1) := by
  let t := gpwPRun (Tree.num 1) gfbDB gfbDB
  have hv : Tree.ap (gpwFuel (Tree.num 1)) gfbDB gfbDB = some Tree.ff := by
    rw [gpwFuel_num]
    exact gpvAp_K1 _ _
  have hr : GpwChkR gpbAx .leaf t (gpwEv gfbDB gfbDB Tree.ff) _ := .run hv
  have hc := gpwChk_of_R hr
  rw [gpwR_size hr rfl] at hc
  have hn : ¬ gbpHasReflection t := gbpRun_no_reflection _ _ _
  have hp := gbpChecked_provenance hc
  exact ⟨t, gbpCount gfbDB gfbDB Tree.ff, hc, hn, gbpEval_count hp,
    gbpEval_without_reflection hp hn⟩

/-- Constructive counterroute to extending the reflection-free bound to all
original proofs: a fixed K theorem is reflected at arbitrary budget B.
Certificate size is logarithmic in B under the unchanged numeral encoding,
while this literal eager search actually takes doubly exponential work.
This is a search certificate, not a cheap second-query certificate. -/
theorem gbpReflectedSearch_witness (B : Nat) (hB : 5 ≤ B) :
    ∃ t m, let φ := gpwImp .leaf (gpwImp .leaf .leaf)
      let q := .fork gpbAx (.fork (gpwN B) φ)
      gpwChk gpbAx .leaf t = some (gpwEv gpwSearchT q Tree.tt, t.size) ∧
        t.size ≤ 2 * (gpwN B).size + 1041 ∧
        Tree.EvalC gpwSearchT q Tree.tt m ∧ 2 ^ (2 ^ (B - 3)) + 18 ≤ m := by
  let φ := gpwImp .leaf (gpwImp .leaf .leaf)
  have hp : gpwPrv gpbAx 5 φ := gpwPrv_K gpbAx .leaf .leaf
  have hb := gpwPrv_nec hp hB
  have ha := gpbAx_R1 (gpwN B) φ
  have hc := gpwPrv_mp ha hb
  have hcert : gpwPrv gpbAx (2 * (gpwN B).size + 1041)
      (gpwEv gpwSearchT (.fork gpbAx (.fork (gpwN B) φ)) Tree.tt) := by
    apply gpwPrv_mono _ hc
    simp only [φ, gpwImp, Tree.size]
    omega
  obtain ⟨t, ht, hs, _⟩ := gbpPrv_provenance hcert
  have hpB : gpwPrv gpbAx B φ := gpwPrv_mono hB hp
  obtain ⟨m, hm⟩ := ((gpbSearch1_tt B φ).2 hpB).cost
  have hl := r15BareStretch_search_count_lower hm
  rw [gpwVal_N] at hl
  have hd := r15BareStretch_count_double (B - 3)
  have he : B - 3 + 2 = B - 1 := by omega
  rw [he] at hd
  exact ⟨t, m, ht, hs, hm, by omega⟩

end Gat
end TreeCalculus

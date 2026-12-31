/-
# Indirection predecessors for introduced wire overlaps

This is our explicit-variant repair of the wire-overlap case in the proof
of [Sal18, Proposition 6], A. Salikhmetov, arXiv:1806.07275v4,
https://arxiv.org/html/1806.07275v4 . The calculus and confluence target
are Salikhmetov's. The predecessor construction here is ours.

**`Repair.Wire.context_fresh`** derives all freshness conditions from the
common reduct's linear name bound. **`Repair.Wire.indirection_diamond`**
constructs a well-formed predecessor of the two sources, with one strict
indirection to each. It allows any unary symbol, arbitrary auxiliary terms,
an arbitrary interface and an arbitrary equation context. Predecessor
well-formedness is derived; source well-formedness is explicit.
**`proper_overlap_shape`** classifies every one-equation overlap of two
self-unary wire contributions. **`proper_overlap_lists_diamond`** then
closes every proper overlap with nonempty shared and exclusive parts for
this rule family; singleton parts are derived from contribution lengths.
**`unary_overlap_regression`** applies this construction to W3's example.

Not proved here. Exhaustiveness for general interaction peaks, Propositions
4–5, or a sufficient replacement confluence criterion is not established.
This module proves a family of indirection diamonds. Later repair modules
give compound crossed and one-sided containment peaks refuting the uniform
strict closing obligation for the present reversibility predicate; no such
generalization of the wire diamonds is asserted here.
-/
import TreeCalculus.IxRevSal

namespace TreeCalculus.Ix.Rev.Sal
namespace Repair.Wire

variable {S : Signature}

/-- A fresh representative of the self-unary wire rule. -/
def rule (k : S.Kind) (x : Nat) : Rule S := ⟨k, k, [.name x, .name x]⟩

/-- An active pair of two occurrences of the same unary symbol. -/
def active (k : K) (a b : Term K) : Equation K :=
  Equation.mk (.agent k [a]) (.agent k [b])

/-- The common reduct of the two overlapping wire contributions. -/
def target (f : List (Term S.Kind)) (x y : Nat) (u v : Term S.Kind)
    (rest : List (Equation S.Kind)) : Configuration S :=
  ⟨f, Equation.mk (.name x) (.name y) ::
    Equation.mk u (.name x) :: Equation.mk v (.name y) :: rest⟩

/-- The first source retains the second contribution's exclusive equation. -/
def leftSource (k : S.Kind) (f : List (Term S.Kind)) (y : Nat)
    (u v : Term S.Kind) (rest : List (Equation S.Kind)) : Configuration S :=
  ⟨f, active k (.name y) u :: Equation.mk v (.name y) :: rest⟩

/-- The second source retains the first contribution's exclusive equation. -/
def rightSource (k : S.Kind) (f : List (Term S.Kind)) (x : Nat)
    (u v : Term S.Kind) (rest : List (Equation S.Kind)) : Configuration S :=
  ⟨f, active k (.name x) v :: Equation.mk u (.name x) :: rest⟩

/-- Keep the two introduced names at the unary active pair's auxiliaries. -/
def predecessor (k : S.Kind) (f : List (Term S.Kind)) (x y : Nat)
    (u v : Term S.Kind) (rest : List (Equation S.Kind)) : Configuration S :=
  ⟨f, active k (.name x) (.name y) ::
    Equation.mk u (.name x) :: Equation.mk v (.name y) :: rest⟩

private theorem wire_count_mk (a b : Term K) (n : Nat) :
    (Equation.mk a b).count n = a.names.count n + b.names.count n := rfl

private theorem wire_active_count (k : K) (a b : Term K) (n : Nat) :
    (active k a b).count n = a.names.count n + b.names.count n := by
  simp only [active, wire_count_mk, Term.names_agent, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

private theorem wire_target_count (f : List (Term S.Kind)) (x y n : Nat)
    (u v : Term S.Kind) (rest : List (Equation S.Kind)) :
    (target f x y u v rest).count n = (Configuration.mk f rest).count n +
      2 * (Term.name (K := S.Kind) x).names.count n +
      2 * (Term.name (K := S.Kind) y).names.count n +
      u.names.count n + v.names.count n := by
  simp only [Configuration.count, target, List.map_cons, List.sum_cons, wire_count_mk]
  omega

/-- Target linearity makes the two introduced names distinct and excludes
both names from each auxiliary term and from the entire old context. -/
theorem context_fresh (f : List (Term S.Kind)) (x y : Nat)
    (u v : Term S.Kind) (rest : List (Equation S.Kind))
    (hc : (target f x y u v rest).WF) :
    x ≠ y ∧ (Configuration.mk f rest).count x = 0 ∧
      (Configuration.mk f rest).count y = 0 ∧
      x ∉ u.names ∧ x ∉ v.names ∧ y ∉ u.names ∧ y ∉ v.names := by
  have hbₓ : (target f x y u v rest).count x ≤ 2 := hc.2.2 x
  have hbᵧ : (target f x y u v rest).count y ≤ 2 := hc.2.2 y
  rw [wire_target_count] at hbₓ hbᵧ
  have hxy : x ≠ y := by
    intro he
    subst y
    simp only [Term.names, List.count_cons_self, List.count_nil] at hbₓ
    omega
  have hx : (Term.name (K := S.Kind) x).names.count x = 1 := by simp [Term.names]
  have hy : (Term.name (K := S.Kind) y).names.count y = 1 := by simp [Term.names]
  have hxy₀ : (Term.name (K := S.Kind) x).names.count y = 0 := by
    simp [Term.names, hxy]
  have hyx₀ : (Term.name (K := S.Kind) y).names.count x = 0 := by
    simp [Term.names, Ne.symm hxy]
  rw [hx, hyx₀] at hbₓ
  rw [hy, hxy₀] at hbᵧ
  refine ⟨hxy, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact List.count_eq_zero.mp (by omega)
  · exact List.count_eq_zero.mp (by omega)
  · exact List.count_eq_zero.mp (by omega)
  · exact List.count_eq_zero.mp (by omega)

private theorem wire_term_subst_eq (x : Nat) (u t : Term K) (hx : x ∉ t.names) :
    Term.subst x u t = t := by
  cases t with
  | name n =>
    have hn : n ≠ x := by intro he; exact hx (by simp [Term.names, he])
    simp only [Term.subst, hn, ite_false]
  | agent k ts =>
    rw [Term.names_agent] at hx
    rw [Term.subst]
    congr 1
    exact (List.map_congr_left (g := id) (fun t ht =>
      wire_term_subst_eq x u t (fun hn => hx
        (List.mem_flatMap.mpr ⟨t, ht, hn⟩)))).trans (List.map_id ts)
termination_by t

private theorem wire_equation_subst_eq (x : Nat) (u : Term K) (e : Equation K)
    (hx : ¬ e.Occurs x) : Equation.subst x u e = e := by
  induction e using Quotient.inductionOn with
  | _ ab =>
    change Equation.mk (Term.subst x u ab.1) (Term.subst x u ab.2) = Equation.mk ab.1 ab.2
    have h₁ : x ∉ ab.1.names := fun hn => hx (.inl hn)
    have h₂ : x ∉ ab.2.names := fun hn => hx (.inr hn)
    rw [wire_term_subst_eq x u ab.1 h₁, wire_term_subst_eq x u ab.2 h₂]

private theorem wire_le_sum (ns : List Nat) (n : Nat) (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => cases h
  | cons a ns ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have hh := ih h
      omega

private theorem wire_context_subst (f : List (Term S.Kind))
    (rest : List (Equation S.Kind)) (x : Nat) (u : Term S.Kind)
    (hx : (Configuration.mk f rest).count x = 0) :
    f.map (Term.subst x u) = f ∧ rest.map (Equation.subst x u) = rest := by
  have hf : (f.flatMap Term.names).count x = 0 := by
    change (f.flatMap Term.names).count x + (rest.map (Equation.count x)).sum = 0 at hx
    omega
  have hr : (rest.map (Equation.count x)).sum = 0 := by
    change (f.flatMap Term.names).count x + (rest.map (Equation.count x)).sum = 0 at hx
    omega
  constructor
  · exact (List.map_congr_left (g := id) (fun t ht =>
      wire_term_subst_eq x u t (fun hn => List.count_eq_zero.mp hf
        (List.mem_flatMap.mpr ⟨t, ht, hn⟩)))).trans (List.map_id f)
  · apply (List.map_congr_left (g := id) ?_).trans (List.map_id rest)
    intro e he
    apply wire_equation_subst_eq
    intro hn
    have hp := (Equation.occurs_iff_count_pos e x).mp hn
    have hl := wire_le_sum (rest.map (Equation.count x)) (e.count x)
      (List.mem_map.mpr ⟨e, he, rfl⟩)
    omega

private theorem wire_unary_wf (k : S.Kind) (hk : S.arity k = 1) (n : Nat) :
    Term.WF S (.agent k [.name n]) :=
  (Term.wf_agent ..).mpr ⟨hk.symm, by
    intro t ht
    have he : t = .name n := List.mem_singleton.mp ht
    subst t
    exact Term.wf_name _ _⟩

/-- The predecessor has exactly the common reduct's name counts, so its
well-formedness follows without a predecessor invariant as an extra premise. -/
theorem predecessor_wf (k : S.Kind) (hk : S.arity k = 1)
    (f : List (Term S.Kind)) (x y : Nat) (u v : Term S.Kind)
    (rest : List (Equation S.Kind)) (hc : (target f x y u v rest).WF) :
    (predecessor k f x y u v rest).WF := by
  refine ⟨hc.1, ?_, ?_⟩
  · intro e he
    change e ∈ active k (.name x) (.name y) ::
      Equation.mk u (.name x) :: Equation.mk v (.name y) :: rest at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨wire_unary_wf k hk x, wire_unary_wf k hk y⟩
    · exact hc.2.1 e (List.mem_cons_of_mem _ he)
  · intro n
    have hb := hc.2.2 n
    change (f.flatMap Term.names).count n +
      ((active k (.name x) (.name y) :: Equation.mk u (.name x) ::
        Equation.mk v (.name y) :: rest).map (Equation.count n)).sum ≤ 2
    change (f.flatMap Term.names).count n +
      ((Equation.mk (.name x) (.name y) :: Equation.mk u (.name x) ::
        Equation.mk v (.name y) :: rest).map (Equation.count n)).sum ≤ 2 at hb
    simpa only [List.map_cons, List.sum_cons, wire_active_count, wire_count_mk] using hb

/-- The wire-overlap sources have a common predecessor by two strict
indirections, for arbitrary terms, interface and equation context. -/
theorem indirection_diamond (k : S.Kind) (hk : S.arity k = 1)
    (f : List (Term S.Kind)) (x y : Nat) (u v : Term S.Kind)
    (rest : List (Equation S.Kind))
    (hc : (target f x y u v rest).WF)
    (hl : (leftSource k f y u v rest).WF)
    (hr : (rightSource k f x u v rest).WF) :
    ∃ b : Configuration S, b.WF ∧
      Indirection b (leftSource k f y u v rest) ∧
      Indirection b (rightSource k f x u v rest) := by
  obtain ⟨hxy, hcx, hcy, hxu, hxv, hyu, hyv⟩ := context_fresh f x y u v rest hc
  have hb := predecessor_wf k hk f x y u v rest hc
  have hsx := wire_context_subst f rest x u hcx
  have hsy := wire_context_subst f rest y v hcy
  refine ⟨predecessor k f x y u v rest, hb, ?_, ?_⟩
  · refine ⟨x, u, active k (.name x) (.name y) :: Equation.mk v (.name y) :: rest,
      hxu, ?_, hb, hl, ?_, hsx.1.symm, ?_⟩
    · right
      refine ⟨_, List.mem_cons_self, ?_⟩
      apply (Equation.occurs_mk ..).mpr
      left
      simp [Term.names_agent, Term.names]
    · change (active k (.name x) (.name y) :: Equation.mk u (.name x) ::
        Equation.mk v (.name y) :: rest).Perm
        (Equation.mk (.name x) u :: active k (.name x) (.name y) ::
          Equation.mk v (.name y) :: rest)
      rw [Equation.mk_comm (.name x) u]
      exact List.Perm.swap _ _ _
    · change (active k (.name y) u :: Equation.mk v (.name y) :: rest).Perm _
      have ha : Equation.subst x u (active k (.name x) (.name y)) =
          active k (.name y) u := by
        simp only [active, Equation.subst_mk, Term.subst_agent, List.map_cons, List.map_nil]
        simp only [Term.subst, ite_true, Ne.symm hxy, ite_false]
        exact Equation.mk_comm ..
      have he : Equation.subst x u (Equation.mk v (.name y)) = Equation.mk v (.name y) := by
        rw [Equation.subst_mk, wire_term_subst_eq x u v hxv]
        simp only [Term.subst, Ne.symm hxy, ite_false]
      apply List.Perm.of_eq
      rw [List.map_cons, List.map_cons, ha, he, hsx.2]
  · refine ⟨y, v, active k (.name x) (.name y) :: Equation.mk u (.name x) :: rest,
      hyv, ?_, hb, hr, ?_, hsy.1.symm, ?_⟩
    · right
      refine ⟨_, List.mem_cons_self, ?_⟩
      apply (Equation.occurs_mk ..).mpr
      right
      simp [Term.names_agent, Term.names]
    · change List.Perm _ (Equation.mk (.name y) v :: _)
      rw [Equation.mk_comm (.name y) v]
      exact List.perm_middle (l₁ := [_, _]) (l₂ := rest)
    · change (active k (.name x) v :: Equation.mk u (.name x) :: rest).Perm _
      have ha : Equation.subst y v (active k (.name x) (.name y)) =
          active k (.name x) v := by
        simp only [active, Equation.subst_mk, Term.subst_agent, List.map_cons, List.map_nil]
        simp only [Term.subst, hxy, ite_false, ite_true]
      have he : Equation.subst y v (Equation.mk u (.name x)) = Equation.mk u (.name x) := by
        rw [Equation.subst_mk, wire_term_subst_eq y v u hyu]
        simp only [Term.subst, hxy, ite_false]
      apply List.Perm.of_eq
      rw [List.map_cons, List.map_cons, ha, he, hsy.2]

private theorem wire_pair_perm {a b c d : A} (h : List.Perm [a, b] [c, d]) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      h.mem_iff.mp (List.mem_cons_self : a ∈ [a, b])
  rcases ha with ha | ha
  · subst c
    exact .inl ⟨rfl, List.singleton_perm_singleton.mp h.cons_inv⟩
  · subst d
    exact .inr ⟨rfl, List.singleton_perm_singleton.mp
      (h.trans (List.Perm.swap a c [])).cons_inv⟩

/-- The unary wire scheme obeys the calculus's arity and internal-name rules. -/
theorem rule_wf (k : S.Kind) (hk : S.arity k = 1) (x : Nat) : (rule k x).WF := by
  refine ⟨by simp [rule, Rule.arity, hk], ?_, ?_⟩
  · intro t ht
    have he : t = .name x := by
      simpa only [rule, List.mem_cons, List.not_mem_nil, or_false, or_self] using ht
    subst t
    exact Term.wf_name _ _
  · intro n
    have he : (rule k x).names = [x, x] := by simp [rule, Rule.names, Term.names]
    rw [he]
    by_cases hn : x = n
    · subst n
      right
      simp
    · left
      simp [hn]

private theorem wire_view (k : S.Kind) (hk : S.arity k = 1) (x : Nat)
    (p : Instance (rule k x)) (e l : Equation S.Kind)
    (hp : p.contribution.Perm [e, l]) :
    ∃ a u, e = Equation.mk a (.name x) ∧ l = Equation.mk u (.name x) ∧
      p.equation = active k a u := by
  have hl : p.args.length = 2 := by simpa only [Rule.arity, rule, hk] using p.length_eq
  obtain ⟨a, u, hau⟩ : ∃ a u, p.args = [a, u] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two p.args hl⟩
  have hp' : List.Perm [Equation.mk a (.name x), Equation.mk u (.name x)] [e, l] := by
    simpa only [Instance.contribution, hau, rule, List.zipWith_cons_cons,
      List.zipWith_nil_left] using hp
  have hpe : p.equation = active k a u := by
    simp [Instance.equation, rule, hau, hk, active]
  rcases wire_pair_perm hp' with ⟨he, hl⟩ | ⟨hl, he⟩
  · exact ⟨a, u, he.symm, hl.symm, hpe⟩
  · exact ⟨u, a, he.symm, hl.symm, hpe.trans (Equation.mk_comm ..)⟩

/-- A single shared occurrence in two two-equation wire contributions must
join their distinct introduced names. The remaining actual terms are arbitrary.
Freshness is already forced by well-formedness of the common reduct. -/
theorem proper_overlap_shape (k : S.Kind) (hk : S.arity k = 1) (x y : Nat)
    (p : Instance (rule k x)) (q : Instance (rule k y))
    (f : List (Term S.Kind)) (e l r : Equation S.Kind) (rest : List (Equation S.Kind))
    (hp : p.contribution.Perm [e, l]) (hq : q.contribution.Perm [e, r])
    (hc : (Configuration.mk f (e :: l :: r :: rest)).WF) :
    ∃ u v, x ≠ y ∧ e = Equation.mk (.name x) (.name y) ∧
      l = Equation.mk u (.name x) ∧ r = Equation.mk v (.name y) ∧
      p.equation = active k (.name y) u ∧ q.equation = active k (.name x) v := by
  obtain ⟨a, u, he, hl, hpe⟩ := wire_view k hk x p e l hp
  obtain ⟨b, v, hf, hr, hqe⟩ := wire_view k hk y q e r hq
  have hxy : x ≠ y := by
    intro hh
    subst y
    have hb := hc.2.2 x
    change (f.flatMap Term.names).count x +
      (e.count x + (l.count x + (r.count x + (rest.map (Equation.count x)).sum))) ≤ 2 at hb
    rw [he, hl, hr, wire_count_mk, wire_count_mk, wire_count_mk] at hb
    simp only [Term.names, List.count_cons_self, List.count_nil] at hb
    omega
  rcases (Equation.mk_eq_iff ..).mp (he.symm.trans hf) with ⟨_, hbad⟩ | ⟨ha, hb⟩
  · exact (hxy (Term.name.inj hbad)).elim
  · have hb' : b = .name x := hb.symm
    subst a
    subst b
    exact ⟨u, v, hxy, he.trans (Equation.mk_comm ..), hl, hr, hpe, hqe⟩

/-- Every one-equation proper overlap of self-unary wire rules closes
upward by indirection, including arbitrary auxiliary terms and context. -/
theorem proper_overlap_diamond (k : S.Kind) (hk : S.arity k = 1) (x y : Nat)
    (p : Instance (rule k x)) (q : Instance (rule k y))
    (f : List (Term S.Kind)) (e l r : Equation S.Kind) (rest : List (Equation S.Kind))
    (hp : p.contribution.Perm [e, l]) (hq : q.contribution.Perm [e, r])
    (hc : (Configuration.mk f (e :: l :: r :: rest)).WF)
    (hl : (Configuration.mk f (p.equation :: r :: rest)).WF)
    (hr : (Configuration.mk f (q.equation :: l :: rest)).WF) :
    ∃ b : Configuration S, b.WF ∧
      Indirection b ⟨f, p.equation :: r :: rest⟩ ∧
      Indirection b ⟨f, q.equation :: l :: rest⟩ := by
  obtain ⟨u, v, _, he, hel, her, hpe, hqe⟩ := proper_overlap_shape k hk x y p q f e l r rest hp hq hc
  have hc' : (target f x y u v rest).WF := by
    simpa only [target, he, hel, her] using hc
  have hl' : (leftSource k f y u v rest).WF := by
    simpa only [leftSource, hpe, her] using hl
  have hr' : (rightSource k f x u v rest).WF := by
    simpa only [rightSource, hqe, hel] using hr
  obtain ⟨b, hb, hbl, hbr⟩ := indirection_diamond k hk f x y u v rest hc' hl' hr'
  exact ⟨b, hb, by simpa only [leftSource, hpe, her] using hbl,
    by simpa only [rightSource, hqe, hel] using hbr⟩

/-- Nonempty shared and exclusive parts of a two-equation wire contribution
are necessarily singletons, so the preceding diamond covers all proper overlaps
with nonempty remainders for this rule family, retaining multiplicities. -/
theorem proper_overlap_lists_diamond (k : S.Kind) (hk : S.arity k = 1) (x y : Nat)
    (p : Instance (rule k x)) (q : Instance (rule k y))
    (f : List (Term S.Kind)) (shared left right rest : List (Equation S.Kind))
    (hp : p.contribution.Perm (shared ++ left))
    (hq : q.contribution.Perm (shared ++ right))
    (hne : shared ≠ []) (hlne : left ≠ []) (hrne : right ≠ [])
    (hc : (Configuration.mk f (shared ++ left ++ right ++ rest)).WF)
    (hl : (Configuration.mk f (p.equation :: (right ++ rest))).WF)
    (hr : (Configuration.mk f (q.equation :: (left ++ rest))).WF) :
    ∃ b : Configuration S, b.WF ∧
      Indirection b ⟨f, p.equation :: (right ++ rest)⟩ ∧
      Indirection b ⟨f, q.equation :: (left ++ rest)⟩ := by
  have hpl := hp.length_eq
  have hql := hq.length_eq
  rw [p.contribution_length (rule_wf k hk x).1, List.length_append] at hpl
  rw [q.contribution_length (rule_wf k hk y).1, List.length_append] at hql
  change S.arity k + S.arity k = shared.length + left.length at hpl
  change S.arity k + S.arity k = shared.length + right.length at hql
  rw [hk] at hpl hql
  have hspos := List.length_pos_iff.mpr hne
  have hlpos := List.length_pos_iff.mpr hlne
  have hrpos := List.length_pos_iff.mpr hrne
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (show shared.length = 1 by omega)
  obtain ⟨l, hel⟩ := List.length_eq_one_iff.mp (show left.length = 1 by omega)
  obtain ⟨r, her⟩ := List.length_eq_one_iff.mp (show right.length = 1 by omega)
  subst shared
  subst left
  subst right
  exact proper_overlap_diamond k hk x y p q f e l r rest hp hq hc hl hr

/-- W3's connected overlap is an instance of the general wire construction;
this uses the new classification and predecessor proof for its closing arms. -/
theorem unary_overlap_regression :
    ∃ b : Configuration unarySignature, b.WF ∧
      Indirection b UnaryOverlap.source₀ ∧ Indirection b UnaryOverlap.source₁ := by
  exact proper_overlap_diamond (S := unarySignature) () rfl 0 1 UnaryOverlap.pair₀ UnaryOverlap.pair₁ []
    UnaryOverlap.shared UnaryOverlap.leftRest UnaryOverlap.rightRest []
    (List.Perm.of_eq UnaryOverlap.proper_overlap.2.2.2.2.2.1)
    (List.Perm.of_eq UnaryOverlap.proper_overlap.2.2.2.2.2.2.1)
    UnaryOverlap.wellFormed.2.2.1 UnaryOverlap.wellFormed.1 UnaryOverlap.wellFormed.2.1

end Repair.Wire
end TreeCalculus.Ix.Rev.Sal

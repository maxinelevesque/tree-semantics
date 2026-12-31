/-
# Independently renamed schemes of the new table

**`Overlap.variant_no_clash_alpha`** checks the literal no-clash condition
against independently renamed schemes, comparing active-pair configurations
modulo W3 alpha, as in the earlier containment fidelity check.
**`variant_connected`** checks connectedness of every variant. Cross-rule
clashes are impossible by contribution length. Two stem variants with
different names can clash only on closed pairs related by a name swap;
there are no free labels to fix in that case. Freshness is not needed for
these two conclusions.

Not proved here. A variant bridge for arbitrary tables, or a replacement
for the stronger graphical no-overlap premise, is not established. The
companion peak and obstruction still concern the specified literal reading
of Definitions 3--5 of [Sal18], arXiv:1806.07275v4.
-/
import TreeCalculus.IxRevSalNetTable

namespace TreeCalculus.Ix.Rev.Sal.Net.Overlap

private theorem variants_cap_shape {r : Rule signature}
    (h : capRule.Renaming r) : r = capRule := by
  obtain ⟨f, _, hl, hr, hp⟩ := h
  have hp' : r.patterns = [sprout ground] := by
    refine hp.trans ?_
    change [Term.rename (K := Kind) f (.agent .f [.agent .e []])] = [.agent .f [.agent .e []]]
    simp [Term.rename]
  cases r
  cases hl
  cases hr
  cases hp'
  rfl

private theorem variants_stem_shape {r : Rule signature}
    (h : (stemRule 0).Renaming r) : ∃ x, r = stemRule x := by
  obtain ⟨f, _, hl, hr, hp⟩ := h
  have hp' : r.patterns = [sprout (.name (f 0)), .name (f 0)] := by
    refine hp.trans ?_
    change [Term.rename (K := Kind) f (.agent .f [.name 0]), Term.rename f (.name 0)] =
      [.agent .f [.name (f 0)], .name (f 0)]
    simp [Term.rename]
  refine ⟨f 0, ?_⟩
  cases r
  cases hl
  cases hr
  cases hp'
  rfl

private def variants_active (u v : Term signature.Kind) : Equation signature.Kind :=
  Equation.mk (.agent .k [u]) (.agent .l [v])

private def variants_closed (tag : Bool) (x : Nat) : Configuration signature :=
  ⟨[], [if tag then variants_active (.name x) (sprout (.name x))
    else variants_active (sprout (.name x)) (.name x)]⟩

private theorem variants_closed_alpha (tag : Bool) (x y : Nat) :
    (variants_closed tag x).Alpha (variants_closed tag y) := by
  by_cases hxy : x = y
  · subst y
    exact .refl _
  · let f : Nat → Nat := fun n => if n = x then y else if n = y then x else n
    have hf : ∀ n, f (f n) = n := by
      intro n
      by_cases hnx : n = x
      · subst n
        simp [f, Ne.symm hxy]
      · by_cases hny : n = y
        · subst n
          simp [f, Ne.symm hxy]
        · simp [f, hnx, hny]
    let π : NamePermutation := ⟨f, f, hf, hf⟩
    refine ⟨π, ?_, ?_⟩
    · intro n hn
      have hcount : (variants_closed tag x).count n = [x].count n + [x].count n := by
        cases tag
        · change 0 + (((Term.agent (K := Kind) .k [.agent .f [.name x]]).names.count n +
            (Term.agent (K := Kind) .l [.name x]).names.count n) + 0) = _
          simp [Term.names]
        · change 0 + (((Term.agent (K := Kind) .k [.name x]).names.count n +
            (Term.agent (K := Kind) .l [.agent .f [.name x]]).names.count n) + 0) = _
          simp [Term.names]
      unfold Configuration.Free at hn
      rw [hcount] at hn
      omega
    · have he : (variants_closed tag x).rename π.toFun = variants_closed tag y := by
        have hrename (a b : Term Kind) :
            (variants_active a b).rename f = variants_active (a.rename f) (b.rename f) := by
          change (Equation.mk (K := Kind) (.agent .k [a]) (.agent .l [b])).rename f =
            Equation.mk (.agent .k [a.rename f]) (.agent .l [b.rename f])
          simp [Term.rename]
        have hmap (a b : Term signature.Kind) :
            (variants_active a b).rename f = variants_active (a.rename f) (b.rename f) :=
          hrename a b
        have hsprout : (sprout (.name x)).rename f = sprout (.name y) := by
          change Term.rename (K := Kind) f (.agent .f [.name x]) = .agent .f [.name y]
          simp [Term.rename, f]
        have hname : (Term.name (K := signature.Kind) x).rename f = .name y := by
          simp [Term.rename, f]
        cases tag <;> simp only [Configuration.rename, variants_closed, Bool.false_eq_true,
          ↓reduceIte, List.map_nil, List.map_cons, show π.toFun = f from rfl, hmap, hsprout, hname]
      rw [he]
      exact .refl _

private theorem variants_pair_perm {a b c d : A} (h : List.Perm [a, b] [c, d]) :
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

private theorem variants_crossed_eq {a b u v : Term K} (hne : u ≠ v)
    (h : Equation.mk a u = Equation.mk b v) : a = v ∧ b = u := by
  rcases (Equation.mk_eq_iff ..).mp h with ⟨_, huv⟩ | ⟨hav, hub⟩
  · exact False.elim (hne huv)
  · exact ⟨hav, hub.symm⟩

/-- Equal complete contributions of independently named stem variants
determine alpha-equivalent pairs; no freshness assumption is needed. -/
theorem stem_variants_no_clash (x y : Nat) (p : Instance (stemRule x))
    (q : Instance (stemRule y)) (hc : Clash p q) :
    (Configuration.mk [] [p.equation]).Alpha (Configuration.mk [] [q.equation]) := by
  by_cases hxy : x = y
  · subst y
    exact Configuration.Alpha.of_equiv
      ⟨rfl, List.Perm.of_eq (congrArg (fun e => [e]) (stemRule_no_clash x p q hc))⟩
  · obtain ⟨a, b, hp⟩ : ∃ a b, p.args = [a, b] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two p.args p.length_eq⟩
    obtain ⟨c, d, hq⟩ : ∃ c d, q.args = [c, d] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two q.args q.length_eq⟩
    have he : List.Perm [Equation.mk a (sprout (.name x)), Equation.mk b (.name x)]
        [Equation.mk c (sprout (.name y)), Equation.mk d (.name y)] := by
      simpa only [Instance.contribution, stemRule, hp, hq, List.zipWith_cons_cons,
        List.zipWith_nil_left] using hc.1
    have hnames : Term.name (K := signature.Kind) x ≠ .name y :=
      fun h => hxy (Term.name.inj h)
    have hsprouts : sprout (.name x) ≠ sprout (.name y) := by
      intro h
      have hn : x = y := by
        change Term.agent (K := Kind) .f [.name x] = .agent .f [.name y] at h
        simpa using h
      exact hxy hn
    rcases variants_pair_perm he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨hav, hcu⟩ := variants_crossed_eq hsprouts ha
      obtain ⟨hbv, hdu⟩ := variants_crossed_eq hnames hb
      have hpe : (Configuration.mk [] [p.equation]) = variants_closed false y := by
        simp [Instance.equation, hp, stemRule, signature, hav, hbv,
          variants_closed, variants_active] <;> rfl
      have hqe : (Configuration.mk [] [q.equation]) = variants_closed false x := by
        simp [Instance.equation, hq, stemRule, signature, hcu, hdu,
          variants_closed, variants_active] <;> rfl
      rw [hpe, hqe]
      exact variants_closed_alpha false y x
    · have h₁ : sprout (.name x) ≠ Term.name y := by intro h; cases h
      have h₂ : Term.name x ≠ sprout (.name y) := by intro h; cases h
      obtain ⟨hav, hdu⟩ := variants_crossed_eq h₁ ha
      obtain ⟨hbv, hcu⟩ := variants_crossed_eq h₂ hb
      have hpe : (Configuration.mk [] [p.equation]) = variants_closed true y := by
        simp [Instance.equation, hp, stemRule, signature, hav, hbv,
          variants_closed, variants_active] <;> rfl
      have hqe : (Configuration.mk [] [q.equation]) = variants_closed true x := by
        simp [Instance.equation, hq, stemRule, signature, hcu, hdu,
          variants_closed, variants_active] <;> rfl
      rw [hpe, hqe]
      exact variants_closed_alpha true y x

/-- Every independently chosen scheme variant of this table is connected. -/
theorem variant_connected {r : Rule signature}
    (hr : ∃ r₀ ∈ table, r₀.Renaming r) : r.Connected := by
  obtain ⟨r₀, hr₀, hrr⟩ := hr
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr₀
  rcases hr₀ with rfl | rfl
  · have he := variants_cap_shape hrr
    subst r
    exact capRule_connected
  · obtain ⟨x, he⟩ := variants_stem_shape hrr
    subst r
    exact stemRule_connected x

/-- No-clash modulo bound-name alpha holds for independently renamed
schemes, not only for a shared fixed scheme name. -/
theorem variant_no_clash_alpha {r s : Rule signature}
    (hr : ∃ r₀ ∈ table, r₀.Renaming r) (hs : ∃ s₀ ∈ table, s₀.Renaming s)
    (p : Instance r) (q : Instance s) (hc : Clash p q) :
    (Configuration.mk [] [p.equation]).Alpha (Configuration.mk [] [q.equation]) := by
  obtain ⟨r₀, hr₀, hrr⟩ := hr
  obtain ⟨s₀, hs₀, hss⟩ := hs
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hr₀ hs₀
  rcases hr₀ with rfl | rfl
  · have hre := variants_cap_shape hrr
    subst r
    rcases hs₀ with rfl | rfl
    · have hse := variants_cap_shape hss
      subst s
      exact Configuration.Alpha.of_equiv
        ⟨rfl, List.Perm.of_eq (congrArg (fun e => [e]) (capRule_no_clash p q hc))⟩
    · obtain ⟨y, hse⟩ := variants_stem_shape hss
      subst s
      have ha := (hc.arities capRule_wf.1 (stemRule_wf y).1).1
      change 1 = 2 at ha
      omega
  · obtain ⟨x, hre⟩ := variants_stem_shape hrr
    subst r
    rcases hs₀ with rfl | rfl
    · have hse := variants_cap_shape hss
      subst s
      have ha := (hc.arities (stemRule_wf x).1 capRule_wf.1).1
      change 2 = 1 at ha
      omega
    · obtain ⟨y, hse⟩ := variants_stem_shape hss
      subst s
      exact stem_variants_no_clash x y p q hc

end TreeCalculus.Ix.Rev.Sal.Net.Overlap

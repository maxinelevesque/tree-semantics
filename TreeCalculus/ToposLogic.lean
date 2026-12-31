import TreeCalculus.ToposCore

namespace TreeCalculus

universe u v

/-! ## Subobjects: the part of an object cut out by a strict predicate -/

namespace Tree
namespace RObj
open Expr

/-- The subobject of `X` cut out by a strict predicate. -/
def sub {X : RObj} (P : SPred X) : RObj where
  carrier := X.carrier
  E := fun x y c => ∃ a b, c = fork a b ∧ X.E x y a ∧ P.P x b
  sym := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨rP, hrP⟩ := P.rel
    refine ⟨pairT (compT sX fstT) (compT rP (pairT sndT fstT)), ?_⟩
    rintro x y c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨sa, hsa, hyx⟩ := hsX _ _ a ha
    obtain ⟨b', hb', hPy⟩ := hrP _ _ b a hb ha
    exact ⟨fork sa b', by ev', sa, b', rfl, hyx, hPy⟩
  trans := by
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨pairT (compT tX (pairT (compT fstT fstT) (compT fstT sndT))) (compT sndT fstT), ?_⟩
    rintro x y z c c' ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', _⟩
    obtain ⟨u, hu, hxz⟩ := htX _ _ _ a a' ha ha'
    exact ⟨fork u b, by ev', u, b, rfl, hxz, hb⟩

/-- The inclusion of a subobject. -/
def incl {X : RObj} (P : SPred X) : FRel (sub P) X where
  F := fun x y c => ∃ a b, c = fork a b ∧ X.E x y a ∧ P.P x b
  strict := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨pairT (pairT (compT tX (pairT fstT (compT sX fstT))) sndT)
      (compT tX (pairT (compT sX fstT) fstT)), ?_⟩
    rintro x y c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨sa, hsa, hyx⟩ := hsX _ _ a ha
    obtain ⟨u, hu, hxx⟩ := htX _ _ _ a sa ha hyx
    obtain ⟨v, hv, hyy⟩ := htX _ _ _ sa a hyx ha
    exact ⟨fork u b, v, by ev', ⟨u, b, rfl, hxx, hb⟩, hyy⟩
  rel := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    obtain ⟨rP, hrP⟩ := P.rel
    refine ⟨pairT
      (compT tX (pairT (compT sX (compT fstT fstT))
        (compT tX (pairT (compT fstT (compT sndT sndT)) (compT fstT sndT)))))
      (compT rP (pairT (compT sndT (compT sndT sndT)) (compT fstT fstT))), ?_⟩
    rintro x x' y y' c1 c2 c3 ⟨a1, b1, rfl, ha1, _⟩ hc2 ⟨a, b, rfl, ha, hb⟩
    obtain ⟨sa1, hsa1, hx'x⟩ := hsX _ _ a1 ha1
    obtain ⟨u, hu, hxy'⟩ := htX _ _ _ a c2 ha hc2
    obtain ⟨w, hw, hx'y'⟩ := htX _ _ _ sa1 u hx'x hxy'
    obtain ⟨b', hb', hPx'⟩ := hrP _ _ b a1 hb ha1
    exact ⟨fork w b', by ev', w, b', rfl, hx'y', hPx'⟩
  sv := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨compT tX (pairT (compT sX (compT fstT fstT)) (compT fstT sndT)), ?_⟩
    rintro x y y' c c' ⟨a, b, rfl, ha, _⟩ ⟨a', b', rfl, ha', _⟩
    obtain ⟨sa, hsa, hyx⟩ := hsX _ _ a ha
    obtain ⟨u, hu, hyy'⟩ := htX _ _ _ sa a' hyx ha'
    exact ⟨u, by ev', hyy'⟩
  tot := ⟨idT, fun x c hc => ⟨c, x, idT_eval c, hc⟩⟩

theorem incl_mono_half {X Z : RObj} (P : SPred X) (H K : FRel Z (sub P))
    (h : ∃ e, ∀ z x c, (comp (incl P) H).F z x c → ∃ d, Eval e c d ∧ (comp (incl P) K).F z x d) :
    ∃ e, ∀ z x c, H.F z x c → ∃ d, Eval e c d ∧ K.F z x d := by
  obtain ⟨e1, he1⟩ := h
  obtain ⟨eH, hH⟩ := H.strict
  obtain ⟨rK, hrK⟩ := K.rel
  refine ⟨compT rK (pairT (compT fstT eH)
    (pairT (compT sndT (compT e1 (pairT idT (compT sndT eH))))
      (compT fstT (compT e1 (pairT idT (compT sndT eH)))))), ?_⟩
  intro z x c hc
  obtain ⟨u, w, huw, hzz, hw⟩ := hH _ _ c hc
  obtain ⟨d, hd, x', c', w', rfl, hc', hw'⟩ := he1 z x (fork c w) ⟨x, c, w, rfl, hc, hw⟩
  obtain ⟨out, hout, hK⟩ := hrK z z x' x u w' c' hzz hw' hc'
  exact ⟨out, by ev', hK⟩

/-- **Inclusions are monomorphisms.** -/
theorem incl_mono {X Z : RObj} (P : SPred X) (H K : FRel Z (sub P))
    (h : (comp (incl P) H).Equiv (comp (incl P) K)) : H.Equiv K :=
  ⟨incl_mono_half P H K h.1, incl_mono_half P K H h.2⟩

/-- A morphism lands in a predicate when its values satisfy it, uniformly. -/
def Lands {X Z : RObj} (F : FRel Z X) (P : SPred X) : Prop :=
  ∃ e, ∀ z x a, F.F z x a → ∃ b, Eval e a b ∧ P.P x b

/-- A morphism that lands in a predicate, as a morphism into the subobject. -/
def factor {X Z : RObj} (F : FRel Z X) (P : SPred X) (h : Lands F P) : FRel Z (sub P) where
  F := fun z x c => ∃ a b, c = fork a b ∧ F.F z x a ∧ P.P x b
  strict := by
    obtain ⟨eF, hF⟩ := F.strict
    refine ⟨pairT (compT fstT (compT eF fstT)) (pairT (compT sndT (compT eF fstT)) sndT), ?_⟩
    rintro z x c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨u, v, huv, hzz, hxx⟩ := hF _ _ a ha
    exact ⟨u, fork v b, by ev', hzz, v, b, rfl, hxx, hb⟩
  rel := by
    obtain ⟨rF, hrF⟩ := F.rel
    obtain ⟨rP, hrP⟩ := P.rel
    refine ⟨pairT
      (compT rF (pairT fstT (pairT (compT fstT (compT fstT sndT)) (compT fstT (compT sndT sndT)))))
      (compT rP (pairT (compT sndT (compT sndT sndT)) (compT fstT (compT fstT sndT)))), ?_⟩
    rintro z z' x x' c1 c2 c3 hc1 ⟨a2, b2, rfl, ha2, _⟩ ⟨a, b, rfl, ha, hb⟩
    obtain ⟨u, hu, hFu⟩ := hrF _ _ _ _ c1 a2 a hc1 ha2 ha
    obtain ⟨b', hb', hPx'⟩ := hrP _ _ b a2 hb ha2
    exact ⟨fork u b', by ev', u, b', rfl, hFu, hPx'⟩
  sv := by
    obtain ⟨vF, hvF⟩ := F.sv
    refine ⟨pairT (compT vF (pairT (compT fstT fstT) (compT fstT sndT))) (compT sndT fstT), ?_⟩
    rintro z x x' c c' ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', _⟩
    obtain ⟨u, hu, hxx'⟩ := hvF _ _ _ a a' ha ha'
    exact ⟨fork u b, by ev', u, b, rfl, hxx', hb⟩
  tot := by
    obtain ⟨tF, htF⟩ := F.tot
    obtain ⟨eL, hL⟩ := h
    refine ⟨pairT tF (compT eL tF), fun z a0 ha0 => ?_⟩
    obtain ⟨a, x, ha, hFa⟩ := htF z a0 ha0
    obtain ⟨b, hb, hPb⟩ := hL _ _ a hFa
    exact ⟨fork a b, x, by ev', a, b, rfl, hFa, hPb⟩

/-- The factorization composes with the inclusion to the original morphism. -/
theorem factor_spec {X Z : RObj} (F : FRel Z X) (P : SPred X) (h : Lands F P) :
    (comp (incl P) (factor F P h)).Equiv F := by
  obtain ⟨eF, hF⟩ := F.strict
  obtain ⟨rF, hrF⟩ := F.rel
  obtain ⟨eL, hL⟩ := h
  constructor
  · refine ⟨compT rF (pairT (compT fstT (compT eF (compT fstT fstT)))
      (pairT (compT fstT sndT) (compT fstT fstT))), ?_⟩
    rintro z x c ⟨x', c1, c2, rfl, ⟨a, b, rfl, ha, _⟩, ⟨a2, b2, rfl, ha2, _⟩⟩
    obtain ⟨u, v, huv, hzz, _⟩ := hF _ _ a ha
    obtain ⟨d, hd, hFd⟩ := hrF _ _ _ _ u a2 a hzz ha2 ha
    exact ⟨d, by ev', hFd⟩
  · refine ⟨pairT (pairT idT eL) (pairT (compT sndT eF) eL), ?_⟩
    intro z x a ha
    obtain ⟨u, v, huv, _, hxx⟩ := hF _ _ a ha
    obtain ⟨b, hb, hPb⟩ := hL _ _ a ha
    exact ⟨fork (fork a b) (fork v b), by ev', x, fork a b, fork v b, rfl,
      ⟨a, b, rfl, ha, hPb⟩, ⟨v, b, rfl, hxx, hPb⟩⟩

/-- The factorization is unique. -/
theorem factor_unique {X Z : RObj} (F : FRel Z X) (P : SPred X) (h : Lands F P)
    (H : FRel Z (sub P)) (hH : (comp (incl P) H).Equiv F) : H.Equiv (factor F P h) :=
  incl_mono P H _ (hH.trans (factor_spec F P h).symm)

/-- A morphism that factors through the inclusion lands in the predicate. -/
theorem lands_of_factor {X Z : RObj} (F : FRel Z X) (P : SPred X) (H : FRel Z (sub P))
    (hH : (comp (incl P) H).Equiv F) : Lands F P := by
  obtain ⟨_, ⟨e2, he2⟩⟩ := hH
  obtain ⟨rP, hrP⟩ := P.rel
  refine ⟨compT rP (pairT (compT sndT (compT sndT e2)) (compT fstT (compT sndT e2))), ?_⟩
  intro z x a ha
  obtain ⟨d, hd, x', c, w, rfl, _, wa, wb, rfl, hwa, hwb⟩ := he2 z x a ha
  obtain ⟨b, hb, hPb⟩ := hrP _ _ wb wa hwb hwa
  exact ⟨b, by ev', hPb⟩

end RObj
end Tree


/-! ## The subobject classifier, and equalizers -/

namespace Tree
namespace RObj
open Expr

/-- The morphism "true" from the terminal object to the truth values. -/
def tru : FRel one omega where
  F := fun _ p c => omega.E p (fun _ => True) c
  strict := ⟨fork leaf (fork leaf (fork idT idT)), fun _ p a _ =>
    ⟨leaf, fork idT idT, Eval.k _ _, trivial, idT, idT, rfl, Imp.id p, Imp.id p⟩⟩
  rel := by
    obtain ⟨sΩ, hsΩ⟩ := omega.sym
    obtain ⟨tΩ, htΩ⟩ := omega.trans
    refine ⟨compT tΩ (pairT (compT sΩ (compT fstT sndT)) (compT sndT sndT)), ?_⟩
    intro _ _ p p' a b c _ hb hc
    obtain ⟨sb, hsb, hp'p⟩ := hsΩ _ _ b hb
    obtain ⟨d, hd, hp'⟩ := htΩ _ _ _ sb c hp'p hc
    exact ⟨d, by ev', hp'⟩
  sv := by
    obtain ⟨sΩ, hsΩ⟩ := omega.sym
    obtain ⟨tΩ, htΩ⟩ := omega.trans
    refine ⟨compT tΩ (pairT fstT (compT sΩ sndT)), ?_⟩
    intro _ p p' a b ha hb
    obtain ⟨sb, hsb, htp'⟩ := hsΩ _ _ b hb
    obtain ⟨d, hd, hpp'⟩ := htΩ _ _ _ a sb ha htp'
    exact ⟨d, by ev', hpp'⟩
  tot := ⟨fork leaf (fork idT idT), fun _ a _ =>
    ⟨fork idT idT, fun _ => True, Eval.k _ _, idT, idT, rfl, Imp.id _, Imp.id _⟩⟩

/-- **Landing in a predicate is the pullback condition.** A morphism lands in
`P` exactly when composing it with the characteristic morphism of `P` gives
"true". -/
theorem lands_iff_square {X Z : RObj} (F : FRel Z X) (P : SPred X) :
    Lands F P ↔ (comp (chi P) F).Equiv (comp tru (toOne Z)) := by
  obtain ⟨eF, hF⟩ := F.strict
  obtain ⟨tF, htF⟩ := F.tot
  constructor
  · rintro ⟨eL, hL⟩
    constructor
    · refine ⟨pairT (compT fstT (compT eF fstT)) (pairT (fork leaf idT)
        (curryT (apT (compT (compT sndT (compT sndT sndT)) fstT)
          (compT eL (compT fstT fstT))))), ?_⟩
      rintro z p c ⟨x, a, k, rfl, ha, e, f, g, rfl, _, _, hg⟩
      obtain ⟨u, v, huv, hzz, _⟩ := hF _ _ a ha
      obtain ⟨r1, hr1, hPx⟩ := hL _ _ a ha
      obtain ⟨r2, hr2, hp⟩ := hg r1 hPx
      refine ⟨_, by ev', (), u, _, rfl, hzz, idT, _, rfl,
        fun r _ => ⟨r, idT_eval r, trivial⟩, fun r _ => ?_⟩
      exact ⟨r2, (curry_beta _ _ _ _).mpr (by ev'), hp⟩
    · refine ⟨pairT (compT tF fstT) (pairT (compT sndT (compT eF (compT tF fstT)))
        (pairT (curryT (compT eL (compT tF (compT fstT fstT))))
          (curryT (apT (compT (compT sndT sndT) fstT) (fork leaf leaf))))), ?_⟩
      rintro z p c ⟨_, a0, k, rfl, ha0, f, g, rfl, _, hg⟩
      obtain ⟨a, x, ha, hFa⟩ := htF z a0 ha0
      obtain ⟨u, v, huv, _, hxx⟩ := hF _ _ a hFa
      obtain ⟨r1, hr1, hPx⟩ := hL _ _ a hFa
      obtain ⟨r2, hr2, hp⟩ := hg leaf trivial
      refine ⟨_, by ev', x, a, _, rfl, hFa, v, _, _, rfl, hxx, fun r _ => ?_, fun r _ => ?_⟩
      · exact ⟨r1, (curry_beta _ _ _ _).mpr (by ev'), hPx⟩
      · exact ⟨r2, (curry_beta _ _ _ _).mpr (by ev'), hp⟩
  · rintro ⟨⟨e1, he1⟩, _⟩
    refine ⟨apT (compT sndT (compT sndT (compT e1
      (pairT idT (pairT (compT sndT eF) (fork leaf (fork idT idT))))))) (fork leaf leaf), ?_⟩
    intro z x a ha
    obtain ⟨u, v, huv, _, hxx⟩ := hF _ _ a ha
    obtain ⟨d, hd, _, a', k, rfl, _, f, g, rfl, _, hg⟩ :=
      he1 z (P.P x) (fork a (fork v (fork idT idT)))
        ⟨x, a, _, rfl, ha, v, idT, idT, rfl, hxx, Imp.id _, Imp.id _⟩
    obtain ⟨r, hr, hPx⟩ := hg leaf trivial
    exact ⟨r, by ev', hPx⟩

/-- The inclusion of a subobject lands in its predicate. -/
theorem incl_lands {X : RObj} (P : SPred X) : Lands (incl P) P := by
  obtain ⟨rP, hrP⟩ := P.rel
  refine ⟨compT rP (pairT sndT fstT), ?_⟩
  rintro x y c ⟨a, b, rfl, ha, hb⟩
  obtain ⟨b', hb', hPy⟩ := hrP _ _ b a hb ha
  exact ⟨b', by ev', hPy⟩

/-- **The subobject classifier.** The subobject cut out by `P` is the pullback
of "true" along the characteristic morphism of `P`: the square commutes, and
every morphism making it commute factors uniquely through the inclusion. -/
theorem classifier_pullback {X : RObj} (P : SPred X) :
    (comp (chi P) (incl P)).Equiv (comp tru (toOne (sub P)))
    ∧ ∀ (Z : RObj) (F : FRel Z X), (comp (chi P) F).Equiv (comp tru (toOne Z)) →
        ∃ H : FRel Z (sub P), (comp (incl P) H).Equiv F
          ∧ ∀ K : FRel Z (sub P), (comp (incl P) K).Equiv F → K.Equiv H := by
  refine ⟨(lands_iff_square _ P).mp (incl_lands P), fun Z F hsq => ?_⟩
  have hL := (lands_iff_square F P).mpr hsq
  exact ⟨factor F P hL, factor_spec F P hL, fun K hK => factor_unique F P hL K hK⟩

/-! ### Equalizers -/

/-- The predicate "the two morphisms agree here". -/
def eqPred {X Y : RObj} (F G : FRel X Y) : SPred X where
  P := fun x c => ∃ y a b, c = fork a b ∧ F.F x y a ∧ G.F x y b
  strict := by
    obtain ⟨eF, hF⟩ := F.strict
    refine ⟨compT fstT (compT eF fstT), ?_⟩
    rintro x c ⟨y, a, b, rfl, ha, _⟩
    obtain ⟨u, v, huv, hxx, _⟩ := hF _ _ a ha
    exact ⟨u, by ev', hxx⟩
  rel := by
    obtain ⟨eF, hF⟩ := F.strict
    obtain ⟨rF, hrF⟩ := F.rel
    obtain ⟨rG, hrG⟩ := G.rel
    refine ⟨pairT
      (compT rF (pairT sndT (pairT (compT sndT (compT eF (compT fstT fstT))) (compT fstT fstT))))
      (compT rG (pairT sndT (pairT (compT sndT (compT eF (compT fstT fstT))) (compT sndT fstT)))),
      ?_⟩
    rintro x x' i c ⟨y, a, b, rfl, ha, hb⟩ hc
    obtain ⟨u, v, huv, _, hyy⟩ := hF _ _ a ha
    obtain ⟨a', ha', hFa'⟩ := hrF _ _ _ _ c v a hc hyy ha
    obtain ⟨b', hb', hGb'⟩ := hrG _ _ _ _ c v b hc hyy hb
    exact ⟨fork a' b', by ev', y, a', b', rfl, hFa', hGb'⟩

theorem eqz_cond_half {X Y : RObj} (F G : FRel X Y) (P : SPred X)
    (hP : ∃ pF pG, ∀ x b, P.P x b →
      ∃ y fa ga, Eval pF b fa ∧ Eval pG b ga ∧ F.F x y fa ∧ G.F x y ga) :
    ∃ e, ∀ x y c, (comp F (incl P)).F x y c → ∃ d, Eval e c d ∧ (comp G (incl P)).F x y d := by
  obtain ⟨pF, pG, hP⟩ := hP
  obtain ⟨sX, hsX⟩ := X.sym
  obtain ⟨tX, htX⟩ := X.trans
  obtain ⟨eF, hF⟩ := F.strict
  obtain ⟨rF, hrF⟩ := F.rel
  obtain ⟨vF, hvF⟩ := F.sv
  obtain ⟨rG, hrG⟩ := G.rel
  refine ⟨pairT
    (pairT (compT tX (pairT (compT fstT fstT) (compT sX (compT fstT fstT)))) (compT sndT fstT))
    (compT rG (pairT
      (compT tX (pairT (compT fstT fstT) (compT sX (compT fstT fstT))))
      (pairT
        (compT vF (pairT (compT pF (compT sndT fstT))
          (compT rF (pairT (compT sX (compT fstT fstT))
            (pairT (compT sndT (compT eF sndT)) sndT)))))
        (compT pG (compT sndT fstT))))), ?_⟩
  rintro x y c ⟨x', i, a', rfl, ⟨a1, b1, rfl, ha1, hb1⟩, ha'⟩
  obtain ⟨y0, fa, ga, hfa, hga, hFfa, hGga⟩ := hP x b1 hb1
  obtain ⟨sa1, hsa1, hx'x⟩ := hsX _ _ a1 ha1
  obtain ⟨xx, hxx, hXxx⟩ := htX _ _ _ a1 sa1 ha1 hx'x
  obtain ⟨u, vy, huvy, _, hyy⟩ := hF _ _ a' ha'
  obtain ⟨a'', ha'', hFxy⟩ := hrF _ _ _ _ sa1 vy a' hx'x hyy ha'
  obtain ⟨y0y, hy0y, hYy0y⟩ := hvF _ _ _ fa a'' hFfa hFxy
  obtain ⟨g, hg, hGxy⟩ := hrG _ _ _ _ xx y0y ga hXxx hYy0y hGga
  exact ⟨fork (fork xx b1) g, by ev', x, fork xx b1, g, rfl, ⟨xx, b1, rfl, hXxx, hb1⟩, hGxy⟩

/-- **The inclusion of the equalizer equalizes.** -/
theorem eqz_cond {X Y : RObj} (F G : FRel X Y) :
    (comp F (incl (eqPred F G))).Equiv (comp G (incl (eqPred F G))) := by
  constructor
  · apply eqz_cond_half F G
    refine ⟨fstT, sndT, ?_⟩
    rintro x b ⟨y, fa, ga, rfl, hfa, hga⟩
    exact ⟨y, fa, ga, fstT_eval _ _, sndT_eval _ _, hfa, hga⟩
  · apply eqz_cond_half G F
    refine ⟨sndT, fstT, ?_⟩
    rintro x b ⟨y, fa, ga, rfl, hfa, hga⟩
    exact ⟨y, ga, fa, sndT_eval _ _, fstT_eval _ _, hga, hfa⟩

/-- A morphism equalizing `F` and `G` lands in the predicate. -/
theorem eqz_lands {X Y Z : RObj} (F G : FRel X Y) (H : FRel Z X)
    (h : (comp F H).Equiv (comp G H)) : Lands H (eqPred F G) := by
  obtain ⟨⟨e1, he1⟩, _⟩ := h
  obtain ⟨eH, hH⟩ := H.strict
  obtain ⟨vH, hvH⟩ := H.sv
  obtain ⟨tF, htF⟩ := F.tot
  obtain ⟨sX, hsX⟩ := X.sym
  obtain ⟨eG, hG⟩ := G.strict
  obtain ⟨rG, hrG⟩ := G.rel
  refine ⟨pairT (compT tF (compT sndT eH))
    (compT rG (pairT
      (compT sX (compT vH (pairT idT
        (compT fstT (compT e1 (pairT idT (compT tF (compT sndT eH))))))))
      (pairT
        (compT sndT (compT eG (compT sndT (compT e1 (pairT idT (compT tF (compT sndT eH)))))))
        (compT sndT (compT e1 (pairT idT (compT tF (compT sndT eH)))))))), ?_⟩
  intro z x c hc
  obtain ⟨u, v, huv, _, hxx⟩ := hH _ _ c hc
  obtain ⟨a, y, ha, hFa⟩ := htF x v hxx
  obtain ⟨d, hd, x', c', b', rfl, hc', hGb'⟩ := he1 z y (fork c a) ⟨x, c, a, rfl, hc, hFa⟩
  obtain ⟨xx', hxx', hXxx'⟩ := hvH _ _ _ c c' hc hc'
  obtain ⟨x'x, hx'x, hXx'x⟩ := hsX _ _ xx' hXxx'
  obtain ⟨u', vy, huvy, _, hyy⟩ := hG _ _ b' hGb'
  obtain ⟨g, hg, hGxy⟩ := hrG _ _ _ _ x'x vy b' hXx'x hyy hGb'
  exact ⟨fork a g, by ev', y, a, g, rfl, hFa, hGxy⟩

/-- **The universal property of the equalizer.** -/
theorem eqz_universal {X Y Z : RObj} (F G : FRel X Y) (H : FRel Z X)
    (h : (comp F H).Equiv (comp G H)) :
    ∃ K : FRel Z (sub (eqPred F G)), (comp (incl (eqPred F G)) K).Equiv H
      ∧ ∀ K' : FRel Z (sub (eqPred F G)), (comp (incl (eqPred F G)) K').Equiv H → K'.Equiv K :=
  ⟨factor H _ (eqz_lands F G H h), factor_spec H _ _, fun K' hK' => factor_unique H _ _ K' hK'⟩

end RObj
end Tree


/-! ## Power objects -/

namespace Tree
namespace RObj
open Expr

/-- `s` witnesses that the family `R` implies existence. -/
def Str (X : RObj) (R : X.carrier → Tree → Prop) (s : Tree) : Prop :=
  ∀ x a, R x a → ∃ b, Eval s a b ∧ X.E x x b

/-- `r` witnesses that the family `R` respects equality. -/
def Rel (X : RObj) (R : X.carrier → Tree → Prop) (r : Tree) : Prop :=
  ∀ x y a b, R x a → X.E x y b → ∃ c, Eval r (fork a b) c ∧ R y c

/-- The power object: families of sets of realizers. Two are equal when the
first is a strict predicate and each entails the other, uniformly. -/
def power (X : RObj) : RObj where
  carrier := X.carrier → Tree → Prop
  E := fun R S c => ∃ s r f g, c = fork (fork s r) (fork f g) ∧ Str X R s ∧ Rel X R r
    ∧ (∀ x, Imp f (R x) (S x)) ∧ (∀ x, Imp g (S x) (R x))
  sym := by
    refine ⟨pairT
      (pairT
        (curryT (apT (compT (compT fstT fstT) fstT) (apT (compT (compT sndT sndT) fstT) sndT)))
        (curryT (apT (compT (compT fstT sndT) fstT)
          (apT (compT (compT sndT fstT) fstT)
            (pairT (apT (compT (compT sndT sndT) fstT) (compT fstT sndT)) (compT sndT sndT))))))
      (pairT (compT sndT sndT) (compT fstT sndT)), ?_⟩
    rintro R S c ⟨s, r, f, g, rfl, hs, hr, hf, hg⟩
    refine ⟨_, by ev', _, _, g, f, rfl, ?_, ?_, hg, hf⟩
    · intro x a ha
      obtain ⟨a1, ha1, hR⟩ := hg x a ha
      obtain ⟨b, hb, hE⟩ := hs x a1 hR
      exact ⟨b, (curry_beta _ _ _ _).mpr (by ev'), hE⟩
    · intro x y a b ha hb
      obtain ⟨a1, ha1, hR⟩ := hg x a ha
      obtain ⟨c1, hc1, hRy⟩ := hr x y a1 b hR hb
      obtain ⟨c2, hc2, hSy⟩ := hf y c1 hRy
      exact ⟨c2, (curry_beta _ _ _ _).mpr (by ev'), hSy⟩
  trans := by
    refine ⟨pairT (compT fstT fstT) (pairT
      (curryT (apT (compT (compT fstT (compT sndT sndT)) fstT)
        (apT (compT (compT fstT (compT sndT fstT)) fstT) sndT)))
      (curryT (apT (compT (compT sndT (compT sndT fstT)) fstT)
        (apT (compT (compT sndT (compT sndT sndT)) fstT) sndT)))), ?_⟩
    rintro R S T c c' ⟨s, r, f, g, rfl, hs, hr, hf, hg⟩ ⟨s', r', f', g', rfl, _, _, hf', hg'⟩
    refine ⟨_, by ev', s, r, _, _, rfl, hs, hr, ?_, ?_⟩
    · intro x a ha
      obtain ⟨a1, ha1, hS⟩ := hf x a ha
      obtain ⟨a2, ha2, hT⟩ := hf' x a1 hS
      exact ⟨a2, (curry_beta _ _ _ _).mpr (by ev'), hT⟩
    · intro x a ha
      obtain ⟨a1, ha1, hS⟩ := hg' x a ha
      obtain ⟨a2, ha2, hR⟩ := hg x a1 hS
      exact ⟨a2, (curry_beta _ _ _ _).mpr (by ev'), hR⟩

/-- Membership: the predicate on `X × P(X)` relating a point to the families
that contain it. -/
def mem (X : RObj) : SPred (prod X (power X)) where
  P := fun p c => ∃ a k, c = fork a k ∧ p.2 p.1 a ∧ (power X).E p.2 p.2 k
  strict := by
    refine ⟨pairT (apT (compT fstT (compT fstT sndT)) fstT) sndT, ?_⟩
    rintro ⟨x, R⟩ c ⟨a, k, rfl, ha, ⟨s, r, f, g, rfl, hs, hr, hf, hg⟩⟩
    obtain ⟨b, hb, hxx⟩ := hs x a ha
    exact ⟨_, by ev', b, _, rfl, hxx, s, r, f, g, rfl, hs, hr, hf, hg⟩
  rel := by
    obtain ⟨sP, hsP⟩ := (power X).sym
    obtain ⟨tP, htP⟩ := (power X).trans
    refine ⟨pairT
      (apT (compT fstT (compT sndT (compT sndT sndT)))
        (apT (compT sndT (compT fstT (compT sndT fstT)))
          (pairT (compT fstT fstT) (compT fstT sndT))))
      (compT tP (pairT (compT sP (compT sndT sndT)) (compT sndT sndT))), ?_⟩
    rintro ⟨x, R⟩ ⟨x', R'⟩ c d ⟨a, k, rfl, ha, ⟨s, r, f, g, rfl, hs, hr, hf, hg⟩⟩
      ⟨d1, d2, rfl, hd1, hd2⟩
    obtain ⟨s2, r2, f2, g2, rfl, hs2, hr2, hf2, hg2⟩ := hd2
    obtain ⟨a1, ha1, hRx'⟩ := hr x x' a d1 ha hd1
    obtain ⟨a', ha', hR'x'⟩ := hf2 x' a1 hRx'
    obtain ⟨d2', hd2', hR'R⟩ := hsP R R' _ ⟨s2, r2, f2, g2, rfl, hs2, hr2, hf2, hg2⟩
    obtain ⟨k', hk', hR'R'⟩ := htP R' R R' d2' _ hR'R ⟨s2, r2, f2, g2, rfl, hs2, hr2, hf2, hg2⟩
    exact ⟨fork a' k', by ev', a', k', rfl, hR'x', hR'R'⟩

end RObj
end Tree


namespace Tree
namespace RObj
open Expr

/-- The family of points related to `y` by a predicate on a product. -/
def slice {X Y : RObj} (Q : SPred (prod X Y)) (y : Y.carrier) : X.carrier → Tree → Prop :=
  fun x a => Q.P (x, y) a

theorem slice_str {X Y : RObj} (Q : SPred (prod X Y)) : ∃ s, ∀ y, Str X (slice Q y) s := by
  obtain ⟨eQ, hQ⟩ := Q.strict
  refine ⟨compT fstT eQ, fun y x a ha => ?_⟩
  obtain ⟨b, hb, u, v, rfl, hu, _⟩ := hQ (x, y) a ha
  exact ⟨u, by ev', hu⟩

theorem slice_rel {X Y : RObj} (Q : SPred (prod X Y)) : ∃ r, ∀ y, Rel X (slice Q y) r := by
  obtain ⟨eQ, hQ⟩ := Q.strict
  obtain ⟨rQ, hrQ⟩ := Q.rel
  refine ⟨compT rQ (pairT fstT (pairT sndT (compT sndT (compT eQ fstT)))), ?_⟩
  intro y x x' a b ha hb
  obtain ⟨c, hc, u, v, rfl, _, hv⟩ := hQ (x, y) a ha
  obtain ⟨d, hd, hQd⟩ := hrQ (x, y) (x', y) a (fork b v) ha ⟨b, v, rfl, hb, hv⟩
  exact ⟨d, by ev', hQd⟩

theorem slice_refl {X Y : RObj} (Q : SPred (prod X Y)) :
    ∃ k, ∀ y, (power X).E (slice Q y) (slice Q y) k := by
  obtain ⟨s, hs⟩ := slice_str Q
  obtain ⟨r, hr⟩ := slice_rel Q
  exact ⟨fork (fork s r) (fork idT idT), fun y =>
    ⟨s, r, idT, idT, rfl, hs y, hr y, fun x => Imp.id _, fun x => Imp.id _⟩⟩

theorem slice_move {X Y : RObj} (Q : SPred (prod X Y)) :
    ∃ m, ∀ y y' c1, Y.E y y' c1 → ∃ w, Eval m c1 w ∧ (power X).E (slice Q y) (slice Q y') w := by
  obtain ⟨s, hs⟩ := slice_str Q
  obtain ⟨r, hr⟩ := slice_rel Q
  obtain ⟨eQ, hQ⟩ := Q.strict
  obtain ⟨rQ, hrQ⟩ := Q.rel
  obtain ⟨sY, hsY⟩ := Y.sym
  refine ⟨pairT (fork leaf (fork s r)) (pairT
    (curryT (compT rQ (pairT sndT (pairT (compT fstT (compT eQ sndT)) fstT))))
    (curryT (compT rQ (pairT sndT (pairT (compT fstT (compT eQ sndT)) (compT sY fstT)))))), ?_⟩
  intro y y' c1 hc1
  obtain ⟨c1', hc1', hy'y⟩ := hsY _ _ c1 hc1
  refine ⟨_, by ev', s, r, _, _, rfl, hs y, hr y, fun x a ha => ?_, fun x a ha => ?_⟩
  · obtain ⟨b, hb, u, v, rfl, hu, _⟩ := hQ (x, y) a ha
    obtain ⟨d, hd, hQd⟩ := hrQ (x, y) (x, y') a (fork u c1) ha ⟨u, c1, rfl, hu, hc1⟩
    exact ⟨d, (curry_beta _ _ _ _).mpr (by ev'), hQd⟩
  · obtain ⟨b, hb, u, v, rfl, hu, _⟩ := hQ (x, y') a ha
    obtain ⟨d, hd, hQd⟩ := hrQ (x, y') (x, y) a (fork u c1') ha ⟨u, c1', rfl, hu, hy'y⟩
    exact ⟨d, (curry_beta _ _ _ _).mpr (by ev'), hQd⟩

/-- The morphism classifying a predicate on a product: it sends `y` to the
family of points related to it. -/
def classify {X Y : RObj} (Q : SPred (prod X Y)) : FRel Y (power X) where
  F := fun y R c => ∃ e k, c = fork e k ∧ Y.E y y e ∧ (power X).E R (slice Q y) k
  strict := by
    obtain ⟨sP, hsP⟩ := (power X).sym
    obtain ⟨tP, htP⟩ := (power X).trans
    refine ⟨pairT fstT (compT tP (pairT sndT (compT sP sndT))), ?_⟩
    rintro y R c ⟨e, k, rfl, he, hk⟩
    obtain ⟨k', hk', hSR⟩ := hsP _ _ k hk
    obtain ⟨kk, hkk, hRR⟩ := htP _ _ _ k k' hk hSR
    exact ⟨e, kk, by ev', he, hRR⟩
  rel := by
    obtain ⟨sP, hsP⟩ := (power X).sym
    obtain ⟨tP, htP⟩ := (power X).trans
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨tY, htY⟩ := Y.trans
    obtain ⟨m, hm⟩ := slice_move Q
    refine ⟨pairT (compT tY (pairT (compT sY fstT) fstT))
      (compT tP (pairT (compT sP (compT fstT sndT))
        (compT tP (pairT (compT sndT (compT sndT sndT)) (compT m fstT))))), ?_⟩
    rintro y y' R R' a b c ha hb ⟨e, k, rfl, _, hk⟩
    obtain ⟨sa, hsa, hy'y⟩ := hsY _ _ a ha
    obtain ⟨e', he', hy'y'⟩ := htY _ _ _ sa a hy'y ha
    obtain ⟨w, hw, hmove⟩ := hm y y' a ha
    obtain ⟨k1, hk1, hRy'⟩ := htP _ _ _ k w hk hmove
    obtain ⟨b', hb', hR'R⟩ := hsP _ _ b hb
    obtain ⟨k', hk', hR'y'⟩ := htP _ _ _ b' k1 hR'R hRy'
    exact ⟨fork e' k', by ev', e', k', rfl, hy'y', hR'y'⟩
  sv := by
    obtain ⟨sP, hsP⟩ := (power X).sym
    obtain ⟨tP, htP⟩ := (power X).trans
    refine ⟨compT tP (pairT (compT sndT fstT) (compT sP (compT sndT sndT))), ?_⟩
    rintro y R R' c c' ⟨e, k, rfl, _, hk⟩ ⟨e', k', rfl, _, hk'⟩
    obtain ⟨k'', hk'', hSR'⟩ := hsP _ _ k' hk'
    obtain ⟨d, hd, hRR'⟩ := htP _ _ _ k k'' hk hSR'
    exact ⟨d, by ev', hRR'⟩
  tot := by
    obtain ⟨k0, hk0⟩ := slice_refl Q
    refine ⟨pairT idT (fork leaf k0), fun y e he => ?_⟩
    exact ⟨fork e k0, slice Q y, by ev', e, k0, rfl, he, hk0 y⟩

/-- A morphism `T` into the power object represents the predicate `Q` when
`Q (x, y)` holds exactly if `x` belongs to the family `T` assigns to `y`. -/
def Represents {X Y : RObj} (T : FRel Y (power X)) (Q : SPred (prod X Y)) : Prop :=
  (∃ e, ∀ x y a, Q.P (x, y) a →
    ∃ b, Eval e a b ∧ ∃ R c m, b = fork c m ∧ T.F y R c ∧ (mem X).P (x, R) m)
  ∧ (∃ e, ∀ x y R c m, T.F y R c → (mem X).P (x, R) m →
    ∃ b, Eval e (fork c m) b ∧ Q.P (x, y) b)

/-- The classifying morphism represents its predicate. -/
theorem classify_spec {X Y : RObj} (Q : SPred (prod X Y)) : Represents (classify Q) Q := by
  obtain ⟨eQ, hQ⟩ := Q.strict
  obtain ⟨k0, hk0⟩ := slice_refl Q
  constructor
  · refine ⟨pairT (pairT (compT sndT eQ) (fork leaf k0)) (pairT idT (fork leaf k0)), ?_⟩
    intro x y a ha
    obtain ⟨b, hb, u, v, rfl, _, hv⟩ := hQ (x, y) a ha
    exact ⟨_, by ev', slice Q y, fork v k0, fork a k0, rfl, ⟨v, k0, rfl, hv, hk0 y⟩,
      ⟨a, k0, rfl, ha, hk0 y⟩⟩
  · refine ⟨apT (compT fstT (compT sndT (compT sndT fstT))) (compT fstT sndT), ?_⟩
    rintro x y R c m ⟨e, k, rfl, _, ⟨s, r, f, g, rfl, _, _, hf, _⟩⟩ ⟨a, k2, rfl, ha, _⟩
    obtain ⟨b, hb, hQb⟩ := hf x a ha
    exact ⟨b, by ev', hQb⟩

/-- **Uniqueness of the classifying morphism.** -/
theorem classify_unique {X Y : RObj} (Q : SPred (prod X Y)) (T : FRel Y (power X))
    (hT : Represents T Q) : T.Equiv (classify Q) := by
  obtain ⟨⟨efw, hfw⟩, ⟨ebw, hbw⟩⟩ := hT
  obtain ⟨eT, heT⟩ := T.strict
  obtain ⟨rT, hrT⟩ := T.rel
  obtain ⟨vT, hvT⟩ := T.sv
  obtain ⟨tT, htT⟩ := T.tot
  obtain ⟨sP, hsP⟩ := (power X).sym
  obtain ⟨tP, htP⟩ := (power X).trans
  have half1 : ∃ e, ∀ y R c, T.F y R c → ∃ d, Eval e c d ∧ (classify Q).F y R d := by
    refine ⟨pairT (compT fstT eT) (pairT (compT fstT (compT sndT eT)) (pairT
      (curryT (compT ebw (pairT fstT (pairT sndT (compT sndT (compT eT fstT))))))
      (curryT (apT
        (compT fstT (compT sndT (compT vT (pairT (compT fstT (compT efw sndT)) fstT))))
        (compT fstT (compT sndT (compT efw sndT))))))), ?_⟩
    intro y R c hc
    obtain ⟨u, kk, hukk, hyy, hRR⟩ := heT _ _ c hc
    obtain ⟨s, r, f0, g0, rfl, hs, hr, hf0, hg0⟩ := hRR
    refine ⟨_, by ev', u, _, rfl, hyy, s, r, _, _, rfl, hs, hr, fun x a ha => ?_, fun x a ha => ?_⟩
    · obtain ⟨b, hb, hQb⟩ := hbw x y R c (fork a (fork (fork s r) (fork f0 g0))) hc
        ⟨a, _, rfl, ha, s, r, f0, g0, rfl, hs, hr, hf0, hg0⟩
      exact ⟨b, (curry_beta _ _ _ _).mpr (by ev'), hQb⟩
    · obtain ⟨b, hb, R', c', m', rfl, hc', a', k', rfl, ha', _⟩ := hfw x y a ha
      obtain ⟨w, hw, s1, r1, f1, g1, rfl, _, _, hf1, _⟩ := hvT _ _ _ c' c hc' hc
      obtain ⟨b', hb', hRx⟩ := hf1 x a' ha'
      exact ⟨b', (curry_beta _ _ _ _).mpr (by ev'), hRx⟩
  obtain ⟨e1, he1⟩ := half1
  refine ⟨⟨e1, he1⟩, ?_⟩
  refine ⟨compT rT (pairT fstT (pairT
    (compT tP (pairT (compT sndT (compT e1 (compT tT fstT))) (compT sP sndT)))
    (compT tT fstT))), ?_⟩
  rintro y R c ⟨e, k, rfl, he, hk⟩
  obtain ⟨c0, R0, hc0, hT0⟩ := htT y e he
  obtain ⟨d0, hd0, e0, k0, rfl, _, hk0⟩ := he1 y R0 c0 hT0
  obtain ⟨k', hk', hSR⟩ := hsP _ _ k hk
  obtain ⟨w, hw, hR0R⟩ := htP _ _ _ k0 k' hk0 hSR
  obtain ⟨d, hd, hTd⟩ := hrT _ _ _ _ e w c0 he hR0R hT0
  exact ⟨d, by ev', hTd⟩

/-- **Power objects.** Every strict predicate on `X × Y` is represented by a
morphism from `Y` to the power object of `X`, unique up to equality. -/
theorem power_object {X Y : RObj} (Q : SPred (prod X Y)) :
    ∃ T : FRel Y (power X), Represents T Q
      ∧ ∀ T' : FRel Y (power X), Represents T' Q → T'.Equiv T :=
  ⟨classify Q, classify_spec Q, fun T' hT' => classify_unique Q T' hT'⟩

end RObj
end Tree


namespace Tree
namespace RObj
open Expr

/-- If the inclusion of `P` lands in `P'`, then `P` entails `P'`. -/
theorem entails_of_incl_lands {X : RObj} (P P' : SPred X) (h : Lands (incl P) P') :
    ∃ e, ∀ x a, P.P x a → ∃ b, Eval e a b ∧ P'.P x b := by
  obtain ⟨eL, hL⟩ := h
  obtain ⟨eP, heP⟩ := P.strict
  refine ⟨compT eL (pairT eP idT), fun x a ha => ?_⟩
  obtain ⟨v, hv, hxx⟩ := heP x a ha
  obtain ⟨b, hb, hP'⟩ := hL x x (fork v a) ⟨v, a, rfl, hxx, ha⟩
  exact ⟨b, by ev', hP'⟩

/-- **The characteristic morphism is unique.** Any morphism into the truth
values that exhibits the subobject of `P` as the pullback of "true" is equal
to the characteristic morphism of `P`. -/
theorem chi_unique {X : RObj} (P : SPred X) (χ : FRel X omega)
    (hsq : (comp χ (incl P)).Equiv (comp tru (toOne (sub P))))
    (huniv : ∀ (Z : RObj) (F : FRel Z X), (comp χ F).Equiv (comp tru (toOne Z)) → Lands F P) :
    χ.Equiv (chi P) := by
  have h1 : Lands (incl P) (pred χ) :=
    (lands_iff_square _ _).mpr ((comp_congr (FRel.Equiv.refl _) (chi_pred χ)).trans hsq)
  have h2 : Lands (incl (pred χ)) P :=
    huniv _ _ ((comp_congr (FRel.Equiv.refl _) (chi_pred χ)).symm.trans
      ((lands_iff_square _ _).mp (incl_lands (pred χ))))
  have hPeq : P.Equiv (pred χ) :=
    ⟨entails_of_incl_lands P (pred χ) h1, entails_of_incl_lands (pred χ) P h2⟩
  exact (chi_pred χ).symm.trans (chi_congr hPeq.symm)

end RObj
end Tree


/-! ## Monomorphisms are injective in the internal sense -/

namespace Tree
namespace RObj
open Expr

/-- A monomorphism of the category of functional relations. -/
def IsMono {S X : RObj} (M : FRel S X) : Prop :=
  ∀ (Z : RObj) (H K : FRel Z S), (comp M H).Equiv (comp M K) → H.Equiv K

/-- The kernel predicate of a morphism: pairs sent to a common point. -/
def kerPred {S X : RObj} (M : FRel S X) : SPred (prod S S) where
  P := fun p c => ∃ x a b, c = fork a b ∧ M.F p.1 x a ∧ M.F p.2 x b
  strict := by
    obtain ⟨eM, hM⟩ := M.strict
    refine ⟨pairT (compT fstT (compT eM fstT)) (compT fstT (compT eM sndT)), ?_⟩
    rintro p c ⟨x, a, b, rfl, ha, hb⟩
    obtain ⟨u, v, huv, hss, _⟩ := hM _ _ a ha
    obtain ⟨u', v', huv', hss', _⟩ := hM _ _ b hb
    exact ⟨fork u u', by ev', u, u', rfl, hss, hss'⟩
  rel := by
    obtain ⟨eM, hM⟩ := M.strict
    obtain ⟨rM, hrM⟩ := M.rel
    refine ⟨pairT
      (compT rM (pairT (compT fstT sndT)
        (pairT (compT sndT (compT eM (compT fstT fstT))) (compT fstT fstT))))
      (compT rM (pairT (compT sndT sndT)
        (pairT (compT sndT (compT eM (compT fstT fstT))) (compT sndT fstT)))), ?_⟩
    rintro p p' c d ⟨x, m1, m2, rfl, hm1, hm2⟩ ⟨a1, a2, rfl, ha1, ha2⟩
    obtain ⟨u, vx, huv, _, hxx⟩ := hM _ _ m1 hm1
    obtain ⟨n1, hn1, hMn1⟩ := hrM _ _ _ _ a1 vx m1 ha1 hxx hm1
    obtain ⟨n2, hn2, hMn2⟩ := hrM _ _ _ _ a2 vx m2 ha2 hxx hm2
    exact ⟨fork n1 n2, by ev', x, n1, n2, rfl, hMn1, hMn2⟩

theorem ker_fst_to_snd {S X : RObj} (M : FRel S X) :
    ∃ e, ∀ p x c, (comp M (comp (fstR S S) (incl (kerPred M)))).F p x c →
      ∃ d, Eval e c d ∧ (comp M (comp (sndR S S) (incl (kerPred M)))).F p x d := by
  obtain ⟨sS, hsS⟩ := S.sym
  obtain ⟨tS, htS⟩ := S.trans
  obtain ⟨eM, hM⟩ := M.strict
  obtain ⟨rM, hrM⟩ := M.rel
  obtain ⟨vM, hvM⟩ := M.sv
  refine ⟨pairT
    (pairT (compT fstT fstT)
      (pairT (compT tS (pairT (compT fstT (compT sndT fstT))
          (compT sS (compT fstT (compT sndT fstT)))))
        (compT sndT (compT sndT fstT))))
    (compT rM (pairT (compT sndT (compT fstT (compT fstT fstT)))
      (pairT
        (compT vM (pairT (compT fstT (compT sndT (compT fstT fstT)))
          (compT rM (pairT
            (compT sS (compT tS (pairT (compT fstT (compT fstT (compT fstT fstT)))
              (compT fstT (compT sndT fstT)))))
            (pairT (compT sndT (compT eM sndT)) sndT)))))
        (compT sndT (compT sndT (compT fstT fstT)))))), ?_⟩
  rintro p x c ⟨s, h, m, rfl, ⟨q, i, d, rfl, ⟨aa, mp, rfl, ⟨a1, a2, rfl, ha1, ha2⟩,
    ⟨x0, m1, m2, rfl, hm1, hm2⟩⟩, ⟨d1, d2, rfl, hd1, hd2⟩⟩, hm⟩
  obtain ⟨p1s, hp1s, hSp1s⟩ := htS _ _ _ a1 d1 ha1 hd1
  obtain ⟨sp1, hsp1, hSsp1⟩ := hsS _ _ p1s hSp1s
  obtain ⟨u, vx, huv, _, hxx⟩ := hM _ _ m hm
  obtain ⟨m1', hm1', hMp1x⟩ := hrM _ _ _ _ sp1 vx m hSsp1 hxx hm
  obtain ⟨e0, he0, hXx0x⟩ := hvM _ _ _ m1 m1' hm1 hMp1x
  obtain ⟨m', hm', hMq2x⟩ := hrM _ _ _ _ a2 e0 m2 ha2 hXx0x hm2
  obtain ⟨sd1, hsd1, hSsq1⟩ := hsS _ _ d1 hd1
  obtain ⟨q11, hq11, hSq11⟩ := htS _ _ _ d1 sd1 hd1 hSsq1
  exact ⟨_, by ev', q.2, _, m', rfl,
    ⟨q, _, _, rfl, ⟨_, _, rfl, ⟨a1, a2, rfl, ha1, ha2⟩, ⟨x0, m1, m2, rfl, hm1, hm2⟩⟩,
      ⟨q11, d2, rfl, hSq11, hd2⟩⟩, hMq2x⟩

theorem ker_snd_to_fst {S X : RObj} (M : FRel S X) :
    ∃ e, ∀ p x c, (comp M (comp (sndR S S) (incl (kerPred M)))).F p x c →
      ∃ d, Eval e c d ∧ (comp M (comp (fstR S S) (incl (kerPred M)))).F p x d := by
  obtain ⟨sS, hsS⟩ := S.sym
  obtain ⟨tS, htS⟩ := S.trans
  obtain ⟨eM, hM⟩ := M.strict
  obtain ⟨rM, hrM⟩ := M.rel
  obtain ⟨vM, hvM⟩ := M.sv
  refine ⟨pairT
    (pairT (compT fstT fstT)
      (pairT (compT fstT (compT sndT fstT))
        (compT tS (pairT (compT sndT (compT sndT fstT))
          (compT sS (compT sndT (compT sndT fstT)))))))
    (compT rM (pairT (compT fstT (compT fstT (compT fstT fstT)))
      (pairT
        (compT vM (pairT (compT sndT (compT sndT (compT fstT fstT)))
          (compT rM (pairT
            (compT sS (compT tS (pairT (compT sndT (compT fstT (compT fstT fstT)))
              (compT sndT (compT sndT fstT)))))
            (pairT (compT sndT (compT eM sndT)) sndT)))))
        (compT fstT (compT sndT (compT fstT fstT)))))), ?_⟩
  rintro p x c ⟨s, h, m, rfl, ⟨q, i, d, rfl, ⟨aa, mp, rfl, ⟨a1, a2, rfl, ha1, ha2⟩,
    ⟨x0, m1, m2, rfl, hm1, hm2⟩⟩, ⟨d1, d2, rfl, hd1, hd2⟩⟩, hm⟩
  obtain ⟨p2s, hp2s, hSp2s⟩ := htS _ _ _ a2 d2 ha2 hd2
  obtain ⟨sp2, hsp2, hSsp2⟩ := hsS _ _ p2s hSp2s
  obtain ⟨u, vx, huv, _, hxx⟩ := hM _ _ m hm
  obtain ⟨m2', hm2', hMp2x⟩ := hrM _ _ _ _ sp2 vx m hSsp2 hxx hm
  obtain ⟨e0, he0, hXx0x⟩ := hvM _ _ _ m2 m2' hm2 hMp2x
  obtain ⟨m', hm', hMq1x⟩ := hrM _ _ _ _ a1 e0 m1 ha1 hXx0x hm1
  obtain ⟨sd2, hsd2, hSsq2⟩ := hsS _ _ d2 hd2
  obtain ⟨q22, hq22, hSq22⟩ := htS _ _ _ d2 sd2 hd2 hSsq2
  exact ⟨_, by ev', q.1, _, m', rfl,
    ⟨q, _, _, rfl, ⟨_, _, rfl, ⟨a1, a2, rfl, ha1, ha2⟩, ⟨x0, m1, m2, rfl, hm1, hm2⟩⟩,
      ⟨d1, q22, rfl, hd1, hSq22⟩⟩, hMq1x⟩

/-- **A monomorphism is injective, with a realizer.** Two points sent to the
same point are equal. -/
theorem mono_injective {S X : RObj} (M : FRel S X) (hM : IsMono M) :
    ∃ e, ∀ s s' x a b, M.F s x a → M.F s' x b → ∃ c, Eval e (fork a b) c ∧ S.E s s' c := by
  obtain ⟨⟨e, he⟩, _⟩ := hM _ _ _ ⟨ker_fst_to_snd M, ker_snd_to_fst M⟩
  obtain ⟨sS, hsS⟩ := S.sym
  obtain ⟨tS, htS⟩ := S.trans
  obtain ⟨eM, hMs⟩ := M.strict
  refine ⟨compT sS (compT tS (pairT
    (compT sndT (compT fstT (compT fstT (compT e
      (pairT (pairT (pairT (compT fstT (compT eM fstT)) (compT fstT (compT eM sndT))) idT)
        (pairT (compT fstT (compT eM fstT)) (compT fstT (compT eM sndT))))))))
    (compT sndT (compT sndT (compT e
      (pairT (pairT (pairT (compT fstT (compT eM fstT)) (compT fstT (compT eM sndT))) idT)
        (pairT (compT fstT (compT eM fstT)) (compT fstT (compT eM sndT))))))))), ?_⟩
  intro s s' x a b ha hb
  obtain ⟨u, v, huv, hss, _⟩ := hMs _ _ a ha
  obtain ⟨u', v', huv', hss', _⟩ := hMs _ _ b hb
  obtain ⟨k, hk, q', i', d', rfl, ⟨aa, mp, rfl, ⟨a1, a2, rfl, _, ha2⟩, _⟩,
    ⟨d1', d2', rfl, _, hd2'⟩⟩ :=
    he (s, s') s (fork (fork (fork u u') (fork a b)) (fork u u'))
      ⟨(s, s'), _, _, rfl, ⟨_, _, rfl, ⟨u, u', rfl, hss, hss'⟩, ⟨x, a, b, rfl, ha, hb⟩⟩,
        ⟨u, u', rfl, hss, hss'⟩⟩
  obtain ⟨t1, ht1, hSs's⟩ := htS _ _ _ a2 d2' ha2 hd2'
  obtain ⟨t2, ht2, hSss'⟩ := hsS _ _ t1 hSs's
  exact ⟨t2, by ev', hSss'⟩

end RObj
end Tree


/-! ## Every monomorphism is the inclusion of a strict predicate -/

namespace Tree
namespace RObj
open Expr

/-- The image of a morphism, as a strict predicate on its codomain. -/
def imPred {S X : RObj} (M : FRel S X) : SPred X where
  P := fun x c => ∃ s, M.F s x c
  strict := by
    obtain ⟨eM, hM⟩ := M.strict
    refine ⟨compT sndT eM, ?_⟩
    rintro x c ⟨s, hc⟩
    obtain ⟨u, v, huv, _, hxx⟩ := hM _ _ c hc
    exact ⟨v, by ev', hxx⟩
  rel := by
    obtain ⟨eM, hM⟩ := M.strict
    obtain ⟨rM, hrM⟩ := M.rel
    refine ⟨compT rM (pairT (compT fstT (compT eM fstT)) (pairT sndT fstT)), ?_⟩
    rintro x y a b ⟨s, ha⟩ hb
    obtain ⟨u, v, huv, hss, _⟩ := hM _ _ a ha
    obtain ⟨c, hc, hMc⟩ := hrM _ _ _ _ u b a hss hb ha
    exact ⟨c, by ev', s, hMc⟩

theorem lands_imPred {S X : RObj} (M : FRel S X) : Lands M (imPred M) :=
  ⟨idT, fun s _ a ha => ⟨a, idT_eval a, s, ha⟩⟩

/-- The inverse of the factorization of a monomorphism through its image. -/
def imInv {S X : RObj} (M : FRel S X) (hM : IsMono M) : FRel (sub (imPred M)) S where
  F := fun x s c => M.F s x c
  strict := by
    obtain ⟨eM, hMs⟩ := M.strict
    refine ⟨pairT (pairT (compT sndT eM) idT) (compT fstT eM), ?_⟩
    intro _ s c hc
    obtain ⟨u, v, huv, hss, hxx⟩ := hMs _ _ c hc
    exact ⟨fork v c, u, by ev', ⟨v, c, rfl, hxx, s, hc⟩, hss⟩
  rel := by
    obtain ⟨rM, hrM⟩ := M.rel
    refine ⟨compT rM (pairT (compT fstT sndT) (pairT (compT fstT fstT) (compT sndT sndT))), ?_⟩
    rintro x x' s s' a b c ⟨a1, b1, rfl, ha1, _⟩ hb hc
    obtain ⟨d, hd, hMd⟩ := hrM _ _ _ _ b a1 c hb ha1 hc
    exact ⟨d, by ev', hMd⟩
  sv := by
    obtain ⟨e, he⟩ := mono_injective M hM
    exact ⟨e, fun x s s' a b ha hb => he s s' x a b ha hb⟩
  tot := by
    refine ⟨sndT, ?_⟩
    rintro x c ⟨a1, b1, rfl, _, ⟨s, hb1⟩⟩
    exact ⟨b1, s, sndT_eval _ _, hb1⟩

/-- **Every monomorphism is a subobject given by a strict predicate.** A
monomorphism factors through the inclusion of its image by an isomorphism.
So the subobject classifier and the power objects, proved for strict
predicates, apply to all subobjects. -/
theorem mono_is_subobject {S X : RObj} (M : FRel S X) (hM : IsMono M) :
    ∃ (J : FRel S (sub (imPred M))) (J' : FRel (sub (imPred M)) S),
      (comp (incl (imPred M)) J).Equiv M
      ∧ (comp J' J).Equiv (idRel S) ∧ (comp J J').Equiv (idRel (sub (imPred M))) := by
  obtain ⟨sS, hsS⟩ := S.sym
  obtain ⟨tS, htS⟩ := S.trans
  obtain ⟨eM, hMs⟩ := M.strict
  obtain ⟨rM, hrM⟩ := M.rel
  obtain ⟨vM, hvM⟩ := M.sv
  obtain ⟨tM, htM⟩ := M.tot
  obtain ⟨ei, hei⟩ := mono_injective M hM
  refine ⟨factor M (imPred M) (lands_imPred M), imInv M hM, factor_spec M _ _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨compT ei (pairT (compT fstT fstT) sndT), ?_⟩
    rintro s s' c ⟨x, j, m, rfl, ⟨a, b, rfl, ha, _⟩, hm⟩
    obtain ⟨d, hd, hSss'⟩ := hei s s' x a m ha hm
    exact ⟨d, by ev', hSss'⟩
  · refine ⟨pairT
      (pairT (compT tM (compT tS (pairT idT sS))) (compT tM (compT tS (pairT idT sS))))
      (compT rM (pairT idT (pairT (compT sndT (compT eM (compT tM (compT tS (pairT idT sS)))))
        (compT tM (compT tS (pairT idT sS)))))), ?_⟩
    intro s s' d hd
    obtain ⟨sd, hsd, hs's⟩ := hsS _ _ d hd
    obtain ⟨ss, hss, hSss⟩ := htS _ _ _ d sd hd hs's
    obtain ⟨a, x, ha, hMa⟩ := htM s ss hSss
    obtain ⟨u, vx, huv, _, hxx⟩ := hMs _ _ a hMa
    obtain ⟨m, hm, hMs'x⟩ := hrM _ _ _ _ d vx a hd hxx hMa
    exact ⟨fork (fork a a) m, by ev', x, fork a a, m, rfl, ⟨a, a, rfl, hMa, s, hMa⟩, hMs'x⟩
  · refine ⟨pairT (compT vM (pairT fstT (compT fstT sndT))) fstT, ?_⟩
    rintro x x' c ⟨s, m, j, rfl, hm, ⟨a, b, rfl, ha, _⟩⟩
    obtain ⟨d, hd, hxx'⟩ := hvM _ _ _ m a hm ha
    exact ⟨fork d m, by ev', d, m, rfl, hxx', s, hm⟩
  · refine ⟨pairT sndT (pairT
      (compT rM (pairT (compT fstT (compT eM sndT)) (pairT fstT sndT)))
      (compT rM (pairT (compT fstT (compT eM sndT)) (pairT fstT sndT)))), ?_⟩
    rintro x x' c ⟨a1, b1, rfl, ha1, ⟨s, hb1⟩⟩
    obtain ⟨u, v, huv, hss, _⟩ := hMs _ _ b1 hb1
    obtain ⟨a, ha, hMsx'⟩ := hrM _ _ _ _ u a1 b1 hss ha1 hb1
    exact ⟨fork b1 (fork a a), by ev', s, b1, fork a a, rfl, hb1, ⟨a, a, rfl, hMsx', s, hMsx'⟩⟩

end RObj
end Tree


/-! ## Assemblies inside the topos

The inclusion of assemblies into the realizability topos is a full and
faithful functor, and every object of the topos is covered by a partitioned
assembly. -/

namespace Tree
namespace RObj
open Expr

/-- The graph of a morphism of assemblies, as a functional relation. -/
def graph {X Y : Asm} (f : Asm.Hom X Y) : FRel (ofAsm X) (ofAsm Y) where
  F := fun x y c => y = f.fn x ∧ X.real x c
  strict := by
    obtain ⟨e, he⟩ := f.tracked
    refine ⟨pairT idT e, ?_⟩
    rintro x y c ⟨rfl, hc⟩
    obtain ⟨b, hb, hY⟩ := he x c hc
    exact ⟨c, b, by ev', ⟨rfl, hc⟩, rfl, hY⟩
  rel := by
    refine ⟨compT sndT sndT, ?_⟩
    rintro x x' y y' a b c ⟨rfl, _⟩ ⟨rfl, _⟩ hc
    exact ⟨c, by ev', hc⟩
  sv := by
    obtain ⟨e, he⟩ := f.tracked
    refine ⟨compT e fstT, ?_⟩
    rintro x y y' a b ⟨rfl, ha⟩ ⟨rfl, _⟩
    obtain ⟨c, hc, hY⟩ := he x a ha
    exact ⟨c, by ev', rfl, hY⟩
  tot := ⟨idT, by rintro x a ⟨_, ha⟩; exact ⟨a, f.fn x, idT_eval a, rfl, ha⟩⟩

/-- The inclusion preserves identities. -/
theorem graph_id (X : Asm) : (graph (Asm.id X)).Equiv (idRel (ofAsm X)) :=
  ⟨⟨idT, by rintro x y a ⟨rfl, ha⟩; exact ⟨a, idT_eval a, rfl, ha⟩⟩,
   ⟨idT, by rintro x y a ⟨rfl, ha⟩; exact ⟨a, idT_eval a, rfl, ha⟩⟩⟩

/-- The inclusion preserves composition. -/
theorem graph_comp {X Y Z : Asm} (g : Asm.Hom Y Z) (f : Asm.Hom X Y) :
    (graph (Asm.comp g f)).Equiv (comp (graph g) (graph f)) := by
  obtain ⟨e, he⟩ := f.tracked
  constructor
  · refine ⟨pairT idT e, ?_⟩
    rintro x z a ⟨rfl, ha⟩
    obtain ⟨b, hb, hY⟩ := he x a ha
    exact ⟨fork a b, by ev', f.fn x, a, b, rfl, ⟨rfl, ha⟩, rfl, hY⟩
  · refine ⟨fstT, ?_⟩
    rintro x z c ⟨y, a, b, rfl, ⟨rfl, ha⟩, ⟨rfl, _⟩⟩
    exact ⟨a, by ev', rfl, ha⟩

/-- **The inclusion is faithful.** -/
theorem graph_faithful {X Y : Asm} (f g : Asm.Hom X Y) (h : (graph f).Equiv (graph g)) :
    f = g := by
  obtain ⟨⟨e, he⟩, _⟩ := h
  apply Asm.Hom.ext
  funext x
  obtain ⟨a, ha⟩ := X.inhab x
  obtain ⟨_, _, hfg, _⟩ := he x (f.fn x) a ⟨rfl, ha⟩
  exact hfg

/-- **The inclusion is full.** Every functional relation between assemblies
is the graph of a tracked function. -/
theorem graph_full {X Y : Asm} (G : FRel (ofAsm X) (ofAsm Y)) :
    ∃ f : Asm.Hom X Y, (graph f).Equiv G := by
  obtain ⟨eG, hG⟩ := G.strict
  obtain ⟨vG, hvG⟩ := G.sv
  obtain ⟨tG, htG⟩ := G.tot
  have uniq : ∀ x y y' b b', G.F x y b → G.F x y' b' → y = y' := by
    intro x y y' b b' hb hb'
    obtain ⟨_, _, hyy', _⟩ := hvG x y y' b b' hb hb'
    exact hyy'
  have key : ∀ x, ∃ y, ∀ a, X.real x a → ∃ b, Eval tG a b ∧ G.F x y b := by
    intro x
    obtain ⟨a0, ha0⟩ := X.inhab x
    obtain ⟨b0, y, hb0, hG0⟩ := htG x a0 ⟨rfl, ha0⟩
    refine ⟨y, fun a ha => ?_⟩
    obtain ⟨b, y', hb, hGb⟩ := htG x a ⟨rfl, ha⟩
    cases uniq x y y' b0 b hG0 hGb
    exact ⟨b, hb, hGb⟩
  let f : Asm.Hom X Y :=
    ⟨fun x => Classical.choose (key x), compT sndT (compT eG tG), fun x a ha => by
      obtain ⟨b, hb, hGb⟩ := Classical.choose_spec (key x) a ha
      obtain ⟨p, q, hpq, _, ⟨_, hq⟩⟩ := hG _ _ b hGb
      exact ⟨q, by ev', hq⟩⟩
  refine ⟨f, ⟨tG, ?_⟩, ⟨compT fstT eG, ?_⟩⟩
  · rintro x y a ⟨rfl, ha⟩
    exact Classical.choose_spec (key x) a ha
  · intro x y c hc
    obtain ⟨p, q, hpq, ⟨_, hp⟩, _⟩ := hG _ _ c hc
    obtain ⟨b, hb, hGb⟩ := Classical.choose_spec (key x) p hp
    exact ⟨p, by ev', uniq x _ _ c b hc hGb, hp⟩

/-- The partitioned assembly of points with a chosen witness of existence. -/
def covAsm (X : RObj) : Asm :=
  ⟨{p : X.carrier × Tree // X.E p.1 p.1 p.2}, fun p b => b = p.1.2, fun p => ⟨p.1.2, rfl⟩⟩

theorem covAsm_partitioned (X : RObj) : Asm.Partitioned (covAsm X) := by
  rintro p a b rfl rfl
  rfl

/-- The canonical morphism from that partitioned assembly. -/
def covRel (X : RObj) : FRel (ofAsm (covAsm X)) X where
  F := fun p y c => ∃ k, c = fork p.1.2 k ∧ X.E p.1.1 y k
  strict := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨pairT fstT (compT tX (pairT (compT sX sndT) sndT)), ?_⟩
    rintro p y c ⟨k, rfl, hk⟩
    obtain ⟨sk, hsk, hyx⟩ := hsX _ _ k hk
    obtain ⟨v, hv, hyy⟩ := htX _ _ _ sk k hyx hk
    exact ⟨p.1.2, v, by ev', ⟨rfl, rfl⟩, hyy⟩
  rel := by
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨pairT (compT fstT (compT sndT sndT))
      (compT tX (pairT (compT sndT (compT sndT sndT)) (compT fstT sndT))), ?_⟩
    rintro p p' y y' a b c ⟨rfl, _⟩ hb ⟨k, rfl, hk⟩
    obtain ⟨k', hk', hxy'⟩ := htX _ _ _ k b hk hb
    exact ⟨fork p.1.2 k', by ev', k', rfl, hxy'⟩
  sv := by
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    refine ⟨compT tX (pairT (compT sX (compT sndT fstT)) (compT sndT sndT)), ?_⟩
    rintro p y y' a b ⟨k, rfl, hk⟩ ⟨k', rfl, hk'⟩
    obtain ⟨sk, hsk, hyx⟩ := hsX _ _ k hk
    obtain ⟨c, hc, hyy'⟩ := htX _ _ _ sk k' hyx hk'
    exact ⟨c, by ev', hyy'⟩
  tot := by
    refine ⟨pairT idT idT, ?_⟩
    rintro p a ⟨_, rfl⟩
    exact ⟨fork p.1.2 p.1.2, p.1.1, by ev', p.1.2, rfl, p.2⟩

/-- **Enough projectives in the topos.** Every object is covered by a
partitioned assembly: each of its points is reached, with a realizer. -/
theorem covRel_cover (X : RObj) :
    ∃ e, ∀ x a, X.E x x a → ∃ p b, Eval e a b ∧ (covRel X).F p x b :=
  ⟨pairT idT idT, fun x a ha => ⟨⟨(x, a), ha⟩, fork a a, by ev', a, rfl, ha⟩⟩

end RObj
end Tree


/-! ## Dependent function types inside a typing judgement -/

namespace Tree
open Expr

/-- A type that may depend on the values of the variables. -/
def DTy (V : Type) : Type := (V → Tree) → PER

/-- Semantic typing at a dependent type. -/
def DSem {V : Type} (Γ : V → PER) (e : Expr V) (T : DTy V) : Prop :=
  ∀ ρ ρ' : V → Tree, (∀ x, (Γ x).rel (ρ x) (ρ' x)) →
    ∃ r r', Ev ρ e r ∧ Ev ρ' e r' ∧ (T ρ).rel r r'

/-- The fibre of a family at the value of an expression. -/
def Fam.atExpr {V : Type} {A : PER} (B : Fam A) (e : Expr V) : DTy V := fun ρ =>
  { rel := fun r r' => ∃ a, Ev ρ e a ∧ (B.fib a).rel r r'
    symm := by rintro r r' ⟨a, ha, h⟩; exact ⟨a, ha, (B.fib a).symm h⟩
    trans := by
      rintro r r' r'' ⟨a, ha, h⟩ ⟨a', ha', h'⟩
      cases ha.det ha'
      exact ⟨a, ha, (B.fib a).trans h h'⟩ }

/-- Typing rules with dependent function types. The type of an application
is the fibre of the family at the value of the argument. -/
inductive DTyped : {V : Type} → (V → PER) → Expr V → DTy V → Prop where
  | var {V : Type} (Γ : V → PER) (x : V) : DTyped Γ (.var x) (fun _ => Γ x)
  | const {V : Type} (Γ : V → PER) {t : Tree} {A : PER} :
      A.rel t t → DTyped Γ (.const t) (fun _ => A)
  | app {V : Type} {Γ : V → PER} {e1 e2 : Expr V} {A : PER} {B : Fam A} :
      DTyped Γ e1 (fun _ => A.pi B) → DTyped Γ e2 (fun _ => A) →
      DTyped Γ (.app e1 e2) (B.atExpr e2)
  | lam {V : Type} {Γ : V → PER} {e : Expr (Option V)} {A : PER} {B : Fam A} :
      DTyped (extΓ Γ A) e (fun ρ => B.fib (ρ none)) → DTyped Γ (Expr.abs e) (fun _ => A.pi B)
  | sub {V : Type} {Γ : V → PER} {e : Expr V} {T T' : DTy V} :
      (∀ ρ r r', (T ρ).rel r r' → (T' ρ).rel r r') → DTyped Γ e T → DTyped Γ e T'

/-- **Soundness of the dependent rules.** -/
theorem DTyped.sound {V : Type} {Γ : V → PER} {e : Expr V} {T : DTy V}
    (h : DTyped Γ e T) : DSem Γ e T := by
  induction h with
  | var Γ x => intro ρ ρ' hρ; exact ⟨ρ x, ρ' x, .var x, .var x, hρ x⟩
  | const Γ ht => intro ρ ρ' _; exact ⟨_, _, .const _, .const _, ht⟩
  | app _ _ ih1 ih2 =>
    intro ρ ρ' hρ
    obtain ⟨f, f', hf, hf', hff⟩ := ih1 ρ ρ' hρ
    obtain ⟨a, a', ha, ha', haa⟩ := ih2 ρ ρ' hρ
    obtain ⟨c, d, hc, hd, hcd⟩ := hff a a' haa
    exact ⟨c, d, .app hf ha hc, .app hf' ha' hd, a, ha, hcd⟩
  | @lam V Γ e A B _ ih =>
    intro ρ ρ' hρ
    refine ⟨Expr.lam ρ e, Expr.lam ρ' e, lam_ev ρ e, lam_ev ρ' e, ?_⟩
    intro a a' haa'
    obtain ⟨r, r', hr, hr', hB⟩ := ih (ext ρ a) (ext ρ' a') (by
      intro x
      cases x with
      | none => exact haa'
      | some x => exact hρ x)
    exact ⟨r, r', lam_spec hr, lam_spec hr', hB⟩
  | sub hsub _ ih =>
    intro ρ ρ' hρ
    obtain ⟨r, r', hr, hr', hT⟩ := ih ρ ρ' hρ
    exact ⟨r, r', hr, hr', hsub ρ r r' hT⟩

/-! ## Copies: how often the S rule fires -/

/-- Evaluation with a count of applications of the S rule, the only rule that
duplicates its argument. -/
inductive EvalS : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalS leaf z (stem z) 0
  | stem (u z) : EvalS (stem u) z (fork u z) 0
  | k (y z) : EvalS (fork leaf y) z y 0
  | s {x y z xz yz r n1 n2 n3} :
      EvalS x z xz n1 → EvalS y z yz n2 → EvalS xz yz r n3 →
      EvalS (fork (stem x) y) z r (n1 + n2 + n3 + 1)
  | tleaf (w x y) : EvalS (fork (fork w x) y) leaf w 0
  | tstem {w x y u r n} : EvalS x u r n → EvalS (fork (fork w x) y) (stem u) r n
  | tfork {w x y u v yu r n1 n2} :
      EvalS y u yu n1 → EvalS yu v r n2 → EvalS (fork (fork w x) y) (fork u v) r (n1 + n2)

theorem EvalS.cast {a b r : Tree} {n m : Nat} (h : EvalS a b r n) (e : n = m) :
    EvalS a b r m := e ▸ h

namespace Expr
variable {V : Type}

/-- Evaluation of an expression with its count of copies. -/
inductive EvS (ρ : V → Tree) : Expr V → Tree → Nat → Prop where
  | var (x) : EvS ρ (var x) (ρ x) 0
  | const (t) : EvS ρ (const t) t 0
  | app {e1 e2 a b r n1 n2 n3} : EvS ρ e1 a n1 → EvS ρ e2 b n2 → EvalS a b r n3 →
      EvS ρ (app e1 e2) r (n1 + n2 + n3)

/-- Copies made by a closure beyond those of its body: one for each
application node and one for each use of the bound variable. -/
def copies : Expr (Option V) → Nat
  | var none => 1
  | var (some _) => 0
  | const _ => 0
  | app p q => copies p + copies q + 1

/-- **Copies are determined by the shape of the source.** Running a closure
copies its argument exactly as often as its body does, plus once for each
application node and each use of the bound variable. So even a body that
uses its argument once is not run without copying. -/
theorem lam_copies {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    EvS (ext ρ v) e r n → EvalS (lam ρ e) v r (n + copies e) := by
  intro e
  induction e with
  | var x =>
    intro v r n h
    cases x with
    | none =>
      cases h
      exact (EvalS.s (EvalS.stem _ _) (EvalS.leaf _) (EvalS.k _ _)).cast (by simp [copies])
    | some x =>
      cases h
      exact (EvalS.k _ _).cast (by simp [copies])
  | const a =>
    intro v r n h
    cases h
    exact (EvalS.k _ _).cast (by simp [copies])
  | app p q ihp ihq =>
    intro v r n h
    cases h with
    | app h1 h2 h3 =>
      exact (EvalS.s (ihp h1) (ihq h2) h3).cast (by simp [copies]; omega)

end Expr

/-! ## Trees are the initial algebra -/

/-- The fold of a tree into any algebra with a point, a unary and a binary
operation. -/
def fold {A : Type u} (l : A) (s : A → A) (f : A → A → A) : Tree → A
  | leaf => l
  | stem t => s (fold l s f t)
  | fork t u => f (fold l s f t) (fold l s f u)

/-- **Trees are the initial algebra of `X ↦ 1 + X + X²`.** The fold is the
only map that preserves the three constructors. -/
theorem fold_unique {A : Type u} (l : A) (s : A → A) (f : A → A → A) (h : Tree → A)
    (hl : h leaf = l) (hs : ∀ t, h (stem t) = s (h t))
    (hf : ∀ t u, h (fork t u) = f (h t) (h u)) : ∀ t, h t = fold l s f t
  | leaf => hl
  | stem t => by rw [hs, fold_unique l s f h hl hs hf t]; rfl
  | fork t u => by
    rw [hf, fold_unique l s f h hl hs hf t, fold_unique l s f h hl hs hf u]; rfl

end Tree


end TreeCalculus

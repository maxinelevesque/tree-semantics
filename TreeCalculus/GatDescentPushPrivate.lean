/-
N3 push, workstream C (part 2): complete private presentations through
actual GAT migration.

Each chart `i` has its own full coded presentation: all common and private
symbols of `Sum O (P i)` and its whole law list `E i`. The glued signature
`Sum O (Sigma P)` has a coded presentation whose laws are all local laws,
translated, over a complete enumeration of the charts.

* `n3pGlobalModel_isModel`: the actual glued GAT model satisfies every
  translated local law, private laws included.
* `n3pChartMorph_WF`: each chart inclusion is an actual well-formed GAT
  morphism (local presentation → global presentation).
* `n3pPrivate_chart` / `n3pPrivate_chart_inv`: restricting the actual glued GAT
  model along the chart inclusion (contravariant direction: global model →
  local model) is typed-isomorphic to the local chart model, by the original
  chart map `e base i` and its inverse.
* `n3pTr_square`: changing every chart's presentation by a common map `g`
  and per-chart maps `h i` (private symbols may land on common ones), then
  gluing, equals gluing and then restricting along the induced global map.
  The private-to-common case uses the overlap isomorphism; neither side is
  defined as the other. `n3pTr_gat_square` lifts this to the actual GAT
  migration with a typed identity isomorphism, and `n3pTr_contain` gives the
  law-containment hypothesis for `gmWF` from per-chart containment.
* Reflection: overlap isomorphisms reflect along a surjective common map
  (`n3pReflectIso`); a forgetful map does not reflect (`n3pNotId_noIso`
  versus `n3pForgetIso`).
* A changed private law that the common-only projection cannot observe
  (`n3pPrivateLaw_*`).
* A concrete coded three-chart Boolean family with nonempty private laws.

Scope: unary operations, one sort, all charts share the whole carrier sort,
a complete chart enumeration and a chosen base. No dependent sorts, partial
overlaps, sites, or execution costs.
-/
import TreeCalculus.GatDescentPushPres
import TreeCalculus.GatDescent15Examples

set_option autoImplicit false

namespace TreeCalculus.Gat

universe uI uO uP uX uO' uP'

section family

variable {I : Type uI} {O : Type uO} {P : I → Type uP} {X : I → Type uX}

/-- All local laws, translated into the glued signature, over an enumeration. -/
def n3pGlobalLaws (is : List I) (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i)))) :
    List (List (Sum O (Sigma P)) × List (Sum O (Sigma P))) :=
  is.flatMap (fun i => (E i).map (r15DescMapEq (r15DescFamilyInc i)))

theorem n3pGlobalLaws_mem (is : List I) (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    {i : I} (hi : i ∈ is) {p : List (Sum O (P i)) × List (Sum O (P i))} (hp : p ∈ E i) :
    r15DescMapEq (r15DescFamilyInc i) p ∈ n3pGlobalLaws is E :=
  List.mem_flatMap.2 ⟨i, hi, List.mem_map.2 ⟨p, hp, rfl⟩⟩

/-- The native glue satisfies every translated local law. -/
theorem n3pGlue_globalLaws (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (is : List I) (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (hE : ∀ i, r15DescHolds (A i) (E i)) :
    r15DescHolds (r15DescFamilyGlue A base e) (n3pGlobalLaws is E) := by
  intro q hq x
  obtain ⟨i, _, hq'⟩ := List.mem_flatMap.1 hq
  exact r15DescFamily_equations A base e E hE i q hq' x

/-- The chart-inclusion symbol map between coded signatures. -/
def n3pChartSym {nL : I → Nat} {N : Nat} (cL : ∀ i, n3pCode (Sum O (P i)) (nL i))
    (cG : n3pCode (Sum O (Sigma P)) N) (i : I) (k : Fin (nL i)) : Fin N :=
  cG.enc (r15DescFamilyInc i ((cL i).dec k))

theorem n3pChartSym_map {nL : I → Nat} {N : Nat} (cL : ∀ i, n3pCode (Sum O (P i)) (nL i))
    (cG : n3pCode (Sum O (Sigma P)) N) (i : I) :
    ∀ l : List (Sum O (P i)),
      (l.map (cL i).enc).map (n3pChartSym cL cG i) = (l.map (r15DescFamilyInc i)).map cG.enc
  | [] => rfl
  | s :: l => by
    show n3pChartSym cL cG i ((cL i).enc s) :: (l.map (cL i).enc).map (n3pChartSym cL cG i) =
      cG.enc (r15DescFamilyInc i s) :: (l.map (r15DescFamilyInc i)).map cG.enc
    rw [n3pChartSym_map cL cG i l]
    show cG.enc (r15DescFamilyInc i ((cL i).dec ((cL i).enc s))) ::
        (l.map (r15DescFamilyInc i)).map cG.enc =
      cG.enc (r15DescFamilyInc i s) :: (l.map (r15DescFamilyInc i)).map cG.enc
    rw [(cL i).dec_enc]

/-- Every coded local law maps to a coded global law. -/
theorem n3pChart_contain {nL : I → Nat} {N : Nat} (is : List I) (his : ∀ i, i ∈ is)
    (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (cL : ∀ i, n3pCode (Sum O (P i)) (nL i)) (cG : n3pCode (Sum O (Sigma P)) N) (i : I) :
    ∀ q ∈ (E i).map (r15DescMapEq (cL i).enc),
      r15DescMapEq (n3pChartSym cL cG i) q ∈ (n3pGlobalLaws is E).map (r15DescMapEq cG.enc) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  have h : r15DescMapEq cG.enc (r15DescMapEq (r15DescFamilyInc i) p) ∈
      (n3pGlobalLaws is E).map (r15DescMapEq cG.enc) :=
    List.mem_map.2 ⟨_, n3pGlobalLaws_mem is E (his i) hp, rfl⟩
  have heq : r15DescMapEq (n3pChartSym cL cG i) (r15DescMapEq (cL i).enc p) =
      r15DescMapEq cG.enc (r15DescMapEq (r15DescFamilyInc i) p) := by
    show (((p.1.map (cL i).enc).map (n3pChartSym cL cG i)),
        ((p.2.map (cL i).enc).map (n3pChartSym cL cG i))) =
      (((p.1.map (r15DescFamilyInc i)).map cG.enc), ((p.2.map (r15DescFamilyInc i)).map cG.enc))
    rw [n3pChartSym_map, n3pChartSym_map]
  rw [heq]
  exact h

/-- The actual GAT morphism of the chart inclusion. -/
def n3pChartMorph {nL : I → Nat} {N : Nat}
    (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (cL : ∀ i, n3pCode (Sum O (P i)) (nL i)) (cG : n3pCode (Sum O (Sigma P)) N) (i : I) :
    GmMorph :=
  n3pMorph (n3pChartSym cL cG i) ((E i).map (r15DescMapEq (cL i).enc))

/-- **Chart inclusions are well-formed GAT morphisms** local → global. -/
theorem n3pChartMorph_WF {nL : I → Nat} {N : Nat} (is : List I) (his : ∀ i, i ∈ is)
    (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (cL : ∀ i, n3pCode (Sum O (P i)) (nL i)) (cG : n3pCode (Sum O (Sigma P)) N) (i : I) :
    gmWF (n3pCodedPres (cL i) (E i)) (n3pCodedPres cG (n3pGlobalLaws is E))
      (n3pChartMorph E cL cG i) :=
  n3pMorph_WF _ _ _ (n3pChart_contain is his E cL cG i)

/-- The actual GAT model of the glued algebra. -/
def n3pGlobalModel {N : Nat} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (cG : n3pCode (Sum O (Sigma P)) N)
    (junk : Nat → List (Option (X base)) → Option (X base)) : SetModel (Option (X base)) :=
  n3pCodedModel cG (r15DescFamilyGlue A base e) junk

/-- **The glued GAT model satisfies the complete private presentations.** -/
theorem n3pGlobalModel_isModel {N : Nat} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (cG : n3pCode (Sum O (Sigma P)) N)
    (junk : Nat → List (Option (X base)) → Option (X base))
    (is : List I) (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (hE : ∀ i, r15DescHolds (A i) (E i)) :
    (n3pGlobalModel A base e cG junk).IsModel (n3pCodedPres cG (n3pGlobalLaws is E)) :=
  n3pCodedModel_isModel cG _ junk _ (n3pGlue_globalLaws A base e is E hE)

/-- Restricting the actual glued model along a chart inclusion is a model of
the complete local presentation. -/
theorem n3pPrivate_restrict_model {nL : I → Nat} {N : Nat}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (cL : ∀ i, n3pCode (Sum O (P i)) (nL i)) (cG : n3pCode (Sum O (Sigma P)) N)
    (junk : Nat → List (Option (X base)) → Option (X base))
    (is : List I) (his : ∀ i, i ∈ is) (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (hE : ∀ i, r15DescHolds (A i) (E i)) (i : I) :
    (gmSetModel (n3pChartMorph E cL cG i) (n3pGlobalModel A base e cG junk)).IsModel
      (n3pCodedPres (cL i) (E i)) :=
  n3pMorph_model _ _ _ (n3pChart_contain is his E cL cG i)
    (n3pGlobalModel_isModel A base e cG junk is E hE)

/-- Every judgement derivable from a complete local presentation holds,
translated, in the actual glued model. -/
theorem n3pPrivate_transport {nL : I → Nat} {N : Nat}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (cL : ∀ i, n3pCode (Sum O (P i)) (nL i)) (cG : n3pCode (Sum O (Sigma P)) N)
    (junk : Nat → List (Option (X base)) → Option (X base))
    (is : List I) (his : ∀ i, i ∈ is) (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (hE : ∀ i, r15DescHolds (A i) (E i)) (i : I)
    {J : Judgement} (hJ : gmArgsOK J) (hd : Derivable (n3pCodedPres (cL i) (E i)) J) :
    (n3pGlobalModel A base e cG junk).Holds (gmJ (n3pChartMorph E cL cG i) J) :=
  gmSet_holds_of_derivable (n3pPres_scoped _ _) (n3pPres_scoped _ _)
    (n3pChartMorph_WF is his E cL cG i) (n3pGlobalModel_isModel A base e cG junk is E hE) hJ hd

/-- **Restriction of the glued GAT model recovers each chart**, forward map. -/
theorem n3pPrivate_chart {nL : I → Nat} {N : Nat}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (cL : ∀ i, n3pCode (Sum O (P i)) (nL i)) (cG : n3pCode (Sum O (Sigma P)) N)
    (junkG : Nat → List (Option (X base)) → Option (X base))
    (junk : ∀ i, Nat → List (Option (X i)) → Option (X i)) (i : I) :
    ggSetIsHom (n3pCodedPres (cL i) (E i))
      (gmSetModel (n3pChartMorph E cL cG i) (n3pGlobalModel A base e cG junkG))
      (n3pCodedModel (cL i) (A i) (junk i)) (Option.map (e base i).toFun) := by
  apply n3pHom_crit
  · intro x hx
    have hx' := (n3pMorph_mem (n3pChartSym cL cG i) ((E i).map (r15DescMapEq (cL i).enc))
      (n3pGlobalModel A base e cG junkG) x).1 hx
    obtain ⟨y, rfl⟩ :=
      (n3pToGat_mem (r15DescRestrict cG.dec (r15DescFamilyGlue A base e)) junkG x).1 hx'
    exact ⟨rfl, rfl, (e base i).toFun y, rfl⟩
  · intro o x hx
    have hx' := (n3pMorph_mem (n3pChartSym cL cG i) ((E i).map (r15DescMapEq (cL i).enc))
      (n3pGlobalModel A base e cG junkG) x).1 hx
    obtain ⟨y, rfl⟩ :=
      (n3pToGat_mem (r15DescRestrict cG.dec (r15DescFamilyGlue A base e)) junkG x).1 hx'
    show Option.map (e base i).toFun
        ((gmSetModel (n3pMorph (n3pChartSym cL cG i) ((E i).map (r15DescMapEq (cL i).enc)))
          (n3pToGat (r15DescRestrict cG.dec (r15DescFamilyGlue A base e)) junkG)).op
            (o.val + 1) [some y]) =
      (n3pToGat (r15DescRestrict (cL i).dec (A i)) (junk i)).op (o.val + 1)
        [some ((e base i).toFun y)]
    rw [n3pMorph_square, n3pToGat_op]
    show some ((e base i).toFun ((r15DescFamilyGlue A base e).op
        (cG.dec (cG.enc (r15DescFamilyInc i ((cL i).dec o)))) y)) =
      some ((A i).op ((cL i).dec o) ((e base i).toFun y))
    rw [cG.dec_enc]
    exact congrArg some ((r15DescFamilyChart A base e i).map_op ((cL i).dec o) y)

/-- Inverse map: the local chart model into the restricted glued model. -/
theorem n3pPrivate_chart_inv {nL : I → Nat} {N : Nat}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (cL : ∀ i, n3pCode (Sum O (P i)) (nL i)) (cG : n3pCode (Sum O (Sigma P)) N)
    (junkG : Nat → List (Option (X base)) → Option (X base))
    (junk : ∀ i, Nat → List (Option (X i)) → Option (X i)) (i : I) :
    ggSetIsHom (n3pCodedPres (cL i) (E i)) (n3pCodedModel (cL i) (A i) (junk i))
      (gmSetModel (n3pChartMorph E cL cG i) (n3pGlobalModel A base e cG junkG))
      (Option.map (e base i).invFun) := by
  apply n3pHom_crit
  · intro x hx
    obtain ⟨y, rfl⟩ := (n3pToGat_mem (r15DescRestrict (cL i).dec (A i)) (junk i) x).1 hx
    exact ⟨rfl, rfl, (e base i).invFun y, rfl⟩
  · intro o x hx
    obtain ⟨y, rfl⟩ := (n3pToGat_mem (r15DescRestrict (cL i).dec (A i)) (junk i) x).1 hx
    show Option.map (e base i).invFun
        ((n3pToGat (r15DescRestrict (cL i).dec (A i)) (junk i)).op (o.val + 1) [some y]) =
      (gmSetModel (n3pMorph (n3pChartSym cL cG i) ((E i).map (r15DescMapEq (cL i).enc)))
          (n3pToGat (r15DescRestrict cG.dec (r15DescFamilyGlue A base e)) junkG)).op
            (o.val + 1) [some ((e base i).invFun y)]
    rw [n3pMorph_square, n3pToGat_op]
    show some ((e base i).invFun ((A i).op ((cL i).dec o) y)) =
      some ((r15DescFamilyGlue A base e).op
        (cG.dec (cG.enc (r15DescFamilyInc i ((cL i).dec o)))) ((e base i).invFun y))
    rw [cG.dec_enc]
    exact congrArg some (r15DescIso_inv_op (r15DescFamilyChart A base e i) ((cL i).dec o) y)

theorem n3pOptMap_left_inv {α : Type uX} {β : Type uX} (f : α → β) (g : β → α)
    (h : ∀ x, g (f x) = x) (x : Option α) : Option.map g (Option.map f x) = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (h x)

/-- The two typed chart maps are mutually inverse on all raw elements. -/
theorem n3pPrivate_chart_inverse (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (i : I) :
    (∀ x, Option.map (e base i).invFun (Option.map (e base i).toFun x) = x) ∧
      ∀ y, Option.map (e base i).toFun (Option.map (e base i).invFun y) = y :=
  ⟨n3pOptMap_left_inv _ _ (e base i).left_inv, n3pOptMap_left_inv _ _ (e base i).right_inv⟩

/-! ## Presentation change: migrate then glue versus glue then migrate -/

section translation

variable {O' : Type uO'} {P' : I → Type uP'}

/-- Per-chart translation: common symbols by `g`, private symbols by `h i`,
which may land on common or private symbols. -/
def n3pTr (g : O' → O) (h : ∀ i, P' i → Sum O (P i)) (i : I) : Sum O' (P' i) → Sum O (P i)
  | .inl o => .inl (g o)
  | .inr p => h i p

/-- The induced translation of glued signatures. -/
def n3pTrGlobal (g : O' → O) (h : ∀ i, P' i → Sum O (P i)) :
    Sum O' (Sigma P') → Sum O (Sigma P)
  | .inl o => .inl (g o)
  | .inr ⟨i, p⟩ => r15DescFamilyInc i (h i p)

/-- The migrated charts. -/
def n3pTrCharts (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (g : O' → O)
    (h : ∀ i, P' i → Sum O (P i)) (i : I) : r15DescAlg (Sum O' (P' i)) (X i) :=
  r15DescRestrict (n3pTr g h i) (A i)

/-- The migrated transitions: the same underlying functions. -/
def n3pTrTransition (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (g : O' → O) (h : ∀ i, P' i → Sum O (P i)) (i j : I) :
    r15DescIso (r15DescRestrict Sum.inl (n3pTrCharts A g h i))
      (r15DescRestrict Sum.inl (n3pTrCharts A g h j)) :=
  r15DescIso_restrict g (e i j)

/-- **Migrate-then-glue equals glue-then-migrate**, on the same carrier. The
case of a private symbol translated to a common one uses the overlap iso. -/
theorem n3pTr_square (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (g : O' → O) (h : ∀ i, P' i → Sum O (P i)) :
    r15DescFamilyGlue (n3pTrCharts A g h) base (n3pTrTransition A e g h) =
      r15DescRestrict (n3pTrGlobal g h) (r15DescFamilyGlue A base e) := by
  apply congrArg r15DescAlg.mk
  funext o x
  cases o with
  | inl o => rfl
  | inr p =>
    obtain ⟨i, p⟩ := p
    show (e base i).invFun ((A i).op (h i p) ((e base i).toFun x)) =
      (r15DescFamilyGlue A base e).op (r15DescFamilyInc i (h i p)) x
    cases h i p with
    | inl o =>
      exact (r15DescIso_inv_op (e base i) o ((e base i).toFun x)).trans
        (congrArg ((A base).op (.inl o)) ((e base i).left_inv x))
    | inr q => rfl

/-- Symbol map of the global translation between coded glued signatures. -/
def n3pTrSym {N N' : Nat} (cG : n3pCode (Sum O (Sigma P)) N)
    (cG' : n3pCode (Sum O' (Sigma P')) N') (g : O' → O) (h : ∀ i, P' i → Sum O (P i))
    (k : Fin N') : Fin N :=
  cG.enc (n3pTrGlobal g h (cG'.dec k))

/-- **The square through actual GAT migration.** Migrating the glued GAT
model along the global translation is typed-isomorphic, by the identity on
typed elements, to the GAT model of the glue of the migrated charts. The
source law list `GL'` is arbitrary here; validity needs `n3pTr_contain`. -/
theorem n3pTr_gat_square {N N' : Nat} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i)) (r15DescRestrict Sum.inl (A j)))
    (g : O' → O) (h : ∀ i, P' i → Sum O (P i))
    (cG : n3pCode (Sum O (Sigma P)) N) (cG' : n3pCode (Sum O' (Sigma P')) N')
    (GL' : List (List (Sum O' (Sigma P')) × List (Sum O' (Sigma P'))))
    (junkG junkG' : Nat → List (Option (X base)) → Option (X base)) :
    ggSetIsHom (n3pCodedPres cG' GL')
        (gmSetModel (n3pMorph (n3pTrSym cG cG' g h) (GL'.map (r15DescMapEq cG'.enc)))
          (n3pGlobalModel A base e cG junkG))
        (n3pGlobalModel (n3pTrCharts A g h) base (n3pTrTransition A e g h) cG' junkG') id ∧
      ggSetIsHom (n3pCodedPres cG' GL')
        (n3pGlobalModel (n3pTrCharts A g h) base (n3pTrTransition A e g h) cG' junkG')
        (gmSetModel (n3pMorph (n3pTrSym cG cG' g h) (GL'.map (r15DescMapEq cG'.enc)))
          (n3pGlobalModel A base e cG junkG)) id := by
  have halg : r15DescRestrict (n3pTrSym cG cG' g h)
      (r15DescRestrict cG.dec (r15DescFamilyGlue A base e)) =
      r15DescRestrict cG'.dec
        (r15DescFamilyGlue (n3pTrCharts A g h) base (n3pTrTransition A e g h)) := by
    rw [n3pTr_square]
    apply congrArg r15DescAlg.mk
    funext k x
    show (r15DescFamilyGlue A base e).op (cG.dec (cG.enc (n3pTrGlobal g h (cG'.dec k)))) x =
      (r15DescFamilyGlue A base e).op (n3pTrGlobal g h (cG'.dec k)) x
    rw [cG.dec_enc]
  have H := n3pMorph_hom_restrict (n3pTrSym cG cG' g h) (GL'.map (r15DescMapEq cG'.enc))
    (r15DescRestrict cG.dec (r15DescFamilyGlue A base e)) junkG junkG'
  rw [halg] at H
  exact H

theorem n3pTr_inc_map (g : O' → O) (h : ∀ i, P' i → Sum O (P i)) (i : I) :
    ∀ l : List (Sum O' (P' i)),
      (l.map (r15DescFamilyInc (P := P') i)).map (n3pTrGlobal g h) =
        (l.map (n3pTr g h i)).map (r15DescFamilyInc i)
  | [] => rfl
  | .inl o :: l => by
    show Sum.inl (g o) :: _ = Sum.inl (g o) :: _
    rw [n3pTr_inc_map g h i l]
  | .inr p :: l => by
    show r15DescFamilyInc i (h i p) :: _ = r15DescFamilyInc i (h i p) :: _
    rw [n3pTr_inc_map g h i l]

theorem n3pTrSym_map {N N' : Nat} (cG : n3pCode (Sum O (Sigma P)) N)
    (cG' : n3pCode (Sum O' (Sigma P')) N') (g : O' → O) (h : ∀ i, P' i → Sum O (P i)) :
    ∀ l : List (Sum O' (Sigma P')),
      (l.map cG'.enc).map (n3pTrSym cG cG' g h) = (l.map (n3pTrGlobal g h)).map cG.enc
  | [] => rfl
  | s :: l => by
    show cG.enc (n3pTrGlobal g h (cG'.dec (cG'.enc s))) ::
        (l.map cG'.enc).map (n3pTrSym cG cG' g h) =
      cG.enc (n3pTrGlobal g h s) :: (l.map (n3pTrGlobal g h)).map cG.enc
    rw [cG'.dec_enc, n3pTrSym_map cG cG' g h l]

/-- **Containment for the global translation**, from per-chart containment
of the new local laws in the old ones. With `n3pMorph_WF` this makes the
global translation an actual well-formed GAT morphism. -/
theorem n3pTr_contain {N N' : Nat} (is : List I)
    (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (E' : ∀ i, List (List (Sum O' (P' i)) × List (Sum O' (P' i))))
    (g : O' → O) (h : ∀ i, P' i → Sum O (P i))
    (hE' : ∀ i, ∀ p ∈ E' i, r15DescMapEq (n3pTr g h i) p ∈ E i)
    (cG : n3pCode (Sum O (Sigma P)) N) (cG' : n3pCode (Sum O' (Sigma P')) N') :
    ∀ q ∈ (n3pGlobalLaws is E').map (r15DescMapEq cG'.enc),
      r15DescMapEq (n3pTrSym cG cG' g h) q ∈ (n3pGlobalLaws is E).map (r15DescMapEq cG.enc) := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
  have hmem : r15DescMapEq cG.enc (r15DescMapEq (r15DescFamilyInc i)
      (r15DescMapEq (n3pTr g h i) p)) ∈ (n3pGlobalLaws is E).map (r15DescMapEq cG.enc) :=
    List.mem_map.2 ⟨_, n3pGlobalLaws_mem is E hi (hE' i p hp), rfl⟩
  have heq : r15DescMapEq (n3pTrSym cG cG' g h)
      (r15DescMapEq cG'.enc (r15DescMapEq (r15DescFamilyInc i) p)) =
      r15DescMapEq cG.enc (r15DescMapEq (r15DescFamilyInc i) (r15DescMapEq (n3pTr g h i) p)) := by
    show ((((p.1.map (r15DescFamilyInc i)).map cG'.enc).map (n3pTrSym cG cG' g h)),
        (((p.2.map (r15DescFamilyInc i)).map cG'.enc).map (n3pTrSym cG cG' g h))) =
      ((((p.1.map (n3pTr g h i)).map (r15DescFamilyInc i)).map cG.enc),
        (((p.2.map (n3pTr g h i)).map (r15DescFamilyInc i)).map cG.enc))
    rw [n3pTrSym_map, n3pTrSym_map, n3pTr_inc_map, n3pTr_inc_map]
  rw [heq]
  exact hmem

end translation

end family

/-! ## Reflection and its failure -/

/-- Overlap isomorphisms reflect along a surjective symbol map. -/
def n3pReflectIso {Q : Type uO} {Q' : Type uO'} {X : Type uX} {Y : Type uP}
    {A : r15DescAlg Q X} {B : r15DescAlg Q Y} (g : Q' → Q) (hg : ∀ q, ∃ q', g q' = q)
    (e : r15DescIso (r15DescRestrict g A) (r15DescRestrict g B)) : r15DescIso A B where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_op := by
    intro q x
    obtain ⟨q', rfl⟩ := hg q
    exact e.map_op q' x

def n3pNotAlg : r15DescAlg Unit Bool := ⟨fun _ => Bool.not⟩
def n3pIdAlg : r15DescAlg Unit Bool := ⟨fun _ => id⟩

/-- Negation and identity overlaps admit no isomorphism. -/
theorem n3pNotId_noIso (e : r15DescIso n3pNotAlg n3pIdAlg) : False := by
  have h := r15DescIso_injective e (e.map_op () false)
  exact absurd h (by decide)

/-- After forgetting the shared symbol they become isomorphic: a forgetful
map preserves but does not reflect overlap compatibility. -/
def n3pForgetIso :
    r15DescIso (r15DescRestrict (Empty.elim : Empty → Unit) n3pNotAlg)
      (r15DescRestrict (Empty.elim : Empty → Unit) n3pIdAlg) where
  toFun := id
  invFun := id
  map_op := fun q _ => q.elim
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-! ## Concrete coded three-chart family with private laws -/

def n3pLCode : n3pCode (Sum Unit Unit) 2 where
  enc
    | .inl _ => 0
    | .inr _ => 1
  dec k := if k.val = 0 then .inl () else .inr ()
  dec_enc := by intro s; cases s <;> rfl
  enc_dec := by
    intro k
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨n + 2, h⟩ => exact absurd h (by omega)

def n3pGDec (k : Fin 4) : Sum Unit (Sigma (fun _ : Fin 3 => Unit)) :=
  match k with
  | ⟨0, _⟩ => .inl ()
  | ⟨1, _⟩ => .inr ⟨0, ()⟩
  | ⟨2, _⟩ => .inr ⟨1, ()⟩
  | _ => .inr ⟨2, ()⟩

def n3pGCode : n3pCode (Sum Unit (Sigma (fun _ : Fin 3 => Unit))) 4 where
  enc
    | .inl _ => 0
    | .inr ⟨i, _⟩ => i.succ
  dec := n3pGDec
  dec_enc := by
    intro s
    rcases s with u | ⟨i, u⟩
    · rfl
    · match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨n + 3, h⟩ => exact absurd h (by omega)
  enc_dec := by
    intro k
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨n + 4, h⟩ => exact absurd h (by omega)

/-- Complete local laws: a common law and a private law (the private
operation is invariant under negation). -/
def n3pPLaws : List (List (Sum Unit Unit) × List (Sum Unit Unit)) :=
  [([.inl (), .inl ()], []), ([.inr (), .inl ()], [.inr ()])]

theorem n3pPatch_laws (i : Fin 3) : r15DescHolds (r15DescPatch i) n3pPLaws := by
  intro q hq x
  simp only [n3pPLaws, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> cases x <;> rfl

/-- Explicit complete enumeration of the three charts. -/
def n3pIs : List (Fin 3) := [0, 1, 2]

theorem n3pIs_complete (i : Fin 3) : i ∈ n3pIs := by
  match i with
  | ⟨0, _⟩ => exact List.Mem.head _
  | ⟨1, _⟩ => exact List.Mem.tail _ (List.Mem.head _)
  | ⟨2, _⟩ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | ⟨n + 3, h⟩ => exact absurd h (by omega)

def n3pExGlobal : SetModel (Option Bool) :=
  n3pGlobalModel r15DescPatch 0 r15DescGoodTransition n3pGCode (fun _ _ => none)

def n3pExLocal (i : Fin 3) : SetModel (Option Bool) :=
  n3pCodedModel n3pLCode (r15DescPatch i) (fun _ _ => if i = 2 then some true else none)

theorem n3pEx_global_model :
    n3pExGlobal.IsModel
      (n3pCodedPres n3pGCode (n3pGlobalLaws n3pIs (fun _ => n3pPLaws))) :=
  n3pGlobalModel_isModel r15DescPatch 0 r15DescGoodTransition n3pGCode _ n3pIs
    (fun _ => n3pPLaws) n3pPatch_laws

theorem n3pEx_chart_WF (i : Fin 3) :
    gmWF (n3pCodedPres n3pLCode n3pPLaws)
      (n3pCodedPres n3pGCode (n3pGlobalLaws n3pIs (fun _ => n3pPLaws)))
      (n3pChartMorph (fun _ => n3pPLaws) (fun _ => n3pLCode) n3pGCode i) :=
  n3pChartMorph_WF n3pIs n3pIs_complete (fun _ => n3pPLaws)
    (fun _ => n3pLCode) n3pGCode i

theorem n3pEx_chart (i : Fin 3) :
    ggSetIsHom (n3pCodedPres n3pLCode n3pPLaws)
        (gmSetModel (n3pChartMorph (fun _ => n3pPLaws) (fun _ => n3pLCode) n3pGCode i)
          n3pExGlobal) (n3pExLocal i) (Option.map (r15DescGoodTransition 0 i).toFun) ∧
      ggSetIsHom (n3pCodedPres n3pLCode n3pPLaws) (n3pExLocal i)
        (gmSetModel (n3pChartMorph (fun _ => n3pPLaws) (fun _ => n3pLCode) n3pGCode i)
          n3pExGlobal) (Option.map (r15DescGoodTransition 0 i).invFun) :=
  ⟨n3pPrivate_chart r15DescPatch 0 r15DescGoodTransition (fun _ => n3pPLaws)
      (fun _ => n3pLCode) n3pGCode (fun _ _ => none)
      (fun i => fun _ _ => if i = 2 then some true else none) i,
    n3pPrivate_chart_inv r15DescPatch 0 r15DescGoodTransition (fun _ => n3pPLaws)
      (fun _ => n3pLCode) n3pGCode (fun _ _ => none)
      (fun i => fun _ _ => if i = 2 then some true else none) i⟩

/-- Actual values: chart 1's private constant `true` becomes `false` in the
glued coordinates (operation position 3), and chart 1's own model returns
`true` (local position 2). The chart map `0 → 1` is negation. -/
theorem n3pEx_values :
    n3pExGlobal.op 3 [some true] = some false ∧ (n3pExLocal 1).op 2 [some false] = some true ∧
      Option.map (r15DescGoodTransition 0 1).toFun (some false) = some true :=
  ⟨rfl, rfl, rfl⟩

/-- Six translated local laws, two of them private, are in the global
presentation. -/
theorem n3pEx_global_law_count :
    (n3pGlobalLaws n3pIs (fun _ => n3pPLaws)).length = 6 := by decide

/-! ## A private law invisible to the common-only projection -/

/-- Same shared operation as patch 1, but the private operation is the
identity instead of a constant. -/
def n3pPatchId : r15DescAlg (Sum Unit Unit) Bool where
  op
    | .inl _ => Bool.not
    | .inr _ => id

/-- The common-only projection cannot see the change. -/
theorem n3pPrivateLaw_sameCommon :
    r15DescRestrict Sum.inl n3pPatchId = r15DescRestrict Sum.inl (r15DescPatch 1) := rfl

theorem n3pPrivateLaw_selectSame (c : Fin 3 → Unit) :
    r15DescRestrict (fun o => Sum.inl (c o)) n3pPatchId =
      r15DescRestrict (fun o => Sum.inl (c o)) (r15DescPatch 1) := rfl

/-- The complete local presentation does: the private law fails. -/
theorem n3pPrivateLaw_fails : ¬ r15DescHolds n3pPatchId n3pPLaws := by
  intro h
  have hx := h ([.inr (), .inl ()], [.inr ()]) (List.Mem.tail _ (List.Mem.head _)) false
  exact absurd hx (by decide)

theorem n3pPrivateLaw_gat (junk : Nat → List (Option Bool) → Option Bool) :
    (n3pCodedModel n3pLCode (r15DescPatch 1) junk).IsModel (n3pCodedPres n3pLCode n3pPLaws) ∧
      ¬ (n3pCodedModel n3pLCode n3pPatchId junk).IsModel (n3pCodedPres n3pLCode n3pPLaws) :=
  ⟨n3pCodedModel_isModel _ _ _ _ (n3pPatch_laws 1),
    fun h => n3pPrivateLaw_fails ((n3pCodedModel_iff _ _ _ _).1 h)⟩

end TreeCalculus.Gat

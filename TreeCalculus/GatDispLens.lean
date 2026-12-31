/-
# disp's `lens_then` over trees, against round 10's composite

disp (read at commit `fe53c8a`) defines lenses between claims in
`lib/claim.disp`:

* `lib/claim.disp:19`: `record lens :: {fwd : W -> V, back : W -> D -> C} -> Lens`.
  By the `record` sugar (`SYNTAX.typ:150`) the constructor is
  `lens := {fwd, back} => pair(fwd, back)`, so a lens is the tree `△ fwd back`
  (`pair` is `t(a, b)`, `lib/prelude.disp:103`), and `l.fwd`, `l.back` are its
  two projections. The backward map is **curried**: `back` takes the witness, and
  the result takes the challenge (`l.back(w, d)` applies `w` then `d`,
  `SYNTAX.typ:267`).
* `lib/claim.disp:23`:
  `lens_then :: {l : Lens, m : Lens} -> Lens :=> lens({w} => m.fwd(l.fwd(w)), {w, e} => l.back(w, m.back(l.fwd(w), e)))`.

Round 10 (`GatGradedNbhdDial`) models a lens as a pair of trees `⟨fw, bw⟩`
whose backward tree takes the **pair** `△ u y`, and composes by
`gnsLensComp M L` with backward map `(u, z) ↦ L.bw (u, M.bw (L.fw u, z))`.
So the two definitions agree in what they compute and differ in one
encoding convention: disp's backward map is curried, round 10's is paired.

**Scope: everything here is in the strict model.** Evaluation is this
repository's `Tree.Eval` (costs `Tree.EvalC`), which runs both branches of
every S step. disp's evaluator discards the second branch when the first
gives a K-closure (`src/core/tree.ts:582`; `Tree.EvalD` in
`TreeCalculus/Eager.lean`), so for partial lenses disp's evaluator and this
model differ. `GatDispLensLazy` makes this precise: under `EvalD` the
agreement below holds for total lenses (`gldThen_agreesD`) and fails for
partial ones (`gldThen_agreesD_fails`).

This module models disp's lens as a pair of trees `⟨fw, bk⟩` with a curried
backward tree (`GldLens`), two-argument application as two applications
(`GldApp2`), and disp's composite as a tree (`gldThen`). The composite's
forward tree is round 10's, `B (m.fwd) (l.fwd)`, the very same tree. Its
backward tree, on `w`, builds the closure `B (l.back w) (m.back (l.fwd w))`,
which on `e` runs `l.back w (m.back (l.fwd w) e)`: under strict evaluation,
exactly what disp's line 23 states (`gldThen_bk_iff`).

**Agreement (strict model).** Uncurrying (`gldUncurry`, `△ w e ↦ bk w e`) and currying
(`gldCurry`, `w ↦ e ↦ bw (△ w e)`) are trees and inverse up to behaviour
(`gldToGns_ofGns`, `gldOfGns_toGns`). Under uncurrying, disp's composite is
round 10's composite (`gldThen_agrees`):

  `(gldToGns (gldThen L M)).Beh (gnsLensComp (gldToGns M) (gldToGns L))`,

with the forward trees literally equal. Behavioural equality of disp lenses
(same forward results, same two-argument backward results) is round 10's
behavioural equality of their uncurried forms (`gldBeh_iff`). So round 10's
laws transfer: congruence, associativity, `id` then `L` is `L`, and `L` then
`id` is `L` when `L`'s forward tree answers everywhere (`gldThen_congr`,
`gldThen_assoc`, `gldThen_idR`, `gldThen_idL`; `lib/claim.disp` defines no
identity lens, ours is `lens({w} => w, {_w, e} => e)` as `⟨I, K I⟩`, the
shape of `lazy_into_pure` in `lib/theories/classical.test.disp:82`). Valid
lenses compose (`gldThen_valid`), where validity is round 10's de Paiva
condition read through uncurrying; disp's own law `lens_holds` is compared
with it in `GatDispLensHolds`.

**Costs** (in `EvalC`'s unit, every rule counted, as in round 10). The
composite's forward run costs `a₁ + a₂ + 2`, as in round 10. Its backward run
on `(w, e)`, counting both applications, costs exactly

  `a₁ + b₁ + b₂ + 15`  (`gldThen_bk_run`),

where `a₁` is the cost of `l.fwd w`, `b₂` of the two applications of
`m.back`, `b₁` of those of `l.back`. Round 10's paired composite has the
same shape, `a₁ + b₁ + b₂ + 24 + I(z)` with `I(z) ≤ 3`, but there `b₁`, `b₂`
are costs of paired backward trees, so the two constants are not a
like-for-like comparison of the same lenses. So a lens within `(a₁, b₁)`
then one within `(a₂, b₂)` is within `(a₁ + a₂ + 2, a₁ + b₁ + b₂ + 15)`
(`gldThen_within`): as in round 10, the backward bound pays for the forward
run of `l` again, because disp's line 23 recomputes `l.fwd(w)`.

* `GldApp2`, `GldApp2C`, `gldApp2_det`, `GldLens`, `GldLens.tree`
* `gldUncurry`, **`gldUncurry_iff`**, `gldCurry`, **`gldCurry_iff`**, `gldToGns`, `gldOfGns`
* **`gldThen`**, `gldThen_fw_eq`, **`gldThen_bk_iff`**  `GldApp2 (gldThen L M).bk w e x ↔
  ∃ v x2, Eval L.fw w v ∧ GldApp2 M.bk v e x2 ∧ GldApp2 L.bk w x2 x`
* **`gldThen_bk_run`**  `EvalC L.fw w v a₁ → GldApp2C M.bk v e x2 b₂ → GldApp2C L.bk w x2 x b₁ →
  GldApp2C (gldThen L M).bk w e x (a₁ + b₁ + b₂ + 15)`
* `GldLens.Beh`, **`gldBeh_iff`**, `gldToGns_ofGns`, `gldOfGns_toGns`
* **`gldThen_agrees`**, `gldOfGns_comp`
* `gldId`, **`gldThen_congr`**, **`gldThen_assoc`**, **`gldThen_idR`**, **`gldThen_idL`**,
  `gldValid_beh`, **`gldThen_valid`**
* `GldLens.Within`, `gldId_within`, **`gldThen_within`**

Not proved here. disp's `lens_then` is a disp program that disp's compiler
turns into some tree; we do not reproduce that tree, only a tree with the
behaviour its source states, so agreement is behavioural, not identity of
trees. Evaluation is this repository's strict `Tree.Eval`. disp's evaluator
discards the argument of a K-closure (`EvalD` in `TreeCalculus/Eager.lean`);
every `Eval` run is an `EvalD` run with the same result (`Eval.evalD`), so
every run built here is also a run of disp's evaluator, but `EvalD` answers
more often, and for partial lenses the agreement theorem is false under
`EvalD` (`GatDispLensLazy.gldThen_agreesD_fails`); the laws are transferred
here for the strict model only, and under `EvalD` only the agreement for
total lenses is proved (`gldThen_agreesD`). Costs are counted with `EvalC` (every rule), not with disp's step
count (`EvalDisp` in `TreeCalculus/Disp.lean`), and the constant 15 belongs
to these particular trees. The laws hold up to behavioural equality, not at
the level of costs.
-/
import TreeCalculus.GatGradedNbhdDial

namespace TreeCalculus
namespace Gat

/-! ## Two-argument application -/

/-- disp's curried call `f(a, b)`: `f a` answers some `g`, and `g b` answers `r`. -/
def GldApp2 (f a b r : Tree) : Prop := ∃ g, Tree.Eval f a g ∧ Tree.Eval g b r

/-- The same with the total number of rule applications of both calls. -/
def GldApp2C (f a b r : Tree) (n : Nat) : Prop :=
  ∃ g n1 n2, Tree.EvalC f a g n1 ∧ Tree.EvalC g b r n2 ∧ n = n1 + n2

theorem gldApp2_det {f a b r r' : Tree} (h : GldApp2 f a b r) (h' : GldApp2 f a b r') :
    r = r' := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h1', h2'⟩ := h'
  rw [Tree.Eval.det h1' h1] at h2'
  exact Tree.Eval.det h2 h2'

theorem GldApp2C.app2 {f a b r : Tree} {n : Nat} (h : GldApp2C f a b r n) : GldApp2 f a b r := by
  obtain ⟨g, n1, n2, h1, h2, -⟩ := h
  exact ⟨g, h1.eval, h2.eval⟩

theorem GldApp2.cost {f a b r : Tree} (h : GldApp2 f a b r) : ∃ n, GldApp2C f a b r n := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨n1, e1⟩ := h1.cost
  obtain ⟨n2, e2⟩ := h2.cost
  exact ⟨n1 + n2, g, n1, n2, e1, e2, rfl⟩

/-! ## disp's lenses -/

/-- **disp's lens** (`lib/claim.disp:19`): a forward tree and a curried
backward tree. -/
structure GldLens where
  fw : Tree
  bk : Tree

/-- The tree disp stores: `lens(fwd, back) = pair(fwd, back) = △ fwd back`. -/
def GldLens.tree (D : GldLens) : Tree := .fork D.fw D.bk

/-! ## Currying and uncurrying -/

/-- **Uncurry**: `△ w e ↦ bk w e`, the tree `S (B bk fst) snd`. -/
def gldUncurry (bk : Tree) : Tree := gnsS (gnsB bk gnsFstT) gnsSndT

theorem gldUncurry_run {bk w e g x : Tree} {n1 n2 : Nat} (h1 : Tree.EvalC bk w g n1)
    (h2 : Tree.EvalC g e x n2) :
    Tree.EvalC (gldUncurry bk) (.fork w e) x (n1 + n2 + gnsIdC e + 8) :=
  (Tree.EvalC.s (gnsB_run (gnsFstT_run w e) h1) (gnsSndT_run w e) h2).cast (by omega)

theorem gldUncurry_iff {bk w e x : Tree} :
    Tree.Eval (gldUncurry bk) (.fork w e) x ↔ GldApp2 bk w e x := by
  constructor
  · intro h
    have h' : Tree.Eval (.fork (.stem (gnsB bk gnsFstT)) gnsSndT) (.fork w e) x := h
    cases h' with
    | s h1 h2 h3 =>
      obtain ⟨y, hy, hg⟩ := gnsB_inv h1
      rw [Tree.Eval.det hy (gnsFstT_run w e).eval] at hg
      rw [Tree.Eval.det h2 (gnsSndT_run w e).eval] at h3
      exact ⟨_, hg, h3⟩
  · rintro ⟨g, h1, h2⟩
    obtain ⟨n1, e1⟩ := h1.cost
    obtain ⟨n2, e2⟩ := h2.cost
    exact (gldUncurry_run e1 e2).eval

/-- **Curry**: `w ↦ (e ↦ bw (△ w e))`, the tree `B (stem (stem (K bw))) leaf`.
On `w` it answers the closure `B bw (stem w)` in four steps. -/
def gldCurry (bw : Tree) : Tree := gnsB (.stem (.stem (gnsK bw))) .leaf

theorem gldCurry_run1 (bw w : Tree) : Tree.EvalC (gldCurry bw) w (gnsB bw (.stem w)) 4 :=
  (gnsB_run (Tree.EvalC.leaf w) (Tree.EvalC.stem (.stem (gnsK bw)) (.stem w))).cast (by omega)

theorem gldCurry_run {bw w e x : Tree} {n : Nat} (h : Tree.EvalC bw (.fork w e) x n) :
    GldApp2C (gldCurry bw) w e x (n + 7) :=
  ⟨_, 4, n + 3, gldCurry_run1 bw w, (gnsB_run (Tree.EvalC.stem w e) h).cast (by omega),
    by omega⟩

theorem gldCurry_iff {bw w e x : Tree} :
    GldApp2 (gldCurry bw) w e x ↔ Tree.Eval bw (.fork w e) x := by
  constructor
  · rintro ⟨g, h1, h2⟩
    rw [Tree.Eval.det h1 (gldCurry_run1 bw w).eval] at h2
    obtain ⟨y, hy, hx⟩ := gnsB_inv h2
    cases hy
    exact hx
  · intro h
    obtain ⟨n, e⟩ := h.cost
    exact (gldCurry_run e).app2

/-- A disp lens read as a round-10 lens: uncurry the backward tree. -/
def gldToGns (D : GldLens) : GnsLens := ⟨D.fw, gldUncurry D.bk⟩

/-- A round-10 lens read as a disp lens: curry the backward tree. -/
def gldOfGns (L : GnsLens) : GldLens := ⟨L.fw, gldCurry L.bw⟩

/-! ## disp's composite as a tree -/

/-- The composite's backward tree: on `w` it builds the closure
`B (L.bk w) (M.bk (L.fw w))`, as `△ (stem (K (L.bk w))) (M.bk (L.fw w))`. -/
def gldThenBk (L M : GldLens) : Tree :=
  gnsPairT (gnsB .leaf (gnsB (.stem .leaf) L.bk)) (gnsB M.bk L.fw)

/-- **disp's `lens_then(L, M)`** (`lib/claim.disp:23`): forward `M.fw ∘ L.fw`,
backward `(w, e) ↦ L.bk w (M.bk (L.fw w) e)`. -/
def gldThen (L M : GldLens) : GldLens := ⟨gnsB M.fw L.fw, gldThenBk L M⟩

/-- The forward tree is round 10's, literally. -/
theorem gldThen_fw_eq (L M : GldLens) :
    (gldToGns (gldThen L M)).fw = (gnsLensComp (gldToGns M) (gldToGns L)).fw := rfl

theorem gldThen_fw_run {L M : GldLens} {u v w : Tree} {a1 a2 : Nat}
    (h1 : Tree.EvalC L.fw u v a1) (h2 : Tree.EvalC M.fw v w a2) :
    Tree.EvalC (gldThen L M).fw u w (a1 + a2 + 2) :=
  gnsB_run h1 h2

theorem gldThen_fw_iff {L M : GldLens} {u w : Tree} :
    Tree.Eval (gldThen L M).fw u w ↔ ∃ v, Tree.Eval L.fw u v ∧ Tree.Eval M.fw v w := by
  constructor
  · intro h
    exact gnsB_inv h
  · rintro ⟨v, h1, h2⟩
    obtain ⟨a1, e1⟩ := h1.cost
    obtain ⟨a2, e2⟩ := h2.cost
    exact (gldThen_fw_run e1 e2).eval

theorem gldThenBk_run1 {L M : GldLens} {w bw v cv : Tree} {p1 a1 q1 : Nat}
    (hb : Tree.EvalC L.bk w bw p1) (hf : Tree.EvalC L.fw w v a1)
    (hc : Tree.EvalC M.bk v cv q1) :
    Tree.EvalC (gldThenBk L M) w (gnsB bw cv) (p1 + a1 + q1 + 13) :=
  (gnsPairT_run (gnsB_run (gnsB_run hb (Tree.EvalC.stem .leaf bw)) (Tree.EvalC.leaf _))
    (gnsB_run hf hc)).cast (by omega)

/-- **The composite's backward run, with its exact cost.** -/
theorem gldThen_bk_run {L M : GldLens} {w e v x2 x : Tree} {a1 b1 b2 : Nat}
    (hf : Tree.EvalC L.fw w v a1) (hm : GldApp2C M.bk v e x2 b2)
    (hl : GldApp2C L.bk w x2 x b1) :
    GldApp2C (gldThen L M).bk w e x (a1 + b1 + b2 + 15) := by
  obtain ⟨cv, q1, q2, hc1, hc2, rfl⟩ := hm
  obtain ⟨bw, p1, p2, hb1, hb2, rfl⟩ := hl
  exact ⟨_, _, _, gldThenBk_run1 hb1 hf hc1, gnsB_run hc2 hb2, by omega⟩

/-- **The composite's backward tree computes `L.bk w (M.bk (L.fw w) e)`, and
nothing else** (disp's line 23). -/
theorem gldThen_bk_iff {L M : GldLens} {w e x : Tree} :
    GldApp2 (gldThen L M).bk w e x ↔
      ∃ v x2, Tree.Eval L.fw w v ∧ GldApp2 M.bk v e x2 ∧ GldApp2 L.bk w x2 x := by
  constructor
  · rintro ⟨g, hg, hx⟩
    have hg' : Tree.Eval (gnsPairT (gnsB .leaf (gnsB (.stem .leaf) L.bk)) (gnsB M.bk L.fw)) w g :=
      hg
    obtain ⟨ra, rb, hP, hQ, rfl⟩ := gnsPairT_inv hg'
    obtain ⟨y, hy, hl⟩ := gnsB_inv hP
    cases hl
    obtain ⟨bw, hbw, hk⟩ := gnsB_inv hy
    cases hk
    obtain ⟨v, hv, hcv⟩ := gnsB_inv hQ
    have hx' : Tree.Eval (gnsB bw rb) e x := hx
    obtain ⟨x2, hx2, hfin⟩ := gnsB_inv hx'
    exact ⟨v, x2, hv, ⟨rb, hcv, hx2⟩, ⟨bw, hbw, hfin⟩⟩
  · rintro ⟨v, x2, hv, hm, hl⟩
    obtain ⟨a1, e1⟩ := hv.cost
    obtain ⟨b2, e2⟩ := hm.cost
    obtain ⟨b1, e3⟩ := hl.cost
    exact (gldThen_bk_run e1 e2 e3).app2

/-! ## Agreement with round 10 -/

/-- **Behavioural equality of disp lenses**: same forward results, same
two-argument backward results. -/
def GldLens.Beh (D E : GldLens) : Prop :=
  (∀ u v, Tree.Eval D.fw u v ↔ Tree.Eval E.fw u v) ∧
    (∀ w e x, GldApp2 D.bk w e x ↔ GldApp2 E.bk w e x)

/-- **Behavioural equality is round 10's, through uncurrying.** -/
theorem gldBeh_iff {D E : GldLens} : D.Beh E ↔ (gldToGns D).Beh (gldToGns E) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u y x => gldUncurry_iff.trans ((h2 u y x).trans gldUncurry_iff.symm)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun w e x => gldUncurry_iff.symm.trans ((h2 w e x).trans gldUncurry_iff)⟩

theorem gldBeh_refl (D : GldLens) : D.Beh D :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-- Uncurrying a curried round-10 lens gives it back, up to behaviour. -/
theorem gldToGns_ofGns (L : GnsLens) : (gldToGns (gldOfGns L)).Beh L :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ => gldUncurry_iff.trans gldCurry_iff⟩

/-- Currying an uncurried disp lens gives it back, up to behaviour. -/
theorem gldOfGns_toGns (D : GldLens) : (gldOfGns (gldToGns D)).Beh D :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ => gldCurry_iff.trans gldUncurry_iff⟩

/-- **disp's `lens_then` is round 10's composite**, through uncurrying, under
strict evaluation (`Tree.Eval`). Under disp's K-discarding evaluator this holds
for total lenses (`gldThen_agreesD`) and fails for partial ones
(`gldThen_agreesD_fails`). -/
theorem gldThen_agrees (L M : GldLens) :
    (gldToGns (gldThen L M)).Beh (gnsLensComp (gldToGns M) (gldToGns L)) := by
  refine ⟨fun _ _ => Iff.rfl, fun u z x => ?_⟩
  have e : Tree.Eval (gnsLensComp (gldToGns M) (gldToGns L)).bw (.fork u z) x ↔ _ :=
    gnsComp_bw_iff
  refine (gldUncurry_iff.trans gldThen_bk_iff).trans (Iff.trans ?_ e.symm)
  constructor
  · rintro ⟨v, x2, h1, h2, h3⟩
    exact ⟨v, x2, h1, gldUncurry_iff.2 h2, gldUncurry_iff.2 h3⟩
  · rintro ⟨v, x2, h1, h2, h3⟩
    exact ⟨v, x2, h1, gldUncurry_iff.1 h2, gldUncurry_iff.1 h3⟩

/-- Composition commutes with currying round-10 lenses. -/
theorem gldOfGns_comp (L M : GnsLens) :
    (gldThen (gldOfGns L) (gldOfGns M)).Beh (gldOfGns (gnsLensComp M L)) := by
  refine gldBeh_iff.2 (gnsBeh_trans (gldThen_agrees _ _) ?_)
  exact gnsBeh_trans (gnsComp_congr (gldToGns_ofGns L) (gldToGns_ofGns M))
    (gnsBeh_symm (gldToGns_ofGns _))

/-! ## The category laws transfer -/

/-- The identity lens `lens({w} => w, {_w, e} => e)`: `⟨I, K I⟩`. -/
def gldId : GldLens := ⟨gnsI, gnsK gnsI⟩

theorem gldId_bk_iff {w e x : Tree} : GldApp2 gldId.bk w e x ↔ x = e := by
  constructor
  · rintro ⟨g, h1, h2⟩
    rw [Tree.Eval.det h1 (Tree.Eval.k gnsI w)] at h2
    exact Tree.Eval.det h2 (gnsI_run e).eval
  · rintro rfl
    exact ⟨gnsI, Tree.Eval.k gnsI w, (gnsI_run x).eval⟩

theorem gldId_toGns : (gldToGns gldId).Beh gnsLensId := by
  refine ⟨fun _ _ => Iff.rfl, fun u y x => ?_⟩
  refine (gldUncurry_iff.trans gldId_bk_iff).trans ?_
  constructor
  · rintro rfl
    exact (gnsSndT_run u x).eval
  · intro h
    exact Tree.Eval.det h (gnsSndT_run u y).eval

/-- **Composition respects behavioural equality.** -/
theorem gldThen_congr {L L' M M' : GldLens} (hL : L.Beh L') (hM : M.Beh M') :
    (gldThen L M).Beh (gldThen L' M') :=
  gldBeh_iff.2 (gnsBeh_trans (gldThen_agrees L M)
    (gnsBeh_trans (gnsComp_congr (gldBeh_iff.1 hL) (gldBeh_iff.1 hM))
      (gnsBeh_symm (gldThen_agrees L' M'))))

/-- **Associativity of `lens_then`.** -/
theorem gldThen_assoc (L M N : GldLens) :
    (gldThen (gldThen L M) N).Beh (gldThen L (gldThen M N)) := by
  refine gldBeh_iff.2 (gnsBeh_trans (gldThen_agrees _ _) ?_)
  refine gnsBeh_trans (gnsComp_congr (gldThen_agrees L M) (gnsBeh_refl _)) ?_
  refine gnsBeh_trans (gnsComp_assoc _ _ _) ?_
  refine gnsBeh_trans (gnsComp_congr (gnsBeh_refl _) (gnsBeh_symm (gldThen_agrees M N))) ?_
  exact gnsBeh_symm (gldThen_agrees _ _)

/-- **`id` then `L` is `L`.** -/
theorem gldThen_idR (L : GldLens) : (gldThen gldId L).Beh L := by
  refine gldBeh_iff.2 (gnsBeh_trans (gldThen_agrees _ _) ?_)
  exact gnsBeh_trans (gnsComp_congr gldId_toGns (gnsBeh_refl _)) (gnsComp_idR _)

/-- **`L` then `id` is `L`**, when `L`'s forward tree answers everywhere: the
composite's backward map computes `L.fw w`, which the law does not. -/
theorem gldThen_idL {L : GldLens} (hL : ∀ u, ∃ v, Tree.Eval L.fw u v) :
    (gldThen L gldId).Beh L := by
  refine gldBeh_iff.2 (gnsBeh_trans (gldThen_agrees _ _) ?_)
  exact gnsBeh_trans (gnsComp_congr (gnsBeh_refl _) gldId_toGns) (gnsComp_idL hL)

/-! ## Validity transfers -/

/-- Round 10's validity is invariant under behavioural equality. -/
theorem gldValid_beh {A B : GnsClaim} {L L' : GnsLens} (h : L.Beh L') (hL : L.Valid A B) :
    L'.Valid A B := by
  intro u y
  obtain ⟨v, x, hv, hx, himp⟩ := hL u y
  exact ⟨v, x, (h.1 u v).1 hv, (h.2 u y x).1 hx, himp⟩

/-- **Composites of valid disp lenses are valid** (validity read through
uncurrying as round 10's de Paiva condition). -/
theorem gldThen_valid {A B C : GnsClaim} {L M : GldLens} (hL : (gldToGns L).Valid A B)
    (hM : (gldToGns M).Valid B C) : (gldToGns (gldThen L M)).Valid A C :=
  gldValid_beh (gnsBeh_symm (gldThen_agrees L M)) (gnsComp_valid hL hM)

/-! ## Costs -/

/-- **A disp lens within `(a, b)`**: the forward tree answers within `a` steps
on every witness, the backward tree within `b` steps (both calls) on every
witness and challenge. -/
def GldLens.Within (D : GldLens) (a b : Nat) : Prop :=
  (∀ u, ∃ v m, m ≤ a ∧ Tree.EvalC D.fw u v m) ∧
    (∀ w e, ∃ x m, m ≤ b ∧ GldApp2C D.bk w e x m)

theorem gldId_within : gldId.Within 3 4 :=
  ⟨fun u => ⟨u, gnsIdC u, gnsIdC_le u, gnsI_run u⟩,
    fun w e => ⟨e, 1 + gnsIdC e, by have := gnsIdC_le e; omega,
      gnsI, 1, gnsIdC e, Tree.EvalC.k gnsI w, gnsI_run e, rfl⟩⟩

/-- **Costs of disp's composite: the sum and a constant.** -/
theorem gldThen_within {L M : GldLens} {a1 b1 a2 b2 : Nat} (hL : L.Within a1 b1)
    (hM : M.Within a2 b2) : (gldThen L M).Within (a1 + a2 + 2) (a1 + b1 + b2 + 15) := by
  constructor
  · intro u
    obtain ⟨v, m1, hm1, h1⟩ := hL.1 u
    obtain ⟨w, m2, hm2, h2⟩ := hM.1 v
    exact ⟨w, m1 + m2 + 2, by omega, gldThen_fw_run h1 h2⟩
  · intro w e
    obtain ⟨v, m1, hm1, h1⟩ := hL.1 w
    obtain ⟨x2, n2, hn2, h2⟩ := hM.2 v e
    obtain ⟨x, n1, hn1, h3⟩ := hL.2 w x2
    exact ⟨x, m1 + n1 + n2 + 15, by omega, gldThen_bk_run h1 h2 h3⟩

end Gat
end TreeCalculus

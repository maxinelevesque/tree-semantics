/-
# The easiness spectrum: every set of shapes occurs

`TreeCalculus.Easy` asks which values a closed term without head normal form can
consistently equal, and records the answer as the set `Tm.ShapeCons t` of shapes
`t` can consistently have. It finds the empty set (`Ω`), every shape
(`S I I (S I I)`) and exactly the stem (the fixed point of one triage). This
module completes the list and says more about the easy terms.

Every subset `S` of `{leaf, stem, fork}` is the set of shapes of a closed term
without head normal form: the fixed point of the triage `keep_S`, which leaves a
value of a shape in `S` unchanged and sends a value of a shape outside `S` to a
different shape. The shapes outside `S` are excluded by the moves criterion of
`TreeCalculus.Easy`; the shapes in `S` are realized by clause models
(`Lazy.clauseReflexive`) whose clause is `Z Z ↦ ↓v`, with `Z = S (K keep_S) (S I I)`
and `v` a leaf, a stem or a fork. For `S = ∅` the triage is `swap` and its fixed
point is `Ω` itself. The clause conditions are checked once, for every map `F`
that is the identity on the prefixes of the clause value (`PT.FixId`).

The same conditions, imposed on every clause value, give easiness: `t` is easy
when `t = v` is consistent for every closed `v` (`Tm.Easy`). The self-application
`X X` of a total finite S-closure `X` is easy whenever the two clause conditions
of `PT.Clause` hold for every clause value (`PT.Loop`); this covers
`S I I (S I I)` and the fixed points of maps that the approximants see as the
identity on every value, such as `I` and `triage △ △ △` (`PT.FixId` for every
value). Easiness is
invariant under convertibility and closed under application on the right, but
not under application on the left, and it is not a property of lazy trees:
`Ω` and `S I I (S I I)` have the same lazy tree.

Finally the natural characterization of `ShapeCons` through the moves criterion,
`σ ∈ ShapeCons t ↔ t is not a fixed point of a map moving σ` (`Tm.MovedBy`),
holds for every term with a head normal form and for every `keep_S` fixed point.
The fixed point `x₀` of `f₀ = triage (Ω △) (K △) (K (K △))`, which is forced `⊥`
in tree-reflexive objects for strictness reasons, can consistently be neither a
stem nor a fork; whether it can be a leaf is open, and a leaf value would make
`Ω △ = △` consistent.

Shapes as identity-preserving triages:
* `PT.zOf`, `PT.FixId`, `PT.FixId.bound`, **`PT.FixId.clause`**
                                        a map that is the identity below the clause value gives a
                                        clause for its fixed point
* `PT.Fixes`, `PT.tri_down`, `PT.tri_up`, `PT.fixId_tri`   triages with identity branches
* `Tm.zTree`, `Tm.fixTm_toTm`, `Tm.fixId_model`, **`Tm.cons_fixId`**

Every set of shapes:
* `Tm.keepTree`, `Tm.keepT`, `Tm.keepFix`, `Tm.keepFix_none`   the triages `keep_S`; `keep_∅` is `swap`
* `Tm.keepT_moves`, `PT.papp_zOf_tri`, `Tm.fixTm_tri_not_hnf`, `Tm.shapeCons_keepFix_of`
* **`Tm.shapeCons_keepFix`**            `keepFix S` has no hnf and `ShapeCons (keepFix S) σ ↔ σ ∈ S`
* **`Tm.every_shape_set`**              every subset of the three shapes is a `ShapeCons` set

Easy terms:
* `Tm.Easy`, `Easy.of_conv`, **`Easy.app`**, `Easy.shapeCons`, `Easy.not_hnf`
* `PT.Loop`, `PT.Loop.clause`, `PT.loop_sii`, `PT.FixId.loop`
* `Tm.denL`, `Tm.chainL`, `Tm.limitL`, `Tm.denL_limit`   solving `W = ⟦v⟧_W` for a looping clause
* **`Tm.easy_of_loop`**                 a looping self-application is easy
* **`Tm.easy_fixId`**, `Tm.easy_fixTm_I`, `Tm.easy_keepFix_all`, `Tm.easy_sii'`
* `Tm.not_easy_omega`, **`Tm.easy_not_bt_invariant`**, **`Tm.easy_not_left_closed`**,
  `Tm.not_easy_keepFix`

The characterization through the moves criterion:
* `Tm.MovedBy`, `Tm.not_shapeCons_of_movedBy`, `Tm.hasShape_cval`, `Tm.movedBy_of_shapeTm`
* **`Tm.shapeCons_iff_of_hnf`**, **`Tm.shapeCons_iff_keepFix`**   the characterization holds for
                                        terms with a hnf and for the fixed points `keepFix S`
* **`Tm.shapeCons_fixTm_fzT`**          `x₀` can be neither a stem nor a fork; a leaf value would
                                        make `Ω △ = △` consistent

Not proved here: a characterization of `ShapeCons` or of the easy terms. I do not
know whether `σ ∈ ShapeCons t ↔ ¬ MovedBy t σ` holds for every closed `t`; the
term `x₀` is a case I cannot settle, since I can neither build a
consistent theory with `x₀ = △` (which needs a non-strict model, as `x₀` is forced
`⊥` in every tree-reflexive object) nor exhibit a map moving the leaf of which
`x₀` is a fixed point. I do not know whether `Ω △ = △` is consistent. I do not
know whether a term can consistently have every shape without being easy. The
sufficient conditions `PT.Loop` and `PT.FixId` are conditions on finite
approximants, checked here for `S I I`, `S (K I) (S I I)` and the triages
`keep_S`; I give no syntactic description of the terms satisfying them. Whether
`ShapeCons` or easiness is decidable is open: the development has Rice's theorem
for trees as programs (`Tree.rice`), but no encoding of closed terms as trees
through which a reduction of the halting problem could be carried out.
-/
import TreeCalculus.Forced

namespace TreeCalculus

universe u

/-! ## Maps that are the identity below the clause value -/

namespace PT

/-- `S (K F) (S I I)` as a partial tree: its self-application unfolds to `F`
applied to that self-application. -/
def zOf (F : PT) : PT := fork (stem (fork leaf F)) siiPT

theorem zOf_total {F : PT} (h : Total F) : Total (zOf F) := ⟨⟨trivial, h⟩, siiPT_total⟩

theorem zOf_ne_iPT (F : PT) : zOf F ≠ iPT := by
  simp [zOf, iPT]

theorem siiPT_ne_zOf (F : PT) : siiPT ≠ zOf F := by
  simp [zOf, siiPT, iPT]

/-- With enough fuel, the approximants compute `I e = e`, provided the clause is
not about `I`. -/
theorem pappC_iPT {Z : PT} (hZ : Z ≠ iPT) (p : PT) (j : Nat) (e : PT) :
    pappC Z p (j + 2) iPT e = e := by
  show pappC Z p ((j + 1) + 1) (fork (stem (stem leaf)) leaf) e = e
  rw [pappC_S, ite_eq_right (fun h => absurd h.1.symm hZ)]
  simp only [pappC]

/-- `S I I` applied to `Z = S (K F) (S I I)` unfolds to `Z Z`, which is the
clause value. -/
theorem pappC_sii_zOf (F p : PT) (j : Nat) : pappC (zOf F) p (j + 3) siiPT (zOf F) = p := by
  show pappC (zOf F) p ((j + 2) + 1) (fork (stem iPT) iPT) (zOf F) = p
  rw [pappC_S, ite_eq_right (fun h => absurd h.1 (siiPT_ne_zOf F)), pappC_iPT (zOf_ne_iPT F)]
  exact pappC_ZZ (fork leaf F) siiPT p (j + 1)

/-- `F` is **the identity on the clause values satisfying `P`**, as seen by the
approximants with the clause `zOf F` applied to itself `↦ p`: applied to a
prefix `q` of `p` it gives at most `q`, and with enough fuel applied to `p` it
gives at least `p`. -/
structure FixId (F : PT) (P : PT → Prop) : Prop where
  total : Total F
  down : ∀ p, P p → ∀ k b q, Le b F → Le q p → Le (pappC (zOf F) p k b q) q
  up : ∀ p, P p → ∃ n, ∀ m, n ≤ m → Le p (pappC (zOf F) p m F p)

theorem FixId.mono {F : PT} {P P' : PT → Prop} (h : FixId F P) (hP : ∀ p, P' p → P p) :
    FixId F P' :=
  ⟨h.total, fun p hp => h.down p (hP p hp), fun p hp => h.up p (hP p hp)⟩

/-- Below `Z Z`, the approximants stay below the clause value; the two parts are
proved by simultaneous induction on the fuel. -/
theorem FixId.bound {F : PT} {P : PT → Prop} (h : FixId F P) {p : PT} (hp : P p) :
    ∀ k : Nat,
    (∀ {d e : PT}, Le d (zOf F) → Le e (zOf F) → Le (pappC (zOf F) p k d e) p) ∧
    (∀ {x' y' e : PT}, Le x' (fork leaf F) → Le y' siiPT → Le e (zOf F) →
      Le (pappC (zOf F) p k (pappC (zOf F) p k x' e) (pappC (zOf F) p k y' e)) p) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ => .bot _, fun _ _ _ => .bot _⟩
  | succ k ih =>
    obtain ⟨ihB, ihD⟩ := ih
    refine ⟨?_, ?_⟩
    · intro d e hd he
      have hd' : Le d (fork (stem (fork leaf F)) siiPT) := hd
      cases hd' with
      | bot => simp only [pappC]; exact .bot _
      | fork h1 h2 =>
        cases h1 with
        | bot => simp only [pappC]; exact .bot _
        | stem hx =>
          rw [pappC_S]
          split
          · exact Le.refl p
          · exact ihD hx h2 he
    · intro x' y' e hx hy he
      have hBv : Le (pappC (zOf F) p (k + 1) y' e) p := by
        have hy' : Le y' (fork (stem iPT) iPT) := hy
        cases hy' with
        | bot => simp only [pappC]; exact .bot _
        | fork h1 h2 =>
          cases h1 with
          | bot => simp only [pappC]; exact .bot _
          | stem hi =>
            rw [pappC_S]
            split
            · rename_i hs
              exfalso
              obtain ⟨hs, -⟩ := hs
              simp only [zOf, fork.injEq] at hs
              rw [hs.2] at h2
              exact not_le_sii_iPT h2
            · exact ihB ((pappC_I (zOf_total h.total) (zOf_ne_iPT F) p k e hi).trans he)
                ((pappC_I (zOf_total h.total) (zOf_ne_iPT F) p k e h2).trans he)
      have hx' : Le x' (fork leaf F) := hx
      cases hx' with
      | bot => simp only [pappC]; exact .bot _
      | fork h1 h2 =>
        cases h1 with
        | bot => simp only [pappC]; exact .bot _
        | leaf =>
          simp only [pappC]
          exact (h.down p hp (k + 1) _ _ h2 hBv).trans hBv

/-- **A map that is the identity on the values of `V` gives a clause** `Z Z ↦ V`
for `Z = S (K F) (S I I)`. -/
def FixId.clause {F : PT} {V : Lazy} (h : FixId F V.mem) : Clause where
  x := fork leaf F
  y := siiPT
  V := V
  total := zOf_total h.total
  up := fun p hp => by
    obtain ⟨n, hn⟩ := h.up p hp
    refine ⟨n + 3, ?_⟩
    show Le p (pappC (zOf F) p (n + 3) (pappC (zOf F) p (n + 3) (fork leaf F) (zOf F))
      (pappC (zOf F) p (n + 3) siiPT (zOf F)))
    rw [pappC_sii_zOf, show pappC (zOf F) p (n + 3) (fork leaf F) (zOf F) = F by simp only [pappC]]
    exact hn (n + 3) (by omega)
  down := fun _ hp _ _ _ _ hx hy he => (h.bound hp _).2 hx hy he

/-! ### Triages whose branches for some shapes are the identity -/

/-- `triage W X Y` leaves `q` unchanged: the branch for the shape of `q` is `△`. -/
def Fixes (W X Y : PT) : PT → Prop
  | bot => True
  | leaf => W = leaf
  | stem _ => X = leaf
  | fork _ _ => Y = leaf

theorem Fixes.of_le {W X Y q p : PT} (h : Le q p) (hp : Fixes W X Y p) : Fixes W X Y q := by
  cases h with
  | bot => trivial
  | leaf => exact hp
  | stem _ => exact hp
  | fork _ _ => exact hp

/-- Below `triage W X Y`, the approximants give a prefix of an argument that the
triage leaves unchanged. -/
theorem tri_down {Z p W X Y : PT} : ∀ (k : Nat) {b q : PT}, Fixes W X Y q →
    Le b (fork (fork W X) Y) → Le (pappC Z p k b q) q := by
  intro k b q hq hb
  cases k with
  | zero => exact .bot _
  | succ k =>
    cases hb with
    | bot => simp only [pappC]; exact .bot _
    | fork h1 h2 =>
      cases h1 with
      | bot => simp only [pappC]; exact .bot _
      | fork hw hx =>
        cases q with
        | bot => simp only [pappC]; exact .bot _
        | leaf =>
          simp only [pappC]
          rw [show W = leaf from hq] at hw
          exact hw
        | stem u =>
          simp only [pappC]
          rw [show X = leaf from hq] at hx
          cases k with
          | zero => simp only [pappC]; exact .bot _
          | succ j =>
            cases hx with
            | bot => simp only [pappC]; exact .bot _
            | leaf => simp only [pappC]; exact Le.refl _
        | fork u v =>
          simp only [pappC]
          rw [show Y = leaf from hq] at h2
          cases k with
          | zero => simp only [pappC]; exact .bot _
          | succ j =>
            cases h2 with
            | bot => simp only [pappC]; exact .bot _
            | leaf => simp only [pappC]; exact Le.refl _

/-- With fuel two, `triage W X Y` returns an argument that it leaves unchanged. -/
theorem tri_up {Z p W X Y : PT} (j : Nat) {q : PT} (hq : Fixes W X Y q) :
    pappC Z p (j + 2) (fork (fork W X) Y) q = q := by
  cases q with
  | bot => simp only [pappC]
  | leaf => simp only [pappC]; exact hq
  | stem u =>
    obtain rfl : X = leaf := hq
    simp only [pappC]
  | fork u v =>
    obtain rfl : Y = leaf := hq
    simp only [pappC]

/-- **A triage is the identity on the values it leaves unchanged.** -/
theorem fixId_tri {W X Y : PT} (hT : Total (fork (fork W X) Y)) {P : PT → Prop}
    (hP : ∀ p, P p → Fixes W X Y p) : FixId (fork (fork W X) Y) P where
  total := hT
  down := fun p hp k _ _ hb hq => tri_down k ((hP p hp).of_le hq) hb
  up := fun p hp => ⟨2, fun m hm => by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [tri_up j (hP p hp)]
    exact Le.refl p⟩

/-- `I` is the identity on every value. -/
theorem fixId_iPT : FixId iPT (fun _ => True) where
  total := ⟨trivial, trivial⟩
  down := fun p _ k _ q hb _ => pappC_I (zOf_total (F := iPT) ⟨trivial, trivial⟩) (zOf_ne_iPT iPT) p k q hb
  up := fun p _ => ⟨2, fun m hm => by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [pappC_iPT (zOf_ne_iPT iPT)]
    exact Le.refl p⟩

/-! ### In the least model, the fixed point of a triage is `⊥` -/

theorem papp_tri_bot {W X Y : PT} : ∀ (n : Nat) {b : PT}, Le b (fork (fork W X) Y) →
    papp n b bot = bot
  | 0, _, _ => rfl
  | n + 1, b, hb => by
    cases hb with
    | bot => simp only [papp]
    | fork h1 h2 =>
      cases h1 with
      | bot => simp only [papp]
      | fork _ _ => simp only [papp]

theorem papp_kF {F : PT} : ∀ (n : Nat) {x' : PT} (e : PT), Le x' (fork leaf F) →
    Le (papp n x' e) F
  | 0, _, _, _ => .bot _
  | n + 1, x', e, hx => by
    cases hx with
    | bot => simp only [papp]; exact .bot _
    | fork h1 h2 =>
      cases h1 with
      | bot => simp only [papp]; exact .bot _
      | leaf => simp only [papp]; exact h2

/-- In the least model the self-application of `S (K F) (S I I)`, for a triage
`F`, is `⊥` at every approximation. -/
theorem papp_zOf_tri {W X Y : PT} : ∀ (n : Nat) {d e : PT}, Le d (zOf (fork (fork W X) Y)) →
    Le e (zOf (fork (fork W X) Y)) → papp n d e = bot := by
  intro n
  induction n with
  | zero => intro d e _ _; rfl
  | succ n ih =>
    intro d e hd he
    have hd' : Le d (fork (stem (fork leaf (fork (fork W X) Y))) siiPT) := hd
    cases hd' with
    | bot => simp only [papp]
    | @fork a _ y _ h1 h2 =>
      cases h1 with
      | bot => simp only [papp]
      | stem hx =>
        simp only [papp]
        have hy : papp n y e = bot := by
          cases n with
          | zero => rfl
          | succ j =>
            have hy' : Le y (fork (stem iPT) iPT) := h2
            cases hy' with
            | bot => simp only [papp]
            | fork g1 g2 =>
              cases g1 with
              | bot => simp only [papp]
              | stem gi =>
                simp only [papp]
                apply Le.bot_right
                rw [← ih he he]
                exact papp_mono j (j + 1) (by omega) (papp_I j e gi) (papp_I j e g2)
        rw [hy]
        exact papp_tri_bot n (papp_kF n e hx)

end PT

namespace Tm
open PT TreeAlgebra

/-! ## Fixed points of identity-like maps, in a clause model -/

/-- The tree of `S (K f) (S I I)`. -/
def zTree (f : Tree) : Tree := .fork (.stem (.fork .leaf f)) (.fork (.stem Tree.idT) Tree.idT)

theorem fixTm_toTm {α : Type u} (f : Tree) :
    (fixTm (Tree.toTm f) : Tm α) = Tree.toTm (zTree f) ∙ Tree.toTm (zTree f) := rfl

theorem ofTree_zTree (f : Tree) : Tm.ofTree (zTree f) = zOf (Tm.ofTree f) := rfl

/-- In the clause model of `FixId.clause`, the fixed point of `f` denotes `V`. -/
theorem fixId_model {f : Tree} {V : Lazy} (h : FixId (Tm.ofTree f) V.mem) :
    interp (A := (Lazy.clauseReflexive h.clause).Carrier) (fun x : Empty => nomatch x)
      (fixTm (Tree.toTm f)) = V := by
  have hz := Lazy.interp_toTm h.clause (fun x : Empty => nomatch x) (zTree f)
  rw [fixTm_toTm]
  show Lazy.appC h.clause (interp (A := (Lazy.clauseReflexive h.clause).Carrier)
      (fun x : Empty => nomatch x) (Tree.toTm (zTree f)))
      (interp (A := (Lazy.clauseReflexive h.clause).Carrier) (fun x : Empty => nomatch x)
        (Tree.toTm (zTree f))) = V
  rw [hz]
  exact Lazy.appC_Z h.clause

/-- **The fixed point of a map that is the identity below a finite tree `v` is
consistently equal to `v`.** -/
theorem cons_fixId {f v : Tree} (h : FixId (Tm.ofTree f) (fun p => Le p (Tm.ofTree v))) :
    Cons (fixTm (Tree.toTm f) : Tm Empty) (Tree.toTm v) := by
  have h' : FixId (Tm.ofTree f) (Lazy.below (Tm.ofTree v)).mem := h
  refine cons_iff.mpr ⟨thy (Lazy.clauseReflexive h'.clause).Carrier, fun ρ => ?_,
    tr_consistent _⟩
  have e : ρ = fun x : Empty => nomatch x := funext nofun
  subst e
  rw [fixId_model h', Lazy.interp_toTm h'.clause _ v]

/-! ## Every set of shapes occurs -/

/-- The leaf branch of `keep_S`: `△` if the leaf is kept, the stem `△ △` if not. -/
def wTree (b : Bool) : Tree := if b then .leaf else .stem .leaf
/-- The stem branch: `△` (so `△ u ↦ △ u`) if the stem is kept, `K △` if not. -/
def xTree (b : Bool) : Tree := if b then .leaf else .fork .leaf .leaf
/-- The fork branch: `△` (so `△ u v ↦ △ u v`) if the fork is kept, `K (K △)` if not. -/
def yTree (b : Bool) : Tree := if b then .leaf else .fork .leaf (.fork .leaf .leaf)

/-- The tree of `keep_S = triage w x y`, which leaves a value of a shape in `S`
unchanged and sends a value of any other shape to a different shape. -/
def keepTree (S : HeadShape → Bool) : Tree :=
  .fork (.fork (wTree (S .leaf)) (xTree (S .stem))) (yTree (S .fork))

def keepT (S : HeadShape → Bool) : Tm Empty := Tree.toTm (keepTree S)

/-- The fixed point of `keep_S`. -/
def keepFix (S : HeadShape → Bool) : Tm Empty := fixTm (keepT S)

/-- `keep_∅` is `swap`, and its fixed point is `Ω`. -/
theorem keepFix_none : keepFix (fun _ => false) = omega := rfl

theorem cval_keepT (A : Type) [TreeAlgebra A] (S : HeadShape → Bool) :
    cval A (keepT S) = triage (cval A (Tree.toTm (wTree (S .leaf))))
      (cval A (Tree.toTm (xTree (S .stem)))) (cval A (Tree.toTm (yTree (S .fork)))) := rfl

/-- `keep_S` moves every shape outside `S`, in every tree algebra. -/
theorem keepT_moves {S : HeadShape → Bool} {σ : HeadShape} (h : S σ = false) :
    Moves (keepT S) σ := by
  intro A _ y hy
  rw [cval_keepT]
  cases σ with
  | leaf =>
    rw [show y = △ from hy, triage_leaf, h]
    exact ⟨.stem, nofun, △, rfl⟩
  | stem =>
    obtain ⟨u, rfl⟩ := hy
    rw [triage_stem, h]
    exact ⟨.leaf, nofun, K_app (△ : A) u⟩
  | fork =>
    obtain ⟨u, v, rfl⟩ := hy
    rw [triage_fork, h]
    refine ⟨.leaf, nofun, ?_⟩
    show (K ⬝ (K ⬝ △) ⬝ u ⬝ v : A) = △
    rw [K_app, K_app]

/-- The fixed point of a triage has no head normal form. -/
theorem fixTm_tri_not_hnf (wt xt yt : Tree) :
    ¬ HNF (fixTm (Tree.toTm (.fork (.fork wt xt) yt)) : Tm Empty) := by
  intro h
  obtain ⟨n, hn⟩ := (sem_ne_bot_iff _).mpr h
  apply hn
  rw [fixTm_toTm]
  show papp n (sem n (Tree.toTm (zTree _) : Tm Empty)) (sem n (Tree.toTm (zTree _) : Tm Empty))
    = .bot
  exact papp_zOf_tri n (sem_toTm_le n _) (sem_toTm_le n _)

/-- A leaf, a stem and a fork. -/
def vTree : HeadShape → Tree
  | .leaf => .leaf
  | .stem => .stem .leaf
  | .fork => .fork .leaf .leaf

theorem shapeTm_vTree : ∀ σ : HeadShape, ShapeTm σ (Tree.toTm (vTree σ) : Tm Empty)
  | .leaf => .refl _
  | .stem => ⟨L, .refl _⟩
  | .fork => ⟨L, L, .refl _⟩

theorem fixes_keep {S : HeadShape → Bool} {σ : HeadShape} (h : S σ = true) {p : PT}
    (hp : Le p (Tm.ofTree (vTree σ))) :
    Fixes (Tm.ofTree (wTree (S .leaf))) (Tm.ofTree (xTree (S .stem)))
      (Tm.ofTree (yTree (S .fork))) p := by
  cases σ with
  | leaf =>
    have hp' : Le p .leaf := hp
    cases hp' with
    | bot => trivial
    | leaf => show Tm.ofTree (wTree (S .leaf)) = .leaf; rw [h]; rfl
  | stem =>
    have hp' : Le p (.stem .leaf) := hp
    cases hp' with
    | bot => trivial
    | stem _ => show Tm.ofTree (xTree (S .stem)) = .leaf; rw [h]; rfl
  | fork =>
    have hp' : Le p (.fork .leaf .leaf) := hp
    cases hp' with
    | bot => trivial
    | fork _ _ => show Tm.ofTree (yTree (S .fork)) = .leaf; rw [h]; rfl

/-- A shape in `S` is a consistent shape of `keepFix S`: in a bijective
tree-reflexive object `keepFix S` is a leaf, the stem `△ △` or the fork `△ △ △`. -/
theorem shapeCons_keepFix_of {S : HeadShape → Bool} {σ : HeadShape} (h : S σ = true) :
    ShapeCons (keepFix S) σ :=
  ⟨Tree.toTm (vTree σ), shapeTm_vTree σ,
    cons_fixId (f := keepTree S) (v := vTree σ)
      (fixId_tri (total_ofTree (keepTree S)) fun _ hp => fixes_keep h hp)⟩

/-- **Every set of shapes is the set of consistent shapes of a fixed point.**
For every `S`, the fixed point of `keep_S` has no head normal form, and it can
consistently have exactly the shapes in `S`. -/
theorem shapeCons_keepFix (S : HeadShape → Bool) :
    ¬ HNF (keepFix S) ∧ ∀ σ, ShapeCons (keepFix S) σ ↔ S σ = true := by
  refine ⟨fixTm_tri_not_hnf _ _ _, fun σ => ⟨fun h => ?_, shapeCons_keepFix_of⟩⟩
  cases hσ : S σ with
  | true => rfl
  | false => exact absurd h (not_shapeCons_of_moves (conv_fixTm _) (keepT_moves hσ))

/-- **Every subset of the three shapes is `ShapeCons t` for a closed term `t`
without head normal form.** -/
theorem every_shape_set (S : HeadShape → Prop) :
    ∃ t : Tm Empty, ¬ HNF t ∧ ∀ σ, ShapeCons t σ ↔ S σ := by
  classical
  obtain ⟨h1, h2⟩ := shapeCons_keepFix (fun σ => decide (S σ))
  exact ⟨_, h1, fun σ => (h2 σ).trans decide_eq_true_iff⟩

/-! ## Easy terms -/

/-- A closed term is **easy** when it is consistently equal to every closed term. -/
def Easy (t : Tm Empty) : Prop := ∀ v, Cons t v

/-- Easiness is invariant under convertibility. -/
theorem Easy.of_conv {t t' : Tm Empty} (h : Conv t t') (ht : Easy t) : Easy t' :=
  fun v => (ht v).of_conv h (.refl v)

/-- **Easiness is closed under application on the right**: `t = K v` gives
`t a = v`. -/
theorem Easy.app {t : Tm Empty} (ht : Easy t) (a : Tm Empty) : Easy (t ∙ a) := by
  intro v
  obtain ⟨T, h1, h2⟩ := cons_iff.mp (ht (kT ∙ v))
  exact cons_iff.mpr ⟨T, T.trans (T.app h1 (T.refl a)) (T.conv (.k v a)), h2⟩

theorem Easy.shapeCons {t : Tm Empty} (ht : Easy t) : ∀ σ, ShapeCons t σ
  | .leaf => ⟨L, .refl _, ht _⟩
  | .stem => ⟨L ∙ L, ⟨L, .refl _⟩, ht _⟩
  | .fork => ⟨L ∙ L ∙ L, ⟨L, L, .refl _⟩, ht _⟩

theorem Easy.not_hnf {t : Tm Empty} (ht : Easy t) : ¬ HNF t := by
  intro h
  obtain ⟨τ, hτ⟩ := shapeTm_of_hnf h
  have h1 := (shapeCons_of_shapeTm hτ .leaf).mp (ht.shapeCons _)
  have h2 := (shapeCons_of_shapeTm hτ .stem).mp (ht.shapeCons _)
  exact absurd (h1.trans h2.symm) nofun

end Tm

namespace PT

/-- The self-application of the S-closure `fork (stem x) y` **loops without
constraint on the clause value**: the two conditions of `Clause` hold for every
`p`, so that every ideal can be the value of the clause. -/
structure Loop (x y : PT) : Prop where
  total : Total (fork (stem x) y)
  up : ∀ p, ∃ n, Le p (pappC (fork (stem x) y) p n
      (pappC (fork (stem x) y) p n x (fork (stem x) y))
      (pappC (fork (stem x) y) p n y (fork (stem x) y)))
  down : ∀ p k x' y' e, Le x' x → Le y' y → Le e (fork (stem x) y) →
      Le (pappC (fork (stem x) y) p k (pappC (fork (stem x) y) p k x' e)
        (pappC (fork (stem x) y) p k y' e)) p

/-- The clause of a loop, with value `V`. -/
def Loop.clause {x y : PT} (h : Loop x y) (V : Lazy) : Clause :=
  ⟨x, y, V, h.total, fun p _ => h.up p, fun p _ => h.down p⟩

/-- `S I I` loops. -/
theorem loop_sii : Loop iPT iPT :=
  ⟨siiPT_total, fun p => (siiClause (Lazy.below p)).up p (Le.refl p),
    fun p => (siiClause (Lazy.below p)).down p (Le.refl p)⟩

/-- `S (K F) (S I I)` loops when `F` is the identity on every value. -/
theorem FixId.loop {F : PT} (h : FixId F (fun _ => True)) : Loop (fork leaf F) siiPT :=
  ⟨zOf_total h.total,
    fun p => (FixId.clause (V := Lazy.below p) (h.mono fun _ _ => trivial)).up p (Le.refl p),
    fun p => (FixId.clause (V := Lazy.below p) (h.mono fun _ _ => trivial)).down p (Le.refl p)⟩

end PT

namespace Tm
open PT TreeAlgebra

section
variable {x y : PT} (h : Loop x y)

/-- The meaning of a closed term when the looping self-application means `W`. -/
noncomputable def denL (W : Lazy) (t : Tm Empty) : Lazy :=
  interp (A := (Lazy.clauseReflexive (h.clause W)).Carrier) nofun t

theorem denL_mono {W W' : Lazy} (hw : ∀ d, W.mem d → W'.mem d) :
    ∀ (t : Tm Empty) (d : PT), (denL h W t).mem d → (denL h W' t).mem d
  | L, _, hd => hd
  | .V x, _, _ => nomatch x
  | f ∙ a, d, hd => by
    have hd' : appMemC (fork (stem x) y) W.mem (denL h W f).mem (denL h W a).mem d := hd
    obtain ⟨n, p, a', b', hp, ha, hb, hle⟩ := hd'
    exact ⟨n, p, a', b', hw _ hp, denL_mono hw f _ ha, denL_mono hw a _ hb, hle⟩

/-- The approximations of a solution of `W = ⟦v⟧_W`. -/
noncomputable def chainL (v : Tm Empty) : Nat → Lazy
  | 0 => Lazy.bot
  | k + 1 => denL h (chainL v k) v

theorem chainL_succ (v : Tm Empty) :
    ∀ (k : Nat) (d : PT), (chainL h v k).mem d → (chainL h v (k + 1)).mem d
  | 0, d, hd => by
    cases d with
    | bot => exact (chainL h v 1).ideal.bot
    | leaf => exact False.elim hd
    | stem _ => exact False.elim hd
    | fork _ _ => exact False.elim hd
  | k + 1, d, hd => denL_mono h (chainL_succ v k) v d hd

theorem chainL_le (v : Tm Empty) {i j : Nat} (hij : i ≤ j) :
    ∀ d, (chainL h v i).mem d → (chainL h v j).mem d := by
  induction hij with
  | refl => exact fun _ h => h
  | step _ ih => exact fun d hd => chainL_succ h v _ d (ih d hd)

theorem limitL_ideal (v : Tm Empty) : IsIdeal (fun d => ∃ k, (chainL h v k).mem d) where
  bot := ⟨0, (chainL h v 0).ideal.bot⟩
  down := by
    rintro d e hle ⟨k, hk⟩
    exact ⟨k, (chainL h v k).ideal.down hle hk⟩
  dir := by
    rintro d e ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨f, hf, h1, h2⟩ := (chainL h v (i + j)).ideal.dir
      (chainL_le h v (Nat.le_add_right i j) d hi) (chainL_le h v (Nat.le_add_left j i) e hj)
    exact ⟨f, ⟨i + j, hf⟩, h1, h2⟩

/-- The union of the chain. -/
noncomputable def limitL (v : Tm Empty) : Lazy :=
  ⟨fun d => ∃ k, (chainL h v k).mem d, limitL_ideal h v⟩

theorem denL_cont (v : Tm Empty) :
    ∀ (t : Tm Empty) (d : PT), (denL h (limitL h v) t).mem d → ∃ k, (denL h (chainL h v k) t).mem d
  | L, _, hd => ⟨0, hd⟩
  | .V x, _, _ => nomatch x
  | f ∙ a, d, hd => by
    have hd' : appMemC (fork (stem x) y) (limitL h v).mem (denL h (limitL h v) f).mem
        (denL h (limitL h v) a).mem d := hd
    obtain ⟨n, p, a', b', ⟨k1, hp⟩, ha, hb, hle⟩ := hd'
    obtain ⟨k2, ha⟩ := denL_cont v f a' ha
    obtain ⟨k3, hb⟩ := denL_cont v a b' hb
    exact ⟨k1 + k2 + k3, n, p, a', b', chainL_le h v (by omega) p hp,
      denL_mono h (chainL_le h v (by omega)) f a' ha,
      denL_mono h (chainL_le h v (by omega)) a b' hb, hle⟩

/-- **The limit solves `W = ⟦v⟧_W`.** -/
theorem denL_limit (v : Tm Empty) : denL h (limitL h v) v = limitL h v := by
  apply Lazy.ext
  intro d
  constructor
  · intro hd
    obtain ⟨k, hk⟩ := denL_cont h v v d hd
    exact ⟨k + 1, hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      cases d with
      | bot => exact (denL h _ v).ideal.bot
      | leaf => exact False.elim hk
      | stem _ => exact False.elim hk
      | fork _ _ => exact False.elim hk
    | succ k => exact denL_mono h (W' := limitL h v) (fun d hd => ⟨k, hd⟩) v d hk

end

/-- The looping self-application means the clause value. -/
theorem denL_ZZ {xt yt : Tree} (h : Loop (Tm.ofTree xt) (Tm.ofTree yt)) (W : Lazy) :
    denL h W (Tree.toTm (.fork (.stem xt) yt) ∙ Tree.toTm (.fork (.stem xt) yt)) = W := by
  have hz : denL h W (Tree.toTm (.fork (.stem xt) yt)) =
      Lazy.below (fork (stem (Tm.ofTree xt)) (Tm.ofTree yt)) :=
    Lazy.interp_toTm (h.clause W) (fun x : Empty => nomatch x) (.fork (.stem xt) yt)
  show Lazy.appC (h.clause W) (denL h W _) (denL h W _) = W
  rw [hz]
  exact Lazy.appC_Z (h.clause W)

/-- **A looping self-application is easy.** If `X = S x y` is a finite S-closure
whose self-application loops without constraint on the clause value
(`PT.Loop`), then `X X = v` holds in a bijective tree-reflexive object, for
every closed `v`. -/
theorem easy_of_loop {xt yt : Tree} (h : Loop (Tm.ofTree xt) (Tm.ofTree yt)) :
    Easy (Tree.toTm (.fork (.stem xt) yt) ∙ Tree.toTm (.fork (.stem xt) yt)) := by
  intro v
  refine cons_iff.mpr ⟨thy (Lazy.clauseReflexive (h.clause (limitL h v))).Carrier, fun ρ => ?_,
    tr_consistent _⟩
  have e : ρ = nofun := funext nofun
  subst e
  show denL h (limitL h v) _ = denL h (limitL h v) v
  rw [denL_ZZ, denL_limit]

/-- `S I I (S I I)` is easy, again, as a loop. -/
theorem easy_sii' : Easy (siiT ∙ siiT) := easy_of_loop (xt := Tree.idT) (yt := Tree.idT) loop_sii

/-- **The fixed point of a map that is the identity on every value is easy.** -/
theorem easy_fixId {f : Tree} (h : FixId (Tm.ofTree f) (fun _ => True)) :
    Easy (fixTm (Tree.toTm f)) :=
  easy_of_loop (xt := .fork .leaf f) (yt := .fork (.stem Tree.idT) Tree.idT) h.loop

/-- `Y I`, the fixed point `S (K I) (S I I) (S (K I) (S I I))` of `I`, is easy. -/
theorem easy_fixTm_I : Easy (fixTm iT) := easy_fixId (f := Tree.idT) fixId_iPT

/-- The fixed point of `keep_S` for `S` all three shapes, `triage △ △ △`, is easy. -/
theorem easy_keepFix_all : Easy (keepFix fun _ => true) :=
  easy_fixId (f := keepTree fun _ => true)
    (fixId_tri (W := .leaf) (X := .leaf) (Y := .leaf) (total_ofTree (keepTree fun _ => true))
      fun p _ => by cases p <;> first | trivial | rfl)

/-- For any other `S`, `keepFix S` is not easy. -/
theorem not_easy_keepFix {S : HeadShape → Bool} {σ : HeadShape} (h : S σ = false) :
    ¬ Easy (keepFix S) := fun he => by
  have := ((shapeCons_keepFix S).2 σ).mp (he.shapeCons σ)
  rw [h] at this
  cases this

theorem not_easy_omega : ¬ Easy omega :=
  fun h => not_cons_omega (σ := .leaf) (.refl L) (h L)

/-- **Easiness is not a property of lazy trees**: `Ω` and `S I I (S I I)` have
the same lazy tree, and only the second is easy. -/
theorem easy_not_bt_invariant :
    BTeq (omega : Tm Empty) (siiT ∙ siiT) ∧ Easy (siiT ∙ siiT) ∧ ¬ Easy omega :=
  ⟨bteq_of_not_hnf omega_not_hnf easy_sii'.not_hnf, easy_sii', not_easy_omega⟩

/-- **Easiness is not closed under application on the left**: `K △ t` is `△`. -/
theorem easy_not_left_closed :
    Easy (siiT ∙ siiT) ∧ ¬ Easy (kT ∙ L ∙ (siiT ∙ siiT)) :=
  ⟨easy_sii', fun h => h.not_hnf ((hnf_iff_shapeTm _).mpr ⟨.leaf, Conv.k L _⟩)⟩

/-! ## Testing the moves criterion as a characterization -/

/-- `t` is a fixed point of a map that moves `σ` in every tree algebra. -/
def MovedBy (t : Tm Empty) (σ : HeadShape) : Prop := ∃ f, Conv (f ∙ t) t ∧ Moves f σ

theorem not_shapeCons_of_movedBy {t : Tm Empty} {σ : HeadShape} (h : MovedBy t σ) :
    ¬ ShapeCons t σ :=
  fun hs => let ⟨_, hf, hm⟩ := h; not_shapeCons_of_moves hf hm hs

theorem hasShape_cval {A : Type} [TreeAlgebra A] {τ : HeadShape} {t : Tm Empty}
    (h : ShapeTm τ t) : HasShape τ (cval A t) := by
  cases τ with
  | leaf => exact cval_conv (A := A) h
  | stem =>
    obtain ⟨u, hu⟩ := h
    exact ⟨cval A u, cval_conv (A := A) hu⟩
  | fork =>
    obtain ⟨u, w, hu⟩ := h
    exact ⟨cval A u, cval A w, cval_conv (A := A) hu⟩

/-- A term of shape `τ` is a fixed point of `K t`, which moves every other shape. -/
theorem movedBy_of_shapeTm {t : Tm Empty} {τ σ : HeadShape} (ht : ShapeTm τ t) (hne : τ ≠ σ) :
    MovedBy t σ :=
  ⟨kT ∙ t, Conv.k t t, fun A _ y _ => ⟨τ, hne, by
    show HasShape τ (K ⬝ cval A t ⬝ y)
    rw [K_app]
    exact hasShape_cval ht⟩⟩

/-- **The characterization holds for terms with a head normal form.** -/
theorem shapeCons_iff_of_hnf {t : Tm Empty} (ht : HNF t) (σ : HeadShape) :
    ShapeCons t σ ↔ ¬ MovedBy t σ := by
  obtain ⟨τ, hτ⟩ := shapeTm_of_hnf ht
  constructor
  · exact fun h hm => not_shapeCons_of_movedBy hm h
  · intro h
    rw [shapeCons_of_shapeTm hτ]
    apply Classical.byContradiction
    intro hne
    exact h (movedBy_of_shapeTm hτ fun e => hne e.symm)

/-- **The characterization holds for the fixed points `keepFix S`.** -/
theorem shapeCons_iff_keepFix (S : HeadShape → Bool) (σ : HeadShape) :
    ShapeCons (keepFix S) σ ↔ ¬ MovedBy (keepFix S) σ := by
  constructor
  · exact fun h hm => not_shapeCons_of_movedBy hm h
  · intro h
    cases hσ : S σ with
    | true => exact shapeCons_keepFix_of hσ
    | false => exact absurd ⟨keepT S, conv_fixTm _, keepT_moves hσ⟩ h

theorem cval_fzT (A : Type) [TreeAlgebra A] :
    cval A fzT = triage (cval A (omega ∙ L)) (K ⬝ △) (K ⬝ (K ⬝ △)) := rfl

/-- **The fixed point `x₀` of `f₀ = triage (Ω △) (K △) (K (K △))`** can
consistently be neither a stem nor a fork, since `f₀` moves both; and if it can
consistently be a leaf, then so can `Ω △`. -/
theorem shapeCons_fixTm_fzT :
    ¬ ShapeCons (fixTm fzT) .stem ∧ ¬ ShapeCons (fixTm fzT) .fork ∧
      (ShapeCons (fixTm fzT) .leaf → Cons (omega ∙ L : Tm Empty) L) := by
  refine ⟨not_shapeCons_of_moves (conv_fixTm fzT) ?_,
    not_shapeCons_of_moves (conv_fixTm fzT) ?_, ?_⟩
  · intro A _ y hy
    obtain ⟨u, rfl⟩ := hy
    rw [cval_fzT, triage_stem]
    exact ⟨.leaf, nofun, K_app (△ : A) u⟩
  · intro A _ y hy
    obtain ⟨u, v, rfl⟩ := hy
    rw [cval_fzT, triage_fork, K_app, K_app]
    exact ⟨.leaf, nofun, rfl⟩
  · rintro ⟨v, hv, hc⟩
    obtain ⟨T, h1, h2⟩ := cons_iff.mp hc
    have hx : T.rel (fixTm fzT) L := T.trans h1 (T.conv hv)
    refine cons_iff.mpr ⟨T, ?_, h2⟩
    -- `Ω △ = f₀ △ = f₀ x₀ = x₀ = △`
    exact T.trans (T.conv (Conv.symm (Conv.tl _ _ _)))
      (T.trans (T.app (T.refl fzT) (T.symm hx)) (T.trans (T.conv (conv_fixTm fzT)) hx))

/-! ### Checks -/

/-- `keep_∅` is `swap`. -/
example : keepTree (fun _ => false) = swapTree := rfl
/-- `keep_{stem}` differs from the map `fT` of `TreeCalculus.Easy` only in its
fork branch. -/
example : keepTree (fun σ => σ == .stem) ≠ PT.fTree := by decide
/-- With the clause value `△ △`, the evaluator's own unfolding of `Z Z`, namely
`K keep_{stem} Z (S I I Z) = keep_{stem} (Z Z)`, returns `△ △`. -/
example : pappC (zOf (Tm.ofTree (keepTree fun σ => σ == .stem))) (stem leaf) 4
    (pappC (zOf (Tm.ofTree (keepTree fun σ => σ == .stem))) (stem leaf) 4
      (fork leaf (Tm.ofTree (keepTree fun σ => σ == .stem)))
      (zOf (Tm.ofTree (keepTree fun σ => σ == .stem))))
    (pappC (zOf (Tm.ofTree (keepTree fun σ => σ == .stem))) (stem leaf) 4 siiPT
      (zOf (Tm.ofTree (keepTree fun σ => σ == .stem)))) = stem leaf := by decide
/-- With the clause value `△` the same unfolding returns `keep_{stem} △ = △ △`,
not `△`: the clause condition `up` fails, as it must, since the leaf is not a
consistent shape of `keepFix {stem}`. -/
example : pappC (zOf (Tm.ofTree (keepTree fun σ => σ == .stem))) leaf 4
    (pappC (zOf (Tm.ofTree (keepTree fun σ => σ == .stem))) leaf 4
      (fork leaf (Tm.ofTree (keepTree fun σ => σ == .stem)))
      (zOf (Tm.ofTree (keepTree fun σ => σ == .stem))))
    (pappC (zOf (Tm.ofTree (keepTree fun σ => σ == .stem))) leaf 4 siiPT
      (zOf (Tm.ofTree (keepTree fun σ => σ == .stem)))) = stem leaf := by decide
/-- ... while in the least model the fixed point stays undefined. -/
example : papp 8 (zOf (Tm.ofTree (keepTree fun σ => σ == .stem)))
    (zOf (Tm.ofTree (keepTree fun σ => σ == .stem))) = bot := by decide

end Tm

end TreeCalculus

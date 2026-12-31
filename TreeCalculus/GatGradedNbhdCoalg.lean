/-
# Budget neighbourhoods as coalgebras, and the grading as a lax monoidal map

The categorical reading of `GatGradedNbhd`, stated concretely for Lean's
types (no category theory library): neighbourhood frames are coalgebras of the
double contravariant powerset functor (Hansen, Kupke and Pacuit), and the
budget grading is a lax monoidal map out of the monoid of grades, which is the
shape Dorsch, Milius and Schröder give graded monads. Both readings are
instantiated by the frame computed by trees (`GatGradedNbhdTree`).

**The functor and its coalgebras.** `GnsNb X = (X → Prop) → Prop`, with
`gnsNbMap f N = {B | f⁻¹ B ∈ N}`; the functor laws hold by definition
(`gnsNbMap_id`, `gnsNbMap_comp`), and the map preserves upward closure
(`gnsNbMap_up`), so monotone neighbourhood systems form a subfunctor. A
graded frame is a grade-indexed family of coalgebras `F.coalg g : W → GnsNb W`;
the computed frame's coalgebras are monotone (`gnsNu_coalg_up`). A morphism of
graded frames is a map `f` with `F'.nb g (f w) = gnsNbMap f (F.nb g w)` at every
grade, the coalgebra square at every grade (`GnsFrame.Hom`); identities and
composites are morphisms. **Truth of graded formulas is invariant under
morphisms** (`gnsSat_hom`): if the valuations agree along `f`, then
`w ⊨ φ ↔ f w ⊨ φ`. The computed frame has a morphism onto the one-point frame
whose only neighbourhood at grade `g ≥ 1` is the whole space
(`gnsNu_hom_pt`): a set that is all or nothing is certified within `r`
exactly when `r ≥ 1` and it is all.

**The monad and nested boxes.** `GnsNb` is a monad (the continuation monad
with answers in `Prop`): unit `η x = {A | x ∈ A}`, multiplication
`μ Φ = {A | {N | A ∈ N} ∈ Φ}`, with the monad laws and naturality holding by
definition (`gnsNbMu_eta`, `gnsNbMu_mapEta`, `gnsNbMu_assoc`, `gnsNbEta_nat`,
`gnsNbMu_nat`). Nested boxes are Kleisli composition: `w ⊨ □_a □_b φ` iff the
truth set of `φ` is in `(ν_a ; ν_b)(w)` (`gnsKl_box`). For the Kleisli
structure the grading is lax in the multiplication and not in the unit: in
every frame with T and M, `ν_a ; ν_b ≤ ν_a` (`gnsKl_le`), and T itself says
`ν_g ≤ η` (`gnsRefl_eta`), the opposite of a unit. For computed budgets,
`ν_r ; ν_s ≤ ν_{r+s}` and `η ≤ ν₀` fails (`gnsNu_kl`).

**The grading.** On `GnsNb X`, ordered by inclusion (`gnsNbLe`), the
conjunction of neighbourhood systems `N ⊗ M = {C | ∃ A ∈ N, B ∈ M, A ∩ B ⊆ C}`
(`gnsNbMeet`) with unit `⊤ = {X}` (`gnsNbTop`) is a commutative monoidal
preorder on upward-closed systems: monotone, associative, commutative,
unital (`gnsNbMeet_mono`, `gnsNbMeet_assoc`, `gnsNbMeet_assoc'`,
`gnsNbMeet_comm`, `gnsNbTop_meet`, `gnsNbMeet_top`), with `gnsNbMap` lax
monoidal (`gnsNbMap_meet`, `gnsNbMap_top`). `GnsLax Gr ν` says that a
grade-indexed family `ν : G → W → GnsNb W` is a lax monoidal map from the
grades `(G, ≤, ⊕, e)` to `(W → GnsNb W, ≤, ⊗, ⊤)` pointwise: monotone in the
grade, a unit `⊤ ≤ ν_e`, and a multiplication `ν_a ⊗ ν_b ≤ ν_{a⊕b}`. Both
sides are preorders, so the coherence laws of a lax monoidal functor hold
automatically; the content is the existence of the unit and multiplication.
For upward-closed frames, being lax monoidal is exactly Mono, N at the unit
and graded C (`gnsLax_iff`), and the computed frame, shifted by its constant
7, is lax monoidal for `(ℕ, ≤, +, 0)` (`gnsNu_lax`).

* `GnsNb`, `gnsNbMap`, `gnsNbMap_id`, `gnsNbMap_comp`, `gnsNbUp`, `gnsNbMap_up`
* `GnsFrame.coalg`, `gnsNu_coalg_up`, **`GnsFrame.Hom`**, `gnsHom_id`, `gnsHom_comp`
* **`gnsSat_hom`**               **`F.Hom F' f → (∀ i w, V i w ↔ V' i (f w)) →
                                  (gnsSat F V φ w ↔ gnsSat F' V' φ (f w))`**
* `gnsPt`, **`gnsNu_hom_pt`**
* `gnsNbEta`, `gnsNbMu`, `gnsNbMu_eta`, `gnsNbMu_mapEta`, `gnsNbMu_assoc`, `gnsNbEta_nat`, `gnsNbMu_nat`
* `gnsKl`, `gnsKl_box`, `gnsRefl_eta`, **`gnsKl_le`**, **`gnsNu_kl`**
                                  **`(∀ A, gnsKl (gnsNu.nb r) (gnsNu.nb s) w A → gnsNu.nb (r + s) w A) ∧
                                  ¬ (∀ A, gnsNbEta w A → gnsNu.nb 0 w A)`**
* `gnsNbLe`, `gnsNbMeet`, `gnsNbTop`, `gnsNbMeet_up`, `gnsNbMeet_mono`, `gnsNbMeet_assoc`,
  `gnsNbMeet_assoc'`, `gnsNbMeet_comm`, `gnsNbTop_meet`, `gnsNbMeet_top`, `gnsNbMap_meet`,
  `gnsNbMap_top`
* **`GnsLax`**, **`gnsLax_iff`**   **`F.Up → (GnsLax Gr F.nb ↔ F.Mono Gr ∧ F.Top Gr.unit ∧ F.Conj Gr)`**
* **`gnsNu_lax`**                **`GnsLax gnsNatGr (gnsShift gnsNu 7).nb`**

Not proved here. This is not a graded monad in the sense of Dorsch, Milius
and Schröder: their graded monads are lax monoidal functors from the grades
into endofunctors under composition, and their graded semantics pairs a
coalgebra with such a monad, grading by depth of observation. Here the target
is the preorder of coalgebra structures on one carrier under `⊗`, and the
grade is a budget; only the lax monoidal shape is shared, and no graded monad
on types is constructed that the computed frame is a coalgebra for. For
Kleisli composition the grading has a multiplication and no unit, so it is
not a graded monad in that direction either. Final coalgebras, bisimulations,
and the converse of `gnsSat_hom` (frames with the same theory are related by
morphisms) are not treated. `gnsNbMap` is shown lax monoidal only; the
converse inclusions are not proved. The only morphism exhibited out of the
computed frame is the one onto a point.
-/
import TreeCalculus.GatGradedNbhdTree

namespace TreeCalculus
namespace Gat

/-! ## The double contravariant powerset functor -/

/-- **Neighbourhood systems on `X`**: `𝒩 X = (X → Prop) → Prop`. -/
def GnsNb (X : Type) : Type := (X → Prop) → Prop

/-- **The functor on maps**: `B ∈ 𝒩 f N` iff `f⁻¹ B ∈ N`. -/
def gnsNbMap {X Y : Type} (f : X → Y) (N : GnsNb X) : GnsNb Y :=
  fun B => N (fun x => B (f x))

theorem gnsNbMap_id {X : Type} (N : GnsNb X) : gnsNbMap (fun x => x) N = N := rfl

theorem gnsNbMap_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) (N : GnsNb X) :
    gnsNbMap (fun x => g (f x)) N = gnsNbMap g (gnsNbMap f N) := rfl

/-- Upward closed (monotone) neighbourhood systems. -/
def gnsNbUp {X : Type} (N : GnsNb X) : Prop :=
  ∀ A B : X → Prop, (∀ x, A x → B x) → N A → N B

theorem gnsNbMap_up {X Y : Type} {f : X → Y} {N : GnsNb X} (h : gnsNbUp N) :
    gnsNbUp (gnsNbMap f N) :=
  fun _ _ hAB hA => h _ _ (fun x hx => hAB (f x) hx) hA

/-! ## Graded frames as families of coalgebras -/

/-- **A graded frame at grade `g` is a coalgebra** `W → 𝒩 W`. -/
def GnsFrame.coalg {G W : Type} (F : GnsFrame G W) (g : G) : W → GnsNb W := F.nb g

/-- The computed frame's coalgebras are monotone. -/
theorem gnsNu_coalg_up (r : Nat) (w : Tree) : gnsNbUp (gnsNu.coalg r w) :=
  fun _ _ hAB hA => gnsNu_up hAB hA

/-- **A morphism of graded frames**: the coalgebra square commutes at every
grade, `F'.nb g ∘ f = 𝒩 f ∘ F.nb g`. -/
def GnsFrame.Hom {G W W' : Type} (F : GnsFrame G W) (F' : GnsFrame G W') (f : W → W') :
    Prop :=
  ∀ g w, F'.nb g (f w) = gnsNbMap f (F.nb g w)

theorem gnsHom_id {G W : Type} (F : GnsFrame G W) : F.Hom F (fun w => w) :=
  fun _ _ => rfl

theorem gnsHom_comp {G W W' W'' : Type} {F : GnsFrame G W} {F' : GnsFrame G W'}
    {F'' : GnsFrame G W''} {f : W → W'} {f' : W' → W''} (h1 : F.Hom F' f) (h2 : F'.Hom F'' f') :
    F.Hom F'' (fun w => f' (f w)) := by
  intro g w
  rw [h2 g (f w), h1 g w]
  rfl

/-- **Truth is invariant under morphisms of graded frames.** -/
theorem gnsSat_hom {G W W' : Type} {F : GnsFrame G W} {F' : GnsFrame G W'} {f : W → W'}
    (hf : F.Hom F' f) {V : Nat → W → Prop} {V' : Nat → W' → Prop}
    (hV : ∀ i w, V i w ↔ V' i (f w)) (φ : GnsFm G) :
    ∀ w, gnsSat F V φ w ↔ gnsSat F' V' φ (f w) := by
  induction φ with
  | var i => exact hV i
  | top => intro w; exact Iff.rfl
  | bot => intro w; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro w
    show (gnsSat F V φ w → gnsSat F V ψ w) ↔ (gnsSat F' V' φ (f w) → gnsSat F' V' ψ (f w))
    exact ⟨fun h a => (ih2 w).1 (h ((ih1 w).2 a)), fun h a => (ih2 w).2 (h ((ih1 w).1 a))⟩
  | cnj φ ψ ih1 ih2 =>
    intro w
    show (gnsSat F V φ w ∧ gnsSat F V ψ w) ↔ (gnsSat F' V' φ (f w) ∧ gnsSat F' V' ψ (f w))
    exact ⟨fun h => ⟨(ih1 w).1 h.1, (ih2 w).1 h.2⟩, fun h => ⟨(ih1 w).2 h.1, (ih2 w).2 h.2⟩⟩
  | box g φ ih =>
    intro w
    show F.nb g w (fun v => gnsSat F V φ v) ↔ F'.nb g (f w) (fun v => gnsSat F' V' φ v)
    rw [hf g w]
    show F.nb g w (fun v => gnsSat F V φ v) ↔ F.nb g w (fun v => gnsSat F' V' φ (f v))
    have e : (fun v => gnsSat F V φ v) = (fun v => gnsSat F' V' φ (f v)) :=
      funext fun v => propext (ih v)
    exact Iff.of_eq (congrArg (F.nb g w) e)

/-- The one-point frame whose only neighbourhood at grade `r ≥ 1` is the whole
space, and which has none at grade `0`. -/
def gnsPt : GnsFrame Nat Unit := ⟨fun r _ B => 1 ≤ r ∧ B ()⟩

/-- **The computed frame maps onto the one-point frame**: an all-or-nothing
set is a neighbourhood at budget `r` exactly when `r ≥ 1` and it is all. -/
theorem gnsNu_hom_pt : gnsNu.Hom gnsPt (fun _ => ()) := by
  intro r w
  funext B
  apply propext
  show (1 ≤ r ∧ B ()) ↔ gnsNu.nb r w (fun _ => B ())
  constructor
  · rintro ⟨hr, hB⟩
    exact gnsNu_up (fun _ _ => hB) (gnsNu_mono (show 1 ≤ r from hr) (gnsNu_top w))
  · intro h
    refine ⟨?_, gnsNu_refl h⟩
    rcases r with _ | r
    · exact absurd h (gnsNu_zero w _)
    · omega

/-! ## The neighbourhood monad and Kleisli composition of grades -/

/-- The unit of the neighbourhood monad: the principal system of `x`. -/
def gnsNbEta {X : Type} (x : X) : GnsNb X := fun A => A x

/-- The multiplication: `A ∈ μ Φ` iff `{N | A ∈ N} ∈ Φ`. -/
def gnsNbMu {X : Type} (Φ : GnsNb (GnsNb X)) : GnsNb X := fun A => Φ (fun N => N A)

theorem gnsNbMu_eta {X : Type} (N : GnsNb X) : gnsNbMu (gnsNbEta N) = N := rfl

theorem gnsNbMu_mapEta {X : Type} (N : GnsNb X) : gnsNbMu (gnsNbMap gnsNbEta N) = N := rfl

theorem gnsNbMu_assoc {X : Type} (Ψ : GnsNb (GnsNb (GnsNb X))) :
    gnsNbMu (gnsNbMu Ψ) = gnsNbMu (gnsNbMap gnsNbMu Ψ) := rfl

theorem gnsNbEta_nat {X Y : Type} (f : X → Y) (x : X) :
    gnsNbMap f (gnsNbEta x) = gnsNbEta (f x) := rfl

theorem gnsNbMu_nat {X Y : Type} (f : X → Y) (Φ : GnsNb (GnsNb X)) :
    gnsNbMap f (gnsNbMu Φ) = gnsNbMu (gnsNbMap (gnsNbMap f) Φ) := rfl

/-- Kleisli composition, `k₁` then `k₂`: `X ∈ (k₁ ; k₂)(w)` iff
`{v | X ∈ k₂ v} ∈ k₁ w`. -/
def gnsKl {W : Type} (k1 k2 : W → GnsNb W) : W → GnsNb W :=
  fun w => gnsNbMu (gnsNbMap k2 (k1 w))

/-- Nested boxes are Kleisli composition: `w ⊨ □_a □_b φ` iff the truth set
of `φ` is in `(ν_a ; ν_b)(w)`. -/
theorem gnsKl_box {G W : Type} (F : GnsFrame G W) (V : Nat → W → Prop) (a b : G)
    (φ : GnsFm G) (w : W) :
    gnsSat F V (.box a (.box b φ)) w ↔ gnsKl (F.nb a) (F.nb b) w (fun v => gnsSat F V φ v) :=
  Iff.rfl

/-- **The unit goes the other way**: T says `ν_g ≤ η`. -/
theorem gnsRefl_eta {G W : Type} {F : GnsFrame G W} (hT : F.Refl) (g : G) (w : W) :
    ∀ A, F.nb g w A → gnsNbEta w A :=
  fun _ h => hT h

/-- **Kleisli multiplication**: with T and M, `ν_a ; ν_b ≤ ν_a`. -/
theorem gnsKl_le {G W : Type} {F : GnsFrame G W} (hT : F.Refl) (hU : F.Up) (a b : G) (w : W) :
    ∀ A, gnsKl (F.nb a) (F.nb b) w A → F.nb a w A :=
  fun _ h => hU (fun _ hv => hT hv) h

/-- **For computed budgets, `ν_r ; ν_s ≤ ν_{r+s}`** (`□_r □_s φ → □_{r+s} φ`),
while `η ≤ ν₀` fails: the grading is lax for Kleisli composition but has no
unit there. -/
theorem gnsNu_kl (r s : Nat) (w : Tree) :
    (∀ A, gnsKl (gnsNu.nb r) (gnsNu.nb s) w A → gnsNu.nb (r + s) w A) ∧
      ¬ (∀ A, gnsNbEta w A → gnsNu.nb 0 w A) := by
  refine ⟨fun A h => gnsNu_mono (show r ≤ r + s by omega) (gnsKl_le gnsNu_refl gnsNu_up r s w A h),
    fun h => gnsNu_zero w _ (h (fun v => v = w) rfl)⟩

/-! ## The monoidal preorder of neighbourhood systems -/

section Meet

variable {X : Type}

/-- Inclusion of neighbourhood systems. -/
def gnsNbLe (N M : GnsNb X) : Prop := ∀ A, N A → M A

/-- **Conjunction of neighbourhood systems**: `C ∈ N ⊗ M` iff `C` contains
`A ∩ B` for some `A ∈ N`, `B ∈ M`. -/
def gnsNbMeet (N M : GnsNb X) : GnsNb X :=
  fun C => ∃ A B, N A ∧ M B ∧ ∀ x, A x → B x → C x

/-- The unit: only the whole space. -/
def gnsNbTop : GnsNb X := fun C => ∀ x, C x

theorem gnsNbMeet_up (N M : GnsNb X) : gnsNbUp (gnsNbMeet N M) :=
  fun _ _ hCD ⟨A, B, hA, hB, h⟩ => ⟨A, B, hA, hB, fun x a b => hCD x (h x a b)⟩

theorem gnsNbMeet_mono {N N' M M' : GnsNb X} (h1 : gnsNbLe N N') (h2 : gnsNbLe M M') :
    gnsNbLe (gnsNbMeet N M) (gnsNbMeet N' M') :=
  fun _ ⟨A, B, hA, hB, h⟩ => ⟨A, B, h1 A hA, h2 B hB, h⟩

theorem gnsNbMeet_assoc (N M L : GnsNb X) :
    gnsNbLe (gnsNbMeet (gnsNbMeet N M) L) (gnsNbMeet N (gnsNbMeet M L)) := by
  rintro C ⟨A, B, ⟨A1, A2, h1, h2, hA⟩, hB, hC⟩
  exact ⟨A1, fun x => A2 x ∧ B x, h1, ⟨A2, B, h2, hB, fun x a b => ⟨a, b⟩⟩,
    fun x a ab => hC x (hA x a ab.1) ab.2⟩

theorem gnsNbMeet_assoc' (N M L : GnsNb X) :
    gnsNbLe (gnsNbMeet N (gnsNbMeet M L)) (gnsNbMeet (gnsNbMeet N M) L) := by
  rintro C ⟨A, B, hA, ⟨B1, B2, h1, h2, hB⟩, hC⟩
  exact ⟨fun x => A x ∧ B1 x, B2, ⟨A, B1, hA, h1, fun x a b => ⟨a, b⟩⟩, h2,
    fun x ab b => hC x ab.1 (hB x ab.2 b)⟩

theorem gnsNbMeet_comm (N M : GnsNb X) : gnsNbLe (gnsNbMeet N M) (gnsNbMeet M N) :=
  fun _ ⟨A, B, hA, hB, h⟩ => ⟨B, A, hB, hA, fun x b a => h x a b⟩

theorem gnsNbTop_meet {N : GnsNb X} (hN : gnsNbUp N) :
    gnsNbLe (gnsNbMeet gnsNbTop N) N ∧ gnsNbLe N (gnsNbMeet gnsNbTop N) := by
  constructor
  · rintro C ⟨A, B, hA, hB, h⟩
    exact hN B C (fun x b => h x (hA x) b) hB
  · intro C hC
    exact ⟨fun _ => True, C, fun _ => trivial, hC, fun _ _ c => c⟩

theorem gnsNbMeet_top {N : GnsNb X} (hN : gnsNbUp N) :
    gnsNbLe (gnsNbMeet N gnsNbTop) N ∧ gnsNbLe N (gnsNbMeet N gnsNbTop) := by
  constructor
  · rintro C ⟨A, B, hA, hB, h⟩
    exact hN A C (fun x a => h x a (hB x)) hA
  · intro C hC
    exact ⟨C, fun _ => True, hC, fun _ => trivial, fun _ c _ => c⟩

end Meet

/-- The functor is lax monoidal for `⊗`. -/
theorem gnsNbMap_meet {X Y : Type} (f : X → Y) (N M : GnsNb X) :
    gnsNbLe (gnsNbMeet (gnsNbMap f N) (gnsNbMap f M)) (gnsNbMap f (gnsNbMeet N M)) :=
  fun _ ⟨A, B, hA, hB, h⟩ =>
    ⟨fun x => A (f x), fun x => B (f x), hA, hB, fun x a b => h (f x) a b⟩

theorem gnsNbMap_top {X Y : Type} (f : X → Y) :
    gnsNbLe (gnsNbTop : GnsNb Y) (gnsNbMap f (gnsNbTop : GnsNb X)) :=
  fun _ h x => h (f x)

/-! ## The grading as a lax monoidal map -/

/-- **A lax monoidal map from the grades** to coalgebra structures on `W`
under `⊗`, pointwise: monotone in the grade, with a unit and a
multiplication. -/
structure GnsLax {G W : Type} (Gr : GnsGr G) (ν : G → W → GnsNb W) : Prop where
  mono : ∀ {a b : G}, Gr.le a b → ∀ w, gnsNbLe (ν a w) (ν b w)
  unit : ∀ w, gnsNbLe gnsNbTop (ν Gr.unit w)
  mult : ∀ a b w, gnsNbLe (gnsNbMeet (ν a w) (ν b w)) (ν (Gr.op a b) w)

/-- **For upward-closed frames, lax monoidal is exactly Mono, N at the unit
and graded C.** -/
theorem gnsLax_iff {G W : Type} {Gr : GnsGr G} {F : GnsFrame G W} (hU : F.Up) :
    GnsLax Gr F.nb ↔ F.Mono Gr ∧ F.Top Gr.unit ∧ F.Conj Gr := by
  constructor
  · intro h
    refine ⟨fun hab hX => h.mono hab _ _ hX, fun w => h.unit w _ (fun _ => trivial), ?_⟩
    intro a b w X Y hX hY
    exact h.mult a b w (fun v => X v ∧ Y v) ⟨X, Y, hX, hY, fun _ x y => ⟨x, y⟩⟩
  · rintro ⟨hM, hN, hC⟩
    refine ⟨fun hab _ _ hX => hM hab hX, fun w C hC' => hU (fun v _ => hC' v) (hN w), ?_⟩
    rintro a b w C ⟨A, B, hA, hB, h⟩
    exact hU (fun v hv => h v (And.left hv) (And.right hv)) (hC hA hB)

/-- **The computed frame, shifted by 7, is lax monoidal for `(ℕ, ≤, +, 0)`.** -/
theorem gnsNu_lax : GnsLax gnsNatGr (gnsShift gnsNu 7).nb :=
  (gnsLax_iff gnsNu_budget.up).2 ⟨gnsNu_budget.mono, gnsNu_budget.top, gnsNu_budget.conj⟩

end Gat
end TreeCalculus

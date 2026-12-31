/-
# A graded monad of budgeted neighbourhoods, and the computed frame as a lax graded coalgebra

`GatGradedNbhdCoalg` read nested boxes as Kleisli composition for the
(ungraded) neighbourhood monad and noted that this is not a graded monad in
the sense of Dorsch, Milius and Schröder (Definition 3.1 of "Graded monads and
graded logics for the linear time – branching time spectrum", CONCUR 2019).
This module constructs one, from neighbourhood systems whose sets carry costs,
and determines exactly how the frame computed by trees sits in it.

**Graded monads.** `GncGradedMonad` states the definition for grades
`(ℕ, +, 0)`, on Lean's types: functors `M r` (`map`, with `map_id`,
`map_comp`), a unit `η : X → M 0 X` and multiplications
`μ : M r (M s X) → M (r + s) X`, both natural (`eta_nat`, `mu_nat`), with the
two unit laws and associativity (`unit_left`, `unit_right`, `assoc`; the grade
equations `0 + r = r` and `(r + s) + t = r + (s + t)` are crossed by `cast`),
and in addition graded monotonicity: maps `M r → M s` for `r ≤ s`, functorial
in the order, natural, and compatible with `μ` (`le_refl`, `le_trans`,
`le_nat`, `le_mu`).

**Budgeted neighbourhoods.** `GncM r X` is the set of neighbourhood systems on
`X × ℕ` (a world with the budget spent reaching it) that only look at costs at
most `r`: `N A ↔ N (A ∩ {cost ≤ r})` (`gncSupp`). The unit is
`η x = {A | (x, 0) ∈ A}`; the multiplication runs the outer system and then the
inner one, adding the costs:

  `A ∈ μ Φ  ⟺  {(N, c) | {(x, c') | (x, c' + c) ∈ A} ∈ N} ∈ Φ`.

This is the continuation monad with answers in `Prop`, transformed by the
writer monad of costs, cut down to bounded costs; costs at most `r` and `s`
compose to costs at most `r + s` (`gncMu_supp`). All the laws hold
(`gncBudgetMonad`). The grading is not trivial: the system `{A | ((), 1) ∈ A}`
lies in `M 1` and not in `M 0` (`gncM_grade_strict`).

**The computed frame in it.** Any frame graded by `ℕ` gives maps
`γ_r : W → M_r W`, `γ_r(w) = {A | ∃ c ≤ r, {v | (v, c) ∈ A} ∈ ν_c(w)}`
(`gncGam`). For a monotone frame `γ` loses nothing: `ν_r(w)` is recovered as
the sets `X` with `X × ℕ ∈ γ_r(w)` (`gncGam_box`), and nested boxes are the
graded Kleisli composite, `w ⊨ □_r □_s φ` iff `|φ| × ℕ ∈ (γ_r ;; γ_s)(w)`
(`gncGam_kl`, `gncGam_sat`). With Mono and T, `γ` is monotone in the grade and
has a lax multiplication `γ_r ;; γ_s ≤ γ_{r+s}`, but its unit goes the other
way, `γ_0 ≤ η` (`gncGam_mult`, `gncGam_counit`, bundled as `GncLaxCoalg`,
`gncGam_lax`). This is the structure that holds; a strict graded coalgebra
(`γ_0 = η`, `γ_r ;; γ_s = γ_{r+s}`) fails in both laws.

* **The unit fails, for a precise reason.** In a frame with T, `γ_0 = η`
  holds iff grade 0 certifies every true membership for free:
  `X w → X ∈ ν_0(w)` (`gncGam_unit_iff`). The computed frame has no
  neighbourhood at budget 0, so `γ_0(w) ≠ η(w)` at every world
  (`gncNu_unit_fails`); the shifted frame has only the whole space at grade 0,
  so it fails too (`gncNuS_unit_fails`). Since the depth-`0` iterate of a
  one-step map in Dorsch–Milius–Schröder's construction is always `η`, the
  budget family is not the family of iterates of any one-step map into this
  graded monad (an argument in prose; the iterates are not defined here).
* **The multiplication is not strict.** `γ_{10+3}(w₀)` contains `(X ∩ Y) × ℕ`
  and `(γ_{10} ;; γ_3)(w₀)` does not, for the world and sets of
  `gnsNu_not_max` (`gncNu_mult_fails`); in the shifted frame the same happens
  at `(10, 10)` (`gncNuS_mult_fails`). The missing inclusion
  `γ_{r+s} ≤ γ_r ;; γ_s` is a splitting form of graded 4.

* **`GncGradedMonad`**, `gncSupp`, **`GncM`**, `gncCongr`, `gncMap`, `gncEta`, `gncMu_supp`,
  **`gncMu`**, `gncSupp_le`, `gncLe`
* `gncMap_id`, `gncMap_comp`, `gncEta_nat`, `gncMu_nat`, **`gncMu_eta`**, **`gncMu_mapEta`**,
  **`gncMu_assoc`**, `gncLe_refl`, `gncLe_trans`, `gncLe_nat`, **`gncLe_mu`**, `gncCast_val`
* **`gncBudgetMonad : GncGradedMonad`**, `gncM_grade_strict`
* `gncGam`, `gncKl`, **`gncGam_box`**, **`gncGam_kl`**, `gncGam_sat`
* **`gncGam_mult`**               **`F.Mono → F.Refl → (γ_r ;; γ_s)(w) ≤ γ_{r+s}(w)`**
* `gncGam_counit`, `gncGam_le`, `GncLaxCoalg`, **`gncGam_lax`**, `gncNu_lax`, `gncNuS_lax`
* **`gncGam_unit_iff`**           **`F.Refl → ((∀ w, γ_0(w) = η(w)) ↔ ∀ w X, X w → X ∈ ν_0(w))`**
* **`gncNu_unit_fails`**, `gncNuS_unit_fails`, **`gncNu_mult_fails`**, `gncNuS_mult_fails`

Not proved here. Dorsch, Milius and Schröder pair a graded monad with a
coalgebra `γ : W → G W` and a map `α : G → M_1`, and grade by depth of
observation; no such `α` is given here, and the budget family `γ_r` is
compared with the graded monad's own Kleisli structure instead. Their graded
logics (graded algebras, the canonical graded logic, expressiveness) are not
constructed for `GncM`. The monad laws are stated for the underlying
neighbourhood systems through `cast` along the grade equations, as the
dependent types require; nothing is claimed about a graded monad on a category
other than Lean's types, and monotone (upward closed) systems are not singled
out as a sub-graded monad. Whether the computed frame satisfies the strict
multiplication at other grades, or a splitting form of graded 4 at any grades,
is not determined (see `GatGradedNbhdCompAx`).
-/
import TreeCalculus.GatGradedNbhdCompAx

namespace TreeCalculus
namespace Gat

/-! ## Graded monads -/

/-- **A graded monad on Lean's types** in the sense of Dorsch, Milius and
Schröder (Definition 3.1), for grades `(ℕ, +, 0)`, with graded monotonicity
for the order of `ℕ`. Grade equations are crossed by `cast`. -/
structure GncGradedMonad where
  M : Nat → Type → Type
  map : {r : Nat} → {X Y : Type} → (X → Y) → M r X → M r Y
  eta : {X : Type} → X → M 0 X
  mu : {r s : Nat} → {X : Type} → M r (M s X) → M (r + s) X
  le : {r s : Nat} → {X : Type} → r ≤ s → M r X → M s X
  map_id : ∀ {r : Nat} {X : Type} (m : M r X), map (fun x => x) m = m
  map_comp : ∀ {r : Nat} {X Y Z : Type} (f : X → Y) (g : Y → Z) (m : M r X),
    map (fun x => g (f x)) m = map g (map f m)
  eta_nat : ∀ {X Y : Type} (f : X → Y) (x : X), map f (eta x) = eta (f x)
  mu_nat : ∀ {r s : Nat} {X Y : Type} (f : X → Y) (m : M r (M s X)),
    map f (mu m) = mu (map (map f) m)
  unit_left : ∀ {r : Nat} {X : Type} (m : M r X),
    cast (congrArg (fun k => M k X) (Nat.zero_add r)) (mu (eta m)) = m
  unit_right : ∀ {r : Nat} {X : Type} (m : M r X),
    cast (congrArg (fun k => M k X) (Nat.add_zero r)) (mu (map eta m)) = m
  assoc : ∀ {r s t : Nat} {X : Type} (m : M r (M s (M t X))),
    cast (congrArg (fun k => M k X) (Nat.add_assoc r s t)) (mu (mu m)) = mu (map mu m)
  le_refl : ∀ {r : Nat} {X : Type} (m : M r X), le (Nat.le_refl r) m = m
  le_trans : ∀ {r s t : Nat} {X : Type} (h1 : r ≤ s) (h2 : s ≤ t) (m : M r X),
    le (Nat.le_trans h1 h2) m = le h2 (le h1 m)
  le_nat : ∀ {r s : Nat} {X Y : Type} (h : r ≤ s) (f : X → Y) (m : M r X),
    le h (map f m) = map f (le h m)
  le_mu : ∀ {r r' s s' : Nat} {X : Type} (hr : r ≤ r') (hs : s ≤ s') (m : M r (M s X)),
    le (Nat.add_le_add hr hs) (mu m) = mu (le hr (map (le hs) m))

/-! ## Budgeted neighbourhood systems -/

/-- `N` only looks at costs at most `r`. -/
def gncSupp {X : Type} (r : Nat) (N : (X × Nat → Prop) → Prop) : Prop :=
  ∀ A : X × Nat → Prop, N A ↔ N (fun p => A p ∧ p.2 ≤ r)

/-- **Budgeted neighbourhood systems at grade `r`**: neighbourhood systems on
`X × ℕ` supported on costs at most `r`. -/
abbrev GncM (r : Nat) (X : Type) : Type :=
  {N : (X × Nat → Prop) → Prop // gncSupp r N}

/-- A neighbourhood system does not distinguish sets with the same members. -/
theorem gncCongr {X : Type} (N : (X → Prop) → Prop) {A B : X → Prop} (h : ∀ x, A x ↔ B x) :
    N A ↔ N B := by
  have e : A = B := funext fun x => propext (h x)
  rw [e]

/-- The functor on maps: `B ∈ M f N` iff `(f × id)⁻¹ B ∈ N`. -/
def gncMap {X Y : Type} {r : Nat} (f : X → Y) (N : GncM r X) : GncM r Y :=
  ⟨fun B => N.1 (fun p => B (f p.1, p.2)), fun B => N.2 (fun p => B (f p.1, p.2))⟩

/-- The unit: `η x = {A | (x, 0) ∈ A}`. -/
def gncEta {X : Type} (x : X) : GncM 0 X :=
  ⟨fun A => A (x, 0), fun _ => ⟨fun h => ⟨h, Nat.le_refl 0⟩, fun h => h.1⟩⟩

/-- Costs at most `r` then at most `s` add up to at most `r + s`. -/
theorem gncMu_supp {X : Type} {r s : Nat} (Φ : GncM r (GncM s X)) :
    gncSupp (r + s) (fun A => Φ.1 (fun p => p.1.1 (fun q => A (q.1, q.2 + p.2)))) := by
  intro A
  have key : ∀ p : GncM s X × Nat,
      (p.1.1 (fun q => A (q.1, q.2 + p.2)) ∧ p.2 ≤ r) ↔
        (p.1.1 (fun q => A (q.1, q.2 + p.2) ∧ q.2 + p.2 ≤ r + s) ∧ p.2 ≤ r) := by
    intro p
    have inner : p.2 ≤ r → ∀ q : X × Nat,
        (A (q.1, q.2 + p.2) ∧ q.2 ≤ s) ↔ ((A (q.1, q.2 + p.2) ∧ q.2 + p.2 ≤ r + s) ∧ q.2 ≤ s) :=
      fun hp q => ⟨fun h => ⟨⟨h.1, by omega⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    constructor
    · intro h
      exact ⟨(p.1.2 _).2 ((gncCongr p.1.1 (inner h.2)).1 ((p.1.2 _).1 h.1)), h.2⟩
    · intro h
      exact ⟨(p.1.2 _).2 ((gncCongr p.1.1 (inner h.2)).2 ((p.1.2 _).1 h.1)), h.2⟩
  exact (Φ.2 _).trans ((gncCongr Φ.1 key).trans (Φ.2 _).symm)

/-- **The multiplication**: run the outer system, then the inner one, adding
the costs. -/
def gncMu {X : Type} {r s : Nat} (Φ : GncM r (GncM s X)) : GncM (r + s) X :=
  ⟨fun A => Φ.1 (fun p => p.1.1 (fun q => A (q.1, q.2 + p.2))), gncMu_supp Φ⟩

theorem gncSupp_le {X : Type} {r s : Nat} (h : r ≤ s) {N : (X × Nat → Prop) → Prop}
    (hN : gncSupp r N) : gncSupp s N := by
  intro A
  have key : ∀ p : X × Nat, (A p ∧ p.2 ≤ r) ↔ ((A p ∧ p.2 ≤ s) ∧ p.2 ≤ r) :=
    fun p => ⟨fun h' => ⟨⟨h'.1, by omega⟩, h'.2⟩, fun h' => ⟨h'.1.1, h'.2⟩⟩
  exact (hN A).trans ((gncCongr N key).trans (hN _).symm)

/-- **Graded monotonicity**: a system supported on costs at most `r` is
supported on costs at most `s ≥ r`. -/
def gncLe {X : Type} {r s : Nat} (h : r ≤ s) (N : GncM r X) : GncM s X :=
  ⟨N.1, gncSupp_le h N.2⟩

/-! ## The laws -/

theorem gncMap_id {X : Type} {r : Nat} (N : GncM r X) : gncMap (fun x => x) N = N := rfl

theorem gncMap_comp {X Y Z : Type} {r : Nat} (f : X → Y) (g : Y → Z) (N : GncM r X) :
    gncMap (fun x => g (f x)) N = gncMap g (gncMap f N) := rfl

theorem gncEta_nat {X Y : Type} (f : X → Y) (x : X) : gncMap f (gncEta x) = gncEta (f x) := rfl

theorem gncMu_nat {X Y : Type} {r s : Nat} (f : X → Y) (Φ : GncM r (GncM s X)) :
    gncMap f (gncMu Φ) = gncMu (gncMap (gncMap f) Φ) := rfl

/-- **Left unit**: `μ (η N) = N`. -/
theorem gncMu_eta {X : Type} {r : Nat} (N : GncM r X) : (gncMu (gncEta N)).1 = N.1 := rfl

/-- **Right unit**: `μ (M η N) = N`. -/
theorem gncMu_mapEta {X : Type} {r : Nat} (N : GncM r X) : (gncMu (gncMap gncEta N)).1 = N.1 := by
  funext A
  show N.1 (fun p => A (p.1, 0 + p.2)) = N.1 A
  exact congrArg N.1 (funext fun p => by rw [Nat.zero_add])

/-- **Associativity**: `μ (μ Ψ) = μ (M μ Ψ)`. -/
theorem gncMu_assoc {X : Type} {r s t : Nat} (Ψ : GncM r (GncM s (GncM t X))) :
    (gncMu (gncMu Ψ)).1 = (gncMu (gncMap gncMu Ψ)).1 := by
  funext A
  show Ψ.1 (fun p => p.1.1 (fun q => q.1.1 (fun u => A (u.1, u.2 + (q.2 + p.2))))) =
    Ψ.1 (fun p => p.1.1 (fun q => q.1.1 (fun u => A (u.1, u.2 + q.2 + p.2))))
  exact congrArg Ψ.1 (funext fun p => congrArg p.1.1 (funext fun q =>
    congrArg q.1.1 (funext fun u => by rw [Nat.add_assoc])))

theorem gncLe_refl {X : Type} {r : Nat} (N : GncM r X) : gncLe (Nat.le_refl r) N = N := rfl

theorem gncLe_trans {X : Type} {r s t : Nat} (h1 : r ≤ s) (h2 : s ≤ t) (N : GncM r X) :
    gncLe (Nat.le_trans h1 h2) N = gncLe h2 (gncLe h1 N) := rfl

theorem gncLe_nat {X Y : Type} {r s : Nat} (h : r ≤ s) (f : X → Y) (N : GncM r X) :
    gncLe h (gncMap f N) = gncMap f (gncLe h N) := rfl

theorem gncLe_mu {X : Type} {r r' s s' : Nat} (hr : r ≤ r') (hs : s ≤ s') (Φ : GncM r (GncM s X)) :
    gncLe (Nat.add_le_add hr hs) (gncMu Φ) = gncMu (gncLe hr (gncMap (gncLe hs) Φ)) := rfl

/-- Casting along a grade equation does not change the system. -/
theorem gncCast_val {X : Type} {r r' : Nat} (h : r = r') (N : GncM r X) :
    (cast (congrArg (fun k => GncM k X) h) N).1 = N.1 := by
  subst h
  rfl

/-- **Budgeted neighbourhood systems form a graded monad.** -/
def gncBudgetMonad : GncGradedMonad where
  M := GncM
  map := gncMap
  eta := gncEta
  mu := gncMu
  le := gncLe
  map_id := gncMap_id
  map_comp := gncMap_comp
  eta_nat := gncEta_nat
  mu_nat := gncMu_nat
  unit_left := fun m => Subtype.ext ((gncCast_val (Nat.zero_add _) _).trans (gncMu_eta m))
  unit_right := fun m => Subtype.ext ((gncCast_val (Nat.add_zero _) _).trans (gncMu_mapEta m))
  assoc := fun m => Subtype.ext ((gncCast_val (Nat.add_assoc _ _ _) _).trans (gncMu_assoc m))
  le_refl := gncLe_refl
  le_trans := gncLe_trans
  le_nat := gncLe_nat
  le_mu := gncLe_mu

/-- **The grading is not trivial**: `{A | ((), 1) ∈ A}` is supported on costs
at most 1 and not on costs at most 0. -/
theorem gncM_grade_strict :
    gncSupp 1 (fun A : Unit × Nat → Prop => A ((), 1)) ∧
      ¬ gncSupp 0 (fun A : Unit × Nat → Prop => A ((), 1)) := by
  refine ⟨fun A => ⟨fun h => ⟨h, Nat.le_refl 1⟩, fun h => h.1⟩, fun h => ?_⟩
  have h1 := ((h (fun _ => True)).1 trivial).2
  exact Nat.not_succ_le_zero 0 h1

/-! ## Graded frames in the graded monad -/

theorem gncGam_supp {W : Type} (F : GnsFrame Nat W) (r : Nat) (w : W) :
    gncSupp r (fun A => ∃ c, c ≤ r ∧ F.nb c w (fun v => A (v, c))) := by
  intro A
  constructor
  · rintro ⟨c, hc, h⟩
    have e : ∀ v, A (v, c) ↔ (A (v, c) ∧ c ≤ r) := fun v => ⟨fun ha => ⟨ha, hc⟩, fun ha => ha.1⟩
    exact ⟨c, hc, (gncCongr (F.nb c w) e).1 h⟩
  · rintro ⟨c, hc, h⟩
    have e : ∀ v, A (v, c) ↔ (A (v, c) ∧ c ≤ r) := fun v => ⟨fun ha => ⟨ha, hc⟩, fun ha => ha.1⟩
    exact ⟨c, hc, (gncCongr (F.nb c w) e).2 h⟩

/-- **A graded frame as maps into the graded monad**:
`γ_r(w) = {A | ∃ c ≤ r, {v | (v, c) ∈ A} ∈ ν_c(w)}`. -/
def gncGam {W : Type} (F : GnsFrame Nat W) (r : Nat) (w : W) : GncM r W :=
  ⟨fun A => ∃ c, c ≤ r ∧ F.nb c w (fun v => A (v, c)), gncGam_supp F r w⟩

/-- Graded Kleisli composition: `k₁` then `k₂`. -/
def gncKl {W : Type} {r s : Nat} (k1 : W → GncM r W) (k2 : W → GncM s W) : W → GncM (r + s) W :=
  fun w => gncMu (gncMap k2 (k1 w))

/-- **`γ` recovers the frame**: `X ∈ ν_r(w)` iff `X × ℕ ∈ γ_r(w)`. -/
theorem gncGam_box {W : Type} {F : GnsFrame Nat W} (hM : F.Mono gnsNatGr) {r : Nat} {w : W}
    {X : W → Prop} : (gncGam F r w).1 (fun p => X p.1) ↔ F.nb r w X :=
  ⟨fun ⟨_, hc, h⟩ => hM hc h, fun h => ⟨r, Nat.le_refl r, h⟩⟩

/-- **Nested boxes are graded Kleisli composition.** -/
theorem gncGam_kl {W : Type} {F : GnsFrame Nat W} (hM : F.Mono gnsNatGr) {r s : Nat} {w : W}
    {X : W → Prop} :
    (gncKl (gncGam F r) (gncGam F s) w).1 (fun p => X p.1) ↔ F.nb r w (fun v => F.nb s v X) := by
  have e : ∀ v, (gncGam F s v).1 (fun p => X p.1) ↔ F.nb s v X := fun _ => gncGam_box hM
  exact (gncGam_box hM (X := fun v => (gncGam F s v).1 (fun p => X p.1))).trans
    (gncCongr (F.nb r w) e)

/-- `w ⊨ □_r □_s φ` iff `|φ| × ℕ ∈ (γ_r ;; γ_s)(w)`. -/
theorem gncGam_sat {W : Type} {F : GnsFrame Nat W} (hM : F.Mono gnsNatGr) (V : Nat → W → Prop)
    (r s : Nat) (φ : GnsFm Nat) (w : W) :
    gnsSat F V (.box r (.box s φ)) w ↔
      (gncKl (gncGam F r) (gncGam F s) w).1 (fun p => gnsSat F V φ p.1) :=
  (gncGam_kl hM).symm

/-- **Lax multiplication**: `γ_r ;; γ_s ≤ γ_{r+s}`. -/
theorem gncGam_mult {W : Type} {F : GnsFrame Nat W} (hM : F.Mono gnsNatGr) (hT : F.Refl)
    (r s : Nat) (w : W) (A : W × Nat → Prop) (h : (gncKl (gncGam F r) (gncGam F s) w).1 A) :
    (gncGam F (r + s) w).1 A := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := hT h
  exact ⟨c' + c, by omega, hM (show c' ≤ c' + c by omega) h'⟩

/-- **The unit goes the other way**: `γ_0 ≤ η`. -/
theorem gncGam_counit {W : Type} {F : GnsFrame Nat W} (hT : F.Refl) (w : W) (A : W × Nat → Prop)
    (h : (gncGam F 0 w).1 A) : (gncEta w).1 A := by
  obtain ⟨c, hc, h⟩ := h
  have e : c = 0 := Nat.le_zero.1 hc
  subst e
  exact hT h

/-- `γ` is monotone in the grade. -/
theorem gncGam_le {W : Type} {F : GnsFrame Nat W} {r s : Nat} (h : r ≤ s) (w : W)
    (A : W × Nat → Prop) (hA : (gncLe h (gncGam F r w)).1 A) : (gncGam F s w).1 A := by
  obtain ⟨c, hc, h'⟩ := hA
  exact ⟨c, Nat.le_trans hc h, h'⟩

/-- **The structure the computed frame has**: monotone in the grade, a lax
multiplication `γ_r ;; γ_s ≤ γ_{r+s}`, and a unit in the opposite direction
`γ_0 ≤ η`. -/
structure GncLaxCoalg {W : Type} (γ : (r : Nat) → W → GncM r W) : Prop where
  mono : ∀ {r s : Nat} (h : r ≤ s) (w : W) (A : W × Nat → Prop),
    (gncLe h (γ r w)).1 A → (γ s w).1 A
  mult : ∀ (r s : Nat) (w : W) (A : W × Nat → Prop), (gncKl (γ r) (γ s) w).1 A → (γ (r + s) w).1 A
  counit : ∀ (w : W) (A : W × Nat → Prop), (γ 0 w).1 A → (gncEta w).1 A

theorem gncGam_lax {W : Type} {F : GnsFrame Nat W} (hM : F.Mono gnsNatGr) (hT : F.Refl) :
    GncLaxCoalg (gncGam F) :=
  ⟨fun h w A hA => gncGam_le h w A hA, gncGam_mult hM hT, gncGam_counit hT⟩

theorem gncNu_lax : GncLaxCoalg (gncGam gnsNu) := gncGam_lax gnsNu_mono gnsNu_refl

theorem gncNuS_lax : GncLaxCoalg (gncGam (gnsShift gnsNu 7)) :=
  gncGam_lax gnsNu_budget.mono gnsNu_budget.refl

/-! ## The strict laws fail -/

/-- **The unit law holds exactly when grade 0 certifies every true membership.** -/
theorem gncGam_unit_iff {W : Type} {F : GnsFrame Nat W} (hT : F.Refl) :
    (∀ w, (gncGam F 0 w).1 = (gncEta w).1) ↔ ∀ (w : W) (X : W → Prop), X w → F.nb 0 w X := by
  constructor
  · intro h w X hX
    have h1 : (gncGam F 0 w).1 (fun p => X p.1) := by
      rw [h w]
      exact hX
    obtain ⟨c, hc, hc'⟩ := h1
    have e : c = 0 := Nat.le_zero.1 hc
    subst e
    exact hc'
  · intro h w
    funext A
    apply propext
    exact ⟨gncGam_counit hT w A, fun hA => ⟨0, Nat.le_refl 0, h w (fun v => A (v, 0)) hA⟩⟩

/-- **The computed frame fails the unit law at every world.** -/
theorem gncNu_unit_fails (w : Tree) : (gncGam gnsNu 0 w).1 ≠ (gncEta w).1 := by
  intro h
  have h1 : (gncGam gnsNu 0 w).1 (fun _ => True) := by
    rw [h]
    exact trivial
  obtain ⟨c, hc, hc'⟩ := h1
  have e : c = 0 := Nat.le_zero.1 hc
  subst e
  exact gnsNu_zero w _ hc'

/-- The shifted frame fails the unit law too. -/
theorem gncNuS_unit_fails : (gncGam (gnsShift gnsNu 7) 0 Tree.leaf).1 ≠ (gncEta Tree.leaf).1 := by
  intro h
  have h1 : (gncGam (gnsShift gnsNu 7) 0 Tree.leaf).1 (fun p => p.1 = Tree.leaf) := by
    rw [h]
    exact rfl
  obtain ⟨c, hc, hc'⟩ := h1
  rcases hc' with hall | ⟨r, hr, -⟩
  · have e : Tree.stem Tree.leaf = Tree.leaf := hall _
    cases e
  · omega

/-- **The multiplication is not strict in the computed frame**:
`γ_{10+3}(w₀) ≰ (γ_10 ;; γ_3)(w₀)`. -/
theorem gncNu_mult_fails :
    ¬ ∀ A, (gncGam gnsNu (10 + 3) gnsW0).1 A →
      (gncKl (gncGam gnsNu 10) (gncGam gnsNu 3) gnsW0).1 A := by
  intro h
  obtain ⟨-, -, hn, hy⟩ := gnsNu_not_max
  have h1 : (gncGam gnsNu (10 + 3) gnsW0).1 (fun p => gncXY p.1) := (gncGam_box gnsNu_mono).2 hy
  have h2 := (gncGam_kl gnsNu_mono).1 (h _ h1)
  exact hn (gnsNu_mono (Nat.le_max_left 3 3) (gnsNu_refl h2))

/-- The same in the shifted frame, at `(10, 10)`. -/
theorem gncNuS_mult_fails :
    ¬ ∀ A, (gncGam (gnsShift gnsNu 7) (10 + 10) gnsW0).1 A →
      (gncKl (gncGam (gnsShift gnsNu 7) 10) (gncGam (gnsShift gnsNu 7) 10) gnsW0).1 A := by
  intro h
  obtain ⟨h20, h10⟩ := gncW0_sep
  have h1 : (gncGam (gnsShift gnsNu 7) (10 + 10) gnsW0).1 (fun p => gncXY p.1) :=
    (gncGam_box gnsNu_budget.mono).2 h20
  exact h10 (gnsNu_budget.refl ((gncGam_kl gnsNu_budget.mono).1 (h _ h1)))

end Gat
end TreeCalculus

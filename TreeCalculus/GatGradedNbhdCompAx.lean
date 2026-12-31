/-
# Graded 4 and 5: frame conditions, collapse, and the computational frame

Graded forms of the modal axioms 4 and 5 for the graded neighbourhood logic of
`GatGradedNbhd`, with three grades each:

* graded 4 at `(a, b, c)`: `□_a φ → □_b □_c φ`,
* graded 5 at `(a, b, c)`: `¬□_a φ → □_b ¬□_c φ`.

**Correspondence.** Each corresponds exactly to its frame condition, in every
frame (`gnc4_iff`, `gnc5_iff`): `GncFour F a b c` (from `GatGradedNbhdComp`) says
`X ∈ ν_a(w) → {v | X ∈ ν_c(v)} ∈ ν_b(w)`, and `GncFive F a b c` says
`X ∉ ν_a(w) → {v | X ∉ ν_c(v)} ∈ ν_b(w)`. The logic with graded 4 axioms is
complete for these frame conditions (`gncPf_complete`).

**What the right shape is: T forces the grades.** In a frame with T and M,
graded 4 at `(a, b, c)` forces `ν_a ⊆ ν_b` and `ν_a ⊆ ν_c`
(`gncFour_collapse`), and graded 5 at `(a, b, c)` forces `ν_c ⊆ ν_a`
(`gncFive_collapse`). So a graded 4 that holds for every outer and inner grade,
for instance the additive shape `□_r φ → □_{r+s} □_s φ` for all `r` and `s`,
makes every grade certify the same sets (`gncFour_uniform`, `gncFour_add`), and
so does a uniform graded 5 (`gncFive_uniform`). In a frame whose grades matter,
graded 4 can hold only with `ν_a` below `ν_b` and `ν_c` (inner and outer grades
at least the antecedent's, up to collapse), and graded 5 only with `ν_c` below
`ν_a`.

**The computational frame.** In the frame `gnsShift gnsNu 7` computed by trees
(the one `GnsPf` is sound for), the world `w₀` and set `X ∩ Y` of
`GatGradedNbhdTree` separate grades 10 and 20 (`gncW0_sep`). Hence:

* graded 4 at `(20, b, c)` fails whenever `b ≤ 10` or `c ≤ 10`, for every
  other grade (`gncNu_not4`); in particular the additive shape
  `□₂₀ φ → □₃₀ □₁₀ φ` fails (`gncNu_not4_add`) and is not a theorem of
  `GnsPf` (`gncNu_not4_pf`);
* graded 5 at `(10, b, c)` fails whenever `c ≥ 20`, for every `b`
  (`gncNu_not5`);
* below the shift both hold, degenerately: at grades up to 7 the only
  neighbourhood is the whole space (`gncShift_low`), so graded 4 with `a ≤ 7`
  and graded 5 with `c ≤ 7` are valid (`gncNu_4_low`, `gncNu_5_low`).

**Graded 4 with an unbounded inner box holds.** The test that certifies `X` at
`w` within `a` steps also certifies, within the same `a` steps, the set of
worlds at which `X` is certified within some budget: every world it accepts is
accepted at some cost (`gncNu_four_inf`). Adjoining a grade `∞` to `ℕ`
(`gncInfGr` on `Option ℕ`, `none` for `∞`, absorbing for `+`) gives the frame
`gncNuInf`, which is a budget frame (`gncNuInf_budget`) validating graded 4 at
`(a, a, ∞)` for every `a` and at `(∞, ∞, ∞)` (`gncNuInf_four`), so the logic
`GncPf` with these axioms is sound for it (`gncNuInf_sound`), while graded 4
with the finite inner grade 10 fails at `(20, b, 10)` (`gncNuInf_not4`).
These positive results at `∞` are degenerate, though not by any fault of the
proofs: every tree `w` has an equality test of finite cost (`Programs`), which
accepts exactly `w` and so is sound for every `X` true at `w`. Hence `X ∈ ν_∞(w)`
holds exactly when `X w` does, `□_∞` is the identity on truth, and graded 4 at
`(a, a, ∞)` says only `□_a φ → □_a φ`. (This is an inference from the
equality test and determinism; it is not stated as a Lean theorem here.)

* `GncFive`, `gncAx4`, `gncAx5`, **`gnc4_iff`**, **`gnc5_iff`**
* **`gncFour_collapse`**         **`F.Refl → F.Up → GncFour F a b c → X ∈ ν_a(w) →
                                  X ∈ ν_b(w) ∧ X ∈ ν_c(w)`**
* **`gncFive_collapse`**         **`F.Refl → GncFive F a b c → X ∈ ν_c(w) → X ∈ ν_a(w)`**
* `gncFour_uniform`, **`gncFour_add`**, `gncFive_uniform`
* `gncXY`, **`gncW0_sep`**, **`gncNu_not4`**, `gncNu_not4_add`, **`gncNu_not4_pf`**, **`gncNu_not5`**
* `gncShift_low`, `gncNu_4_low`, `gncNu_5_low`
* **`gncNu_four_inf`**           **`gnsNu.nb a w X → gnsNu.nb a w {v | ∃ c, gnsNu.nb c v X}`**
* `gncInfLe`, `gncInfOp`, `gncInfGr`, `gncNuInf`, **`gncNuInf_budget`**, `gncInfS4`,
  **`gncNuInf_four`**, `gncNuInf_ax4`, **`gncNuInf_sound`**, `gncNuInf_not4`

Not proved here. The refutations in the computational frame are at the
specific grades where `gncW0_sep` separates `ν`; they rest on one world and the
exhaustive analysis of runs of cost at most 3 in `GatGradedNbhdTree`. That the
computational frame separates every pair of grades (so that 4 at `(a, b, c)`
fails for all `b < a`, and 5 for all `c > a`) is not proved: it needs lower
bounds on all tests at every budget. Whether graded 4 with a *finite* inner
grade `c ≥ a` holds in the computational frame for some outer grade `b` is
open; we expect it does with `b` linear in `a`, since a run within `a` steps
inspects only a bounded part of its input, but this locality of evaluation is
not formalized. Whether graded 5 holds at any `(a, b, c)` with `8 ≤ c ≤ a`
is open. With inner grade `∞`, since `□_∞` is the identity on truth (above),
graded 5 at `(∞, ∞, ∞)` reduces to `¬φ → ¬φ` and holds; the other cases with
inner grade `∞` are not studied. Graded 5 is not added to the
complete logic of `GatGradedNbhdComp`. The grade `∞` is adjoined by hand; it
is not a budget any run has.
-/
import TreeCalculus.GatGradedNbhdComp
import TreeCalculus.GatGradedNbhdTree

namespace TreeCalculus
namespace Gat

/-! ## The axioms and their frame conditions -/

/-- **The frame condition of graded 5 at `(a, b, c)`**:
`X ∉ ν_a(w) → {v | X ∉ ν_c(v)} ∈ ν_b(w)`. -/
def GncFive {G W : Type} (F : GnsFrame G W) (a b c : G) : Prop :=
  ∀ (w : W) (X : W → Prop), ¬ F.nb a w X → F.nb b w (fun v => ¬ F.nb c v X)

/-- Graded 4 at `(a, b, c)`: `□_a p → □_b □_c p`. -/
def gncAx4 {G : Type} (a b c : G) : GnsFm G :=
  .imp (.box a (.var 0)) (.box b (.box c (.var 0)))

/-- Graded 5 at `(a, b, c)`: `¬□_a p → □_b ¬□_c p`. -/
def gncAx5 {G : Type} (a b c : G) : GnsFm G :=
  .imp (.imp (.box a (.var 0)) .bot) (.box b (.imp (.box c (.var 0)) .bot))

section GncCorr

variable {G W : Type}

/-- **Graded 4 is its frame condition.** -/
theorem gnc4_iff (F : GnsFrame G W) (a b c : G) :
    GncFour F a b c ↔ gnsValid F (gncAx4 a b c) := by
  constructor
  · intro h V w hw
    exact h w _ hw
  · intro h w X hX
    exact h (gnsVal1 X) w hX

/-- **Graded 5 is its frame condition.** -/
theorem gnc5_iff (F : GnsFrame G W) (a b c : G) :
    GncFive F a b c ↔ gnsValid F (gncAx5 a b c) := by
  constructor
  · intro h V w hw
    exact h w _ hw
  · intro h w X hX
    exact h (gnsVal1 X) w hX

/-! ## T forces the grades -/

/-- **Graded 4 forces `ν_a ⊆ ν_b ∩ ν_c`** in a frame with T and M. -/
theorem gncFour_collapse {F : GnsFrame G W} (hT : F.Refl) (hU : F.Up) {a b c : G}
    (h : GncFour F a b c) {w : W} {X : W → Prop} (hX : F.nb a w X) :
    F.nb b w X ∧ F.nb c w X :=
  ⟨hU (fun _ hv => hT hv) (h w X hX), hT (h w X hX)⟩

/-- **Graded 5 forces `ν_c ⊆ ν_a`** in a frame with T. -/
theorem gncFive_collapse {F : GnsFrame G W} (hT : F.Refl) {a b c : G} (h : GncFive F a b c)
    {w : W} {X : W → Prop} (hX : F.nb c w X) : F.nb a w X :=
  Classical.byContradiction fun hn => hT (h w X hn) hX

/-- **A uniform graded 4 collapses the grading**: if for all `a`, `c` some `b`
validates graded 4 at `(a, b, c)`, then every grade certifies the same sets. -/
theorem gncFour_uniform {F : GnsFrame G W} (hT : F.Refl) (hU : F.Up)
    (h : ∀ a c : G, ∃ b, GncFour F a b c) (a c : G) {w : W} {X : W → Prop}
    (hX : F.nb a w X) : F.nb c w X :=
  let ⟨_, hb⟩ := h a c
  (gncFour_collapse hT hU hb hX).2

/-- **The additive graded 4 `□_r φ → □_{r ⊕ s} □_s φ` collapses the grading.** -/
theorem gncFour_add (Gr : GnsGr G) {F : GnsFrame G W} (hT : F.Refl) (hU : F.Up)
    (h : ∀ r s : G, GncFour F r (Gr.op r s) s) (r s : G) {w : W} {X : W → Prop}
    (hX : F.nb r w X) : F.nb s w X :=
  gncFour_uniform hT hU (fun a c => ⟨Gr.op a c, h a c⟩) r s hX

/-- **A uniform graded 5 collapses the grading.** -/
theorem gncFive_uniform {F : GnsFrame G W} (hT : F.Refl)
    (h : ∀ a c : G, ∃ b, GncFive F a b c) (a c : G) {w : W} {X : W → Prop}
    (hX : F.nb c w X) : F.nb a w X :=
  let ⟨_, hb⟩ := h a c
  gncFive_collapse hT hb hX

end GncCorr

/-! ## The computational frame -/

/-- The set `X ∩ Y` of `gnsNu_not_max`: `△ tt b` and `△ a leaf`, that is, `w₀`. -/
def gncXY : Tree → Prop := fun v => gnsX v ∧ gnsY v

/-- **Grades 10 and 20 differ at `w₀`** in the shifted computed frame. -/
theorem gncW0_sep :
    (gnsShift gnsNu 7).nb 20 gnsW0 gncXY ∧ ¬ (gnsShift gnsNu 7).nb 10 gnsW0 gncXY := by
  obtain ⟨-, -, hn, hy⟩ := gnsNu_not_max
  refine ⟨Or.inr ⟨3 + 3 + 7, by omega, hy⟩, ?_⟩
  rintro (h | ⟨r, hr, h⟩)
  · obtain ⟨⟨b, e⟩, -⟩ := h .leaf
    cases e
  · exact hn (gnsNu_mono (Nat.le_trans (show r ≤ 3 by omega) (Nat.le_max_left 3 3)) h)

/-- **Graded 4 at `(20, b, c)` fails when `b ≤ 10` or `c ≤ 10`.** -/
theorem gncNu_not4 (b c : Nat) (hbc : b ≤ 10 ∨ c ≤ 10) :
    ¬ gnsValid (gnsShift gnsNu 7) (gncAx4 20 b c) := by
  intro h
  have h4 := (gnc4_iff _ 20 b c).2 h
  obtain ⟨h20, h10⟩ := gncW0_sep
  obtain ⟨hb, hc⟩ := gncFour_collapse gnsNu_budget.refl gnsNu_budget.up h4 h20
  rcases hbc with hb' | hc'
  · exact h10 (gnsNu_budget.mono (show b ≤ 10 from hb') hb)
  · exact h10 (gnsNu_budget.mono (show c ≤ 10 from hc') hc)

/-- The additive shape `□_r φ → □_{r+s} □_s φ` fails at `r = 20`, `s = 10`. -/
theorem gncNu_not4_add : ¬ gnsValid (gnsShift gnsNu 7) (gncAx4 20 (20 + 10) 10) :=
  gncNu_not4 _ _ (Or.inr (Nat.le_refl 10))

/-- **The additive graded 4 is not a theorem of the graded logic.** -/
theorem gncNu_not4_pf : ¬ GnsPf gnsNatGr 0 (gncAx4 20 (20 + 10) 10) :=
  fun h => gncNu_not4_add (gnsNu_sound h)

/-- **Graded 5 at `(10, b, c)` fails when `c ≥ 20`.** -/
theorem gncNu_not5 (b c : Nat) (hc : 20 ≤ c) : ¬ gnsValid (gnsShift gnsNu 7) (gncAx5 10 b c) := by
  intro h
  have h5 := (gnc5_iff _ 10 b c).2 h
  obtain ⟨h20, h10⟩ := gncW0_sep
  exact h10 (gncFive_collapse gnsNu_budget.refl h5 (gnsNu_budget.mono (show 20 ≤ c from hc) h20))

/-- At grades up to the shift, the only neighbourhood is the whole space. -/
theorem gncShift_low {g : Nat} (hg : g ≤ 7) {w : Tree} {X : Tree → Prop} :
    (gnsShift gnsNu 7).nb g w X ↔ ∀ v, X v := by
  constructor
  · rintro (h | ⟨r, hr, h⟩)
    · exact h
    · exact absurd (gnsNu_mono (show r ≤ 0 by omega) h) (gnsNu_zero w X)
  · exact Or.inl

/-- Graded 4 holds, degenerately, when the antecedent's grade is at most 7. -/
theorem gncNu_4_low {a : Nat} (ha : a ≤ 7) (b c : Nat) :
    gnsValid (gnsShift gnsNu 7) (gncAx4 a b c) := by
  apply (gnc4_iff _ a b c).1
  intro w X hX
  have hall := (gncShift_low ha).1 hX
  exact Or.inl fun _ => Or.inl hall

/-- Graded 5 holds, degenerately, when the inner grade is at most 7. -/
theorem gncNu_5_low (a b : Nat) {c : Nat} (hc : c ≤ 7) :
    gnsValid (gnsShift gnsNu 7) (gncAx5 a b c) := by
  apply (gnc5_iff _ a b c).1
  intro w X hX
  exact Or.inl fun v hv => hX (Or.inl ((gncShift_low hc).1 hv))

/-! ## Graded 4 with an unbounded inner box -/

/-- **The certifying test certifies certifiability**: a test sound for `X`
that accepts `w` within `a` is sound for the set of worlds where `X` is
certified at some budget. -/
theorem gncNu_four_inf {a : Nat} {w : Tree} {X : Tree → Prop} (h : gnsNu.nb a w X) :
    gnsNu.nb a w (fun v => ∃ c, gnsNu.nb c v X) := by
  obtain ⟨p, hp, hs⟩ := h
  refine ⟨p, hp, fun v hv => ?_⟩
  obtain ⟨m, hm⟩ := hv.cost
  exact ⟨m, p, ⟨m, Nat.le_refl m, hm⟩, hs⟩

/-- The same in the shifted frame. -/
theorem gncNuS_four_inf {r : Nat} {w : Tree} {X : Tree → Prop}
    (h : (gnsShift gnsNu 7).nb r w X) :
    (gnsShift gnsNu 7).nb r w (fun v => ∃ t, (gnsShift gnsNu 7).nb t v X) := by
  rcases h with h | ⟨r', hr', h⟩
  · exact Or.inl fun _ => ⟨0, Or.inl h⟩
  · exact Or.inr ⟨r', hr', gnsNu_up (fun _ ⟨c, hc⟩ => ⟨c + 7, Or.inr ⟨c, Nat.le_refl _, hc⟩⟩)
      (gncNu_four_inf h)⟩

/-- The order on `ℕ ∪ {∞}`, with `none` for `∞`. -/
def gncInfLe (a b : Option Nat) : Prop :=
  match b with
  | none => True
  | some y => match a with
    | none => False
    | some x => x ≤ y

/-- Addition on `ℕ ∪ {∞}`, with `∞` absorbing. -/
def gncInfOp (a b : Option Nat) : Option Nat :=
  match a with
  | none => none
  | some x => match b with
    | none => none
    | some y => some (x + y)

/-- **Budgets with `∞`**: `(ℕ ∪ {∞}, ≤, +, 0)`. -/
def gncInfGr : GnsGr (Option Nat) where
  le := gncInfLe
  op := gncInfOp
  unit := some 0
  le_refl := by
    intro a
    cases a with
    | none => exact True.intro
    | some x => exact Nat.le_refl x
  le_trans := by
    intro a b c h1 h2
    cases c with
    | none => exact True.intro
    | some z =>
      cases b with
      | none => exact False.elim h2
      | some y =>
        cases a with
        | none => exact False.elim h1
        | some x => exact Nat.le_trans h1 h2
  op_mono := by
    intro a a' b b' h1 h2
    cases a' with
    | none => exact True.intro
    | some x' =>
      cases b' with
      | none => exact True.intro
      | some y' =>
        cases a with
        | none => exact False.elim h1
        | some x =>
          cases b with
          | none => exact False.elim h2
          | some y => exact Nat.add_le_add h1 h2
  op_assoc := by
    intro a b c
    cases a with
    | none => rfl
    | some x =>
      cases b with
      | none => rfl
      | some y =>
        cases c with
        | none => rfl
        | some z => exact congrArg some (Nat.add_assoc x y z)
  unit_op := by
    intro a
    cases a with
    | none => rfl
    | some x => exact congrArg some (Nat.zero_add x)
  op_unit := by
    intro a
    cases a with
    | none => rfl
    | some x => rfl

/-- **The computed frame with `∞`**: finite grades as in `gnsShift gnsNu 7`,
and `X ∈ ν_∞(w)` iff `X ∈ ν_r(w)` for some `r`. -/
def gncNuInf : GnsFrame (Option Nat) Tree :=
  ⟨fun g w X => match g with
    | some r => (gnsShift gnsNu 7).nb r w X
    | none => ∃ r, (gnsShift gnsNu 7).nb r w X⟩

/-- **The computed frame with `∞` is a budget frame.** -/
theorem gncNuInf_budget : gncNuInf.Budget gncInfGr (some 0) := by
  have hB := gnsNu_budget
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b w X hab h
    cases b with
    | none =>
      cases a with
      | none => exact h
      | some x => exact ⟨x, h⟩
    | some y =>
      cases a with
      | none => exact False.elim hab
      | some x => exact hB.mono hab h
  · intro g w X Y hXY h
    cases g with
    | none =>
      obtain ⟨r, hr⟩ := h
      exact ⟨r, hB.up hXY hr⟩
    | some r => exact hB.up hXY h
  · intro g w X h
    cases g with
    | none =>
      obtain ⟨r, hr⟩ := h
      exact hB.refl hr
    | some r => exact hB.refl h
  · intro w
    exact hB.top w
  · intro a b w X Y hX hY
    cases a with
    | none =>
      obtain ⟨r, hr⟩ := hX
      cases b with
      | none =>
        obtain ⟨s, hs⟩ := hY
        exact ⟨r + s, hB.conj hr hs⟩
      | some s => exact ⟨r + s, hB.conj hr hY⟩
    | some r =>
      cases b with
      | none =>
        obtain ⟨s, hs⟩ := hY
        exact ⟨r + s, hB.conj hX hs⟩
      | some s => exact hB.conj hX hY

/-- The graded 4 axioms with inner grade `∞`: `(a, a, ∞)` and `(∞, ∞, ∞)`. -/
def gncInfS4 (a b c : Option Nat) : Prop :=
  (∃ r, a = some r ∧ b = some r ∧ c = none) ∨ (a = none ∧ b = none ∧ c = none)

/-- **Graded 4 with inner grade `∞` holds in the computed frame**, at the
same outer budget. -/
theorem gncNuInf_four {a b c : Option Nat} (h : gncInfS4 a b c) : GncFour gncNuInf a b c := by
  rcases h with ⟨r, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · intro w X hX
    exact gncNuS_four_inf hX
  · intro w X hX
    obtain ⟨r, hr⟩ := hX
    exact ⟨r, gncNuS_four_inf hr⟩

/-- `□_a p → □_a □_∞ p` is valid in the computed frame with `∞`. -/
theorem gncNuInf_ax4 (a : Nat) : gnsValid gncNuInf (gncAx4 (some a) (some a) none) :=
  (gnc4_iff _ _ _ _).1 (gncNuInf_four (Or.inl ⟨a, rfl, rfl, rfl⟩))

/-- **The graded logic with graded 4 at inner grade `∞` is sound for the
computed frame with `∞`.** -/
theorem gncNuInf_sound {φ : GnsFm (Option Nat)} (h : GncPf gncInfGr (some 0) gncInfS4 φ) :
    gnsValid gncNuInf φ :=
  gncPf_sound h gncNuInf_budget (fun _ _ _ hs => gncNuInf_four hs)

/-- With the finite inner grade 10, graded 4 at `(20, b, 10)` fails for every
`b`. -/
theorem gncNuInf_not4 (b : Nat) : ¬ GncFour gncNuInf (some 20) (some b) (some 10) := by
  intro h
  obtain ⟨h20, h10⟩ := gncW0_sep
  exact h10 (gncFour_collapse gncNuInf_budget.refl gncNuInf_budget.up h h20).2

end Gat
end TreeCalculus

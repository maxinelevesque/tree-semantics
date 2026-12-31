/-
# Graded neighbourhood frames for budgets

disp's author asked whether a budget-graded neighbourhood semantics obeys the
modal axioms: `ν_r(w)` is the family of sets `X` for which some procedure
within budget `r` can show `w ∈ X`, and `□_r φ` holds at `w` when the truth
set of `φ` is in `ν_r(w)`. This module sets up the abstract side: frames
graded by a preordered monoid of grades, the graded modal language, its
semantics, a Hilbert system with graded axioms, and soundness. The
computational instance over trees is `GatGradedNbhdTree`; the coalgebraic
reading is `GatGradedNbhdCoalg`.

**Grades.** `GnsGr G` is a preordered monoid: a preorder `le`, an
associative operation `op` with unit `unit`, monotone in both arguments. The
main instance is `gnsNatGr = (ℕ, ≤, +, 0)`.

**Frames and their conditions.** A graded neighbourhood frame `F : GnsFrame G W`
gives, for each grade `g` and world `w`, a family `F.nb g w` of sets of worlds
(predicates `W → Prop`). The conditions, each named after the axiom it
validates:

* `Mono`: `a ≤ b → ν_a(w) ⊆ ν_b(w)` (more budget certifies more);
* `Up` (M): each `ν_g(w)` is upward closed;
* `Refl` (T): `X ∈ ν_g(w) → w ∈ X`;
* `Top n` (N at grade `n`): the whole space is in `ν_n(w)`;
* `Conj` (graded C): `X ∈ ν_a(w) → Y ∈ ν_b(w) → X ∩ Y ∈ ν_{a ⊕ b}(w)`.

`F.Budget Gr n` bundles all five. Each condition is *equivalent* to the
validity of its axiom in the frame (`gnsT_iff`, `gnsM_iff`, `gnsN_iff`,
`gnsC_iff`, `gnsMono_iff`), so the class of budget frames is exactly the class
of frames validating the graded axioms, not a class picked to make soundness
easy.

**Offsets become a monoid by shifting.** A computed conjunction law has the
form `X ∈ ν_r, Y ∈ ν_s ⟹ X ∩ Y ∈ ν_{r+s+c}` (`ConjOff c`): the grades with
`r ⊕_c s = r + s + c` form a semigroup, with no unit in `ℕ`. Shifting every
grade by `c` turns it into addition, since `(r ⊕_c s) + c = (r + c) + (s + c)`
(`gnsOff_shift`). `gnsShift F c` re-grades `F`: `X ∈ μ_g(w)` iff `X` is the
whole space, or `X ∈ ν_r(w)` for some `r` with `r + c ≤ g`. The whole space
is adjoined at every grade so that the unit of the monoid, grade `0`, has
the neighbourhood that N asks for; when `F` already has the whole space at
grade `n`, this changes nothing from grade `n + c` on (`gnsShift_nb_iff`).
Then (`gnsShift_budget`):

  `F.Up → F.Refl → F.ConjOff c → (gnsShift F c).Budget gnsNatGr 0`.

**The language and the logic.** `GnsFm G`: variables, `⊤`, `⊥`, `→`, `∧` and
`□_g` for every grade `g`. `gnsSat F V φ w` is truth at `w` under the valuation
`V`, with `w ⊨ □_g φ` iff the truth set of `φ` is in `F.nb g w`. `GnsPf Gr n`
is a Hilbert system: the propositional axioms `K`, `S`, double negation,
the `∧` axioms, `⊤`, modus ponens; the graded rule RM (from `φ → ψ` infer
`□_g φ → □_g ψ`); and the graded axioms Mono `□_a φ → □_b φ` (`a ≤ b`),
T `□_g φ → φ`, N `□_n ⊤` and C `□_a φ ∧ □_b ψ → □_{a ⊕ b} (φ ∧ ψ)`.
Necessitation at grade `n` is derived (`GnsPf.nec`).

* `GnsGr`, `gnsNatGr`, `GnsFrame`, `GnsFrame.Mono`, `GnsFrame.Up`, `GnsFrame.Refl`,
  `GnsFrame.Top`, `GnsFrame.Conj`, **`GnsFrame.Budget`**, `GnsFrame.ConjOff`
* `gnsOff_shift`, `gnsShift`, **`gnsShift_budget`**, **`gnsShift_nb_iff`**
* `GnsFm`, `gnsSat`, `gnsValid`, `GnsPf`, `GnsPf.nec`
* **`gnsPf_sound`**                **`GnsPf Gr n φ → F.Budget Gr n → gnsValid F φ`**
* **`gnsT_iff`**, **`gnsM_iff`**, **`gnsN_iff`**, **`gnsC_iff`**, **`gnsMono_iff`**
                                  each frame condition iff its axiom is valid in the frame

Not proved here (`GatGradedNbhdComp*` proves completeness for countable
grades and studies graded 4 and 5). Completeness of `GnsPf` for budget frames
is not proved
(the standard canonical-neighbourhood construction for monotone logics is the
expected route; it is not done). Only the axioms named above are treated: no
graded 4 or 5, and no interaction axioms between grades beyond Mono and C.
The shift adjoins the whole space at small grades by fiat; that is a choice,
recorded in `gnsShift`, not a property of the unshifted frame. That these
conditions hold for budgets computed by trees, and that the ungraded C fails
there, is in `GatGradedNbhdTree`.
-/

namespace TreeCalculus
namespace Gat

/-! ## Grades -/

/-- **A preordered monoid of grades**: a preorder `le` and an associative
operation `op` with unit `unit`, monotone in both arguments. -/
structure GnsGr (G : Type) where
  le : G → G → Prop
  op : G → G → G
  unit : G
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  op_mono : ∀ {a a' b b'}, le a a' → le b b' → le (op a b) (op a' b')
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  unit_op : ∀ a, op unit a = a
  op_unit : ∀ a, op a unit = a

/-- **Budgets**: `(ℕ, ≤, +, 0)`. -/
def gnsNatGr : GnsGr Nat where
  le := fun a b => a ≤ b
  op := fun a b => a + b
  unit := 0
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  op_mono := Nat.add_le_add
  op_assoc := Nat.add_assoc
  unit_op := Nat.zero_add
  op_unit := Nat.add_zero

/-! ## Graded neighbourhood frames -/

/-- **A graded neighbourhood frame**: for each grade `g` and world `w`, the
family `nb g w` of neighbourhoods of `w` at grade `g`. -/
structure GnsFrame (G W : Type) where
  nb : G → W → (W → Prop) → Prop

namespace GnsFrame

variable {G W : Type}

/-- More budget certifies more. -/
def Mono (Gr : GnsGr G) (F : GnsFrame G W) : Prop :=
  ∀ {a b : G} {w : W} {X : W → Prop}, Gr.le a b → F.nb a w X → F.nb b w X

/-- (M) Neighbourhoods are upward closed. -/
def Up (F : GnsFrame G W) : Prop :=
  ∀ {g : G} {w : W} {X Y : W → Prop}, (∀ v, X v → Y v) → F.nb g w X → F.nb g w Y

/-- (T) A neighbourhood of `w` contains `w`. -/
def Refl (F : GnsFrame G W) : Prop :=
  ∀ {g : G} {w : W} {X : W → Prop}, F.nb g w X → X w

/-- (N at grade `n`) The whole space is a neighbourhood at grade `n`. -/
def Top (F : GnsFrame G W) (n : G) : Prop :=
  ∀ w, F.nb n w (fun _ => True)

/-- (graded C) Neighbourhoods at grades `a` and `b` meet at grade `a ⊕ b`. -/
def Conj (Gr : GnsGr G) (F : GnsFrame G W) : Prop :=
  ∀ {a b : G} {w : W} {X Y : W → Prop}, F.nb a w X → F.nb b w Y →
    F.nb (Gr.op a b) w (fun v => X v ∧ Y v)

/-- **A budget frame**: all five conditions, with N at grade `n`. -/
structure Budget (Gr : GnsGr G) (F : GnsFrame G W) (n : G) : Prop where
  mono : F.Mono Gr
  up : F.Up
  refl : F.Refl
  top : F.Top n
  conj : F.Conj Gr

/-- The conjunction law with an offset `c`, as computed laws come:
`X ∈ ν_r, Y ∈ ν_s ⟹ X ∩ Y ∈ ν_{r+s+c}`. -/
def ConjOff (F : GnsFrame Nat W) (c : Nat) : Prop :=
  ∀ {r s : Nat} {w : W} {X Y : W → Prop}, F.nb r w X → F.nb s w Y →
    F.nb (r + s + c) w (fun v => X v ∧ Y v)

end GnsFrame

/-! ## Shifting an offset law into a monoid law -/

/-- Shifting by `c` sends the offset operation `r + s + c` to addition. -/
theorem gnsOff_shift (c r s : Nat) : (r + s + c) + c = (r + c) + (s + c) := by omega

/-- **The shifted frame**: `X ∈ μ_g(w)` iff `X` is the whole space or
`X ∈ ν_r(w)` for some `r` with `r + c ≤ g`. -/
def gnsShift {W : Type} (F : GnsFrame Nat W) (c : Nat) : GnsFrame Nat W :=
  ⟨fun g w X => (∀ v, X v) ∨ ∃ r, r + c ≤ g ∧ F.nb r w X⟩

/-- **An offset law becomes a monoid law**: the shifted frame is a budget
frame for `(ℕ, +, 0)`, with N at grade `0`. -/
theorem gnsShift_budget {W : Type} {F : GnsFrame Nat W} {c : Nat} (hU : F.Up) (hT : F.Refl)
    (hC : F.ConjOff c) : (gnsShift F c).Budget gnsNatGr 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b w X hab h
    rcases h with h | ⟨r, hr, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, Nat.le_trans hr hab, h⟩
  · intro g w X Y hXY h
    rcases h with h | ⟨r, hr, h⟩
    · exact Or.inl fun v => hXY v (h v)
    · exact Or.inr ⟨r, hr, hU hXY h⟩
  · intro g w X h
    rcases h with h | ⟨r, -, h⟩
    · exact h w
    · exact hT h
  · intro w
    exact Or.inl fun _ => trivial
  · intro a b w X Y hX hY
    show (∀ v, X v ∧ Y v) ∨ ∃ r, r + c ≤ a + b ∧ F.nb r w (fun v => X v ∧ Y v)
    rcases hX with hX | ⟨r, hr, hX⟩ <;> rcases hY with hY | ⟨s, hs, hY⟩
    · exact Or.inl fun v => ⟨hX v, hY v⟩
    · exact Or.inr ⟨s, by omega, hU (fun v h => ⟨hX v, h⟩) hY⟩
    · exact Or.inr ⟨r, by omega, hU (fun v h => ⟨h, hY v⟩) hX⟩
    · exact Or.inr ⟨r + s + c, by omega, hC hX hY⟩

/-- **The adjoined whole space changes nothing from grade `n + c` on** when
`F` already has it at grade `n`. -/
theorem gnsShift_nb_iff {W : Type} {F : GnsFrame Nat W} {c n g : Nat} (hU : F.Up)
    (hN : F.Top n) (hg : n + c ≤ g) {w : W} {X : W → Prop} :
    (gnsShift F c).nb g w X ↔ ∃ r, r + c ≤ g ∧ F.nb r w X := by
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨n, hg, hU (fun v _ => h v) (hN w)⟩
    · exact h
  · exact Or.inr

/-! ## The graded modal language -/

/-- Formulas: variables, `⊤`, `⊥`, implication, conjunction and a box for
every grade. -/
inductive GnsFm (G : Type) where
  | var : Nat → GnsFm G
  | top : GnsFm G
  | bot : GnsFm G
  | imp : GnsFm G → GnsFm G → GnsFm G
  | cnj : GnsFm G → GnsFm G → GnsFm G
  | box : G → GnsFm G → GnsFm G

/-- **Truth** at `w` in the frame `F` under the valuation `V`:
`w ⊨ □_g φ` iff the truth set of `φ` is a neighbourhood of `w` at grade `g`. -/
def gnsSat {G W : Type} (F : GnsFrame G W) (V : Nat → W → Prop) : GnsFm G → W → Prop
  | .var i, w => V i w
  | .top, _ => True
  | .bot, _ => False
  | .imp φ ψ, w => gnsSat F V φ w → gnsSat F V ψ w
  | .cnj φ ψ, w => gnsSat F V φ w ∧ gnsSat F V ψ w
  | .box g φ, w => F.nb g w (fun v => gnsSat F V φ v)

/-- Validity in a frame: true at every world under every valuation. -/
def gnsValid {G W : Type} (F : GnsFrame G W) (φ : GnsFm G) : Prop :=
  ∀ (V : Nat → W → Prop) (w : W), gnsSat F V φ w

/-- **The graded logic**, with N at grade `n`. -/
inductive GnsPf {G : Type} (Gr : GnsGr G) (n : G) : GnsFm G → Prop where
  | ak (φ ψ : GnsFm G) : GnsPf Gr n (.imp φ (.imp ψ φ))
  | as (φ ψ χ : GnsFm G) :
      GnsPf Gr n (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | dne (φ : GnsFm G) : GnsPf Gr n (.imp (.imp (.imp φ .bot) .bot) φ)
  | top : GnsPf Gr n .top
  | cnjI (φ ψ : GnsFm G) : GnsPf Gr n (.imp φ (.imp ψ (.cnj φ ψ)))
  | cnjL (φ ψ : GnsFm G) : GnsPf Gr n (.imp (.cnj φ ψ) φ)
  | cnjR (φ ψ : GnsFm G) : GnsPf Gr n (.imp (.cnj φ ψ) ψ)
  | mp {φ ψ : GnsFm G} : GnsPf Gr n (.imp φ ψ) → GnsPf Gr n φ → GnsPf Gr n ψ
  | rm (g : G) {φ ψ : GnsFm G} : GnsPf Gr n (.imp φ ψ) → GnsPf Gr n (.imp (.box g φ) (.box g ψ))
  | mono {a b : G} (φ : GnsFm G) : Gr.le a b → GnsPf Gr n (.imp (.box a φ) (.box b φ))
  | tax (g : G) (φ : GnsFm G) : GnsPf Gr n (.imp (.box g φ) φ)
  | nax : GnsPf Gr n (.box n .top)
  | cax (a b : G) (φ ψ : GnsFm G) :
      GnsPf Gr n (.imp (.cnj (.box a φ) (.box b ψ)) (.box (Gr.op a b) (.cnj φ ψ)))

/-- Necessitation at grade `n` is derived: from `φ` infer `□_n φ`. -/
theorem GnsPf.nec {G : Type} {Gr : GnsGr G} {n : G} {φ : GnsFm G} (h : GnsPf Gr n φ) :
    GnsPf Gr n (.box n φ) :=
  .mp (.rm n (.mp (.ak φ .top) h)) .nax

/-- **Soundness**: every theorem of the graded logic is valid in every budget
frame. -/
theorem gnsPf_sound {G : Type} {Gr : GnsGr G} {n : G} {φ : GnsFm G} (h : GnsPf Gr n φ)
    {W : Type} {F : GnsFrame G W} (hF : F.Budget Gr n) : gnsValid F φ := by
  intro V
  induction h with
  | ak φ ψ => intro w h1 _; exact h1
  | as φ ψ χ => intro w h1 h2 h3; exact h1 h3 (h2 h3)
  | dne φ =>
    intro w h1
    exact Classical.byContradiction fun h2 => h1 h2
  | top => intro w; exact trivial
  | cnjI φ ψ => intro w h1 h2; exact And.intro h1 h2
  | cnjL φ ψ => intro w h1; exact And.left h1
  | cnjR φ ψ => intro w h1; exact And.right h1
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | rm g _ ih => intro w h1; exact hF.up (fun v hv => ih v hv) h1
  | mono φ hab => intro w h1; exact hF.mono hab h1
  | tax g φ => intro w h1; exact hF.refl h1
  | nax => intro w; exact hF.top w
  | cax a b φ ψ => intro w h1; exact hF.conj (And.left h1) (And.right h1)

/-! ## Each condition is its axiom -/

section Corr

variable {G W : Type}

/-- The valuation sending every variable to `X`. -/
def gnsVal1 (X : W → Prop) : Nat → W → Prop := fun _ => X

/-- The valuation sending variable `0` to `X` and the others to `Y`. -/
def gnsVal2 (X Y : W → Prop) : Nat → W → Prop := fun i => match i with
  | 0 => X
  | _ => Y

/-- Two neighbourhoods with the same members are the same neighbourhood. -/
theorem gnsNb_congr (F : GnsFrame G W) {g : G} {w : W} {X Y : W → Prop}
    (h : ∀ v, X v ↔ Y v) (hX : F.nb g w X) : F.nb g w Y := by
  have e : X = Y := funext fun v => propext (h v)
  exact e ▸ hX

/-- **T**: the frame is reflexive iff `□_g p → p` is valid for every `g`. -/
theorem gnsT_iff (F : GnsFrame G W) :
    F.Refl ↔ ∀ g, gnsValid F (.imp (.box g (.var 0)) (.var 0)) := by
  constructor
  · intro hT g V w h; exact hT h
  · intro h g w X hX
    exact h g (gnsVal1 X) w hX

/-- **M**: neighbourhoods are upward closed iff `□_g (p ∧ q) → □_g p` is
valid for every `g`. -/
theorem gnsM_iff (F : GnsFrame G W) :
    F.Up ↔ ∀ g, gnsValid F (.imp (.box g (.cnj (.var 0) (.var 1))) (.box g (.var 0))) := by
  constructor
  · intro hU g V w h
    exact hU (fun v hv => And.left hv) h
  · intro h g w X Y hXY hX
    have hX' : F.nb g w (fun v => gnsSat F (gnsVal2 Y X) (.cnj (.var 0) (.var 1)) v) :=
      gnsNb_congr F (fun v => ⟨fun hv => And.intro (hXY v hv) hv, fun hv => And.right hv⟩) hX
    exact h g (gnsVal2 Y X) w hX'

/-- **N**: the whole space is a neighbourhood at grade `n` iff `□_n ⊤` is
valid. -/
theorem gnsN_iff (F : GnsFrame G W) (n : G) : F.Top n ↔ gnsValid F (.box n .top) := by
  constructor
  · intro hN V w; exact hN w
  · intro h w; exact h (gnsVal1 fun _ => True) w

/-- **Graded C**: neighbourhoods at grades `a` and `b` meet at `a ⊕ b` iff
`□_a p ∧ □_b q → □_{a ⊕ b} (p ∧ q)` is valid for all `a`, `b`. -/
theorem gnsC_iff (Gr : GnsGr G) (F : GnsFrame G W) :
    F.Conj Gr ↔ ∀ a b, gnsValid F
      (.imp (.cnj (.box a (.var 0)) (.box b (.var 1))) (.box (Gr.op a b) (.cnj (.var 0) (.var 1)))) := by
  constructor
  · intro hC a b V w h
    exact hC (And.left h) (And.right h)
  · intro h a b w X Y hX hY
    exact h a b (gnsVal2 X Y) w (And.intro hX hY)

/-- **Mono**: more budget certifies more iff `□_a p → □_b p` is valid
whenever `a ≤ b`. -/
theorem gnsMono_iff (Gr : GnsGr G) (F : GnsFrame G W) :
    F.Mono Gr ↔ ∀ a b, Gr.le a b → gnsValid F (.imp (.box a (.var 0)) (.box b (.var 0))) := by
  constructor
  · intro hM a b hab V w h
    exact hM hab h
  · intro h a b w X hab hX
    exact h a b hab (gnsVal1 X) w hX

end Corr

end Gat
end TreeCalculus

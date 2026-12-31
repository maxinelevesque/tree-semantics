/-
# Native paid formation: finite primitives and actual tree execution

The primitive grammar has three identities and two possible missing arrows.
An empty installation slot admits neither missing arrow; one paid installation
admits exactly one. Arbitrary finite compositions of the admitted primitives
are allowed. The impossibility results are derived from this grammar.

All syntax and compilers here are executable. `r15Form_compile_exact` gives
the exact ordinary-tree result and rule count for every typed program.
This core imports neither Mathlib nor the external communication library.

Not proved here: GAT-checker authentication of this finite typed grammar,
heap allocation/live/peak bounds, a classifying topos, or an imported external communication
adapter. Tree sizes below are expanded syntax sizes, not heap charges.
The new source is uncompiled until a separately authorized remote check.
-/
import TreeCalculus.Programs

namespace TreeCalculus
namespace Gat

open Tree

/-- Publicly distinguished objects. Formation adds arrows, not objects. -/
inductive r15FormObj where
  | anchor | left | right
  deriving DecidableEq, Repr

def r15FormTarget : Bool → r15FormObj
  | false => .left
  | true => .right

theorem r15Form_target_ne_anchor (b : Bool) : r15FormTarget b ≠ .anchor := by
  cases b <;> decide

theorem r15Form_target_injective {a b : Bool}
    (h : r15FormTarget a = r15FormTarget b) : a = b := by
  cases a <;> cases b <;> simp_all [r15FormTarget]

/-- Both targets have three nodes, and the anchor remains a distinct object. -/
def r15FormObjCode : r15FormObj → Tree
  | .anchor => .leaf
  | .left => .stem (.stem .leaf)
  | .right => .fork .leaf .leaf

theorem r15Form_objCode_injective {x y : r15FormObj}
    (h : r15FormObjCode x = r15FormObjCode y) : x = y := by
  cases x <;> cases y <;> simp_all [r15FormObjCode]

/-- Only these two installation primitives exist. `seq` closes the primitive
grammar under typed composition; it does not install another capability. -/
inductive r15FormArrow (slot : Option Bool) : r15FormObj → r15FormObj → Type where
  | id (x) : r15FormArrow slot x x
  | make (b) (admitted : slot = some b) :
      r15FormArrow slot .anchor (r15FormTarget b)
  | seq {x y z} : r15FormArrow slot x y → r15FormArrow slot y z →
      r15FormArrow slot x z

def r15FormReach (slot : Option Bool) (x y : r15FormObj) : Prop :=
  x = y ∨ ∃ b, slot = some b ∧ x = .anchor ∧ y = r15FormTarget b

theorem r15Form_reach_trans {slot : Option Bool} {x y z : r15FormObj}
    (hxy : r15FormReach slot x y) (hyz : r15FormReach slot y z) :
    r15FormReach slot x z := by
  rcases hxy with hxy | ⟨b, hb, hx, hy⟩
  · subst y
    exact hyz
  · rcases hyz with hyz | ⟨c, hc, hy', hz⟩
    · exact Or.inr ⟨b, hb, hx, hyz.symm.trans hy⟩
    · have bad : r15FormTarget b = .anchor := hy.symm.trans hy'
      exact False.elim (r15Form_target_ne_anchor b bad)

/-- Semantic impossibility is proved by induction over the actual grammar. -/
theorem r15Form_arrow_sound {slot : Option Bool} {x y : r15FormObj}
    (p : r15FormArrow slot x y) : r15FormReach slot x y := by
  induction p with
  | id x => exact Or.inl rfl
  | make b h => exact Or.inr ⟨b, h, rfl, rfl⟩
  | seq p q ihp ihq => exact r15Form_reach_trans ihp ihq

theorem r15Form_arrow_complete {slot : Option Bool} {x y : r15FormObj}
    (h : r15FormReach slot x y) : Nonempty (r15FormArrow slot x y) := by
  rcases h with h | ⟨b, hb, rfl, rfl⟩
  · subst y
    exact ⟨.id x⟩
  · exact ⟨.make b hb⟩

def r15FormSolves (slot : Option Bool) (b : Bool) : Prop :=
  Nonempty (r15FormArrow slot .anchor (r15FormTarget b))

/-- An exact characterization, with no assumed incompatibility field. -/
theorem r15Form_solves_iff (slot : Option Bool) (b : Bool) :
    r15FormSolves slot b ↔ slot = some b := by
  constructor
  · rintro ⟨p⟩
    rcases r15Form_arrow_sound p with h | ⟨c, hc, _, ht⟩
    · exact False.elim (r15Form_target_ne_anchor b h.symm)
    · have hbc : b = c := r15Form_target_injective ht
      subst c
      exact hc
  · intro h
    exact ⟨.make b h⟩

theorem r15Form_before_install (b : Bool) : ¬ r15FormSolves none b := by
  rw [r15Form_solves_iff]
  simp

theorem r15Form_incompatible (slot : Option Bool) :
    ¬ (r15FormSolves slot false ∧ r15FormSolves slot true) := by
  rintro ⟨hf, ht⟩
  have hf' := (r15Form_solves_iff slot false).1 hf
  have ht' := (r15Form_solves_iff slot true).1 ht
  simp_all

theorem r15Form_wrong_install (b : Bool) :
    ¬ r15FormSolves (some (!b)) b := by
  cases b <;> simp [r15Form_solves_iff]

/-- Direct S/K composition, avoiding a noncomputable compiler. -/
def r15FormCompose (g f : Tree) : Tree :=
  .fork (.stem (.fork .leaf g)) f

def r15FormCompile {slot : Option Bool} {x y : r15FormObj} :
    r15FormArrow slot x y → Tree
  | .id _ => Tree.idT
  | .make b _ => .fork .leaf (r15FormObjCode (r15FormTarget b))
  | .seq p q => r15FormCompose (r15FormCompile q) (r15FormCompile p)

def r15FormSteps {slot : Option Bool} {x y : r15FormObj} :
    r15FormArrow slot x y → Nat
  | .id _ => 4
  | .make _ _ => 1
  | .seq p q => r15FormSteps p + r15FormSteps q + 2

theorem r15Form_steps_positive {slot : Option Bool} {x y : r15FormObj}
    (p : r15FormArrow slot x y) : 1 ≤ r15FormSteps p := by
  induction p with
  | id x => simp [r15FormSteps]
  | make b h => simp [r15FormSteps]
  | seq p q ihp ihq =>
    simp only [r15FormSteps]
    omega

theorem r15Form_id_cost (t : Tree) : Tree.EvalC Tree.idT t t 4 :=
  .s (.stem _ _) (.leaf _) (.k _ _)

theorem r15Form_compose_cost {f g x y z : Tree} {n m : Nat}
    (hf : Tree.EvalC f x y n) (hg : Tree.EvalC g y z m) :
    Tree.EvalC (r15FormCompose g f) x z (n + m + 2) := by
  exact (Tree.EvalC.s (Tree.EvalC.k g x) hf hg).cast (by omega)

/-- Every source program compiles to an actual terminating tree application. -/
theorem r15Form_compile_cost {slot : Option Bool} {x y : r15FormObj}
    (p : r15FormArrow slot x y) :
    Tree.EvalC (r15FormCompile p) (r15FormObjCode x) (r15FormObjCode y)
      (r15FormSteps p) := by
  induction p with
  | id x => exact r15Form_id_cost _
  | make b h => exact .k _ _
  | seq p q ihp ihq => exact r15Form_compose_cost ihp ihq

/-- Exact result and exact cost, including the reverse direction. -/
theorem r15Form_compile_exact {slot : Option Bool} {x y : r15FormObj}
    (p : r15FormArrow slot x y) (r : Tree) (n : Nat) :
    Tree.EvalC (r15FormCompile p) (r15FormObjCode x) r n ↔
      r = r15FormObjCode y ∧ n = r15FormSteps p := by
  constructor
  · intro h
    exact h.det (r15Form_compile_cost p)
  · rintro ⟨rfl, rfl⟩
    exact r15Form_compile_cost p

theorem r15Form_compile_eval_exact {slot : Option Bool} {x y : r15FormObj}
    (p : r15FormArrow slot x y) (r : Tree) :
    Tree.Eval (r15FormCompile p) (r15FormObjCode x) r ↔ r = r15FormObjCode y := by
  constructor
  · intro h
    exact h.det (r15Form_compile_cost p).eval
  · rintro rfl
    exact (r15Form_compile_cost p).eval

/-- Actual tree behavior cannot acquire a second target behind the typed
grammar: determinism and injective object encoding recover the source end. -/
theorem r15Form_operational_no_bypass {slot : Option Bool} {y : r15FormObj}
    (p : r15FormArrow slot .anchor y) (b : Bool)
    (h : Tree.Eval (r15FormCompile p) (r15FormObjCode .anchor)
      (r15FormObjCode (r15FormTarget b))) : slot = some b := by
  have hy : r15FormTarget b = y := r15Form_objCode_injective
    (h.det (r15Form_compile_cost p).eval)
  subst y
  exact (r15Form_solves_iff slot b).1 ⟨p⟩

def r15FormInstalledCode (b : Bool) : Tree :=
  .fork .leaf (r15FormObjCode (r15FormTarget b))

theorem r15Form_installed_code_exact (b : Bool) :
    r15FormCompile (r15FormArrow.make (slot := some b) b rfl) =
      r15FormInstalledCode b := rfl

theorem r15Form_installed_exec (b : Bool) :
    Tree.EvalC (r15FormInstalledCode b) (r15FormObjCode .anchor)
      (r15FormObjCode (r15FormTarget b)) 1 := .k _ _

theorem r15Form_target_code_size (b : Bool) :
    Tree.size (r15FormObjCode (r15FormTarget b)) = 3 := by
  cases b <;> rfl

theorem r15Form_installed_code_size (b : Bool) :
    Tree.size (r15FormInstalledCode b) = 5 := by
  cases b <;> rfl

end Gat
end TreeCalculus

/-
# A specified two-generator monoid derivation fragment

The grammar contains reflexivity, symmetry, transitivity, multiplication
congruence, both unit laws, and associativity, with arbitrary nesting.
Its terms contain two distinct open variables.

* **`gsa14MonFragEmbed`** embeds every fragment derivation into the actual
  `Examples.Mon.pres` in its two-variable context.
* **`gsa14MonFragAccept`** gives whole closed-checker acceptance equations.
* **`gsa14MonFragFlat`** proves flattening preservation by grammar induction;
  **`gsa14MonFragNoncomm`** rejects commutativity in this grammar.

Not proved here. A uniform internal soundness term for accepted numeric
fragment codes. The flattening theorem below is metatheory of the specified
inductive grammar, and is not that stronger internal soundness theorem.
-/
import TreeCalculus.GatSelfAcceptFull

namespace TreeCalculus
namespace Gat

/-- Open monoid expressions over two generators. -/
inductive gsa14MonT where
  | x : gsa14MonT
  | y : gsa14MonT
  | unit : gsa14MonT
  | mul : gsa14MonT → gsa14MonT → gsa14MonT

def gsa14MonTerm : gsa14MonT → Tm
  | .x => .var 0
  | .y => .var 1
  | .unit => Examples.Mon.e
  | .mul a b => Examples.Mon.mul (gsa14MonTerm a) (gsa14MonTerm b)

/-- Two different Boolean letters record the ordered variables. -/
def gsa14MonWord : gsa14MonT → List Bool
  | .x => [false]
  | .y => [true]
  | .unit => []
  | .mul a b => gsa14MonWord a ++ gsa14MonWord b

/-- The exact admitted equation constructors of the fragment. -/
inductive gsa14MonEq : gsa14MonT → gsa14MonT → Prop where
  | refl (a) : gsa14MonEq a a
  | symm {a b} : gsa14MonEq a b → gsa14MonEq b a
  | trans {a b c} : gsa14MonEq a b → gsa14MonEq b c → gsa14MonEq a c
  | mul {a a' b b'} : gsa14MonEq a a' → gsa14MonEq b b' → gsa14MonEq (.mul a b) (.mul a' b')
  | unitL (a) : gsa14MonEq (.mul .unit a) a
  | unitR (a) : gsa14MonEq (.mul a .unit) a
  | assoc (a b c) : gsa14MonEq (.mul (.mul a b) c) (.mul a (.mul b c))

def gsa14MonCtx2 : Ctx := [Examples.Mon.M, Examples.Mon.M]

theorem gsa14MonCtx2_typed : Derivable Examples.Mon.pres (.tele [] gsa14MonCtx2) :=
  check_sound Examples.Mon.dCtx2 gsa14MonCtxCheck

/-- Every term of the grammar is typed in the actual monoid presentation. -/
theorem gsa14MonTerm_typed : ∀ a : gsa14MonT,
    Derivable Examples.Mon.pres (.tm gsa14MonCtx2 (gsa14MonTerm a) Examples.Mon.M)
  | .x => Derivable.var gsa14MonCtx2_typed rfl
  | .y => Derivable.var gsa14MonCtx2_typed rfl
  | .unit => Derivable.op (f := 1) (Δ := []) (B := Examples.Mon.M) (σ := []) rfl
      (.argsNil gsa14MonCtx2_typed)
  | .mul a b => Derivable.op (f := 2) (Δ := [Examples.Mon.M, Examples.Mon.M])
      (B := Examples.Mon.M) (σ := [gsa14MonTerm a, gsa14MonTerm b]) rfl
      (.argsCons (gsa14MonTerm_typed a) (.argsCons (gsa14MonTerm_typed b) (.argsNil gsa14MonCtx2_typed)))

/-- The fragment uses only actual derivation rules and actual monoid axioms. -/
theorem gsa14MonFragEmbed {a b : gsa14MonT} (h : gsa14MonEq a b) :
    Derivable Examples.Mon.pres (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M) := by
  induction h with
  | refl a => exact .refl (gsa14MonTerm_typed a)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | mul h1 h2 ih1 ih2 =>
    exact Derivable.opCong (f := 2) (Δ := [Examples.Mon.M, Examples.Mon.M]) (B := Examples.Mon.M)
      rfl (.argsEqCons ih1 (.argsEqCons ih2 (.argsEqNil gsa14MonCtx2_typed)))
  | unitL a =>
    exact Derivable.ax (k := 3) (Δ := [Examples.Mon.M])
      (σ := [gsa14MonTerm a]) rfl (.argsCons (gsa14MonTerm_typed a) (.argsNil gsa14MonCtx2_typed))
  | unitR a =>
    exact Derivable.ax (k := 4) (Δ := [Examples.Mon.M])
      (σ := [gsa14MonTerm a]) rfl (.argsCons (gsa14MonTerm_typed a) (.argsNil gsa14MonCtx2_typed))
  | assoc a b c =>
    exact Derivable.ax (k := 5) (Δ := [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M])
      (σ := [gsa14MonTerm a, gsa14MonTerm b, gsa14MonTerm c]) rfl
      (.argsCons (gsa14MonTerm_typed a) (.argsCons (gsa14MonTerm_typed b)
        (.argsCons (gsa14MonTerm_typed c) (.argsNil gsa14MonCtx2_typed))))

/-- Every grammar proof is accepted by the whole literal closed checker. -/
theorem gsa14MonFragAccept {a b : gsa14MonT} (h : gsa14MonEq a b) :
    ∃ d : Deriv, GinE (gsa14Apply3 gskChkF
      (giNum Examples.TT.emp (gskHt d + 1))
      (giNum Examples.TT.emp (gskCodePres Examples.Mon.pres))
      (giNum Examples.TT.emp (gskProb
        (.tmEq gsa14MonCtx2 (gsa14MonTerm a) (gsa14MonTerm b) Examples.Mon.M) d)))
      (ginTt Examples.TT.emp) (Examples.CwF.TmS Examples.TT.emp (ginBo Examples.TT.emp)) :=
  gsa14AcceptDerivable (gsa14MonFragEmbed h)

/-- Ordered words are preserved by exactly the declared grammar rules. -/
theorem gsa14MonFragFlat {a b : gsa14MonT} (h : gsa14MonEq a b) : gsa14MonWord a = gsa14MonWord b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | mul _ _ ih1 ih2 => simp only [gsa14MonWord, ih1, ih2]
  | unitL => rfl
  | unitR a => exact List.append_nil (gsa14MonWord a)
  | assoc a b c => exact List.append_assoc (gsa14MonWord a) (gsa14MonWord b) (gsa14MonWord c)

/-- The fragment has two generators and cannot derive commutativity. -/
theorem gsa14MonFragNoncomm : ¬ gsa14MonEq (.mul .x .y) (.mul .y .x) := by
  intro h
  have e := gsa14MonFragFlat h
  simp [gsa14MonWord] at e

/-- A congruence/unit example contains both variables in order. -/
theorem gsa14MonFragExample :
    gsa14MonEq (.mul (.mul .x .unit) .y) (.mul .x .y) :=
  .mul (.unitR .x) (.refl .y)

end Gat
end TreeCalculus

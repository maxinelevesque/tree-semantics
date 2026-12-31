/-
# Injective source quotation and the old code-equality representation boundary

**`irs14TyCode_inj`** and **`irs14TmCode_inj`** prove injective type and
term representations, retaining annotations, Nat constants and both kinds of
variable. **`irs14OldEquality_collision`** gives two closed Bool terms whose
old compiled codes are equal but whose injective source quotations differ.
**`irs14AstEquality_rejects`** actually runs tree equality on those source
quotations and obtains false. Thus source-AST equality cannot by itself
preserve the old compiled-code equality primitive.

Not proved here. No forcing interpreter or CBN source-machine adequacy is
claimed by the representation module. The new branch declares AST equality
as a new intensional signature; the embedding is not an equality-primitive
preservation theorem.
-/
import TreeCalculus.IntRecSourceSyntax
import TreeCalculus.IntRecSourceCbn

namespace TreeCalculus

open Tree

/-- Numeral equality, used to separate the finite constructor tags. -/
theorem irs14Num_eq (m n : Nat) : Tree.num m = Tree.num n ↔ m = n :=
  ⟨Tree.num_injective m n, fun h => h ▸ rfl⟩

/-- Injective type data, including every retained annotation. -/
def irs14TyCode : irs14Ty → Tree
  | .bool => .fork (num 0) .leaf
  | .nat => .fork (num 1) .leaf
  | .arr A B => .fork (num 2) (.fork (irs14TyCode A) (irs14TyCode B))
  | .prod A B => .fork (num 3) (.fork (irs14TyCode A) (irs14TyCode B))
  | .box A => .fork (num 4) (irs14TyCode A)

/-- **Every source type has a distinct literal representation.** -/
theorem irs14TyCode_inj (A B : irs14Ty) : irs14TyCode A = irs14TyCode B ↔ A = B := by
  induction A generalizing B <;> cases B <;>
    simp_all [irs14TyCode, Tree.num]

/-- Injective source syntax data. No compiler erasure is performed. -/
def irs14TmCode : irs14Tm → Tree
  | .mv i => .fork (num 0) (num i)
  | .v i => .fork (num 1) (num i)
  | .lam A M => .fork (num 2) (.fork (irs14TyCode A) (irs14TmCode M))
  | .app M N => .fork (num 3) (.fork (irs14TmCode M) (irs14TmCode N))
  | .pair M N => .fork (num 4) (.fork (irs14TmCode M) (irs14TmCode N))
  | .fst M => .fork (num 5) (irs14TmCode M)
  | .snd M => .fork (num 6) (irs14TmCode M)
  | .tru => .fork (num 7) .leaf
  | .fls => .fork (num 8) .leaf
  | .ite M N P => .fork (num 9) (.fork (irs14TmCode M) (.fork (irs14TmCode N) (irs14TmCode P)))
  | .box M => .fork (num 10) (irs14TmCode M)
  | .letbox M N => .fork (num 11) (.fork (irs14TmCode M) (irs14TmCode N))
  | .fix A M => .fork (num 12) (.fork (irs14TyCode A) (irs14TmCode M))
  | .eqc A => .fork (num 13) (irs14TyCode A)
  | .numeral n => .fork (num 14) (num n)
  | .succ => .fork (num 15) .leaf
  | .pred => .fork (num 16) .leaf
  | .iszero => .fork (num 17) .leaf

/-- **Injective source quotation**, including all type annotations. -/
theorem irs14TmCode_inj (M N : irs14Tm) : irs14TmCode M = irs14TmCode N ↔ M = N := by
  induction M generalizing N <;> cases N <;>
    simp_all [irs14TmCode, irs14TyCode_inj, irs14Num_eq, Tree.num]

/-- First closed Bool term in the representation collision. -/
def irs14OldCollisionL : IrcTm :=
  .app (.lam (.arr .bool .bool) .tru) (.lam .bool .tru)

/-- Same unannotated program, with a different internal parameter type. -/
def irs14OldCollisionR : IrcTm :=
  .app (.lam (.arr (.box .bool) .bool) .tru) (.lam (.box .bool) .tru)

/-- Both terms in the collision have the same observable ground type. -/
theorem irs14OldCollision_typed :
    IrcHas [] [] irs14OldCollisionL .bool ∧ IrcHas [] [] irs14OldCollisionR .bool :=
  ⟨.app (.lam .tru) (.lam .tru), .app (.lam .tru) (.lam .tru)⟩

/-- **Old compiled-code equality and injective source equality differ**,
even for two closed source terms at the same Bool type. -/
theorem irs14OldEquality_collision (δ : Nat → Tree) :
    ircC δ irs14OldCollisionL = ircC δ irs14OldCollisionR ∧
      irs14TmCode (irs14Embed irs14OldCollisionL) ≠
        irs14TmCode (irs14Embed irs14OldCollisionR) := by
  refine ⟨rfl, ?_⟩
  intro he
  have ht := (irs14TmCode_inj _ _).mp he
  exact (by decide : irs14Embed irs14OldCollisionL ≠ irs14Embed irs14OldCollisionR) ht

/-- The new injective AST signature is realized by an actual tree equality run. -/
theorem irs14AstEquality_rejects :
    ∃ p, Eval eqT (irs14TmCode (irs14Embed irs14OldCollisionL)) p ∧
      Eval p (irs14TmCode (irs14Embed irs14OldCollisionR)) ff := by
  obtain ⟨p, hp, hspec⟩ := eqT_spec (irs14TmCode (irs14Embed irs14OldCollisionL))
  exact ⟨p, hp, (hspec _).2 (irs14OldEquality_collision (fun _ => .leaf)).2⟩

end TreeCalculus

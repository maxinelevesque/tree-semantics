/-
# Agreement of causal and natural-number guarded realizability

`ofNat` and `toNat` translate between causal predicates for `natTime` and
`Tree.GPred`, with both round trips and identical uniform entailment.
**`ofNat_imp`** preserves Kripke implication, and **`ofNat_later`** preserves
suspended later. The other fibre operations and both quantifiers also agree.
**`shift_not_mono`** transports the existing plain-shift counterexample.

Not proved here. This compares realizability predicates and their uniform
entailment, not a tripos-to-topos construction. Numerical budget function
predicates are not generalized to arbitrary causal orders.
-/
import TreeCalculus.CausalTriposLater
import TreeCalculus.CausalShift

namespace TreeCalculus.Causal.Tripos

open Tree

universe u v

namespace CPred
variable {X Y : Type}

/-- Extensionality ignores the proof of downward closure. -/
theorem ext {E : Type u} {T : Time E} {X : Type v} {φ ψ : CPred T X}
    (h : ∀ x e a, φ.P x e a ↔ ψ.P x e a) : φ = ψ := by
  have hp : φ.P = ψ.P := funext fun x => funext fun e => funext fun a => propext (h x e a)
  cases φ
  cases ψ
  cases hp
  rfl

/-- Regard natural-number downward closure as closure for causal `natTime`. -/
def ofNat (φ : Tree.GPred X) : CPred natTime X where
  P := φ.P
  down h p := φ.mono_le (Shift.le_nat h) p

/-- Adjacent restriction recovers the original natural-number predicate. -/
def toNat (φ : CPred natTime X) : Tree.GPred X where
  P := φ.P
  mono p := φ.down (Or.inr (Nat.lt_succ_self _)) p

/-- Translating to causal time and back does not change a guarded predicate. -/
theorem toNat_ofNat (φ : Tree.GPred X) : toNat (ofNat φ) = φ := rfl

/-- Translating from causal natural time and back does not change a predicate. -/
theorem ofNat_toNat (φ : CPred natTime X) : ofNat (toNat φ) = φ := rfl

/-- Exactly the same tree realizes an entailment in both presentations. -/
theorem ofNat_ent_iff (φ ψ : Tree.GPred X) :
    CEnt (ofNat φ) (ofNat ψ) ↔ Tree.GEnt φ ψ := Iff.rfl

/-- The inverse translation likewise preserves and reflects entailment. -/
theorem toNat_ent_iff (φ ψ : CPred natTime X) :
    Tree.GEnt (toNat φ) (toNat ψ) ↔ CEnt φ ψ := Iff.rfl

theorem ofNat_top : ofNat (Tree.GPred.top : Tree.GPred X) = top := rfl
theorem ofNat_bot : ofNat (Tree.GPred.bot : Tree.GPred X) = bot := rfl

theorem ofNat_conj (φ ψ : Tree.GPred X) :
    ofNat (Tree.GPred.conj φ ψ) = conj (ofNat φ) (ofNat ψ) := rfl

theorem ofNat_disj (φ ψ : Tree.GPred X) :
    ofNat (Tree.GPred.disj φ ψ) = disj (ofNat φ) (ofNat ψ) := rfl

/-- The two presentations of the reflexive order give identical implication. -/
theorem ofNat_imp (φ ψ : Tree.GPred X) :
    ofNat (Tree.GPred.imp φ ψ) = imp (ofNat φ) (ofNat ψ) := by
  apply ext
  intro x n r
  exact ⟨fun h m hm => h m (Shift.le_nat hm),
    fun h m hm => h m (Shift.nat_le hm)⟩

theorem ofNat_reindex (f : X → Y) (φ : Tree.GPred Y) :
    ofNat (Tree.GPred.reindex f φ) = reindex f (ofNat φ) := rfl

theorem ofNat_ex (f : X → Y) (φ : Tree.GPred X) :
    ofNat (Tree.GPred.ex f φ) = ex f (ofNat φ) := rfl

theorem ofNat_all (f : X → Y) (φ : Tree.GPred X) :
    ofNat (Tree.GPred.all f φ) = all f (ofNat φ) := rfl

theorem ofNat_thunk (φ : Tree.GPred X) :
    ofNat (Tree.GPred.thunk φ) = thunk (ofNat φ) := rfl

theorem ofNat_shift (φ : Tree.GPred X) :
    ofNat (Tree.GPred.shift φ) = shift (ofNat φ) := rfl

/-- Causal suspended later is the existing natural-number later exactly. -/
theorem ofNat_later (φ : Tree.GPred X) :
    ofNat (Tree.GPred.later φ) = later (ofNat φ) := rfl

/-- The classifier at a point agrees with the existing causal `SType` translation. -/
theorem ofNat_classifier (φ : Tree.GPred X) (x : X) :
    toCType (ofNat φ) x = Causal.ofSType (Tree.GPred.toSType φ x) := rfl

/-- The unsuspended shift already fails to preserve entailment on causal ℕ. -/
theorem shift_not_mono :
    CEnt (thunk (ofNat Tree.GPred.codePred)) (ofNat Tree.GPred.codePred) ∧
      ¬ CEnt (shift (thunk (ofNat Tree.GPred.codePred)))
        (shift (ofNat Tree.GPred.codePred)) :=
  Tree.GPred.shift_not_mono

end CPred
end TreeCalculus.Causal.Tripos

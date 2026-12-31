/-
# The guarded logic of step-indexed types over trees

`Tree.Guarded` builds step-indexed types over trees, the predicates of the
topos of trees with trees as realizers. This module proves two facts about
them that are the logical core of guarded recursion.

First, with Kripke implication, the later modality `▷` satisfies the axioms
of Gödel–Löb provability logic: K, 4, necessitation and the Löb axiom
`(▷A ⇒ A) ⇒ A`, valid as an internal formula, not only as a rule. It does not
collapse: `▷⊥ ⇒ ⊥` is not valid. The formula Löb proved about provability in
1955 holds here about "one step later".

Second, a predicate transformer that only looks at smaller indices has a
unique fixed point, the guarded analogue of Banach's fixed-point theorem.
Guarded recursive types are its instances (`Tree.Streams`).

* `SType.imp`, `SType.top`, `SType.bot`, `Valid`   Kripke implication and validity
* `valid_K`, `valid_next`, `valid_4`, `valid_nec`, `valid_lob`   the axioms of GL hold
* `not_valid_refl`                  `▷⊥ ⇒ ⊥` fails: `▷` is not reflexive
* `Contractive`, `gfix`, `gfix_eq`, `gfix_unique`, `gfix_mono`   unique fixed points of
                                    contractive transformers
-/
import TreeCalculus.Improve

namespace TreeCalculus
namespace Tree

/-! ## Kripke implication and the axioms of GL -/

def SType.top : SType where
  P := fun _ _ => True
  mono := fun h => h

def SType.bot : SType where
  P := fun _ _ => False
  mono := fun h => h

/-- Kripke implication: at index `n`, `A` implies `B` at every smaller index. -/
def SType.imp (A B : SType) : SType where
  P := fun n t => ∀ m, m ≤ n → A.P m t → B.P m t
  mono := fun h m hm => h m (by omega)

/-- Valid at every index, for every tree. -/
def Valid (A : SType) : Prop := ∀ n t, A.P n t

/-- **K**: `▷(A ⇒ B) ⇒ ▷A ⇒ ▷B`. -/
theorem valid_K (A B : SType) : Valid ((A.imp B).later.imp (A.later.imp B.later)) := by
  intro n t m _ hab k hk ha j hj
  exact hab j (by omega) j (Nat.le_refl j) (ha j hj)

/-- `A ⇒ ▷A`: what holds now holds later. -/
theorem valid_next (A : SType) : Valid (A.imp A.later) :=
  fun _ _ _ _ ha => A.later_of ha

/-- **4**: `▷A ⇒ ▷▷A`. -/
theorem valid_4 (A : SType) : Valid (A.later.imp A.later.later) :=
  fun _ _ _ _ ha => A.later.later_of ha

/-- **Necessitation**: if `A` is valid, so is `▷A`. -/
theorem valid_nec {A : SType} (h : Valid A) : Valid A.later :=
  fun _ t _ _ => h _ t

/-- **The Löb axiom**: `(▷A ⇒ A) ⇒ A` is valid. -/
theorem valid_lob (A : SType) : Valid ((A.later.imp A).imp A) := by
  intro _ t m _ h
  induction m using Nat.strongRecOn with
  | _ m ih =>
    exact h m (Nat.le_refl m) (fun k hk => ih k hk (by omega)
      (fun j hj => h j (by omega)))

/-- **GL's form of the Löb axiom**: `▷(▷A ⇒ A) ⇒ ▷A`. -/
theorem valid_lob_GL (A : SType) : Valid ((A.later.imp A).later.imp A.later) := by
  intro _ t m _ h k hk
  exact valid_lob A k t k (Nat.le_refl k) (h k hk)

/-- **`▷` is not reflexive**: `▷⊥ ⇒ ⊥` fails, at index `0`. -/
theorem not_valid_refl : ¬ Valid (SType.bot.later.imp SType.bot) := by
  intro h
  exact h 0 leaf 0 (Nat.le_refl 0) (fun m hm => absurd hm (Nat.not_lt_zero m))

/-! ## Unique fixed points of contractive transformers -/

variable {α : Type}

/-- A transformer of indexed predicates is contractive when its value at `n`
depends only on its argument below `n`. -/
def Contractive (F : (Nat → α → Prop) → Nat → α → Prop) : Prop :=
  ∀ X Y n, (∀ m, m < n → ∀ a, X m a ↔ Y m a) → ∀ a, F X n a ↔ F Y n a

/-- The iterates of `F` from the empty predicate. -/
def iter (F : (Nat → α → Prop) → Nat → α → Prop) : Nat → Nat → α → Prop
  | 0 => fun _ _ => False
  | k + 1 => F (iter F k)

theorem iter_agree {F : (Nat → α → Prop) → Nat → α → Prop} (hF : Contractive F) :
    ∀ k m, m < k → ∀ a, iter F k m a ↔ iter F (k + 1) m a := by
  intro k
  induction k with
  | zero => intro m h; omega
  | succ k ih =>
    intro m hm a
    exact hF _ _ m (fun j hj b => ih j (by omega) b) a

theorem iter_agree_le {F : (Nat → α → Prop) → Nat → α → Prop} (hF : Contractive F)
    (k d : Nat) : ∀ m, m < k → ∀ a, iter F k m a ↔ iter F (k + d) m a := by
  induction d with
  | zero => intro m _ a; exact Iff.rfl
  | succ d ih =>
    intro m hm a
    exact (ih m hm a).trans (iter_agree hF (k + d) m (by omega) a)

/-- **The fixed point**: at index `n`, the `n + 1`-st iterate. -/
def gfix (F : (Nat → α → Prop) → Nat → α → Prop) : Nat → α → Prop := fun n a => iter F (n + 1) n a

/-- **It is a fixed point.** -/
theorem gfix_eq {F : (Nat → α → Prop) → Nat → α → Prop} (hF : Contractive F) :
    ∀ n a, gfix F n a ↔ F (gfix F) n a := by
  intro n a
  show F (iter F n) n a ↔ F (gfix F) n a
  refine hF _ _ n (fun m hm b => ?_) a
  have := iter_agree_le hF (m + 1) (n - (m + 1)) m (by omega) b
  rw [show m + 1 + (n - (m + 1)) = n by omega] at this
  exact this.symm

/-- **It is the only one.** -/
theorem gfix_unique {F : (Nat → α → Prop) → Nat → α → Prop} (hF : Contractive F)
    {P Q : Nat → α → Prop} (hP : ∀ n a, P n a ↔ F P n a) (hQ : ∀ n a, Q n a ↔ F Q n a) :
    ∀ n a, P n a ↔ Q n a := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a
    rw [hP, hQ]
    exact hF _ _ n (fun m hm b => ih m hm b) a

/-- If `F` always produces predicates closed downwards, so is its fixed point. -/
theorem gfix_mono {F : (Nat → α → Prop) → Nat → α → Prop} (hF : Contractive F)
    (hdown : ∀ X n a, F X (n + 1) a → F X n a) : ∀ n a, gfix F (n + 1) a → gfix F n a := by
  intro n a h
  rw [gfix_eq hF] at h ⊢
  exact hdown _ n a h

end Tree
end TreeCalculus

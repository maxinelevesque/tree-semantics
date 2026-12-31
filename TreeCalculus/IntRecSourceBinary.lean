/-
# A binary logical relation for lazy ordinary values and literal code

**`irs14CbnRel`** distinguishes Boolean results, relates delayed product
components and function arguments by their forcing behavior, and retains
literal executable-code equality at box types. **`irs14CbnThunk_build`**
relates captured code/environment thunks using actual tree runs.

Not proved here. This relation is an internal step-indexed simulation, not a
PER or a transitivity theorem. Source equation soundness and injective-AST
representation are not inferred from its definition.
-/
import TreeCalculus.IntRecSourceMachineInverse

namespace TreeCalculus

open Tree

/-- Delayed values are observed by actual forcing at every smaller index. -/
def irs14Lazy (R : Nat → Tree → Tree → Prop) (n : Nat) (a a' : Tree) : Prop :=
  ∀ j, j ≤ n → irbRun R j irs14Force a irs14Force a'

/-- CBN binary values, with literal code retained at box types. -/
def irs14CbnRel : IrcTy → Nat → Tree → Tree → Prop
  | .bool, _, a, a' => (a = tt ∧ a' = tt) ∨ (a = ff ∧ a' = ff)
  | .prod A B, n, p, p' => ∃ a b a' b', p = .fork a b ∧ p' = .fork a' b' ∧
      irs14Lazy (irs14CbnRel A) n a a' ∧ irs14Lazy (irs14CbnRel B) n b b'
  | .arr A B, n, f, f' => ∀ j, j ≤ n → ∀ a a', irs14Lazy (irs14CbnRel A) j a a' →
      irbRun (irs14CbnRel B) j f a f' a'
  | .box A, n, c, c' => c = c' ∧ ∀ j, j ≤ n → ∀ γ γ',
      irbRun (irs14CbnRel A) j c γ c' γ'

theorem irs14Lazy_mono {R : Nat → Tree → Tree → Prop} {m n : Nat} {a a' : Tree}
    (hmn : m ≤ n) (h : irs14Lazy R n a a') : irs14Lazy R m a a' :=
  fun j hj => h j (Nat.le_trans hj hmn)

theorem irs14CbnRel_mono (A : IrcTy) {m n : Nat} {v v' : Tree} (hmn : m ≤ n)
    (h : irs14CbnRel A n v v') : irs14CbnRel A m v v' := by
  cases A with
  | bool => exact h
  | prod A B =>
    obtain ⟨a, b, a', b', rfl, rfl, ha, hb⟩ := h
    exact ⟨a, b, a', b', rfl, rfl, irs14Lazy_mono hmn ha, irs14Lazy_mono hmn hb⟩
  | arr A B => exact fun j hj => h j (Nat.le_trans hj hmn)
  | box A => exact ⟨h.1, fun j hj => h.2 j (Nat.le_trans hj hmn)⟩

/-- Ordinary environments relate delayed values rather than forced results. -/
def irs14CbnEnv : List IrcTy → Nat → Tree → Tree → Prop
  | [], _, _, _ => True
  | A :: Γ, n, γ, γ' => ∃ g a g' a', γ = .fork g a ∧ γ' = .fork g' a' ∧
      irs14CbnEnv Γ n g g' ∧ irs14Lazy (irs14CbnRel A) n a a'

theorem irs14CbnEnv_mono : ∀ {Γ : List IrcTy} {m n : Nat} {γ γ' : Tree}, m ≤ n →
    irs14CbnEnv Γ n γ γ' → irs14CbnEnv Γ m γ γ'
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, _, _, _, _, hmn, ⟨g, a, g', a', rfl, rfl, hg, ha⟩ =>
      ⟨g, a, g', a', rfl, rfl, irs14CbnEnv_mono hmn hg, irs14Lazy_mono hmn ha⟩

theorem irs14CbnEnv_proj : ∀ {Γ : List IrcTy} {k : Nat} {A : IrcTy} {n : Nat} {γ γ' : Tree},
    Γ[k]? = some A → irs14CbnEnv Γ n γ γ' → ∃ a a',
      Eval (ircProj k) γ a ∧ Eval (ircProj k) γ' a' ∧ irs14Lazy (irs14CbnRel A) n a a'
  | [], _, _, _, _, _, hk, _ => by simp at hk
  | _ :: _, 0, _, _, _, _, hk, ⟨g, a, g', a', rfl, rfl, hg, ha⟩ => by
    simp at hk; subst hk
    exact ⟨a, a', ircProj_eval_zero g a, ircProj_eval_zero g' a', ha⟩
  | _ :: _, k + 1, _, _, _, _, hk, ⟨g, a, g', a', rfl, rfl, hg, ha⟩ => by
    obtain ⟨b, b', hb, hb', hbb⟩ := irs14CbnEnv_proj (by simpa using hk) hg
    exact ⟨b, b', ircProj_eval_succ hb, ircProj_eval_succ hb', hbb⟩

/-- Modal assignments retain literal executable codes and uniform forcing. -/
def irs14CbnMod (Δ : List IrcTy) (n : Nat) (δ : Nat → Tree) : Prop :=
  ∀ i A, Δ[i]? = some A → irs14CbnRel (.box A) n (δ i) (δ i)

theorem irs14CbnMod_mono {Δ : List IrcTy} {m n : Nat} {δ : Nat → Tree} (hmn : m ≤ n)
    (h : irs14CbnMod Δ n δ) : irs14CbnMod Δ m δ :=
  fun i A hi => irs14CbnRel_mono (.box A) hmn (h i A hi)

theorem irs14CbnMod_cons {Δ : List IrcTy} {n : Nat} {δ : Nat → Tree} {A : IrcTy} {c : Tree}
    (h : irs14CbnMod Δ n δ) (hc : irs14CbnRel (.box A) n c c) :
    irs14CbnMod (A :: Δ) n (ircCons c δ) := by
  intro i B hi
  cases i with
  | zero => simp at hi; subst hi; exact hc
  | succ j => exact h j B (by simpa using hi)

/-- Open CBN term simulation, on related delayed environments. -/
def irs14CbnSem (Δ Γ : List IrcTy) (M N : IrcTm) (A : IrcTy) : Prop :=
  ∀ n δ γ γ', irs14CbnMod Δ n δ → irs14CbnEnv Γ n γ γ' →
    irbRun (irs14CbnRel A) n (irs14CbnC δ M) γ (irs14CbnC δ N) γ'

/-- Captured thunks preserve a computation simulation without requiring their
literal code or captured environments to be identical. -/
theorem irs14CbnThunk_build (A : IrcTy) {n : Nat} {c γ d γ' : Tree}
    (h : ∀ j, j ≤ n → irbRun (irs14CbnRel A) j c γ d γ') :
    irs14Lazy (irs14CbnRel A) n (.fork c γ) (.fork d γ') := by
  intro j hj r m hev hm
  obtain ⟨k, hk, hkm⟩ := irs14CbnForce_invC hev
  obtain ⟨s, hs, hrs⟩ := h j hj r k hk (by omega)
  exact ⟨s, irs14Force_eval hs, irs14CbnRel_mono A (by omega) hrs⟩

/-- A thunk returning a related constant is related without forcing that constant. -/
theorem irs14CbnThunk_constant (A : IrcTy) {n : Nat} {c d : Tree}
    (h : irs14CbnRel A n c d) :
    irs14Lazy (irs14CbnRel A) n (.fork (.fork .leaf c) .leaf) (.fork (.fork .leaf d) .leaf) := by
  apply irs14CbnThunk_build A
  intro j hj r m hev hm
  cases hev
  exact ⟨d, Eval.k _ _, irs14CbnRel_mono A (by omega) h⟩

/-- The old finite-index transitivity obstruction is not assumed away here. -/
theorem irs14CbnSem_mv {Δ Γ : List IrcTy} {i : Nat} {A : IrcTy}
    (hi : Δ[i]? = some A) : irs14CbnSem Δ Γ (.mv i) (.mv i) A :=
  fun n δ γ γ' hδ hγ => (hδ i A hi).2 n (Nat.le_refl n) γ γ'

end TreeCalculus

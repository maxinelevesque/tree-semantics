/-
# Full-ground lazy binary interpretation with paired literal code

**`irs14FullRel`** relates Bool and Nat observations, delayed products and
functions, and literal AST/executable code pairs with uniform execution.
**`irs14FullMod_cons`** extends both modal slots together. The existing
finite-index relation is used directly, without assuming transitivity.

Not proved here. The relation's all-constructor fundamental lemma and the
full source-equation theorem are separate obligations. The source-AST and
executable same-source invariant is proved separately by closing finite
source code closures.
-/
import TreeCalculus.IntRecSourceFullInverse
import TreeCalculus.IntRecSourceBinary

namespace TreeCalculus

open Tree

/-- CBN binary values, with literal code retained at box types. -/
def irs14FullRel : irs14Ty → Nat → Tree → Tree → Prop
  | .bool, _, a, a' => (a = tt ∧ a' = tt) ∨ (a = ff ∧ a' = ff)
  | .nat, _, a, a' => ∃ q, a = num q ∧ a' = num q
  | .prod A B, n, p, p' => ∃ a b a' b', p = .fork a b ∧ p' = .fork a' b' ∧
      irs14Lazy (irs14FullRel A) n a a' ∧ irs14Lazy (irs14FullRel B) n b b'
  | .arr A B, n, f, f' => ∀ j, j ≤ n → ∀ a a', irs14Lazy (irs14FullRel A) j a a' →
      irbRun (irs14FullRel B) j f a f' a'
  | .box A, n, c, c' => c = c' ∧ ∃ ast exe, c = .fork ast exe ∧
      ∀ j, j ≤ n → ∀ γ γ', irbRun (irs14FullRel A) j exe γ exe γ'

theorem irs14FullLazy_mono {R : Nat → Tree → Tree → Prop} {m n : Nat} {a a' : Tree}
    (hmn : m ≤ n) (h : irs14Lazy R n a a') : irs14Lazy R m a a' :=
  fun j hj => h j (Nat.le_trans hj hmn)

theorem irs14FullRel_mono (A : irs14Ty) {m n : Nat} {v v' : Tree} (hmn : m ≤ n)
    (h : irs14FullRel A n v v') : irs14FullRel A m v v' := by
  cases A with
  | bool => exact h
  | nat => exact h
  | prod A B =>
    obtain ⟨a, b, a', b', rfl, rfl, ha, hb⟩ := h
    exact ⟨a, b, a', b', rfl, rfl, irs14FullLazy_mono hmn ha, irs14FullLazy_mono hmn hb⟩
  | arr A B => exact fun j hj => h j (Nat.le_trans hj hmn)
  | box A =>
    obtain ⟨he, ast, exe, hc, hr⟩ := h
    exact ⟨he, ast, exe, hc, fun j hj => hr j (Nat.le_trans hj hmn)⟩

/-- Ordinary environments relate delayed values rather than forced results. -/
def irs14FullEnv : List irs14Ty → Nat → Tree → Tree → Prop
  | [], _, _, _ => True
  | A :: Γ, n, γ, γ' => ∃ g a g' a', γ = .fork g a ∧ γ' = .fork g' a' ∧
      irs14FullEnv Γ n g g' ∧ irs14Lazy (irs14FullRel A) n a a'

theorem irs14FullEnv_mono : ∀ {Γ : List irs14Ty} {m n : Nat} {γ γ' : Tree}, m ≤ n →
    irs14FullEnv Γ n γ γ' → irs14FullEnv Γ m γ γ'
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, _, _, _, _, hmn, ⟨g, a, g', a', rfl, rfl, hg, ha⟩ =>
      ⟨g, a, g', a', rfl, rfl, irs14FullEnv_mono hmn hg, irs14FullLazy_mono hmn ha⟩

theorem irs14FullEnv_proj : ∀ {Γ : List irs14Ty} {k : Nat} {A : irs14Ty} {n : Nat} {γ γ' : Tree},
    Γ[k]? = some A → irs14FullEnv Γ n γ γ' → ∃ a a',
      Eval (ircProj k) γ a ∧ Eval (ircProj k) γ' a' ∧ irs14Lazy (irs14FullRel A) n a a'
  | [], _, _, _, _, _, hk, _ => by simp at hk
  | _ :: _, 0, _, _, _, _, hk, ⟨g, a, g', a', rfl, rfl, hg, ha⟩ => by
    simp at hk; subst hk
    exact ⟨a, a', ircProj_eval_zero g a, ircProj_eval_zero g' a', ha⟩
  | _ :: _, k + 1, _, _, _, _, hk, ⟨g, a, g', a', rfl, rfl, hg, ha⟩ => by
    obtain ⟨b, b', hb, hb', hbb⟩ := irs14FullEnv_proj (by simpa using hk) hg
    exact ⟨b, b', ircProj_eval_succ hb, ircProj_eval_succ hb', hbb⟩

/-- The executable component of a related code pair runs uniformly. -/
theorem irs14FullBox_run {A : irs14Ty} {n : Nat} {ast exe : Tree}
    (h : irs14FullRel (.box A) n (.fork ast exe) (.fork ast exe)) :
    ∀ j, j ≤ n → ∀ γ γ', irbRun (irs14FullRel A) j exe γ exe γ' := by
  obtain ⟨_, ast', exe', he, hr⟩ := h
  cases he
  exact hr

/-- Modal metadata and executables have separate slots; the executable is uniform. -/
def irs14FullMod (Δ : List irs14Ty) (n : Nat) (δ : Nat → Tree) : Prop :=
  ∀ i A, Δ[i]? = some A → ∀ j, j ≤ n → ∀ γ γ',
    irbRun (irs14FullRel A) j (δ (2 * i + 1)) γ (δ (2 * i + 1)) γ'

theorem irs14FullMod_mono {Δ : List irs14Ty} {m n : Nat} {δ : Nat → Tree} (hmn : m ≤ n)
    (h : irs14FullMod Δ n δ) : irs14FullMod Δ m δ :=
  fun i A hi j hj => h i A hi j (Nat.le_trans hj hmn)

theorem irs14FullMod_cons {Δ : List irs14Ty} {n : Nat} {δ : Nat → Tree} {A : irs14Ty} {ast exe : Tree}
    (h : irs14FullMod Δ n δ) (hc : irs14FullRel (.box A) n (.fork ast exe) (.fork ast exe)) :
    irs14FullMod (A :: Δ) n (ircCons ast (ircCons exe δ)) := by
  intro i B hi
  cases i with
  | zero => simp at hi; subst hi; exact irs14FullBox_run hc
  | succ i => simpa only [Nat.mul_add, Nat.add_assoc, ircCons] using h i B (by simpa using hi)

/-- Open CBN term simulation, on related delayed environments. -/
def irs14FullSem (Δ Γ : List irs14Ty) (M N : irs14Tm) (A : irs14Ty) : Prop :=
  ∀ n δ γ γ', irs14FullMod Δ n δ → irs14FullEnv Γ n γ γ' →
    irbRun (irs14FullRel A) n (irs14FullC δ M) γ (irs14FullC δ N) γ'

/-- Captured thunks preserve a computation simulation without requiring their
literal code or captured environments to be identical. -/
theorem irs14FullThunk_build (A : irs14Ty) {n : Nat} {c γ d γ' : Tree}
    (h : ∀ j, j ≤ n → irbRun (irs14FullRel A) j c γ d γ') :
    irs14Lazy (irs14FullRel A) n (.fork c γ) (.fork d γ') := by
  intro j hj r m hev hm
  obtain ⟨k, hk, hkm⟩ := irs14CbnForce_invC hev
  obtain ⟨s, hs, hrs⟩ := h j hj r k hk (by omega)
  exact ⟨s, irs14Force_eval hs, irs14FullRel_mono A (by omega) hrs⟩

/-- A thunk returning a related constant is related without forcing that constant. -/
theorem irs14FullThunk_constant (A : irs14Ty) {n : Nat} {c d : Tree}
    (h : irs14FullRel A n c d) :
    irs14Lazy (irs14FullRel A) n (.fork (.fork .leaf c) .leaf) (.fork (.fork .leaf d) .leaf) := by
  apply irs14FullThunk_build A
  intro j hj r m hev hm
  cases hev
  exact ⟨d, Eval.k _ _, irs14FullRel_mono A (by omega) h⟩

/-- The old finite-index transitivity obstruction is not assumed away here. -/
theorem irs14FullSem_mv {Δ Γ : List irs14Ty} {i : Nat} {A : irs14Ty}
    (hi : Δ[i]? = some A) : irs14FullSem Δ Γ (.mv i) (.mv i) A :=
  fun n δ γ γ' hδ hγ => hδ i A hi n (Nat.le_refl n) γ γ'

end TreeCalculus

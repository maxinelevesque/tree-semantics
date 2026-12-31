/-
# The assistant completed, III: the model's normal forms are round 7's normal forms

`GatAsst2Frag` shows that a fragment term denotes `gjaEval t` in the
normalizing model. Here: reifying `gjaEval t` at the environment of reflected
variables gives exactly round 7's normal form `gjNorm t` (`GatAsstNbE`),
written with de Bruijn levels (`gjaNorm_eq`), and that writing is injective
(`gjaLvNf_inj`). So equal evaluations give equal normal forms
(`gjNorm_eq_of_gjaEval`).

**Levels.** `gjaLvNf ℓ k n` writes a normal form `n : GjNf Δ A` (de Bruijn
indices) as a raw term: a free variable `x` becomes the level `ℓ x`, the
variable bound by a `λ` at depth `k` becomes the level `k`, and the `λ` carries
the raw name of its domain (`gjaLvNe`, `gjaLvNf`). Renaming along `ρ` is
precomposing the levels with `ρ` (`gjaLvNf_ren`). For the standard levels of a
context (`gjaStd`: the oldest variable is level 0) and `k` the length of the
context the writing is injective, at heterogeneous types: equal raw terms come
from normal forms of the same type, equal (`gjaLvNe_inj`, `gjaLvNf_inj`). The
domain names on `λ` are needed for this: without them `λx. true` at
`Bool ⇒ Bool` and at `(Bool × Bool) ⇒ Bool` would be written alike.

**The relation.** `gjaR A ℓ K v w` relates a Kripke value `v : GjVal A Δ` of
round 7 to a value `w` of the model, for levels `ℓ` of `Δ` and a bound `K` on
the depths at which `w` will be read: at `Bool`, the same `true` or `false`, or
a neutral `n` and a family `r` with `r k = gjaLvNe ℓ k n` for every `k ≥ K`; at
`A ⇒ B`, related arguments give related results at every renaming `ρ` and
levels `ℓ'` with `ℓ' ∘ ρ = ℓ` and every larger bound; at `A × B`,
componentwise. Reflection gives related values and reification of related
values is the writing of the Kripke reification, at every `k ≥ K` (`gjaRR`);
the relation is stable under renaming (`gjaR_mono`); `if` respects it
(`gjaIte_rel`); so evaluation in related environments gives related values
(`gjaFund`), and the reflected variables are related (`gjaGen_rel`).

* `GjaLv`, `gjaLvExt`, `gjaLvNe`, `gjaLvNf`, `gjaLvNf_ren`, `gjaStd`, `GjaInj`,
  `gjaStd_inj`, **`gjaLvNe_inj`**, **`gjaLvNf_inj`**
* **`gjaR`**, `gjaRB`, `gjaR_mono`, **`gjaRR`**, `gjaIte_rel`, `GjaREnv`, **`gjaFund`**,
  `gjaGen`, `gjaGen_rel`
* `gjaNorm`, **`gjaNorm_eq`**     `gjaNorm t = gjaLvNf (gjaStd Γ) |Γ| (gjNorm t)`
* **`gjNorm_eq_of_gjaEval`**      `gjaEval t = gjaEval u → gjNorm t = gjNorm u`

Not proved here. Nothing about types outside the fragment. The relation is
between two semantics of the fragment; it is not used to show that `t`
converts to its normal form by the fragment's own rules (`GjConv`).
-/
import TreeCalculus.GatAsst2Frag
import TreeCalculus.GatAsstNbE

namespace TreeCalculus
namespace Gat

/-! ## Writing normal forms with levels -/

/-- Levels for the variables of a context. -/
abbrev GjaLv (Δ : List GnTy) : Type := (A : GnTy) → GnVar Δ A → Nat

/-- The levels of `B :: Δ`: the new variable at level `k`. -/
def gjaLvExt {Δ : List GnTy} (B : GnTy) (ℓ : GjaLv Δ) (k : Nat) : GjaLv (B :: Δ)
  | _, .zero => k
  | _, .succ x => ℓ _ x

mutual
/-- A neutral term as a raw term with levels. -/
def gjaLvNe : {Δ : List GnTy} → GjaLv Δ → Nat → {A : GnTy} → GjNe Δ A → GjaR
  | _, ℓ, _, _, .var x => .var (ℓ _ x)
  | _, ℓ, k, _, .app n m => .app (gjaLvNe ℓ k n) (gjaLvNf ℓ k m)
  | _, ℓ, k, _, .fst n => .fst (gjaLvNe ℓ k n)
  | _, ℓ, k, _, .snd n => .snd (gjaLvNe ℓ k n)
  | _, ℓ, k, _, .ite n x y => .ite (gjaLvNe ℓ k n) (gjaLvNf ℓ k x) (gjaLvNf ℓ k y)
/-- **A normal form as a raw term with levels**, binders from level `k` on. -/
def gjaLvNf : {Δ : List GnTy} → GjaLv Δ → Nat → {A : GnTy} → GjNf Δ A → GjaR
  | _, ℓ, k, _, .ne n => gjaLvNe ℓ k n
  | _, _, _, _, .tt => .tt
  | _, _, _, _, .ff => .ff
  | _, ℓ, k, _, @GjNf.lam _ A _ t => .lam (gjaTy A).name (gjaLvNf (gjaLvExt A ℓ k) (k + 1) t)
  | _, ℓ, k, _, .pair x y => .pair (gjaLvNf ℓ k x) (gjaLvNf ℓ k y)
end

mutual
theorem gjaLvNe_ren : ∀ {Δ Δ' : List GnTy} (ρ : GjRen Δ' Δ) (ℓ : GjaLv Δ) (ℓ' : GjaLv Δ'),
    (∀ C x, ℓ' C (ρ C x) = ℓ C x) → ∀ (k : Nat) {A : GnTy} (n : GjNe Δ A),
    gjaLvNe ℓ' k (gjRenNe ρ n) = gjaLvNe ℓ k n
  | _, _, _, _, _, h, _, _, .var x => by simp only [gjRenNe, gjaLvNe, h]
  | _, _, ρ, ℓ, ℓ', h, k, _, .app n m => by
    simp only [gjRenNe, gjaLvNe, gjaLvNe_ren ρ ℓ ℓ' h k n, gjaLvNf_ren ρ ℓ ℓ' h k m]
  | _, _, ρ, ℓ, ℓ', h, k, _, .fst n => by simp only [gjRenNe, gjaLvNe, gjaLvNe_ren ρ ℓ ℓ' h k n]
  | _, _, ρ, ℓ, ℓ', h, k, _, .snd n => by simp only [gjRenNe, gjaLvNe, gjaLvNe_ren ρ ℓ ℓ' h k n]
  | _, _, ρ, ℓ, ℓ', h, k, _, .ite n x y => by
    simp only [gjRenNe, gjaLvNe, gjaLvNe_ren ρ ℓ ℓ' h k n, gjaLvNf_ren ρ ℓ ℓ' h k x,
      gjaLvNf_ren ρ ℓ ℓ' h k y]
theorem gjaLvNf_ren : ∀ {Δ Δ' : List GnTy} (ρ : GjRen Δ' Δ) (ℓ : GjaLv Δ) (ℓ' : GjaLv Δ'),
    (∀ C x, ℓ' C (ρ C x) = ℓ C x) → ∀ (k : Nat) {A : GnTy} (n : GjNf Δ A),
    gjaLvNf ℓ' k (gjRenNf ρ n) = gjaLvNf ℓ k n
  | _, _, ρ, ℓ, ℓ', h, k, _, .ne n => by simp only [gjRenNf, gjaLvNf, gjaLvNe_ren ρ ℓ ℓ' h k n]
  | _, _, _, _, _, _, _, _, .tt => rfl
  | _, _, _, _, _, _, _, _, .ff => rfl
  | _, _, ρ, ℓ, ℓ', h, k, _, @GjNf.lam _ A _ t => by
    have h' : ∀ C (x : GnVar (A :: _) C), gjaLvExt A ℓ' k C (gjLift A ρ C x) = gjaLvExt A ℓ k C x := by
      intro C x
      cases x with
      | zero => rfl
      | succ y => exact h C y
    simp only [gjRenNf, gjaLvNf, gjaLvNf_ren (gjLift A ρ) (gjaLvExt A ℓ k) (gjaLvExt A ℓ' k) h' (k + 1) t]
  | _, _, ρ, ℓ, ℓ', h, k, _, .pair x y => by
    simp only [gjRenNf, gjaLvNf, gjaLvNf_ren ρ ℓ ℓ' h k x, gjaLvNf_ren ρ ℓ ℓ' h k y]
end

/-! ## The writing is injective -/

theorem gjaTy_name_bool : (gjaTy .bool).name = .tyB := rfl
theorem gjaTy_name_arr (A B : GnTy) : (gjaTy (.arr A B)).name = .tyPi (gjaTy A).name (gjaTy B).name := rfl
theorem gjaTy_name_prod (A B : GnTy) : (gjaTy (.prod A B)).name = .tySg (gjaTy A).name (gjaTy B).name :=
  rfl

/-- The raw name of a simple type determines it. -/
theorem gjaTy_name_inj : ∀ A B : GnTy, (gjaTy A).name = (gjaTy B).name → A = B
  | .bool, .bool, _ => rfl
  | .bool, .arr _ _, h => by rw [gjaTy_name_bool, gjaTy_name_arr] at h; cases h
  | .bool, .prod _ _, h => by rw [gjaTy_name_bool, gjaTy_name_prod] at h; cases h
  | .arr _ _, .bool, h => by rw [gjaTy_name_bool, gjaTy_name_arr] at h; cases h
  | .arr A B, .arr A' B', h => by
    rw [gjaTy_name_arr, gjaTy_name_arr] at h
    injection h with h1 h2
    rw [gjaTy_name_inj A A' h1, gjaTy_name_inj B B' h2]
  | .arr _ _, .prod _ _, h => by rw [gjaTy_name_arr, gjaTy_name_prod] at h; cases h
  | .prod _ _, .bool, h => by rw [gjaTy_name_bool, gjaTy_name_prod] at h; cases h
  | .prod _ _, .arr _ _, h => by rw [gjaTy_name_arr, gjaTy_name_prod] at h; cases h
  | .prod A B, .prod A' B', h => by
    rw [gjaTy_name_prod, gjaTy_name_prod] at h
    injection h with h1 h2
    rw [gjaTy_name_inj A A' h1, gjaTy_name_inj B B' h2]

/-- Levels that tell variables apart (at all types) and are below `k`. -/
def GjaInj {Δ : List GnTy} (ℓ : GjaLv Δ) (k : Nat) : Prop :=
  (∀ (A A' : GnTy) (x : GnVar Δ A) (y : GnVar Δ A'), ℓ A x = ℓ A' y → A = A' ∧ HEq x y) ∧
    (∀ (A : GnTy) (x : GnVar Δ A), ℓ A x < k)

theorem gjaLvExt_inj {Δ : List GnTy} {B : GnTy} {ℓ : GjaLv Δ} {k : Nat} (hi : GjaInj ℓ k) :
    GjaInj (gjaLvExt B ℓ k) (k + 1) := by
  refine ⟨?_, ?_⟩
  · intro A A' x y h
    cases x with
    | zero =>
      cases y with
      | zero => exact ⟨rfl, HEq.rfl⟩
      | succ y =>
        have := hi.2 _ y
        change k = ℓ _ y at h
        omega
    | succ x =>
      cases y with
      | zero =>
        have := hi.2 _ x
        change ℓ _ x = k at h
        omega
      | succ y =>
        change ℓ _ x = ℓ _ y at h
        obtain ⟨hA, hxy⟩ := hi.1 _ _ x y h
        subst hA
        cases hxy
        exact ⟨rfl, HEq.rfl⟩
  · intro A x
    cases x with
    | zero => show k < k + 1; omega
    | succ x => have := hi.2 _ x; show ℓ _ x < k + 1; omega

/-- The standard levels of a context: the oldest variable is level 0. -/
def gjaStd : (Γ : List GnTy) → GjaLv Γ
  | [] => fun _ x => nomatch x
  | A :: Γ => gjaLvExt A (gjaStd Γ) Γ.length

theorem gjaStd_inj : ∀ Γ : List GnTy, GjaInj (gjaStd Γ) Γ.length
  | [] => ⟨fun _ _ x => (nomatch x), fun _ x => (nomatch x)⟩
  | _ :: Γ => gjaLvExt_inj (gjaStd_inj Γ)

/-- Raw terms that are neutral. -/
def gjaRIsNe : GjaR → Bool
  | .var _ => true
  | .app _ _ => true
  | .fst _ => true
  | .snd _ => true
  | .ite _ _ _ => true
  | _ => false

theorem gjaLvNe_isNe {Δ : List GnTy} (ℓ : GjaLv Δ) (k : Nat) {A : GnTy} (n : GjNe Δ A) :
    gjaRIsNe (gjaLvNe ℓ k n) = true := by
  cases n <;> rfl

mutual
/-- **Neutral terms are determined by their writing**, at heterogeneous types. -/
theorem gjaLvNe_inj : ∀ {Δ : List GnTy} {ℓ : GjaLv Δ} {k : Nat}, GjaInj ℓ k →
    ∀ {A A' : GnTy} (n : GjNe Δ A) (n' : GjNe Δ A'), gjaLvNe ℓ k n = gjaLvNe ℓ k n' →
    A = A' ∧ HEq n n'
  | _, _, _, hi, _, _, .var x, .var y, h => by
    simp only [gjaLvNe, GjaR.var.injEq] at h
    obtain ⟨hA, hxy⟩ := hi.1 _ _ x y h
    subst hA
    cases hxy
    exact ⟨rfl, HEq.rfl⟩
  | _, _, _, hi, _, _, .app n m, .app n2 m2, h => by
    simp only [gjaLvNe, GjaR.app.injEq] at h
    obtain ⟨hT, hn⟩ := gjaLvNe_inj hi n n2 h.1
    injection hT with h1 h2
    subst h1
    subst h2
    cases hn
    obtain ⟨_, hm⟩ := gjaLvNf_inj hi m m2 h.2
    cases hm
    exact ⟨rfl, HEq.rfl⟩
  | _, _, _, hi, _, _, .fst n, .fst n2, h => by
    simp only [gjaLvNe, GjaR.fst.injEq] at h
    obtain ⟨hT, hn⟩ := gjaLvNe_inj hi n n2 h
    injection hT with h1 h2
    subst h1
    subst h2
    cases hn
    exact ⟨rfl, HEq.rfl⟩
  | _, _, _, hi, _, _, .snd n, .snd n2, h => by
    simp only [gjaLvNe, GjaR.snd.injEq] at h
    obtain ⟨hT, hn⟩ := gjaLvNe_inj hi n n2 h
    injection hT with h1 h2
    subst h1
    subst h2
    cases hn
    exact ⟨rfl, HEq.rfl⟩
  | _, _, _, hi, _, _, .ite n x y, .ite n2 x2 y2, h => by
    simp only [gjaLvNe, GjaR.ite.injEq] at h
    obtain ⟨_, hn⟩ := gjaLvNe_inj hi n n2 h.1
    cases hn
    obtain ⟨hA, hx⟩ := gjaLvNf_inj hi x x2 h.2.1
    subst hA
    cases hx
    obtain ⟨_, hy⟩ := gjaLvNf_inj hi y y2 h.2.2
    cases hy
    exact ⟨rfl, HEq.rfl⟩
  | _, _, _, _, _, _, .var _, .app _ _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .var _, .fst _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .var _, .snd _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .var _, .ite _ _ _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .app _ _, .var _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .app _ _, .fst _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .app _ _, .snd _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .app _ _, .ite _ _ _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .fst _, .var _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .fst _, .app _ _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .fst _, .snd _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .fst _, .ite _ _ _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .snd _, .var _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .snd _, .app _ _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .snd _, .fst _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .snd _, .ite _ _ _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .ite _ _ _, .var _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .ite _ _ _, .app _ _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .ite _ _ _, .fst _, h => by simp [gjaLvNe] at h
  | _, _, _, _, _, _, .ite _ _ _, .snd _, h => by simp [gjaLvNe] at h
/-- **Normal forms are determined by their writing**, at heterogeneous types. -/
theorem gjaLvNf_inj : ∀ {Δ : List GnTy} {ℓ : GjaLv Δ} {k : Nat}, GjaInj ℓ k →
    ∀ {A A' : GnTy} (n : GjNf Δ A) (n' : GjNf Δ A'), gjaLvNf ℓ k n = gjaLvNf ℓ k n' →
    A = A' ∧ HEq n n'
  | _, _, _, hi, _, _, .ne n, .ne n2, h => by
    simp only [gjaLvNf] at h
    obtain ⟨_, hn⟩ := gjaLvNe_inj hi n n2 h
    cases hn
    exact ⟨rfl, HEq.rfl⟩
  | _, _, _, _, _, _, .tt, .tt, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, _, _, _, .ff, .ff, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, hi, _, _, @GjNf.lam _ A _ t, @GjNf.lam _ A2 _ t2, h => by
    simp only [gjaLvNf, GjaR.lam.injEq] at h
    have hA := gjaTy_name_inj A A2 h.1
    subst hA
    obtain ⟨hB, ht⟩ := gjaLvNf_inj (gjaLvExt_inj hi) t t2 h.2
    subst hB
    cases ht
    exact ⟨rfl, HEq.rfl⟩
  | _, _, _, hi, _, _, .pair x y, .pair x2 y2, h => by
    simp only [gjaLvNf, GjaR.pair.injEq] at h
    obtain ⟨hA, hx⟩ := gjaLvNf_inj hi x x2 h.1
    subst hA
    cases hx
    obtain ⟨hB, hy⟩ := gjaLvNf_inj hi y y2 h.2
    subst hB
    cases hy
    exact ⟨rfl, HEq.rfl⟩
  | _, ℓ, k, _, _, _, .ne n, .tt, h => by
    have hn := gjaLvNe_isNe ℓ k n
    simp only [gjaLvNf] at h
    rw [h] at hn
    simp [gjaRIsNe] at hn
  | _, ℓ, k, _, _, _, .ne n, .ff, h => by
    have hn := gjaLvNe_isNe ℓ k n
    simp only [gjaLvNf] at h
    rw [h] at hn
    simp [gjaRIsNe] at hn
  | _, ℓ, k, _, _, _, .ne n, .lam _, h => by
    have hn := gjaLvNe_isNe ℓ k n
    simp only [gjaLvNf] at h
    rw [h] at hn
    simp [gjaRIsNe] at hn
  | _, ℓ, k, _, _, _, .ne n, .pair _ _, h => by
    have hn := gjaLvNe_isNe ℓ k n
    simp only [gjaLvNf] at h
    rw [h] at hn
    simp [gjaRIsNe] at hn
  | _, ℓ, k, _, _, _, .tt, .ne n, h => by
    have hn := gjaLvNe_isNe ℓ k n
    simp only [gjaLvNf] at h
    rw [← h] at hn
    simp [gjaRIsNe] at hn
  | _, _, _, _, _, _, .tt, .ff, h => by simp [gjaLvNf] at h
  | _, _, _, _, _, _, .tt, .lam _, h => by simp [gjaLvNf] at h
  | _, _, _, _, _, _, .tt, .pair _ _, h => by simp [gjaLvNf] at h
  | _, ℓ, k, _, _, _, .ff, .ne n, h => by
    have hn := gjaLvNe_isNe ℓ k n
    simp only [gjaLvNf] at h
    rw [← h] at hn
    simp [gjaRIsNe] at hn
  | _, _, _, _, _, _, .ff, .tt, h => by simp [gjaLvNf] at h
  | _, _, _, _, _, _, .ff, .lam _, h => by simp [gjaLvNf] at h
  | _, _, _, _, _, _, .ff, .pair _ _, h => by simp [gjaLvNf] at h
  | _, ℓ, k, _, _, _, .lam _, .ne n, h => by
    have hn := gjaLvNe_isNe ℓ k n
    simp only [gjaLvNf] at h
    rw [← h] at hn
    simp [gjaRIsNe] at hn
  | _, _, _, _, _, _, .lam _, .tt, h => by simp [gjaLvNf] at h
  | _, _, _, _, _, _, .lam _, .ff, h => by simp [gjaLvNf] at h
  | _, _, _, _, _, _, .lam _, .pair _ _, h => by simp [gjaLvNf] at h
  | _, ℓ, k, _, _, _, .pair _ _, .ne n, h => by
    have hn := gjaLvNe_isNe ℓ k n
    simp only [gjaLvNf] at h
    rw [← h] at hn
    simp [gjaRIsNe] at hn
  | _, _, _, _, _, _, .pair _ _, .tt, h => by simp [gjaLvNf] at h
  | _, _, _, _, _, _, .pair _ _, .ff, h => by simp [gjaLvNf] at h
  | _, _, _, _, _, _, .pair _ _, .lam _, h => by simp [gjaLvNf] at h
end

/-! ## The relation between the two semantics -/

/-- The relation at `Bool`. -/
@[reducible] def gjaRB {Δ : List GnTy} (ℓ : GjaLv Δ) (K : Nat) : GjNf Δ .bool → GjaB → Prop
  | .ne n, .ne r => ∀ k, K ≤ k → r k = gjaLvNe ℓ k n
  | .tt, .tt => True
  | .ff, .ff => True
  | _, _ => False

/-- **Kripke values and the model's values, related.** -/
@[reducible] def gjaR : (A : GnTy) → {Δ : List GnTy} → GjaLv Δ → Nat → GjVal A Δ → (gjaTy A).T → Prop
  | .bool, _, ℓ, K, v, w => gjaRB ℓ K v w
  | .arr A B, Δ, ℓ, K, f, g => ∀ (Δ' : List GnTy) (ρ : GjRen Δ' Δ) (ℓ' : GjaLv Δ') (K' : Nat),
      (∀ C x, ℓ' C (ρ C x) = ℓ C x) → K ≤ K' → ∀ a b, gjaR A ℓ' K' a b → gjaR B ℓ' K' (f Δ' ρ a) (g b)
  | .prod A B, _, ℓ, K, p, q =>
    gjaR A ℓ K (Prod.fst p) (Sigma.fst q) ∧ gjaR B ℓ K (Prod.snd p) (Sigma.snd q)

theorem gjaR_mono : ∀ (A : GnTy) {Δ Δ' : List GnTy} (ρ : GjRen Δ' Δ) (ℓ : GjaLv Δ) (ℓ' : GjaLv Δ')
    (K K' : Nat), (∀ C x, ℓ' C (ρ C x) = ℓ C x) → K ≤ K' →
    ∀ (v : GjVal A Δ) (w : (gjaTy A).T), gjaR A ℓ K v w → gjaR A ℓ' K' (gjWkVal A ρ v) w
  | .bool, _, _, ρ, ℓ, ℓ', K, K', hℓ, hK, v, w, h => by
    change GjNf _ .bool at v
    change GjaB at w
    change gjaRB ℓ' K' (gjRenNf ρ v) w
    change gjaRB ℓ K v w at h
    cases v with
    | ne n =>
      cases w with
      | ne r =>
        simp only [gjRenNf, gjaRB] at h ⊢
        intro k hk
        rw [gjaLvNe_ren ρ ℓ ℓ' hℓ k n]
        exact h k (Nat.le_trans hK hk)
      | tt => simp [gjaRB] at h
      | ff => simp [gjaRB] at h
    | tt => cases w <;> first | exact trivial | (simp [gjaRB] at h)
    | ff => cases w <;> first | exact trivial | (simp [gjaRB] at h)
  | .arr A B, _, _, ρ, ℓ, ℓ', K, K', hℓ, hK, f, g, h => by
    intro Δ'' ρ'' ℓ'' K'' hℓ'' hK'' a b hab
    exact h Δ'' (gjRenComp ρ ρ'') ℓ'' K'' (fun C x => by simp only [gjRenComp]; rw [hℓ'', hℓ])
      (Nat.le_trans hK hK'') a b hab
  | .prod A B, _, _, ρ, ℓ, ℓ', K, K', hℓ, hK, p, q, h =>
    ⟨gjaR_mono A ρ ℓ ℓ' K K' hℓ hK _ _ h.1, gjaR_mono B ρ ℓ ℓ' K K' hℓ hK _ _ h.2⟩

theorem gjaRB_reify {Δ : List GnTy} (ℓ : GjaLv Δ) (K : Nat) (v : GjNf Δ .bool) (w : GjaB)
    (h : gjaRB ℓ K v w) : ∀ k, K ≤ k → gjaBReify w k = gjaLvNf ℓ k v := by
  intro k hk
  cases v with
  | ne n =>
    cases w with
    | ne r => exact h k hk
    | tt => simp [gjaRB] at h
    | ff => simp [gjaRB] at h
  | tt => cases w <;> first | rfl | (simp [gjaRB] at h)
  | ff => cases w <;> first | rfl | (simp [gjaRB] at h)

/-- Reflection gives related values; related values reify to the writing of the
Kripke reification. -/
def GjaRRProp (A : GnTy) : Prop :=
  (∀ {Δ : List GnTy} (ℓ : GjaLv Δ) (K : Nat) (n : GjNe Δ A) (r : Nat → GjaR),
     (∀ k, K ≤ k → r k = gjaLvNe ℓ k n) → gjaR A ℓ K (gjReflect A n) ((gjaTy A).refl r)) ∧
  (∀ {Δ : List GnTy} (ℓ : GjaLv Δ) (K : Nat) (v : GjVal A Δ) (w : (gjaTy A).T),
     gjaR A ℓ K v w → ∀ k, K ≤ k → (gjaTy A).reify w k = gjaLvNf ℓ k (gjReify A v))

/-- **Reflection and reification.** -/
theorem gjaRR : ∀ A : GnTy, GjaRRProp A
  | .bool => ⟨fun _ _ _ _ h => h, fun ℓ K v w h => gjaRB_reify ℓ K v w h⟩
  | .arr A B => by
    obtain ⟨rA, iA⟩ := gjaRR A
    obtain ⟨rB, iB⟩ := gjaRR B
    refine ⟨?_, ?_⟩
    · intro Δ ℓ K n r hr Δ' ρ ℓ' K' hℓ hK a b hab
      refine rB ℓ' K' _ _ ?_
      intro k hk
      show GjaR.app (r k) ((gjaTy A).reify b k) = GjaR.app (gjaLvNe ℓ' k (gjRenNe ρ n)) (gjaLvNf ℓ' k (gjReify A a))
      rw [hr k (Nat.le_trans hK hk), gjaLvNe_ren ρ ℓ ℓ' hℓ k n, iA ℓ' K' a b hab k hk]
    · intro Δ ℓ K f g h k hk
      have ha := rA (gjaLvExt A ℓ k) (k + 1) (GjNe.var GnVar.zero) (fun _ => GjaR.var k) (fun _ _ => rfl)
      have hfa := h (A :: Δ) gjWk1 (gjaLvExt A ℓ k) (k + 1) (fun _ _ => rfl) (by omega) _ _ ha
      show GjaR.lam (gjaTy A).name ((gjaTy B).reify (g ((gjaTy A).refl fun _ => GjaR.var k)) (k + 1)) =
        GjaR.lam (gjaTy A).name (gjaLvNf (gjaLvExt A ℓ k) (k + 1)
          (gjReify B (f (A :: Δ) gjWk1 (gjReflect A (GjNe.var GnVar.zero)))))
      rw [iB _ _ _ _ hfa (k + 1) (Nat.le_refl _)]
  | .prod A B => by
    obtain ⟨rA, iA⟩ := gjaRR A
    obtain ⟨rB, iB⟩ := gjaRR B
    refine ⟨?_, ?_⟩
    · intro Δ ℓ K n r hr
      refine ⟨rA ℓ K (GjNe.fst n) (fun k => GjaR.fst (r k)) ?_,
        rB ℓ K (GjNe.snd n) (fun k => GjaR.snd (r k)) ?_⟩
      · intro k hk
        show GjaR.fst (r k) = GjaR.fst (gjaLvNe ℓ k n)
        rw [hr k hk]
      · intro k hk
        show GjaR.snd (r k) = GjaR.snd (gjaLvNe ℓ k n)
        rw [hr k hk]
    · intro Δ ℓ K p q h k hk
      show GjaR.pair ((gjaTy A).reify (Sigma.fst q) k) ((gjaTy B).reify (Sigma.snd q) k) =
        GjaR.pair (gjaLvNf ℓ k (gjReify A (Prod.fst p))) (gjaLvNf ℓ k (gjReify B (Prod.snd p)))
      rw [iA ℓ K _ _ h.1 k hk, iB ℓ K _ _ h.2 k hk]

/-- `if` respects the relation. -/
theorem gjaIte_rel {Δ : List GnTy} (ℓ : GjaLv Δ) (K : Nat) {A : GnTy} (vb : GjNf Δ .bool) (wb : GjaB)
    (vx vy : GjVal A Δ) (wx wy : (gjaTy A).T) (hb : gjaRB ℓ K vb wb) (hx : gjaR A ℓ K vx wx)
    (hy : gjaR A ℓ K vy wy) :
    gjaR A ℓ K (gjIte vb vx vy) (gjaIf (C := fun _ => gjaTy A) wx wy wb) := by
  cases vb with
  | ne n =>
    cases wb with
    | ne r =>
      refine (gjaRR A).1 ℓ K _ _ ?_
      intro k hk
      show GjaR.ite (r k) ((gjaTy A).reify wx k) ((gjaTy A).reify wy k) =
        GjaR.ite (gjaLvNe ℓ k n) (gjaLvNf ℓ k (gjReify A vx)) (gjaLvNf ℓ k (gjReify A vy))
      rw [hb k hk, (gjaRR A).2 ℓ K vx wx hx k hk, (gjaRR A).2 ℓ K vy wy hy k hk]
    | tt => simp [gjaRB] at hb
    | ff => simp [gjaRB] at hb
  | tt => cases wb <;> first | exact hx | (simp [gjaRB] at hb)
  | ff => cases wb <;> first | exact hy | (simp [gjaRB] at hb)

/-- Related environments, pointwise. -/
def GjaREnv {Γ Δ : List GnTy} (ℓ : GjaLv Δ) (K : Nat) (ρ : GjEnv Γ Δ) (γ : gjaEnv Γ) : Prop :=
  ∀ (A : GnTy) (x : GnVar Γ A), gjaR A ℓ K (ρ A x) (gjaLook x γ)

/-- **Evaluation in related environments gives related values.** -/
theorem gjaFund : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Δ : List GnTy} (ℓ : GjaLv Δ) (K : Nat)
    (ρ : GjEnv Γ Δ) (γ : gjaEnv Γ), GjaREnv ℓ K ρ γ → gjaR A ℓ K (gjEval t ρ) (gjaEval t γ)
  | _, _, .var x, _, _, _, _, _, h => h _ x
  | _, _, @GnTm.lam Γ A B t, Δ, ℓ, K, ρ, γ, h => by
    intro Δ' ρ' ℓ' K' hℓ hK a b hab
    refine gjaFund t ℓ' K' (gjExtEnv (gjWkEnv ρ' ρ) a) ⟨γ, b⟩ ?_
    intro C x
    cases x with
    | zero => exact hab
    | succ y => exact gjaR_mono C ρ' ℓ ℓ' K K' hℓ hK _ _ (h C y)
  | _, _, .app t u, Δ, ℓ, K, ρ, γ, h =>
    gjaFund t ℓ K ρ γ h Δ gjRenId ℓ K (fun _ _ => rfl) (Nat.le_refl K) _ _ (gjaFund u ℓ K ρ γ h)
  | _, _, .pair x y, _, ℓ, K, ρ, γ, h => ⟨gjaFund x ℓ K ρ γ h, gjaFund y ℓ K ρ γ h⟩
  | _, _, .fst t, _, ℓ, K, ρ, γ, h => (gjaFund t ℓ K ρ γ h).1
  | _, _, .snd t, _, ℓ, K, ρ, γ, h => (gjaFund t ℓ K ρ γ h).2
  | _, _, .tt, _, _, _, _, _, _ => trivial
  | _, _, .ff, _, _, _, _, _, _ => trivial
  | _, _, .ite b x y, _, ℓ, K, ρ, γ, h =>
    gjaIte_rel ℓ K _ _ _ _ _ _ (gjaFund b ℓ K ρ γ h) (gjaFund x ℓ K ρ γ h) (gjaFund y ℓ K ρ γ h)

/-- The environment of reflected variables, at the standard levels. -/
def gjaGen : (Γ : List GnTy) → gjaEnv Γ
  | [] => PUnit.unit
  | A :: Γ => ⟨gjaGen Γ, (gjaTy A).refl (fun _ => .var Γ.length)⟩

theorem gjaLook_gen : ∀ {Γ : List GnTy} {A : GnTy} (x : GnVar Γ A),
    gjaLook x (gjaGen Γ) = (gjaTy A).refl (fun _ => .var (gjaStd Γ A x))
  | _, _, @GnVar.zero _ _ => rfl
  | _, _, @GnVar.succ _ _ _ x => gjaLook_gen x

theorem gjaGen_rel (Γ : List GnTy) : GjaREnv (gjaStd Γ) Γ.length (gjEnv0 Γ) (gjaGen Γ) := by
  intro A x
  rw [gjaLook_gen]
  exact (gjaRR A).1 _ _ (GjNe.var x) _ (fun _ _ => rfl)

/-- **The model's normal form**: reify the evaluation at the reflected
variables, at the depth of the context. -/
def gjaNorm {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) : GjaR :=
  (gjaTy A).reify (gjaEval t (gjaGen Γ)) Γ.length

/-- **The model's normal form is round 7's normal form, written with levels.** -/
theorem gjaNorm_eq {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) :
    gjaNorm t = gjaLvNf (gjaStd Γ) Γ.length (gjNorm t) :=
  (gjaRR A).2 _ _ _ _ (gjaFund t _ _ _ _ (gjaGen_rel Γ)) Γ.length (Nat.le_refl _)

/-- **Equal evaluations in the model give equal normal forms.** -/
theorem gjNorm_eq_of_gjaEval {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A}
    (h : gjaEval t = gjaEval u) : gjNorm t = gjNorm u := by
  have H : gjaLvNf (gjaStd Γ) Γ.length (gjNorm t) = gjaLvNf (gjaStd Γ) Γ.length (gjNorm u) := by
    rw [← gjaNorm_eq, ← gjaNorm_eq]
    unfold gjaNorm
    rw [h]
  exact eq_of_heq (gjaLvNf_inj (gjaStd_inj Γ) _ _ H).2

end Gat
end TreeCalculus

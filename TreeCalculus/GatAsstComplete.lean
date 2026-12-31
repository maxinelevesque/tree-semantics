/-
# The assistant: the normalizer is complete for βη-conversion of the fragment

`GatAsstCert` proves that `gjNorm t` is derivably equal to `t` in `TT.pres`.
Here the other direction, for the fragment's own equational theory:
**βη-convertible terms have the same normal form** (`gjNorm_complete`).

**The theory.** `GjConv` is the least congruence on the terms `GnTm Γ A`
(open, at every type) containing β and η for functions (with capture-avoiding
substitution `gjSubTm` and renaming `gjRenTm` on de Bruijn terms), β and η for
pairs, and the two β-laws of `if`. It has no η-law for `Bool` and no commuting
conversions, as `TT.pres` has none. Every conversion is derivable in
`TT.pres` (`gjConv_derivable`, from completeness and the certificates).

**The proof** is the standard one for normalization by evaluation (Berger,
Coquand, Altenkirch–Hofmann–Streicher, Abel): a Kripke partial equivalence
relation `GjEqV` on the values of `GatAsstNbE` (equality at `Bool`; at
`A ⇒ B`, related arguments to related results at every renaming, and
*naturality*: applying then renaming agrees with renaming then applying);
reflection gives related values and reification sends related values to the
same normal form, both commuting with renaming (`gjRR`); evaluation in related
environments gives related values and commutes with renaming (`gjEval_eq`),
evaluation of a renamed or substituted term is evaluation in the renamed or
substituted environment (`gjEval_ren`, `gjEval_sub`); so convertible terms
evaluate to related values (`gjConv_eq`), and reification of the reflected
variables gives equal normal forms.

* `gjRenTm`, `GjSub`, `gjLiftS`, `gjSubTm`, `gjSg`   renaming and substitution of terms
* **`GjConv`**                   βη-conversion of the fragment
* `gjRenNe_comp`, `gjRenNf_comp`, `gjRenNe_id`, `gjRenNf_id`   renaming normal forms is functorial
* **`GjEqV`**, `GjEqEnv`, `gjEqV_symm`, `gjEqV_trans`, `gjWkVal_eq`, `gjWkVal_comp`, `gjWkVal_id`
* **`gjRR`**, `gjReflect_self`, `gjReify_eq`, `gjReflect_wk`, `gjReify_wk`, `gjIte_eq`, `gjIte_wk`
* **`gjEval_eq`**, **`gjEval_ren`**, **`gjEval_sub`**, **`gjConv_eq`**
* **`gjNorm_complete`**          **`GjConv t u → gjNorm t = gjNorm u`**
* `gjConv_derivable`, **`gjNot_conv`**   conversions are derivable in `TT.pres`; different
                                  normal forms: not convertible

Not proved here. The converse inside the fragment (equal normal forms imply
convertible, that is `t` converts to `gjNorm t` by the fragment's own rules);
in `TT.pres` the corresponding statement is the certificate theorem
`gjEq_of_norm`. Conservativity of `TT.pres` over the fragment (proved later, in
`GatAsst2Conserv`, with the converse: `gjaConv_iff`): that an
equation between translated terms derivable in `TT.pres` (whose derivation may
pass through dependent types, the universe, and terms that are not
translations) is a βη-conversion. So completeness is proved for the
fragment's βη-theory, not for derivability in `TT.pres`; for the latter only
the set model's refutations of `GatAsstDecide` are available.
-/
import TreeCalculus.GatAsstCert

namespace TreeCalculus
namespace Gat

/-! ## Renaming and substitution of terms -/

/-- Renaming a term. -/
def gjRenTm : {Δ Γ : List GnTy} → GjRen Δ Γ → {A : GnTy} → GnTm Γ A → GnTm Δ A
  | _, _, ρ, _, .var x => .var (ρ _ x)
  | _, _, ρ, _, @GnTm.lam _ A _ t => .lam (gjRenTm (gjLift A ρ) t)
  | _, _, ρ, _, .app t u => .app (gjRenTm ρ t) (gjRenTm ρ u)
  | _, _, ρ, _, .pair x y => .pair (gjRenTm ρ x) (gjRenTm ρ y)
  | _, _, ρ, _, .fst t => .fst (gjRenTm ρ t)
  | _, _, ρ, _, .snd t => .snd (gjRenTm ρ t)
  | _, _, _, _, .tt => .tt
  | _, _, _, _, .ff => .ff
  | _, _, ρ, _, .ite b x y => .ite (gjRenTm ρ b) (gjRenTm ρ x) (gjRenTm ρ y)

/-- A substitution: a term over `Δ` for each variable of `Γ`. -/
abbrev GjSub (Δ Γ : List GnTy) : Type := (A : GnTy) → GnVar Γ A → GnTm Δ A

/-- A substitution under a binder. -/
def gjLiftS {Δ Γ : List GnTy} (B : GnTy) (σ : GjSub Δ Γ) : (A : GnTy) → GnVar (B :: Γ) A → GnTm (B :: Δ) A
  | _, .zero => .var .zero
  | _, .succ x => gjRenTm gjWk1 (σ _ x)

/-- Substituting in a term. -/
def gjSubTm : {Δ Γ : List GnTy} → GjSub Δ Γ → {A : GnTy} → GnTm Γ A → GnTm Δ A
  | _, _, σ, _, .var x => σ _ x
  | _, _, σ, _, @GnTm.lam _ A _ t => .lam (gjSubTm (gjLiftS A σ) t)
  | _, _, σ, _, .app t u => .app (gjSubTm σ t) (gjSubTm σ u)
  | _, _, σ, _, .pair x y => .pair (gjSubTm σ x) (gjSubTm σ y)
  | _, _, σ, _, .fst t => .fst (gjSubTm σ t)
  | _, _, σ, _, .snd t => .snd (gjSubTm σ t)
  | _, _, _, _, .tt => .tt
  | _, _, _, _, .ff => .ff
  | _, _, σ, _, .ite b x y => .ite (gjSubTm σ b) (gjSubTm σ x) (gjSubTm σ y)

/-- The single substitution `[u/#0]`. -/
def gjSg {Γ : List GnTy} {B : GnTy} (u : GnTm Γ B) : (A : GnTy) → GnVar (B :: Γ) A → GnTm Γ A
  | _, .zero => u
  | _, .succ x => .var x

/-- **βη-conversion** of the fragment: a congruence with β and η for functions and
pairs and the β-laws of `if`. -/
inductive GjConv : {Γ : List GnTy} → {A : GnTy} → GnTm Γ A → GnTm Γ A → Prop where
  | refl {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) : GjConv t t
  | symm {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} : GjConv t u → GjConv u t
  | trans {Γ : List GnTy} {A : GnTy} {t u w : GnTm Γ A} : GjConv t u → GjConv u w → GjConv t w
  | lam {Γ : List GnTy} {A B : GnTy} {t t' : GnTm (A :: Γ) B} : GjConv t t' → GjConv (.lam t) (.lam t')
  | app {Γ : List GnTy} {A B : GnTy} {t t' : GnTm Γ (.arr A B)} {u u' : GnTm Γ A} :
      GjConv t t' → GjConv u u' → GjConv (.app t u) (.app t' u')
  | pair {Γ : List GnTy} {A B : GnTy} {x x' : GnTm Γ A} {y y' : GnTm Γ B} :
      GjConv x x' → GjConv y y' → GjConv (.pair x y) (.pair x' y')
  | fst {Γ : List GnTy} {A B : GnTy} {t t' : GnTm Γ (.prod A B)} : GjConv t t' → GjConv (.fst t) (.fst t')
  | snd {Γ : List GnTy} {A B : GnTy} {t t' : GnTm Γ (.prod A B)} : GjConv t t' → GjConv (.snd t) (.snd t')
  | ite {Γ : List GnTy} {A : GnTy} {b b' : GnTm Γ .bool} {x x' y y' : GnTm Γ A} :
      GjConv b b' → GjConv x x' → GjConv y y' → GjConv (.ite b x y) (.ite b' x' y')
  | beta {Γ : List GnTy} {A B : GnTy} (t : GnTm (A :: Γ) B) (u : GnTm Γ A) :
      GjConv (.app (.lam t) u) (gjSubTm (gjSg u) t)
  | eta {Γ : List GnTy} {A B : GnTy} (t : GnTm Γ (.arr A B)) :
      GjConv t (.lam (.app (gjRenTm gjWk1 t) (.var .zero)))
  | fstPair {Γ : List GnTy} {A B : GnTy} (x : GnTm Γ A) (y : GnTm Γ B) : GjConv (.fst (.pair x y)) x
  | sndPair {Γ : List GnTy} {A B : GnTy} (x : GnTm Γ A) (y : GnTm Γ B) : GjConv (.snd (.pair x y)) y
  | etaPair {Γ : List GnTy} {A B : GnTy} (t : GnTm Γ (.prod A B)) : GjConv t (.pair (.fst t) (.snd t))
  | iteT {Γ : List GnTy} {A : GnTy} (x y : GnTm Γ A) : GjConv (.ite .tt x y) x
  | iteF {Γ : List GnTy} {A : GnTy} (x y : GnTm Γ A) : GjConv (.ite .ff x y) y

/-! ## Renaming normal forms is functorial -/

theorem gjLift_comp {Θ Δ Γ : List GnTy} (B : GnTy) (ρ : GjRen Δ Γ) (ρ' : GjRen Θ Δ) :
    gjRenComp (gjLift B ρ) (gjLift B ρ') = gjLift B (gjRenComp ρ ρ') := by
  funext A x
  cases x <;> rfl

theorem gjLift_id {Γ : List GnTy} (B : GnTy) : gjLift B (gjRenId (Γ := Γ)) = gjRenId := by
  funext A x
  cases x <;> rfl

mutual
theorem gjRenNe_comp : ∀ {Θ Δ Γ : List GnTy} (ρ : GjRen Δ Γ) (ρ' : GjRen Θ Δ) {A : GnTy} (n : GjNe Γ A),
    gjRenNe ρ' (gjRenNe ρ n) = gjRenNe (gjRenComp ρ ρ') n
  | _, _, _, _, _, _, .var _ => rfl
  | _, _, _, ρ, ρ', _, .app n m => by
    simp only [gjRenNe, gjRenNe_comp ρ ρ' n, gjRenNf_comp ρ ρ' m]
  | _, _, _, ρ, ρ', _, .fst n => by simp only [gjRenNe, gjRenNe_comp ρ ρ' n]
  | _, _, _, ρ, ρ', _, .snd n => by simp only [gjRenNe, gjRenNe_comp ρ ρ' n]
  | _, _, _, ρ, ρ', _, .ite n x y => by
    simp only [gjRenNe, gjRenNe_comp ρ ρ' n, gjRenNf_comp ρ ρ' x, gjRenNf_comp ρ ρ' y]
theorem gjRenNf_comp : ∀ {Θ Δ Γ : List GnTy} (ρ : GjRen Δ Γ) (ρ' : GjRen Θ Δ) {A : GnTy} (n : GjNf Γ A),
    gjRenNf ρ' (gjRenNf ρ n) = gjRenNf (gjRenComp ρ ρ') n
  | _, _, _, ρ, ρ', _, .ne n => by simp only [gjRenNf, gjRenNe_comp ρ ρ' n]
  | _, _, _, _, _, _, .tt => rfl
  | _, _, _, _, _, _, .ff => rfl
  | _, _, _, ρ, ρ', _, @GjNf.lam _ A _ t => by
    simp only [gjRenNf, gjRenNf_comp (gjLift A ρ) (gjLift A ρ') t, gjLift_comp]
  | _, _, _, ρ, ρ', _, .pair x y => by
    simp only [gjRenNf, gjRenNf_comp ρ ρ' x, gjRenNf_comp ρ ρ' y]
end

mutual
theorem gjRenNe_id : ∀ {Γ : List GnTy} {A : GnTy} (n : GjNe Γ A), gjRenNe gjRenId n = n
  | _, _, .var _ => rfl
  | _, _, .app n m => by simp only [gjRenNe, gjRenNe_id n, gjRenNf_id m]
  | _, _, .fst n => by simp only [gjRenNe, gjRenNe_id n]
  | _, _, .snd n => by simp only [gjRenNe, gjRenNe_id n]
  | _, _, .ite n x y => by simp only [gjRenNe, gjRenNe_id n, gjRenNf_id x, gjRenNf_id y]
theorem gjRenNf_id : ∀ {Γ : List GnTy} {A : GnTy} (n : GjNf Γ A), gjRenNf gjRenId n = n
  | _, _, .ne n => by simp only [gjRenNf, gjRenNe_id n]
  | _, _, .tt => rfl
  | _, _, .ff => rfl
  | _, _, @GjNf.lam _ A _ t => by simp only [gjRenNf, gjLift_id, gjRenNf_id t]
  | _, _, .pair x y => by simp only [gjRenNf, gjRenNf_id x, gjRenNf_id y]
end

/-! ## The Kripke partial equivalence relation -/

/-- **Related values**: equal normal booleans; functions sending related
arguments to related results at every renaming, both natural; pairs of related
components. -/
@[reducible] def GjEqV : (A : GnTy) → {Γ : List GnTy} → GjVal A Γ → GjVal A Γ → Prop
  | .bool, _, v, v' => v = v'
  | .arr A B, Γ, f, f' =>
    (∀ (Δ : List GnTy) (ρ : GjRen Δ Γ) (a a' : GjVal A Δ), GjEqV A a a' → GjEqV B (f Δ ρ a) (f' Δ ρ a')) ∧
    (∀ (Δ Δ' : List GnTy) (ρ : GjRen Δ Γ) (ρ' : GjRen Δ' Δ) (a : GjVal A Δ), GjEqV A a a →
      GjEqV B (gjWkVal B ρ' (f Δ ρ a)) (f Δ' (gjRenComp ρ ρ') (gjWkVal A ρ' a))) ∧
    (∀ (Δ Δ' : List GnTy) (ρ : GjRen Δ Γ) (ρ' : GjRen Δ' Δ) (a : GjVal A Δ), GjEqV A a a →
      GjEqV B (gjWkVal B ρ' (f' Δ ρ a)) (f' Δ' (gjRenComp ρ ρ') (gjWkVal A ρ' a)))
  | .prod A B, _, p, p' => GjEqV A (Prod.fst p) (Prod.fst p') ∧ GjEqV B (Prod.snd p) (Prod.snd p')

/-- Related environments, pointwise. -/
@[reducible] def GjEqEnv {Γ Δ : List GnTy} (ρ ρ' : GjEnv Γ Δ) : Prop := ∀ (A : GnTy) (x : GnVar Γ A), GjEqV A (ρ A x) (ρ' A x)

theorem gjEqV_symm : ∀ (A : GnTy) {Γ : List GnTy} {v v' : GjVal A Γ}, GjEqV A v v' → GjEqV A v' v
  | .bool, _, _, _, h => Eq.symm h
  | .arr _ B, _, _, _, h =>
    ⟨fun Δ ρ a a' ha => gjEqV_symm B (h.1 Δ ρ a' a (gjEqV_symm _ ha)), h.2.2, h.2.1⟩
  | .prod A B, _, _, _, h => ⟨gjEqV_symm A h.1, gjEqV_symm B h.2⟩

theorem gjEqV_trans : ∀ (A : GnTy) {Γ : List GnTy} {u v w : GjVal A Γ}, GjEqV A u v → GjEqV A v w →
    GjEqV A u w
  | .bool, _, _, _, _, h1, h2 => Eq.trans h1 h2
  | .arr A B, _, _, _, _, h1, h2 =>
    ⟨fun Δ ρ a a' ha => gjEqV_trans B (h1.1 Δ ρ a a' ha)
        (h2.1 Δ ρ a' a' (gjEqV_trans A (gjEqV_symm A ha) ha)), h1.2.1, h2.2.2⟩
  | .prod A B, _, _, _, _, h1, h2 => ⟨gjEqV_trans A h1.1 h2.1, gjEqV_trans B h1.2 h2.2⟩

theorem gjEqV_left {A : GnTy} {Γ : List GnTy} {v v' : GjVal A Γ} (h : GjEqV A v v') : GjEqV A v v :=
  gjEqV_trans A h (gjEqV_symm A h)

theorem gjEqV_right {A : GnTy} {Γ : List GnTy} {v v' : GjVal A Γ} (h : GjEqV A v v') : GjEqV A v' v' :=
  gjEqV_trans A (gjEqV_symm A h) h

/-- Two self-related functions related pointwise are related. -/
theorem gjEqV_arr {A B : GnTy} {Γ : List GnTy} {f f' : GjVal (.arr A B) Γ} (hf : GjEqV (.arr A B) f f)
    (hf' : GjEqV (.arr A B) f' f')
    (h : ∀ (Δ : List GnTy) (ρ : GjRen Δ Γ) (a a' : GjVal A Δ), GjEqV A a a' → GjEqV B (f Δ ρ a) (f' Δ ρ a')) :
    GjEqV (.arr A B) f f' :=
  ⟨h, hf.2.1, hf'.2.2⟩

theorem gjEqEnv_symm {Γ Δ : List GnTy} {ρ ρ' : GjEnv Γ Δ} (h : GjEqEnv ρ ρ') : GjEqEnv ρ' ρ :=
  fun A x => gjEqV_symm A (h A x)

theorem gjEqEnv_left {Γ Δ : List GnTy} {ρ ρ' : GjEnv Γ Δ} (h : GjEqEnv ρ ρ') : GjEqEnv ρ ρ :=
  fun A x => gjEqV_left (h A x)

theorem gjEqEnv_right {Γ Δ : List GnTy} {ρ ρ' : GjEnv Γ Δ} (h : GjEqEnv ρ ρ') : GjEqEnv ρ' ρ' :=
  fun A x => gjEqV_right (h A x)

theorem gjEqEnv_ext {Γ Δ : List GnTy} {B : GnTy} {ρ ρ' : GjEnv Γ Δ} {a a' : GjVal B Δ} (h : GjEqEnv ρ ρ')
    (ha : GjEqV B a a') : GjEqEnv (gjExtEnv ρ a) (gjExtEnv ρ' a') := by
  intro A x
  cases x with
  | zero => exact ha
  | succ y => exact h A y

/-! ## Renaming values -/

theorem gjWkVal_eq : ∀ (A : GnTy) {Γ Δ : List GnTy} (ρ : GjRen Δ Γ) {v v' : GjVal A Γ}, GjEqV A v v' →
    GjEqV A (gjWkVal A ρ v) (gjWkVal A ρ v')
  | .bool, _, _, ρ, v, v', h => by
    show gjRenNf ρ v = gjRenNf ρ v'
    exact congrArg (gjRenNf ρ) h
  | .arr _ _, _, _, ρ, _, _, h =>
    ⟨fun Δ' ρ' a a' ha => h.1 Δ' (gjRenComp ρ ρ') a a' ha,
     fun Δ1 Δ2 ρ1 ρ2 a ha => h.2.1 Δ1 Δ2 (gjRenComp ρ ρ1) ρ2 a ha,
     fun Δ1 Δ2 ρ1 ρ2 a ha => h.2.2 Δ1 Δ2 (gjRenComp ρ ρ1) ρ2 a ha⟩
  | .prod A B, _, _, ρ, _, _, h => ⟨gjWkVal_eq A ρ h.1, gjWkVal_eq B ρ h.2⟩

theorem gjEqEnv_wk {Γ Δ Δ' : List GnTy} {ρ ρ' : GjEnv Γ Δ} (r : GjRen Δ' Δ) (h : GjEqEnv ρ ρ') :
    GjEqEnv (gjWkEnv r ρ) (gjWkEnv r ρ') :=
  fun A x => gjWkVal_eq A r (h A x)

theorem gjWkVal_comp : ∀ (A : GnTy) {Γ Δ Θ : List GnTy} (ρ : GjRen Δ Γ) (ρ' : GjRen Θ Δ) {v : GjVal A Γ},
    GjEqV A v v → GjEqV A (gjWkVal A ρ' (gjWkVal A ρ v)) (gjWkVal A (gjRenComp ρ ρ') v)
  | .bool, _, _, _, ρ, ρ', v, _ => gjRenNf_comp ρ ρ' (show GjNf _ .bool from v)
  | .arr A B, _, _, _, ρ, ρ', _, h => gjWkVal_eq (.arr A B) (gjRenComp ρ ρ') h
  | .prod A B, _, _, _, ρ, ρ', _, h => ⟨gjWkVal_comp A ρ ρ' h.1, gjWkVal_comp B ρ ρ' h.2⟩

theorem gjWkVal_id : ∀ (A : GnTy) {Γ : List GnTy} {v : GjVal A Γ}, GjEqV A v v →
    GjEqV A (gjWkVal A gjRenId v) v
  | .bool, _, v, _ => gjRenNf_id (show GjNf _ .bool from v)
  | .arr _ _, _, _, h => h
  | .prod A B, _, _, h => ⟨gjWkVal_id A h.1, gjWkVal_id B h.2⟩

/-! ## Reflection and reification -/

/-- The four facts about reflection and reification at a type: reflected values
are self-related, related values have equal read-backs, and both commute with
renaming. -/
@[reducible] def GjRRProp (A : GnTy) : Prop :=
  (∀ (Γ : List GnTy) (n : GjNe Γ A), GjEqV A (gjReflect A n) (gjReflect A n)) ∧
  (∀ (Γ : List GnTy) (v v' : GjVal A Γ), GjEqV A v v' → gjReify A v = gjReify A v') ∧
  (∀ (Γ Δ : List GnTy) (ρ : GjRen Δ Γ) (n : GjNe Γ A),
    GjEqV A (gjWkVal A ρ (gjReflect A n)) (gjReflect A (gjRenNe ρ n))) ∧
  (∀ (Γ Δ : List GnTy) (ρ : GjRen Δ Γ) (v : GjVal A Γ), GjEqV A v v →
    gjRenNf ρ (gjReify A v) = gjReify A (gjWkVal A ρ v))

theorem gjRR : ∀ A : GnTy, GjRRProp A := by
  intro A
  induction A with
  | bool => exact ⟨fun _ _ => rfl, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | arr A B ihA ihB =>
    obtain ⟨a1, a2, a3, a4⟩ := ihA
    obtain ⟨b1, b2, b3, a4'⟩ := ihB
    -- reflected functions are natural
    have nat : ∀ (Γ : List GnTy) (n : GjNe Γ (.arr A B)) (Δ Δ' : List GnTy) (ρ : GjRen Δ Γ)
        (ρ' : GjRen Δ' Δ) (a : GjVal A Δ), GjEqV A a a →
        GjEqV B (gjWkVal B ρ' (gjReflect B (GjNe.app (gjRenNe ρ n) (gjReify A a))))
          (gjReflect B (GjNe.app (gjRenNe (gjRenComp ρ ρ') n) (gjReify A (gjWkVal A ρ' a)))) := by
      intro Γ n Δ Δ' ρ ρ' a ha
      have h := b3 Δ Δ' ρ' (GjNe.app (gjRenNe ρ n) (gjReify A a))
      have e : gjRenNe ρ' (GjNe.app (gjRenNe ρ n) (gjReify A a)) =
          GjNe.app (gjRenNe (gjRenComp ρ ρ') n) (gjReify A (gjWkVal A ρ' a)) := by
        show GjNe.app (gjRenNe ρ' (gjRenNe ρ n)) (gjRenNf ρ' (gjReify A a)) = _
        rw [gjRenNe_comp, a4 Δ Δ' ρ' a ha]
      rw [e] at h
      exact h
    have p1 : ∀ (Γ : List GnTy) (n : GjNe Γ (.arr A B)),
        GjEqV (.arr A B) (gjReflect (.arr A B) n) (gjReflect (.arr A B) n) := by
      intro Γ n
      refine ⟨fun Δ ρ a a' ha => ?_, nat Γ n, nat Γ n⟩
      show GjEqV B (gjReflect B (GjNe.app (gjRenNe ρ n) (gjReify A a)))
        (gjReflect B (GjNe.app (gjRenNe ρ n) (gjReify A a')))
      rw [a2 Δ a a' ha]
      exact b1 Δ _
    refine ⟨p1, ?_, ?_, ?_⟩
    · intro Γ f f' h
      show GjNf.lam _ = GjNf.lam _
      rw [b2 _ _ _ (h.1 (A :: Γ) gjWk1 _ _ (a1 (A :: Γ) (GjNe.var GnVar.zero)))]
    · intro Γ Δ ρ n
      refine gjEqV_arr (gjWkVal_eq (.arr A B) ρ (p1 Γ n)) (p1 Δ (gjRenNe ρ n)) ?_
      intro Δ' r a a' ha
      show GjEqV B (gjReflect B (GjNe.app (gjRenNe (gjRenComp ρ r) n) (gjReify A a)))
        (gjReflect B (GjNe.app (gjRenNe r (gjRenNe ρ n)) (gjReify A a')))
      rw [gjRenNe_comp, a2 Δ' a a' ha]
      exact b1 Δ' _
    · intro Γ Δ ρ f hf
      have hr0 : GjEqV A (gjReflect A (GjNe.var (GnVar.zero (Γ := Γ) (A := A))))
          (gjReflect A (GjNe.var (GnVar.zero (Γ := Γ) (A := A)))) := a1 (A :: Γ) (GjNe.var GnVar.zero)
      have hself := hf.1 (A :: Γ) gjWk1 _ _ hr0
      have e1 := a4' (A :: Γ) (A :: Δ) (gjLift A ρ) _ hself
      have hnat : GjEqV B (gjWkVal B (gjLift A ρ) (f (A :: Γ) gjWk1 (gjReflect A (GjNe.var GnVar.zero))))
          (f (A :: Δ) (gjRenComp gjWk1 (gjLift A ρ))
            (gjWkVal A (gjLift A ρ) (gjReflect A (GjNe.var GnVar.zero)))) :=
        hf.2.1 (A :: Γ) (A :: Δ) gjWk1 (gjLift A ρ) _ hr0
      have hv : GjEqV A (gjWkVal A (gjLift A ρ) (gjReflect A (GjNe.var (GnVar.zero (Γ := Γ) (A := A)))))
          (gjReflect A (GjNe.var (GnVar.zero (Γ := Δ) (A := A)))) :=
        a3 (A :: Γ) (A :: Δ) (gjLift A ρ) (GjNe.var GnVar.zero)
      have happ : GjEqV B (f (A :: Δ) (gjRenComp gjWk1 (gjLift A ρ))
            (gjWkVal A (gjLift A ρ) (gjReflect A (GjNe.var GnVar.zero))))
          (f (A :: Δ) (gjRenComp gjWk1 (gjLift A ρ)) (gjReflect A (GjNe.var GnVar.zero))) :=
        hf.1 (A :: Δ) (gjRenComp gjWk1 (gjLift A ρ)) _ _ hv
      have e2 := b2 (A :: Δ) _ _ (gjEqV_trans B hnat happ)
      show GjNf.lam (gjRenNf (gjLift A ρ) (gjReify B (f (A :: Γ) gjWk1 (gjReflect A (GjNe.var GnVar.zero))))) =
        GjNf.lam (gjReify B (f (A :: Δ) (gjRenComp gjWk1 (gjLift A ρ)) (gjReflect A (GjNe.var GnVar.zero))))
      rw [e1, e2]
  | prod A B ihA ihB =>
    obtain ⟨a1, a2, a3, a4⟩ := ihA
    obtain ⟨b1, b2, b3, b4⟩ := ihB
    refine ⟨fun Γ n => ⟨a1 Γ _, b1 Γ _⟩, fun Γ p p' h => ?_, fun Γ Δ ρ n => ⟨a3 Γ Δ ρ _, b3 Γ Δ ρ _⟩,
      fun Γ Δ ρ p h => ?_⟩
    · show GjNf.pair _ _ = GjNf.pair _ _
      rw [a2 Γ _ _ h.1, b2 Γ _ _ h.2]
    · show GjNf.pair (gjRenNf ρ _) (gjRenNf ρ _) = GjNf.pair _ _
      rw [a4 Γ Δ ρ _ h.1, b4 Γ Δ ρ _ h.2]
      rfl

theorem gjReflect_self (A : GnTy) {Γ : List GnTy} (n : GjNe Γ A) : GjEqV A (gjReflect A n) (gjReflect A n) :=
  (gjRR A).1 Γ n

theorem gjReify_eq (A : GnTy) {Γ : List GnTy} {v v' : GjVal A Γ} (h : GjEqV A v v') :
    gjReify A v = gjReify A v' :=
  (gjRR A).2.1 Γ v v' h

theorem gjReflect_wk (A : GnTy) {Γ Δ : List GnTy} (ρ : GjRen Δ Γ) (n : GjNe Γ A) :
    GjEqV A (gjWkVal A ρ (gjReflect A n)) (gjReflect A (gjRenNe ρ n)) :=
  (gjRR A).2.2.1 Γ Δ ρ n

theorem gjReify_wk (A : GnTy) {Γ Δ : List GnTy} (ρ : GjRen Δ Γ) {v : GjVal A Γ} (h : GjEqV A v v) :
    gjRenNf ρ (gjReify A v) = gjReify A (gjWkVal A ρ v) :=
  (gjRR A).2.2.2 Γ Δ ρ v h

theorem gjIte_eq {Δ : List GnTy} {A : GnTy} (vb : GjNf Δ .bool) {x x' y y' : GjVal A Δ}
    (hx : GjEqV A x x') (hy : GjEqV A y y') : GjEqV A (gjIte vb x y) (gjIte vb x' y') := by
  cases vb with
  | tt => exact hx
  | ff => exact hy
  | ne n =>
    show GjEqV A (gjReflect A (GjNe.ite n (gjReify A x) (gjReify A y)))
      (gjReflect A (GjNe.ite n (gjReify A x') (gjReify A y')))
    rw [gjReify_eq A hx, gjReify_eq A hy]
    exact gjReflect_self A _

theorem gjIte_wk {Δ Δ' : List GnTy} {A : GnTy} (ρ : GjRen Δ' Δ) (vb : GjNf Δ .bool) {x y : GjVal A Δ}
    (hx : GjEqV A x x) (hy : GjEqV A y y) :
    GjEqV A (gjWkVal A ρ (gjIte vb x y)) (gjIte (gjRenNf ρ vb) (gjWkVal A ρ x) (gjWkVal A ρ y)) := by
  cases vb with
  | tt => exact gjWkVal_eq A ρ hx
  | ff => exact gjWkVal_eq A ρ hy
  | ne n =>
    have h := gjReflect_wk A ρ (GjNe.ite n (gjReify A x) (gjReify A y))
    have e : gjRenNe ρ (GjNe.ite n (gjReify A x) (gjReify A y)) =
        GjNe.ite (gjRenNe ρ n) (gjReify A (gjWkVal A ρ x)) (gjReify A (gjWkVal A ρ y)) := by
      show GjNe.ite (gjRenNe ρ n) (gjRenNf ρ (gjReify A x)) (gjRenNf ρ (gjReify A y)) = _
      rw [gjReify_wk A ρ hx, gjReify_wk A ρ hy]
    rw [e] at h
    exact h

/-! ## Evaluation -/

/-- **Evaluation respects related environments and commutes with renaming.** -/
theorem gjEval_eq : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Δ : List GnTy} (ρ ρ' : GjEnv Γ Δ),
    GjEqEnv ρ ρ' → GjEqV A (gjEval t ρ) (gjEval t ρ') ∧
      ∀ (Δ' : List GnTy) (r : GjRen Δ' Δ), GjEqV A (gjWkVal A r (gjEval t ρ)) (gjEval t (gjWkEnv r ρ'))
  | _, _, .var x, _, _, _, h => ⟨h _ x, fun _ r => gjWkVal_eq _ r (h _ x)⟩
  | Γ, _, @GnTm.lam _ A B t, Δ, ρ, ρ', h => by
    have hFL : ∀ {Θ : List GnTy} (ρ1 ρ2 : GjEnv Γ Θ), GjEqEnv ρ1 ρ2 →
        GjEqV (.arr A B) (gjEval (GnTm.lam t) ρ1) (gjEval (GnTm.lam t) ρ2) := by
      intro Θ ρ1 ρ2 h12
      have hnat : ∀ (ρ0 : GjEnv Γ Θ), GjEqEnv ρ0 ρ0 →
          ∀ (Δ1 Δ2 : List GnTy) (r1 : GjRen Δ1 Θ) (r2 : GjRen Δ2 Δ1) (a : GjVal A Δ1), GjEqV A a a →
            GjEqV B (gjWkVal B r2 (gjEval t (gjExtEnv (gjWkEnv r1 ρ0) a)))
              (gjEval t (gjExtEnv (gjWkEnv (gjRenComp r1 r2) ρ0) (gjWkVal A r2 a))) := by
        intro ρ0 h0 Δ1 Δ2 r1 r2 a ha
        have hE : GjEqEnv (gjExtEnv (gjWkEnv r1 ρ0) a) (gjExtEnv (gjWkEnv r1 ρ0) a) :=
          gjEqEnv_ext (gjEqEnv_wk r1 h0) ha
        have h1 := (gjEval_eq t _ _ hE).2 Δ2 r2
        have hE2 : GjEqEnv (gjWkEnv r2 (gjExtEnv (gjWkEnv r1 ρ0) a))
            (gjExtEnv (gjWkEnv (gjRenComp r1 r2) ρ0) (gjWkVal A r2 a)) := by
          intro C x
          cases x with
          | zero => exact gjWkVal_eq A r2 ha
          | succ y => exact gjWkVal_comp C r1 r2 (h0 C y)
        exact gjEqV_trans B h1 (gjEval_eq t _ _ hE2).1
      exact ⟨fun Δ' r a a' ha => (gjEval_eq t _ _ (gjEqEnv_ext (gjEqEnv_wk r h12) ha)).1,
        hnat ρ1 (gjEqEnv_left h12), hnat ρ2 (gjEqEnv_right h12)⟩
    refine ⟨hFL ρ ρ' h, fun Δ' r => ?_⟩
    refine gjEqV_arr (gjWkVal_eq (.arr A B) r (hFL ρ ρ (gjEqEnv_left h)))
      (hFL _ _ (gjEqEnv_wk r (gjEqEnv_right h))) ?_
    intro Δ'' r1 a a' ha
    have hE : GjEqEnv (gjExtEnv (gjWkEnv (gjRenComp r r1) ρ) a) (gjExtEnv (gjWkEnv r1 (gjWkEnv r ρ')) a') := by
      intro C x
      cases x with
      | zero => exact ha
      | succ y =>
        exact gjEqV_trans C (gjWkVal_eq C (gjRenComp r r1) (h C y))
          (gjEqV_symm C (gjWkVal_comp C r r1 (gjEqEnv_right h C y)))
    exact (gjEval_eq t _ _ hE).1
  | _, _, @GnTm.app _ A B t u, Δ, ρ, ρ', h => by
    have ht := gjEval_eq t ρ ρ' h
    have hu := gjEval_eq u ρ ρ' h
    have ht0 := (gjEval_eq t ρ ρ (gjEqEnv_left h)).1
    have hu0 := (gjEval_eq u ρ ρ (gjEqEnv_left h)).1
    refine ⟨ht.1.1 Δ gjRenId _ _ hu.1, fun Δ' r => ?_⟩
    have s1 := ht0.2.1 Δ Δ' gjRenId r _ hu0
    have s2 := (ht.2 Δ' r).1 Δ' gjRenId _ _ (hu.2 Δ' r)
    exact gjEqV_trans B s1 s2
  | _, _, @GnTm.pair _ A B x y, _, ρ, ρ', h =>
    have hx := gjEval_eq x ρ ρ' h
    have hy := gjEval_eq y ρ ρ' h
    ⟨⟨hx.1, hy.1⟩, fun Δ' r => ⟨hx.2 Δ' r, hy.2 Δ' r⟩⟩
  | _, _, @GnTm.fst _ A B t, _, ρ, ρ', h =>
    have ht := gjEval_eq t ρ ρ' h
    ⟨ht.1.1, fun Δ' r => (ht.2 Δ' r).1⟩
  | _, _, @GnTm.snd _ A B t, _, ρ, ρ', h =>
    have ht := gjEval_eq t ρ ρ' h
    ⟨ht.1.2, fun Δ' r => (ht.2 Δ' r).2⟩
  | _, _, .tt, _, _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | _, _, .ff, _, _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | _, A, .ite b x y, _, ρ, ρ', h => by
    have hb := gjEval_eq b ρ ρ' h
    have hx := gjEval_eq x ρ ρ' h
    have hy := gjEval_eq y ρ ρ' h
    have hx0 := (gjEval_eq x ρ ρ (gjEqEnv_left h)).1
    have hy0 := (gjEval_eq y ρ ρ (gjEqEnv_left h)).1
    have hb1 : gjEval b ρ = gjEval b ρ' := hb.1
    refine ⟨?_, fun Δ' r => ?_⟩
    · show GjEqV A (gjIte (gjEval b ρ) (gjEval x ρ) (gjEval y ρ)) (gjIte (gjEval b ρ') (gjEval x ρ') (gjEval y ρ'))
      rw [← hb1]
      exact gjIte_eq _ hx.1 hy.1
    · have hb2 : gjRenNf r (gjEval b ρ) = gjEval b (gjWkEnv r ρ') := hb.2 Δ' r
      show GjEqV A (gjWkVal A r (gjIte (gjEval b ρ) (gjEval x ρ) (gjEval y ρ)))
        (gjIte (gjEval b (gjWkEnv r ρ')) (gjEval x (gjWkEnv r ρ')) (gjEval y (gjWkEnv r ρ')))
      rw [← hb2]
      exact gjEqV_trans A (gjIte_wk r _ hx0 hy0) (gjIte_eq _ (hx.2 Δ' r) (hy.2 Δ' r))

theorem gjEval_self {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Δ : List GnTy} {ρ : GjEnv Γ Δ}
    (h : GjEqEnv ρ ρ) : GjEqV A (gjEval t ρ) (gjEval t ρ) :=
  (gjEval_eq t ρ ρ h).1

/-- **Evaluating a renamed term** is evaluating in the renamed environment. -/
theorem gjEval_ren : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Γ' Δ : List GnTy} (r : GjRen Γ' Γ)
    (ρ ρ' : GjEnv Γ' Δ), GjEqEnv ρ ρ' →
    GjEqV A (gjEval (gjRenTm r t) ρ) (gjEval t (fun B x => ρ' B (r B x)))
  | _, _, .var x, _, _, r, _, _, h => h _ (r _ x)
  | Γ, _, @GnTm.lam _ A B t, Γ', Δ, r, ρ, ρ', h => by
    have hR : GjEqEnv (fun C (x : GnVar Γ C) => ρ' C (r C x)) (fun C x => ρ' C (r C x)) :=
      fun C x => gjEqEnv_right h C (r C x)
    refine gjEqV_arr (gjEval_self (GnTm.lam (gjRenTm (gjLift A r) t)) (gjEqEnv_left h))
      (gjEval_self (GnTm.lam t) hR) ?_
    intro Δ' r1 a a' ha
    have h1 := gjEval_ren t (gjLift A r) _ _ (gjEqEnv_ext (gjEqEnv_wk r1 h) ha)
    have hE : GjEqEnv (fun C x => gjExtEnv (gjWkEnv r1 ρ') a' C (gjLift A r C x))
        (gjExtEnv (gjWkEnv r1 (fun C x => ρ' C (r C x))) a') := by
      intro C x
      cases x with
      | zero => exact gjEqV_right ha
      | succ y => exact gjWkVal_eq C r1 (gjEqEnv_right h C (r C y))
    exact gjEqV_trans B h1 (gjEval_eq t _ _ hE).1
  | _, _, @GnTm.app _ A B t u, _, Δ, r, ρ, ρ', h =>
    (gjEval_ren t r ρ ρ' h).1 Δ gjRenId _ _ (gjEval_ren u r ρ ρ' h)
  | _, _, .pair x y, _, _, r, ρ, ρ', h => ⟨gjEval_ren x r ρ ρ' h, gjEval_ren y r ρ ρ' h⟩
  | _, _, .fst t, _, _, r, ρ, ρ', h => (gjEval_ren t r ρ ρ' h).1
  | _, _, .snd t, _, _, r, ρ, ρ', h => (gjEval_ren t r ρ ρ' h).2
  | _, _, .tt, _, _, _, _, _, _ => rfl
  | _, _, .ff, _, _, _, _, _, _ => rfl
  | _, A, .ite b x y, _, _, r, ρ, ρ', h => by
    have hb : gjEval (gjRenTm r b) ρ = gjEval b (fun B x => ρ' B (r B x)) := gjEval_ren b r ρ ρ' h
    show GjEqV A (gjIte (gjEval (gjRenTm r b) ρ) (gjEval (gjRenTm r x) ρ) (gjEval (gjRenTm r y) ρ)) _
    rw [hb]
    exact gjIte_eq _ (gjEval_ren x r ρ ρ' h) (gjEval_ren y r ρ ρ' h)

/-- **Evaluating a substituted term** is evaluating in the substituted environment. -/
theorem gjEval_sub : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Γ' Δ : List GnTy} (σ : GjSub Γ' Γ)
    (ρ ρ' : GjEnv Γ' Δ), GjEqEnv ρ ρ' →
    GjEqV A (gjEval (gjSubTm σ t) ρ) (gjEval t (fun B x => gjEval (σ B x) ρ'))
  | _, _, .var x, _, _, σ, ρ, ρ', h => (gjEval_eq (σ _ x) ρ ρ' h).1
  | Γ, _, @GnTm.lam _ A B t, Γ', Δ, σ, ρ, ρ', h => by
    have hR : GjEqEnv (fun C (x : GnVar Γ C) => gjEval (σ C x) ρ') (fun C x => gjEval (σ C x) ρ') :=
      fun C x => gjEval_self (σ C x) (gjEqEnv_right h)
    refine gjEqV_arr (gjEval_self (GnTm.lam (gjSubTm (gjLiftS A σ) t)) (gjEqEnv_left h))
      (gjEval_self (GnTm.lam t) hR) ?_
    intro Δ' r1 a a' ha
    have hE' : GjEqEnv (gjExtEnv (gjWkEnv r1 ρ') a') (gjExtEnv (gjWkEnv r1 ρ') a') :=
      gjEqEnv_ext (gjEqEnv_wk r1 (gjEqEnv_right h)) (gjEqV_right ha)
    have h1 := gjEval_sub t (gjLiftS A σ) _ _ (gjEqEnv_ext (gjEqEnv_wk r1 h) ha)
    have hE : GjEqEnv (fun C x => gjEval (gjLiftS A σ C x) (gjExtEnv (gjWkEnv r1 ρ') a'))
        (gjExtEnv (gjWkEnv r1 (fun C x => gjEval (σ C x) ρ')) a') := by
      intro C x
      cases x with
      | zero => exact gjEqV_right ha
      | succ y =>
        have k1 := gjEval_ren (σ C y) gjWk1 _ _ hE'
        have k2 := (gjEval_eq (σ C y) ρ' ρ' (gjEqEnv_right h)).2 Δ' r1
        exact gjEqV_trans C k1 (gjEqV_symm C k2)
    exact gjEqV_trans B h1 (gjEval_eq t _ _ hE).1
  | _, _, @GnTm.app _ A B t u, _, Δ, σ, ρ, ρ', h =>
    (gjEval_sub t σ ρ ρ' h).1 Δ gjRenId _ _ (gjEval_sub u σ ρ ρ' h)
  | _, _, .pair x y, _, _, σ, ρ, ρ', h => ⟨gjEval_sub x σ ρ ρ' h, gjEval_sub y σ ρ ρ' h⟩
  | _, _, .fst t, _, _, σ, ρ, ρ', h => (gjEval_sub t σ ρ ρ' h).1
  | _, _, .snd t, _, _, σ, ρ, ρ', h => (gjEval_sub t σ ρ ρ' h).2
  | _, _, .tt, _, _, _, _, _, _ => rfl
  | _, _, .ff, _, _, _, _, _, _ => rfl
  | _, A, .ite b x y, _, _, σ, ρ, ρ', h => by
    have hb : gjEval (gjSubTm σ b) ρ = gjEval b (fun B x => gjEval (σ B x) ρ') := gjEval_sub b σ ρ ρ' h
    show GjEqV A (gjIte (gjEval (gjSubTm σ b) ρ) (gjEval (gjSubTm σ x) ρ) (gjEval (gjSubTm σ y) ρ)) _
    rw [hb]
    exact gjIte_eq _ (gjEval_sub x σ ρ ρ' h) (gjEval_sub y σ ρ ρ' h)

/-! ## Convertible terms evaluate to related values -/

theorem gjConv_eq {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} (h : GjConv t u) :
    ∀ {Δ : List GnTy} (ρ ρ' : GjEnv Γ Δ), GjEqEnv ρ ρ' → GjEqV A (gjEval t ρ) (gjEval u ρ') := by
  induction h with
  | refl t => exact fun ρ ρ' h => (gjEval_eq t ρ ρ' h).1
  | symm _ ih => exact fun ρ ρ' h => gjEqV_symm _ (ih ρ' ρ (gjEqEnv_symm h))
  | trans _ _ ih1 ih2 => exact fun ρ ρ' h => gjEqV_trans _ (ih1 ρ ρ' h) (ih2 ρ' ρ' (gjEqEnv_right h))
  | @lam Γ A B t t' _ ih =>
    intro Δ ρ ρ' h
    refine gjEqV_arr (gjEval_self (GnTm.lam t) (gjEqEnv_left h)) (gjEval_self (GnTm.lam t') (gjEqEnv_right h)) ?_
    intro Δ' r a a' ha
    exact ih _ _ (gjEqEnv_ext (gjEqEnv_wk r h) ha)
  | app _ _ ih1 ih2 => exact fun ρ ρ' h => (ih1 ρ ρ' h).1 _ gjRenId _ _ (ih2 ρ ρ' h)
  | pair _ _ ih1 ih2 => exact fun ρ ρ' h => ⟨ih1 ρ ρ' h, ih2 ρ ρ' h⟩
  | fst _ ih => exact fun ρ ρ' h => (ih ρ ρ' h).1
  | snd _ ih => exact fun ρ ρ' h => (ih ρ ρ' h).2
  | @ite Γ A b b' x x' y y' _ _ _ ihb ihx ihy =>
    intro Δ ρ ρ' h
    have hb : gjEval b ρ = gjEval b' ρ' := ihb ρ ρ' h
    show GjEqV A (gjIte (gjEval b ρ) (gjEval x ρ) (gjEval y ρ)) (gjIte (gjEval b' ρ') (gjEval x' ρ') (gjEval y' ρ'))
    rw [hb]
    exact gjIte_eq _ (ihx ρ ρ' h) (ihy ρ ρ' h)
  | @beta Γ A B t u =>
    intro Δ ρ ρ' h
    have h1 := gjEqV_symm B (gjEval_sub t (gjSg u) ρ' ρ' (gjEqEnv_right h))
    have hE : GjEqEnv (gjExtEnv (gjWkEnv gjRenId ρ) (gjEval u ρ)) (fun C x => gjEval (gjSg u C x) ρ') := by
      intro C x
      cases x with
      | zero => exact (gjEval_eq u ρ ρ' h).1
      | succ y => exact gjEqV_trans C (gjWkVal_id C (gjEqEnv_left h C y)) (h C y)
    exact gjEqV_trans B (gjEval_eq t _ _ hE).1 h1
  | @eta Γ A B t =>
    intro Δ ρ ρ' h
    refine gjEqV_arr (gjEval_self t (gjEqEnv_left h))
      (gjEval_self (GnTm.lam (GnTm.app (gjRenTm gjWk1 t) (GnTm.var GnVar.zero))) (gjEqEnv_right h)) ?_
    intro Δ' r a a' ha
    have hE : GjEqEnv (gjExtEnv (gjWkEnv r ρ') a') (gjExtEnv (gjWkEnv r ρ') a') :=
      gjEqEnv_ext (gjEqEnv_wk r (gjEqEnv_right h)) (gjEqV_right ha)
    have h1 := ((gjEval_eq t ρ ρ' h).2 Δ' r).1 Δ' gjRenId a a' ha
    have h2 := (gjEval_ren t gjWk1 _ _ hE).1 Δ' gjRenId a' a' (gjEqV_right ha)
    exact gjEqV_trans B h1 (gjEqV_symm B h2)
  | fstPair x _ => exact fun ρ ρ' h => (gjEval_eq x ρ ρ' h).1
  | sndPair _ y => exact fun ρ ρ' h => (gjEval_eq y ρ ρ' h).1
  | etaPair t => exact fun ρ ρ' h => (gjEval_eq t ρ ρ' h).1
  | iteT x _ => exact fun ρ ρ' h => (gjEval_eq x ρ ρ' h).1
  | iteF _ y => exact fun ρ ρ' h => (gjEval_eq y ρ ρ' h).1

/-! ## Completeness -/

theorem gjEnv0_eq (Γ : List GnTy) : GjEqEnv (gjEnv0 Γ) (gjEnv0 Γ) :=
  fun A x => gjReflect_self A (GjNe.var x)

/-- **Completeness of the normalizer for βη-conversion**: convertible terms have
the same normal form. -/
theorem gjNorm_complete {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} (h : GjConv t u) :
    gjNorm t = gjNorm u :=
  gjReify_eq A (gjConv_eq h (gjEnv0 Γ) (gjEnv0 Γ) (gjEnv0_eq Γ))

/-- Every βη-conversion of the fragment is derivable in `TT.pres`, with a certificate. -/
theorem gjConv_derivable {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} (h : GjConv t u) :
    Derivable Examples.TT.pres (.tmEq [] (gnTm t) (gnTm u) (gnSort Γ A)) :=
  gjEq_of_norm (by unfold gjNormTm; rw [gjNorm_complete h])

/-- **Different normal forms: not convertible.** -/
theorem gjNot_conv {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} (h : gjNormTm t ≠ gjNormTm u) :
    ¬ GjConv t u :=
  fun hc => h (by unfold gjNormTm; rw [gjNorm_complete hc])

end Gat
end TreeCalculus

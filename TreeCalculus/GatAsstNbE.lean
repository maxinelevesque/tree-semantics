/-
# The assistant: normalization by evaluation for open terms

Round 4 (`GatNbE`) decided closed boolean equations of the simply typed
fragment (`→`, `×`, `Bool`) by evaluating into Lean's types and reading back
`true` or `false`. Here the fragment's *open* terms, at every type, get
normal forms, by normalization by evaluation in a Kripke model over
renamings (Berger–Schwichtenberg, Coquand, Altenkirch–Hofmann–Streicher).
This module only computes; the certificates (`GatAsstCert`) and the
completeness theorem (`GatAsstComplete`) are proved later.

**Normal forms** are β-normal and η-long: a normal form of type `A ⇒ B` is a
`λ`, one of type `A × B` a pair, one of type `Bool` is `true`, `false`, or a
neutral term. Neutral terms are a variable applied to normal forms,
projected, or eliminated by `if` with normal branches: `GjNe`, `GjNf`.
`TT.pres` has no η-law for `Bool` and no commuting conversions, so `if` on a
neutral boolean stays a neutral of the branches' type (at a function type it
is then η-expanded: `λz. (if n f g) z`).

**The model.** A value of `Bool` over a context `Γ` is a normal boolean; a
value of `A ⇒ B` over `Γ` is a family of functions, one for each renaming
`Δ ← Γ`, from values of `A` over `Δ` to values of `B` over `Δ`; a value of
`A × B` is a pair of values (`GjVal`). Evaluation (`gjEval`) interprets
`λ` by such families and `if` by its β-laws on `true` and `false` and by a
neutral otherwise; `gjReflect` turns a neutral term into a value (η-expanding
it), `gjReify` reads a value back as a normal form, applying functions to a
fresh variable. Everything is structurally recursive: the normalizer is a
total Lean function.

* `GjNe`, `GjNf`, `gjNeTm`, `gjNfTm`   neutral and normal forms, and their embedding into
                                  the fragment's terms `GnTm`
* `GjRen`, `gjRenId`, `gjWk1`, `gjRenComp`, `gjLift`, `gjRenNe`, `gjRenNf`   renamings
* **`GjVal`**, `gjWkVal`, `GjEnv`, `gjExtEnv`, `gjWkEnv`   the Kripke model
* **`gjReflect`**, **`gjReify`**, `gjIte`, **`gjEval`**
* **`gjNorm`**                    **the normal form of an open term**, `gjEnv0` the
                                  environment of reflected variables
* `gjNormTm`                      its translation into `TT.pres`, a `Tm`
* `gjShowNf`                      a printer for examples

Not proved here. Everything is a definition. That `gjNorm t` is derivably
equal to `t` in `TT.pres` is `gjCert` (`GatAsstCert`); that convertible terms
have the same normal form is `GatAsstComplete`. Dependent types, the
universe and terms of `TT.pres` that are not translations of the fragment are
not normalized.
-/
import TreeCalculus.GatNbE

namespace TreeCalculus
namespace Gat

/-! ## Normal forms -/

mutual
/-- **Neutral terms**: a variable under eliminations. -/
inductive GjNe : List GnTy → GnTy → Type where
  | var {Γ : List GnTy} {A : GnTy} : GnVar Γ A → GjNe Γ A
  | app {Γ : List GnTy} {A B : GnTy} : GjNe Γ (.arr A B) → GjNf Γ A → GjNe Γ B
  | fst {Γ : List GnTy} {A B : GnTy} : GjNe Γ (.prod A B) → GjNe Γ A
  | snd {Γ : List GnTy} {A B : GnTy} : GjNe Γ (.prod A B) → GjNe Γ B
  | ite {Γ : List GnTy} {A : GnTy} : GjNe Γ .bool → GjNf Γ A → GjNf Γ A → GjNe Γ A
/-- **Normal forms**, β-normal and η-long: neutrals only at `Bool`. -/
inductive GjNf : List GnTy → GnTy → Type where
  | ne {Γ : List GnTy} : GjNe Γ .bool → GjNf Γ .bool
  | tt {Γ : List GnTy} : GjNf Γ .bool
  | ff {Γ : List GnTy} : GjNf Γ .bool
  | lam {Γ : List GnTy} {A B : GnTy} : GjNf (A :: Γ) B → GjNf Γ (.arr A B)
  | pair {Γ : List GnTy} {A B : GnTy} : GjNf Γ A → GjNf Γ B → GjNf Γ (.prod A B)
end

mutual
/-- A neutral term as a term of the fragment. -/
def gjNeTm : {Γ : List GnTy} → {A : GnTy} → GjNe Γ A → GnTm Γ A
  | _, _, .var x => .var x
  | _, _, .app n m => .app (gjNeTm n) (gjNfTm m)
  | _, _, .fst n => .fst (gjNeTm n)
  | _, _, .snd n => .snd (gjNeTm n)
  | _, _, .ite n x y => .ite (gjNeTm n) (gjNfTm x) (gjNfTm y)
/-- A normal form as a term of the fragment. -/
def gjNfTm : {Γ : List GnTy} → {A : GnTy} → GjNf Γ A → GnTm Γ A
  | _, _, .ne n => gjNeTm n
  | _, _, .tt => .tt
  | _, _, .ff => .ff
  | _, _, .lam t => .lam (gjNfTm t)
  | _, _, .pair x y => .pair (gjNfTm x) (gjNfTm y)
end

/-! ## Renamings -/

/-- A renaming from `Γ` to `Δ`: every variable of `Γ` goes to one of `Δ` of the
same type. -/
abbrev GjRen (Δ Γ : List GnTy) : Type := (A : GnTy) → GnVar Γ A → GnVar Δ A

def gjRenId {Γ : List GnTy} : GjRen Γ Γ := fun _ x => x

/-- Weakening by one variable. -/
def gjWk1 {Γ : List GnTy} {B : GnTy} : GjRen (B :: Γ) Γ := fun _ x => .succ x

/-- First `ρ`, then `ρ'`. -/
def gjRenComp {Θ Δ Γ : List GnTy} (ρ : GjRen Δ Γ) (ρ' : GjRen Θ Δ) : GjRen Θ Γ :=
  fun A x => ρ' A (ρ A x)

/-- A renaming under a binder. -/
def gjLift {Δ Γ : List GnTy} (B : GnTy) (ρ : GjRen Δ Γ) : (A : GnTy) → GnVar (B :: Γ) A → GnVar (B :: Δ) A
  | _, .zero => .zero
  | _, .succ x => .succ (ρ _ x)

mutual
def gjRenNe : {Δ Γ : List GnTy} → GjRen Δ Γ → {A : GnTy} → GjNe Γ A → GjNe Δ A
  | _, _, ρ, _, .var x => .var (ρ _ x)
  | _, _, ρ, _, .app n m => .app (gjRenNe ρ n) (gjRenNf ρ m)
  | _, _, ρ, _, .fst n => .fst (gjRenNe ρ n)
  | _, _, ρ, _, .snd n => .snd (gjRenNe ρ n)
  | _, _, ρ, _, .ite n x y => .ite (gjRenNe ρ n) (gjRenNf ρ x) (gjRenNf ρ y)
def gjRenNf : {Δ Γ : List GnTy} → GjRen Δ Γ → {A : GnTy} → GjNf Γ A → GjNf Δ A
  | _, _, ρ, _, .ne n => .ne (gjRenNe ρ n)
  | _, _, _, _, .tt => .tt
  | _, _, _, _, .ff => .ff
  | _, _, ρ, _, @GjNf.lam _ A _ t => .lam (gjRenNf (gjLift A ρ) t)
  | _, _, ρ, _, .pair x y => .pair (gjRenNf ρ x) (gjRenNf ρ y)
end

/-! ## The Kripke model -/

/-- **Values** of a type over a context. Reducible, so that a value of a
function type can be applied (as `GnDen` in `GatNbE`). -/
@[reducible] def GjVal : GnTy → List GnTy → Type
  | .bool, Γ => GjNf Γ .bool
  | .arr A B, Γ => (Δ : List GnTy) → GjRen Δ Γ → GjVal A Δ → GjVal B Δ
  | .prod A B, Γ => GjVal A Γ × GjVal B Γ

/-- Values move along renamings. -/
def gjWkVal : (A : GnTy) → {Δ Γ : List GnTy} → GjRen Δ Γ → GjVal A Γ → GjVal A Δ
  | .bool, _, _, ρ, v => gjRenNf ρ (show GjNf _ .bool from v)
  | .arr _ _, _, _, ρ, f => fun Θ ρ' a => f Θ (gjRenComp ρ ρ') a
  | .prod A B, _, _, ρ, p => (gjWkVal A ρ (Prod.fst p), gjWkVal B ρ (Prod.snd p))

mutual
/-- **Reflection**: a neutral term as a value, η-expanded. -/
def gjReflect : (A : GnTy) → {Γ : List GnTy} → GjNe Γ A → GjVal A Γ
  | .bool, _, n => GjNf.ne n
  | .arr A B, _, n => fun _ ρ a => gjReflect B (GjNe.app (gjRenNe ρ n) (gjReify A a))
  | .prod A B, _, n => (gjReflect A (GjNe.fst n), gjReflect B (GjNe.snd n))
/-- **Reification**: a value read back as a normal form. -/
def gjReify : (A : GnTy) → {Γ : List GnTy} → GjVal A Γ → GjNf Γ A
  | .bool, _, v => v
  | .arr A B, Γ, f => GjNf.lam (gjReify B (f (A :: Γ) gjWk1 (gjReflect A (GjNe.var GnVar.zero))))
  | .prod A B, _, p => GjNf.pair (gjReify A (Prod.fst p)) (gjReify B (Prod.snd p))
end

/-- Environments: a value over `Δ` for each variable of `Γ`. -/
abbrev GjEnv (Γ Δ : List GnTy) : Type := (A : GnTy) → GnVar Γ A → GjVal A Δ

def gjExtEnv {Γ Δ : List GnTy} {B : GnTy} (ρ : GjEnv Γ Δ) (a : GjVal B Δ) :
    (A : GnTy) → GnVar (B :: Γ) A → GjVal A Δ
  | _, .zero => a
  | _, .succ x => ρ _ x

def gjWkEnv {Γ Δ Δ' : List GnTy} (r : GjRen Δ' Δ) (ρ : GjEnv Γ Δ) : GjEnv Γ Δ' :=
  fun A x => gjWkVal A r (ρ A x)

/-- `if` on a value: its β-laws on `true` and `false`, a neutral otherwise. -/
def gjIte : {Δ : List GnTy} → {A : GnTy} → GjNf Δ .bool → GjVal A Δ → GjVal A Δ → GjVal A Δ
  | _, _, .tt, x, _ => x
  | _, _, .ff, _, y => y
  | _, A, .ne n, x, y => gjReflect A (GjNe.ite n (gjReify A x) (gjReify A y))

/-- **Evaluation** in the Kripke model. -/
def gjEval : {Γ : List GnTy} → {A : GnTy} → GnTm Γ A → {Δ : List GnTy} → GjEnv Γ Δ → GjVal A Δ
  | _, _, .var x, _, ρ => ρ _ x
  | _, _, .lam t, _, ρ => fun _ r a => gjEval t (gjExtEnv (gjWkEnv r ρ) a)
  | _, _, .app t u, Δ, ρ => gjEval t ρ Δ gjRenId (gjEval u ρ)
  | _, _, .pair x y, _, ρ => (gjEval x ρ, gjEval y ρ)
  | _, _, .fst t, _, ρ => Prod.fst (gjEval t ρ)
  | _, _, .snd t, _, ρ => Prod.snd (gjEval t ρ)
  | _, _, .tt, _, _ => GjNf.tt
  | _, _, .ff, _, _ => GjNf.ff
  | _, _, .ite b x y, _, ρ => gjIte (gjEval b ρ) (gjEval x ρ) (gjEval y ρ)

/-- The environment of reflected variables. -/
def gjEnv0 (Γ : List GnTy) : GjEnv Γ Γ := fun A x => gjReflect A (GjNe.var x)

/-- **The normal form** of an open term. -/
def gjNorm {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) : GjNf Γ A := gjReify A (gjEval t (gjEnv0 Γ))

/-- The normal form as a term of `TT.pres`. -/
def gjNormTm {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) : Tm := gnTm (gjNfTm (gjNorm t))

/-! ## Printing, for examples -/

/-- The index of a variable. -/
def gjVarIdx : {Γ : List GnTy} → {A : GnTy} → GnVar Γ A → Nat
  | _, _, .zero => 0
  | _, _, .succ x => gjVarIdx x + 1

mutual
def gjShowNe : {Γ : List GnTy} → {A : GnTy} → GjNe Γ A → String
  | _, _, .var x => "#" ++ toString (gjVarIdx x)
  | _, _, .app n m => "(" ++ gjShowNe n ++ " " ++ gjShowNf m ++ ")"
  | _, _, .fst n => "fst " ++ gjShowNe n
  | _, _, .snd n => "snd " ++ gjShowNe n
  | _, _, .ite n x y => "(if " ++ gjShowNe n ++ " then " ++ gjShowNf x ++ " else " ++ gjShowNf y ++ ")"
/-- A normal form as a string, with de Bruijn indices `#i`. -/
def gjShowNf : {Γ : List GnTy} → {A : GnTy} → GjNf Γ A → String
  | _, _, .ne n => gjShowNe n
  | _, _, .tt => "true"
  | _, _, .ff => "false"
  | _, _, .lam t => "(λ. " ++ gjShowNf t ++ ")"
  | _, _, .pair x y => "(" ++ gjShowNf x ++ ", " ++ gjShowNf y ++ ")"
end

end Gat
end TreeCalculus

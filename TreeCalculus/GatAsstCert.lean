/-
# The assistant: certificates for the normal forms of open terms

For every term `t : GnTm Γ A` of the simply typed fragment (`→`, `×`, `Bool`),
open or closed, at every type, the normal form `gjNorm t` of `GatAsstNbE` is
derivably equal to `t` in `TT.pres`, and the derivation is computed:

  `check TT.pres (⟦Γ⟧ ⊢ ⟦t⟧ = ⟦gjNorm t⟧ : ⟦A⟧) (gjCert t).1 = true`   (`gjCert_check`).

So `gjNorm` is a certifying normalizer, and two terms with the same normal
form are derivably equal, with a certificate (`gjEqCert`).

**The proof** is a Kripke logical relation between terms of `TT.pres` and
values of the model of `GatAsstNbE`, glued to the syntax and made
proof-relevant, as round 4's `GnR` (which related closed terms to values in
Lean's types). Every derivability in it is a certified tree (`GnD`), so the
lemmas are functions that build trees.

* The Kripke morphisms are `GjWk Δ Γ`: a renaming `Δ ← Γ` together with a
  substitution `σ : Sub ⟦Δ⟧ ⟦Γ⟧` of `TT.pres` and certificates that `σ` acts
  on every variable as the renaming does (`x[σ] = ρ(x)`). The identity,
  weakening by one variable (`σ = p`, where `x[p]` *is* the translation of the
  weakened variable), composition and lifting under a binder
  (`σ↑ = ⟨σ ∘ p, q⟩`) are such morphisms (`gjWkId`, `gjWkP`, `gjWkComp`,
  `gjWkLift`).
* **Renaming commutes with the translation**, up to derivable equality:
  `⟦n⟧[σ] = ⟦n renamed⟧` for neutral and normal forms (`gjRenEqNe`,
  `gjRenEqNf`); under `λ` through η, β and composition.
* `GjR A Δ t v`: at `Bool`, `t = ⟦v⟧`; at `A ⇒ B`, for every morphism
  `(ρ, σ) : Δ' ← Δ` and every `u` related to `a`, `t[σ] · u` is related to the
  value of `v` at `ρ` and `a`; at `A × B`, the projections are related. It is
  closed under derivable equality (`gjR_closed`) and monotone along morphisms
  (`gjR_mono`).
* Reflection and reification (`gjReflectR`, `gjReifyR`): a neutral term is
  related to its reflection, and a related term is derivably equal to the
  normal form read back from the value (η for functions and pairs).
* The fundamental lemma (`gjFund`): a term closed by a related substitution
  is related to its value.

* `gjSubT`, `gjApl`, `gjFst`, `gjSnd`, `gjSubTy`   the translation's forms of `t[σ]`, `·`,
                                  `fst`, `snd`, and the typing of `t[σ]`
* **`GjWk`**, `gjWkId`, `gjWkP`, `gjWkComp`, `gjLiftSub`, `gjWkLift`
* **`gjRenEqNe`**, **`gjRenEqNf`**   renaming commutes with the translation
* **`GjR`**, `gjR_has`, **`gjR_closed`**, **`gjR_mono`**
* **`gjReflectR`**, **`gjReifyR`**
* `GjEnvR`, `gjEnvR_cons`, `gjEnvR_wk`, `gjFundIte`, **`gjFund`**, `gjEnvR0`
* **`gjCert`**, **`gjCert_check`**, **`gjNorm_sound`**
                                  **the certificate of `⟦Γ⟧ ⊢ ⟦t⟧ = ⟦gjNorm t⟧ : ⟦A⟧`**
* `gjEqCert`, **`gjEq_of_norm`**  equal normal forms: a certified derivation of `⟦t⟧ = ⟦u⟧`

Not proved here. The converse (convertible terms have equal normal forms) is
in `GatAsstComplete`, for the fragment's own βη-theory; that every equation
derivable in `TT.pres` between translated terms is such a conversion
(conservativity of `TT.pres` over the fragment) is not proved. The
certificates are large trees with much sharing; their size is not bounded
here, and they are not re-checked in the kernel (their acceptance is the
theorem). Dependent types and the universe are not covered.
-/
import TreeCalculus.GatAsstNbE
import TreeCalculus.GatAsstScheme
import TreeCalculus.GatAsstSchemeEq
import TreeCalculus.GatAsstSchemeBeta
import TreeCalculus.GatAsstSchemeApp
import TreeCalculus.GatAsstSchemeProj
import TreeCalculus.GatNbECanon

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## The translation's forms -/

/-- `t[σ]` for `t` over `Γ` of type `A` and `σ : Sub ⟦Δ⟧ ⟦Γ⟧`, annotated as the translation. -/
abbrev gjSubT (Δ Γ : List GnTy) (A : GnTy) (t s : Tm) : Tm :=
  tmSub (gnCx Δ) (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) t s

/-- `t · u` over `Δ`, annotated as the translation annotates it. -/
abbrev gjApl (Δ : List GnTy) (A B : GnTy) (t u : Tm) : Tm :=
  aplTm (gnCx Δ) (gnA (gnCx Δ) (gnTy0 A)) (gnA (gnE (gnCx Δ) (gnTy0 A)) (gnTy0 B)) t u

abbrev gjFst (Δ : List GnTy) (A B : GnTy) (t : Tm) : Tm :=
  fstTm (gnCx Δ) (gnA (gnCx Δ) (gnTy0 A)) (gnA (gnE (gnCx Δ) (gnTy0 A)) (gnTy0 B)) t

abbrev gjSnd (Δ : List GnTy) (A B : GnTy) (t : Tm) : Tm :=
  sndTm (gnCx Δ) (gnA (gnCx Δ) (gnTy0 A)) (gnA (gnE (gnCx Δ) (gnTy0 A)) (gnTy0 B)) t

/-- The typing of `t[σ]`. -/
def gjSubTy {Δ Γ : List GnTy} {A : GnTy} {t s : Tm} (hs : GnHas s (Sub (gnCx Δ) (gnCx Γ)))
    (ht : GnHas t (gnSort Γ A)) : GnHas (gjSubT Δ Γ A t s) (gnSort Δ A) :=
  gjI_sub (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) ht hs

/-- The typing of `t · u`. -/
def gjAplTy {Δ : List GnTy} {A B : GnTy} {t u : Tm} (ht : GnHas t (gnSort Δ (.arr A B)))
    (hu : GnHas u (gnSort Δ A)) : GnHas (gjApl Δ A B t u) (gnSort Δ B) :=
  gnI_app (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) ht hu

def gjFstTy {Δ : List GnTy} {A B : GnTy} {t : Tm} (ht : GnHas t (gnSort Δ (.prod A B))) :
    GnHas (gjFst Δ A B t) (gnSort Δ A) :=
  gnI_fst (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) ht

def gjSndTy {Δ : List GnTy} {A B : GnTy} {t : Tm} (ht : GnHas t (gnSort Δ (.prod A B))) :
    GnHas (gjSnd Δ A B t) (gnSort Δ B) :=
  gnI_snd (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) ht

/-! ## Kripke morphisms: renamings with their substitutions -/

/-- **A morphism of contexts**: a renaming, a substitution of `TT.pres` between the
translated contexts, and certificates that the substitution acts on each
variable as the renaming. -/
structure GjWk (Δ Γ : List GnTy) where
  ren : GjRen Δ Γ
  sub : Tm
  hsub : GnHas sub (Sub (gnCx Δ) (gnCx Γ))
  hvar : (A : GnTy) → (x : GnVar Γ A) →
    GnEq (gjSubT Δ Γ A (gnVarT x) sub) (gnVarT (ren A x)) (gnSort Δ A)

def gjWkId (Γ : List GnTy) : GjWk Γ Γ where
  ren := gjRenId
  sub := idS (gnCx Γ)
  hsub := gjI_id (gnCx_con Γ)
  hvar A x := gjI_eId (gnCx_con Γ) (gnTy0_ty A) (gnVarT_ty x)

/-- Weakening by one variable: the substitution `p`, under which a variable
becomes, syntactically, the translation of its weakening. -/
def gjWkP (Γ : List GnTy) (B : GnTy) : GjWk (B :: Γ) Γ where
  ren := gjWk1
  sub := pS (gnCx Γ) (gnA (gnCx Γ) (gnTy0 B))
  hsub := gjI_p (gnCx_con Γ) (gnTy0_ty B)
  hvar A x := gnD_refl (gnVarT_ty (@GnVar.succ Γ A B x))

/-- First `w`, then `w'`; the substitution is `w.sub ∘ w'.sub`. -/
def gjWkComp {Θ Δ Γ : List GnTy} (w : GjWk Δ Γ) (w' : GjWk Θ Δ) : GjWk Θ Γ where
  ren := gjRenComp w.ren w'.ren
  sub := compS (gnCx Θ) (gnCx Δ) (gnCx Γ) w'.sub w.sub
  hsub := gjI_comp (gnCx_con Θ) (gnCx_con Δ) (gnCx_con Γ) w'.hsub w.hsub
  hvar A x :=
    gnD_trans (gnD_symm (gjI_eComp (gnCx_con Θ) (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnVarT_ty x)
        w'.hsub w.hsub))
      (gnD_trans (gjDC_sub (gnCx_con Θ) (gnCx_con Δ) (gnTy0_ty A) w'.hsub (w.hvar A x))
        (w'.hvar A (w.ren A x)))

/-- The lifting `σ↑ = ⟨σ ∘ p, q⟩` of the substitution of `w` under a binder of type `B`. -/
abbrev gjLiftSub {Δ Γ : List GnTy} (B : GnTy) (w : GjWk Δ Γ) : Tm :=
  pair (gnCx (B :: Δ)) (gnCx Γ) (gnA (gnCx Γ) (gnTy0 B))
    (compS (gnCx (B :: Δ)) (gnCx Δ) (gnCx Γ) (pS (gnCx Δ) (gnA (gnCx Δ) (gnTy0 B))) w.sub)
    (qS (gnCx Δ) (gnA (gnCx Δ) (gnTy0 B)))

def gjLiftComp_ty {Δ Γ : List GnTy} (B : GnTy) (w : GjWk Δ Γ) :
    GnHas (compS (gnCx (B :: Δ)) (gnCx Δ) (gnCx Γ) (pS (gnCx Δ) (gnA (gnCx Δ) (gnTy0 B))) w.sub)
      (Sub (gnCx (B :: Δ)) (gnCx Γ)) :=
  gjI_comp (gnCx_con (B :: Δ)) (gnCx_con Δ) (gnCx_con Γ) (gjI_p (gnCx_con Δ) (gnTy0_ty B)) w.hsub

def gjLiftSub_ty {Δ Γ : List GnTy} (B : GnTy) (w : GjWk Δ Γ) :
    GnHas (gjLiftSub B w) (Sub (gnCx (B :: Δ)) (gnCx (B :: Γ))) :=
  gjI_ext (gnCx_con (B :: Δ)) (gnCx_con Γ) (gnTy0_ty B) (gjLiftComp_ty B w)
    (gnVarT_ty (@GnVar.zero Δ B))

def gjWkLiftVar {Δ Γ : List GnTy} (B : GnTy) (w : GjWk Δ Γ) : (A : GnTy) → (x : GnVar (B :: Γ) A) →
    GnEq (gjSubT (B :: Δ) (B :: Γ) A (gnVarT x) (gjLiftSub B w)) (gnVarT (gjLift B w.ren A x))
      (gnSort (B :: Δ) A)
  | _, .zero =>
    gjI_eVarZ (gnCx_con (B :: Δ)) (gnCx_con Γ) (gnTy0_ty B) (gjLiftComp_ty B w)
      (gnVarT_ty (@GnVar.zero Δ B))
  | A, .succ x =>
    gnD_trans (gjI_eVarS (gnCx_con (B :: Δ)) (gnCx_con Γ) (gnTy0_ty B) (gnTy0_ty A) (gnVarT_ty x)
        (gjLiftComp_ty B w) (gnVarT_ty (@GnVar.zero Δ B)))
      (gnD_trans (gnD_symm (gjI_eComp (gnCx_con (B :: Δ)) (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A)
          (gnVarT_ty x) (gjI_p (gnCx_con Δ) (gnTy0_ty B)) w.hsub))
        (gjDC_sub (gnCx_con (B :: Δ)) (gnCx_con Δ) (gnTy0_ty A) (gjI_p (gnCx_con Δ) (gnTy0_ty B))
          (w.hvar A x)))

/-- A morphism under a binder. -/
def gjWkLift {Δ Γ : List GnTy} (B : GnTy) (w : GjWk Δ Γ) : GjWk (B :: Δ) (B :: Γ) where
  ren := gjLift B w.ren
  sub := gjLiftSub B w
  hsub := gjLiftSub_ty B w
  hvar := gjWkLiftVar B w

/-! ## Renaming commutes with the translation -/

def gjNeTy {Γ : List GnTy} {A : GnTy} (n : GjNe Γ A) : GnHas (gnTm (gjNeTm n)) (gnSort Γ A) :=
  gnTm_ty (gjNeTm n)

def gjNfTy {Γ : List GnTy} {A : GnTy} (n : GjNf Γ A) : GnHas (gnTm (gjNfTm n)) (gnSort Γ A) :=
  gnTm_ty (gjNfTm n)

/-- `(λ t)[σ] = λ (t[σ↑])`, derived from η, composition and β. -/
def gjLamSub {Δ Γ : List GnTy} {A B : GnTy} (w : GjWk Δ Γ) {t : Tm}
    (ht : GnHas t (gnSort (A :: Γ) B)) :
    GnEq (gjSubT Δ Γ (.arr A B) (lamTm (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) (gnA (gnE (gnCx Γ) (gnTy0 A)) (gnTy0 B)) t)
        w.sub)
      (lamTm (gnCx Δ) (gnA (gnCx Δ) (gnTy0 A)) (gnA (gnE (gnCx Δ) (gnTy0 A)) (gnTy0 B))
        (gjSubT (A :: Δ) (A :: Γ) B t (gjLiftSub A w)))
      (gnSort Δ (.arr A B)) :=
  let hA := gnTy0_ty A
  let hB := gnTy0_ty B
  let hlam := gnI_lam (gnCx_con Γ) hA hB ht
  let hL := gjSubTy (A := .arr A B) w.hsub hlam
  let hq := gnVarT_ty (@GnVar.zero Δ A)
  gnD_trans (gjI_etaArr (gnCx_con Δ) hA hB hL)
    (gjDC_lam (gnCx_con Δ) hA hB
      (gnD_trans
        (gjDC_app (gnCx_con (A :: Δ)) hA hB hq
          (gjI_eComp (gnCx_con (A :: Δ)) (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty (.arr A B)) hlam
            (gjI_p (gnCx_con Δ) hA) w.hsub)
          (gnD_refl hq))
        (gjI_eBeta (gnCx_con (A :: Δ)) (gnCx_con Γ) hA hB ht (gjLiftComp_ty A w) hq)))

mutual
/-- **Renaming a neutral term commutes with the translation.** -/
def gjRenEqNe : {Δ Γ : List GnTy} → (w : GjWk Δ Γ) → {A : GnTy} → (n : GjNe Γ A) →
    GnEq (gjSubT Δ Γ A (gnTm (gjNeTm n)) w.sub) (gnTm (gjNeTm (gjRenNe w.ren n))) (gnSort Δ A)
  | _, _, w, _, .var x => w.hvar _ x
  | Δ, Γ, w, _, @GjNe.app _ A B n m =>
    gnD_trans (gjI_eApp (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gjNeTy n) (gjNfTy m) w.hsub)
      (gjDC_app (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjSubTy w.hsub (gjNfTy m))
        (gjRenEqNe w n) (gjRenEqNf w m))
  | Δ, Γ, w, _, @GjNe.fst _ A B n =>
    gnD_trans (gjI_eFst (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gjNeTy n) w.hsub)
      (gjDC_fst (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjRenEqNe w n))
  | Δ, Γ, w, _, @GjNe.snd _ A B n =>
    gnD_trans (gjI_eSnd (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gjNeTy n) w.hsub)
      (gjDC_snd (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjSubTy (A := .prod A B) w.hsub (gjNeTy n))
        (gjRenEqNe w n))
  | Δ, Γ, w, _, @GjNe.ite _ A n x y =>
    gnD_trans (gjI_eIte (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gjNeTy n) (gjNfTy x) (gjNfTy y) w.hsub)
      (gjDC_ite (gnCx_con Δ) (gnTy0_ty A) (gjSubTy (A := .bool) w.hsub (gjNeTy n)) (gjRenEqNe w n)
        (gjRenEqNf w x) (gjRenEqNf w y))
/-- **Renaming a normal form commutes with the translation.** -/
def gjRenEqNf : {Δ Γ : List GnTy} → (w : GjWk Δ Γ) → {A : GnTy} → (n : GjNf Γ A) →
    GnEq (gjSubT Δ Γ A (gnTm (gjNfTm n)) w.sub) (gnTm (gjNfTm (gjRenNf w.ren n))) (gnSort Δ A)
  | _, _, w, _, .ne n => gjRenEqNe w n
  | Δ, Γ, w, _, .tt => gjI_eTrue (gnCx_con Δ) (gnCx_con Γ) w.hsub
  | Δ, Γ, w, _, .ff => gjI_eFalse (gnCx_con Δ) (gnCx_con Γ) w.hsub
  | Δ, _, w, _, @GjNf.lam _ A B t =>
    gnD_trans (gjLamSub w (gjNfTy t))
      (gjDC_lam (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjRenEqNf (gjWkLift A w) t))
  | Δ, Γ, w, _, @GjNf.pair _ A B x y =>
    let hp := gjSubTy (A := .prod A B) w.hsub (gnTm_ty (gjNfTm (GjNf.pair x y)))
    gnD_trans (gjI_etaPrd (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) hp)
      (gjDC_pair (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjFstTy hp)
        (gnD_trans (gjI_eFstPair (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gjNfTy x) (gjNfTy y)
          w.hsub) (gjRenEqNf w x))
        (gnD_trans (gjI_eSndPair (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gjNfTy x) (gjNfTy y)
          w.hsub) (gjRenEqNf w y)))
end

/-! ## The logical relation -/

/-- **The Kripke logical relation** between terms of `TT.pres` over `⟦Δ⟧` and
values over `Δ`, with certified derivations as its evidence. -/
def GjR : (A : GnTy) → (Δ : List GnTy) → Tm → GjVal A Δ → Type
  | .bool, Δ, t, v => GnHas t (gnSort Δ .bool) ×
      GnEq t (gnTm (gjNfTm (show GjNf Δ .bool from v))) (gnSort Δ .bool)
  | .arr A B, Δ, t, f => GnHas t (gnSort Δ (.arr A B)) ×
      ((Δ' : List GnTy) → (w : GjWk Δ' Δ) → (u : Tm) → (a : GjVal A Δ') → GjR A Δ' u a →
        GjR B Δ' (gjApl Δ' A B (gjSubT Δ' Δ (.arr A B) t w.sub) u) (f Δ' w.ren a))
  | .prod A B, Δ, t, p => GnHas t (gnSort Δ (.prod A B)) ×
      (GjR A Δ (gjFst Δ A B t) (Prod.fst p) × GjR B Δ (gjSnd Δ A B t) (Prod.snd p))

def gjRb_eq {Δ : List GnTy} {t : Tm} {v : GjNf Δ .bool} (h : GjR .bool Δ t v) :
    GnEq t (gnTm (gjNfTm v)) (gnSort Δ .bool) :=
  (show GnHas t (gnSort Δ .bool) × GnEq t (gnTm (gjNfTm v)) (gnSort Δ .bool) from h).2

def gjRa_app {Δ : List GnTy} {A B : GnTy} {t : Tm} {f : GjVal (.arr A B) Δ} (h : GjR (.arr A B) Δ t f) :
    (Δ' : List GnTy) → (w : GjWk Δ' Δ) → (u : Tm) → (a : GjVal A Δ') → GjR A Δ' u a →
      GjR B Δ' (gjApl Δ' A B (gjSubT Δ' Δ (.arr A B) t w.sub) u) (f Δ' w.ren a) :=
  (show GnHas t (gnSort Δ (.arr A B)) ×
    ((Δ' : List GnTy) → (w : GjWk Δ' Δ) → (u : Tm) → (a : GjVal A Δ') → GjR A Δ' u a →
      GjR B Δ' (gjApl Δ' A B (gjSubT Δ' Δ (.arr A B) t w.sub) u) (f Δ' w.ren a)) from h).2

def gjRp_fst {Δ : List GnTy} {A B : GnTy} {t : Tm} {p : GjVal (.prod A B) Δ} (h : GjR (.prod A B) Δ t p) :
    GjR A Δ (gjFst Δ A B t) (Prod.fst p) :=
  (show GnHas t (gnSort Δ (.prod A B)) ×
    (GjR A Δ (gjFst Δ A B t) (Prod.fst p) × GjR B Δ (gjSnd Δ A B t) (Prod.snd p)) from h).2.1

def gjRp_snd {Δ : List GnTy} {A B : GnTy} {t : Tm} {p : GjVal (.prod A B) Δ} (h : GjR (.prod A B) Δ t p) :
    GjR B Δ (gjSnd Δ A B t) (Prod.snd p) :=
  (show GnHas t (gnSort Δ (.prod A B)) ×
    (GjR A Δ (gjFst Δ A B t) (Prod.fst p) × GjR B Δ (gjSnd Δ A B t) (Prod.snd p)) from h).2.2

/-- A related term has the type. -/
def gjR_has : {A : GnTy} → {Δ : List GnTy} → {t : Tm} → {v : GjVal A Δ} → GjR A Δ t v →
    GnHas t (gnSort Δ A)
  | .bool, _, _, _, h => (show GnHas _ _ × GnEq _ _ _ from h).1
  | .arr _ _, _, _, _, h => (show GnHas _ _ × _ from h).1
  | .prod _ _, _, _, _, h => (show GnHas _ _ × _ from h).1

/-- **The relation is closed under derivable equality.** -/
def gjR_closed : {A : GnTy} → {Δ : List GnTy} → {t t' : Tm} → {v : GjVal A Δ} →
    GjR A Δ t v → GnHas t' (gnSort Δ A) → GnEq t' t (gnSort Δ A) → GjR A Δ t' v
  | .bool, _, _, _, _, h, ht', e => (ht', gnD_trans e (gjRb_eq h))
  | .arr A B, Δ, _, _, _, h, ht', e => (ht', fun Δ' w u a ha =>
      gjR_closed (gjRa_app h Δ' w u a ha)
        (gjAplTy (gjSubTy (A := .arr A B) w.hsub ht') (gjR_has ha))
        (gjDC_app (gnCx_con Δ') (gnTy0_ty A) (gnTy0_ty B) (gjR_has ha)
          (gjDC_sub (gnCx_con Δ') (gnCx_con Δ) (gnTy0_ty (.arr A B)) w.hsub e) (gnD_refl (gjR_has ha))))
  | .prod A B, Δ, _, _, _, h, ht', e => (ht',
      gjR_closed (gjRp_fst h) (gjFstTy ht') (gjDC_fst (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) e),
      gjR_closed (gjRp_snd h) (gjSndTy ht') (gjDC_snd (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) ht' e))

/-- **The relation is monotone** along morphisms of contexts. -/
def gjR_mono : {A : GnTy} → {Δ Δ' : List GnTy} → {t : Tm} → {v : GjVal A Δ} → GjR A Δ t v →
    (w : GjWk Δ' Δ) → GjR A Δ' (gjSubT Δ' Δ A t w.sub) (gjWkVal A w.ren v)
  | .bool, Δ, Δ', _, v, h, w => (gjSubTy w.hsub (gjR_has h),
      gnD_trans (gjDC_sub (gnCx_con Δ') (gnCx_con Δ) (gnTy0_ty .bool) w.hsub (gjRb_eq h))
        (gjRenEqNf w (show GjNf Δ .bool from v)))
  | .arr A B, Δ, Δ', _, _, h, w => (gjSubTy w.hsub (gjR_has h), fun Δ'' w2 u a ha =>
      gjR_closed (gjRa_app h Δ'' (gjWkComp w w2) u a ha)
        (gjAplTy (gjSubTy (A := .arr A B) w2.hsub (gjSubTy (A := .arr A B) w.hsub (gjR_has h))) (gjR_has ha))
        (gjDC_app (gnCx_con Δ'') (gnTy0_ty A) (gnTy0_ty B) (gjR_has ha)
          (gjI_eComp (gnCx_con Δ'') (gnCx_con Δ') (gnCx_con Δ) (gnTy0_ty (.arr A B)) (gjR_has h)
            w2.hsub w.hsub)
          (gnD_refl (gjR_has ha))))
  | .prod A B, Δ, Δ', _, _, h, w =>
    let hs := gjSubTy (A := .prod A B) w.hsub (gjR_has h)
    (hs,
      gjR_closed (gjR_mono (gjRp_fst h) w) (gjFstTy hs)
        (gnD_symm (gjI_eFst (gnCx_con Δ') (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjR_has h) w.hsub)),
      gjR_closed (gjR_mono (gjRp_snd h) w) (gjSndTy hs)
        (gnD_symm (gjI_eSnd (gnCx_con Δ') (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjR_has h) w.hsub)))

/-! ## Reflection and reification -/

mutual
/-- **A neutral term is related to its reflection.** -/
def gjReflectR : (A : GnTy) → {Δ : List GnTy} → (n : GjNe Δ A) →
    GjR A Δ (gnTm (gjNeTm n)) (gjReflect A n)
  | .bool, _, n => (gjNeTy n, gnD_refl (gjNeTy n))
  | .arr A B, _, n => (gjNeTy n, fun _ w _ _ ha =>
      gjR_closed (gjReflectR B (GjNe.app (gjRenNe w.ren n) (gjReify A _)))
        (gjAplTy (gjSubTy (A := .arr A B) w.hsub (gjNeTy n)) (gjR_has ha))
        (gjDC_app (gnCx_con _) (gnTy0_ty A) (gnTy0_ty B) (gjR_has ha) (gjRenEqNe w n) (gjReifyR A ha)))
  | .prod A B, _, n => (gjNeTy n, gjReflectR A (GjNe.fst n), gjReflectR B (GjNe.snd n))
/-- **A related term equals the normal form read back from its value.** -/
def gjReifyR : (A : GnTy) → {Δ : List GnTy} → {t : Tm} → {v : GjVal A Δ} → GjR A Δ t v →
    GnEq t (gnTm (gjNfTm (gjReify A v))) (gnSort Δ A)
  | .bool, _, _, _, h => gjRb_eq h
  | .arr A B, Δ, _, _, h =>
    gnD_trans (gjI_etaArr (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjR_has h))
      (gjDC_lam (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B)
        (gjReifyR B (gjRa_app h (A :: Δ) (gjWkP Δ A) _ _ (gjReflectR A (GjNe.var GnVar.zero)))))
  | .prod A B, Δ, _, _, h =>
    gnD_trans (gjI_etaPrd (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjR_has h))
      (gjDC_pair (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) (gjFstTy (gjR_has h))
        (gjReifyR A (gjRp_fst h)) (gjReifyR B (gjRp_snd h)))
end

/-! ## Environments and the fundamental lemma -/

/-- Related environments: a substitution `s : Sub ⟦Δ⟧ ⟦Γ⟧` whose action on each
variable is related to the value of the environment there. -/
def GjEnvR (Γ Δ : List GnTy) (s : Tm) (ρ : GjEnv Γ Δ) : Type :=
  GnHas s (Sub (gnCx Δ) (gnCx Γ)) ×
    ((A : GnTy) → (x : GnVar Γ A) → GjR A Δ (gjSubT Δ Γ A (gnVarT x) s) (ρ A x))

def gjEnvR_consVar {Γ Δ : List GnTy} {A : GnTy} {s u : Tm} {ρ : GjEnv Γ Δ} {a : GjVal A Δ}
    (h : GjEnvR Γ Δ s ρ) (ha : GjR A Δ u a) :
    (B : GnTy) → (x : GnVar (A :: Γ) B) →
      GjR B Δ (gjSubT Δ (A :: Γ) B (gnVarT x) (pair (gnCx Δ) (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) s u))
        (gjExtEnv ρ a B x)
  | _, .zero =>
    gjR_closed ha
      (gjSubTy (gjI_ext (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) h.1 (gjR_has ha))
        (gnVarT_ty (@GnVar.zero Γ A)))
      (gjI_eVarZ (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) h.1 (gjR_has ha))
  | B, .succ x =>
    gjR_closed (h.2 B x)
      (gjSubTy (gjI_ext (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) h.1 (gjR_has ha))
        (gnVarT_ty (@GnVar.succ Γ B A x)))
      (gjI_eVarS (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnVarT_ty x) h.1 (gjR_has ha))

def gjEnvR_cons {Γ Δ : List GnTy} {A : GnTy} {s u : Tm} {ρ : GjEnv Γ Δ} {a : GjVal A Δ}
    (h : GjEnvR Γ Δ s ρ) (ha : GjR A Δ u a) :
    GjEnvR (A :: Γ) Δ (pair (gnCx Δ) (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) s u) (gjExtEnv ρ a) :=
  (gjI_ext (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) h.1 (gjR_has ha), gjEnvR_consVar h ha)

def gjEnvR_wk {Γ Δ Δ' : List GnTy} {s : Tm} {ρ : GjEnv Γ Δ} (h : GjEnvR Γ Δ s ρ) (w : GjWk Δ' Δ) :
    GjEnvR Γ Δ' (compS (gnCx Δ') (gnCx Δ) (gnCx Γ) w.sub s) (gjWkEnv w.ren ρ) :=
  let hc := gjI_comp (gnCx_con Δ') (gnCx_con Δ) (gnCx_con Γ) w.hsub h.1
  (hc, fun A x =>
    gjR_closed (gjR_mono (h.2 A x) w) (gjSubTy hc (gnVarT_ty x))
      (gnD_symm (gjI_eComp (gnCx_con Δ') (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnVarT_ty x)
        w.hsub h.1)))

/-- The `if` case: by the value of the scrutinee, a β-law of `if` or a neutral `if`. -/
def gjFundIte {Δ : List GnTy} {A : GnTy} {lhs xs ys bs : Tm} {vx vy : GjVal A Δ}
    (hl : GnHas lhs (gnSort Δ A))
    (e1 : GnEq lhs (ifTm (gnCx Δ) (gnA (boolE (gnCx Δ)) (gnTy0 A)) xs ys bs) (gnSort Δ A))
    (hx : GjR A Δ xs vx) (hy : GjR A Δ ys vy) :
    (vb : GjNf Δ .bool) → GjR .bool Δ bs vb → GjR A Δ lhs (gjIte vb vx vy)
  | .tt, hb => gjR_closed hx hl (gnD_trans e1 (gnD_trans
      (gjDC_ite (gnCx_con Δ) (gnTy0_ty A) (gjR_has hb) (gjRb_eq hb) (gnD_refl (gjR_has hx))
        (gnD_refl (gjR_has hy)))
      (gjI_eIfT (gnCx_con Δ) (gnTy0_ty A) (gjR_has hx) (gjR_has hy))))
  | .ff, hb => gjR_closed hy hl (gnD_trans e1 (gnD_trans
      (gjDC_ite (gnCx_con Δ) (gnTy0_ty A) (gjR_has hb) (gjRb_eq hb) (gnD_refl (gjR_has hx))
        (gnD_refl (gjR_has hy)))
      (gjI_eIfF (gnCx_con Δ) (gnTy0_ty A) (gjR_has hx) (gjR_has hy))))
  | .ne n, hb => gjR_closed (gjReflectR A (GjNe.ite n (gjReify A vx) (gjReify A vy))) hl
      (gnD_trans e1 (gjDC_ite (gnCx_con Δ) (gnTy0_ty A) (gjR_has hb) (gjRb_eq hb)
        (gjReifyR A hx) (gjReifyR A hy)))

/-- **The fundamental lemma**, as a function: a term closed by a related
substitution is related to its value. -/
def gjFund : {Γ : List GnTy} → {A : GnTy} → (t : GnTm Γ A) → {Δ : List GnTy} → {s : Tm} →
    {ρ : GjEnv Γ Δ} → GjEnvR Γ Δ s ρ → GjR A Δ (gjSubT Δ Γ A (gnTm t) s) (gjEval t ρ)
  | _, _, .var x, _, _, _, h => h.2 _ x
  | Γ, _, @GnTm.lam _ A B t, Δ, _, _, h => (gjSubTy h.1 (gnTm_ty (GnTm.lam t)), fun Δ' w _ _ ha =>
      gjR_closed (gjFund t (gjEnvR_cons (gjEnvR_wk h w) ha))
        (gjAplTy (gjSubTy (A := .arr A B) w.hsub (gjSubTy h.1 (gnTm_ty (GnTm.lam t)))) (gjR_has ha))
        (gnD_trans
          (gjDC_app (gnCx_con Δ') (gnTy0_ty A) (gnTy0_ty B) (gjR_has ha)
            (gjI_eComp (gnCx_con Δ') (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty (.arr A B)) (gnTm_ty (GnTm.lam t))
              w.hsub h.1)
            (gnD_refl (gjR_has ha)))
          (gjI_eBeta (gnCx_con Δ') (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t)
            (gjI_comp (gnCx_con Δ') (gnCx_con Δ) (gnCx_con Γ) w.hsub h.1) (gjR_has ha))))
  | Γ, _, @GnTm.app _ A B t u, Δ, _, _, h =>
    let htS := gjSubTy (A := .arr A B) h.1 (gnTm_ty t)
    let huS := gjSubTy h.1 (gnTm_ty u)
    gjR_closed (gjRa_app (gjFund t h) Δ (gjWkId Δ) _ _ (gjFund u h)) (gjSubTy h.1 (gnTm_ty (GnTm.app t u)))
      (gnD_trans (gjI_eApp (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t) (gnTm_ty u) h.1)
        (gjDC_app (gnCx_con Δ) (gnTy0_ty A) (gnTy0_ty B) huS
          (gnD_symm (gjI_eId (gnCx_con Δ) (gnTy0_ty (.arr A B)) htS)) (gnD_refl huS)))
  | Γ, _, @GnTm.pair _ A B x y, Δ, _, _, h =>
    let hp := gjSubTy (A := .prod A B) h.1 (gnTm_ty (GnTm.pair x y))
    (hp,
      gjR_closed (gjFund x h) (gjFstTy hp)
        (gjI_eFstPair (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty x) (gnTm_ty y) h.1),
      gjR_closed (gjFund y h) (gjSndTy hp)
        (gjI_eSndPair (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty x) (gnTm_ty y) h.1))
  | Γ, _, @GnTm.fst _ A B t, Δ, _, _, h =>
    gjR_closed (gjRp_fst (gjFund t h)) (gjSubTy h.1 (gnTm_ty (GnTm.fst t)))
      (gjI_eFst (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t) h.1)
  | Γ, _, @GnTm.snd _ A B t, Δ, _, _, h =>
    gjR_closed (gjRp_snd (gjFund t h)) (gjSubTy h.1 (gnTm_ty (GnTm.snd t)))
      (gjI_eSnd (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t) h.1)
  | Γ, _, .tt, Δ, _, _, h => (gjSubTy h.1 (gnTm_ty (@GnTm.tt Γ)), gjI_eTrue (gnCx_con Δ) (gnCx_con Γ) h.1)
  | Γ, _, .ff, Δ, _, _, h => (gjSubTy h.1 (gnTm_ty (@GnTm.ff Γ)), gjI_eFalse (gnCx_con Δ) (gnCx_con Γ) h.1)
  | Γ, A, .ite b x y, Δ, _, ρ, h =>
    gjFundIte (gjSubTy h.1 (gnTm_ty (GnTm.ite b x y)))
      (gjI_eIte (gnCx_con Δ) (gnCx_con Γ) (gnTy0_ty A) (gnTm_ty b) (gnTm_ty x) (gnTm_ty y) h.1)
      (gjFund x h) (gjFund y h) (gjEval b ρ) (gjFund b h)

/-- The identity substitution is related to the environment of reflected variables. -/
def gjEnvR0 (Γ : List GnTy) : GjEnvR Γ Γ (idS (gnCx Γ)) (gjEnv0 Γ) :=
  (gjI_id (gnCx_con Γ), fun A x =>
    gjR_closed (gjReflectR A (GjNe.var x)) (gjSubTy (gjI_id (gnCx_con Γ)) (gnVarT_ty x))
      (gjI_eId (gnCx_con Γ) (gnTy0_ty A) (gnVarT_ty x)))

/-! ## The certificates -/

/-- **The certificate** of `⟦Γ⟧ ⊢ ⟦t⟧ = ⟦gjNorm t⟧ : ⟦A⟧`, computed from `t`. -/
def gjCert {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) : GnEq (gnTm t) (gjNormTm t) (gnSort Γ A) :=
  gnD_trans (gnD_symm (gjI_eId (gnCx_con Γ) (gnTy0_ty A) (gnTm_ty t))) (gjReifyR A (gjFund t (gjEnvR0 Γ)))

/-- **The certificate is always accepted.** -/
theorem gjCert_check {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) :
    check TT.pres (.tmEq [] (gnTm t) (gjNormTm t) (gnSort Γ A)) (gjCert t).1 = true :=
  (gjCert t).2

/-- **Soundness of the normalizer**: every term of the fragment, open or closed,
at every type, is derivably equal in `TT.pres` to its normal form. -/
theorem gjNorm_sound {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) :
    Derivable TT.pres (.tmEq [] (gnTm t) (gjNormTm t) (gnSort Γ A)) :=
  check_sound _ (gjCert_check t)

/-- A certified derivation of `⟦t⟧ = ⟦u⟧` when the normal forms agree. -/
def gjEqCert {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) (h : gjNormTm t = gjNormTm u) :
    GnEq (gnTm t) (gnTm u) (gnSort Γ A) :=
  gnD_trans (gjCert t) (gnD_symm (show GnEq (gnTm u) (gjNormTm t) (gnSort Γ A) from h ▸ gjCert u))

/-- **Equal normal forms give a derivable equation.** -/
theorem gjEq_of_norm {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} (h : gjNormTm t = gjNormTm u) :
    Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (gnSort Γ A)) :=
  check_sound _ (gjEqCert t u h).2

end Gat
end TreeCalculus

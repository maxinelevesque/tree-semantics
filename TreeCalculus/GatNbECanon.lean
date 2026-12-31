/-
# Canonicity for closed booleans, with computed certificates

For the simply typed fragment of `GatNbE` read into `TT.pres`: every closed
term `t` of type `Bool` is derivably equal, in `TT.pres`, to `true` or to
`false`, namely to its normal form `gnNorm t`, the boolean it evaluates to.
More: the derivation is computed. `gnCert t` is a derivation tree, built by a
Lean function from the term, together with the proof that `check` accepts it
for `◇ ⊢ ⟦t⟧ = gnNorm t : Bool`, for every `t`:

  `check TT.pres (◇ ⊢ ⟦t⟧ = gnNorm t : Bool) (gnCert t).1 = true`   (`gnCert_check`).

So the normalizer is certifying, and its certificate never fails: canonicity
holds in the GAT itself, through every substitution law and conversion the
73 declarations need, and each instance comes with its derivation.

**The proof** is a logical relation between closed terms of `TT.pres` and
values of the standard semantics (Tait's computability, glued to the
syntax), made proof-relevant: every derivability in it is a certified tree
(`GnD`, a tree with the fact that `check` accepts it), so the fundamental
lemma is a function that builds trees. `GnR A t x` is: for `bool`, typings
and a tree of `◇ ⊢ t = b̂ : Bool[ε]`, `b̂` being `true` or `false` as `x` is;
for `A ⇒ B`, a typing of `t` and a function sending each `u` related to `a`
to a relation between `t · u` and `x a`; for `A × B`, a typing of `t` and
relations for its projections. It is closed under derivable equality
(`gnR_closed`, using the congruences `gnDC_…` of `GatNbEScheme`, computed
along conversion-free schemes). The fundamental lemma (`gnFund`) relates the
translation of every `t : Γ ⊢ A`, closed by an explicit substitution
`s : Sub ◇ ⟦Γ⟧` of related terms (`GnEnvR`), to its value: the translation is
never substituted into syntactically; `TT.pres` pushes the explicit
substitution through, and each step is an instance of a scheme.

* `gnTy0_ty`, `gnCx_con`, `gnVarT_ty`, **`gnTm_ty`**
                                  certified typings of the translations of types, contexts, terms
* **`GnR`**, `gnR_has`, **`gnR_closed`**, `GnEnvR`, `gnEnvR_has`
* `gnFundVar`, `gnFundIte`, **`gnFund`**   the fundamental lemma, as a function
* **`gnCert`**, **`gnCert_check`**   **the certificate of `◇ ⊢ ⟦t⟧ = gnNorm t : Bool`, always
                                  accepted by `check`**
* **`gnCanon`**                   `Derivable TT.pres (◇ ⊢ ⟦t⟧ = gnNorm t : Bool)`
* `gnCanon_true_or_false`         `◇ ⊢ ⟦t⟧ = true : Bool` or `◇ ⊢ ⟦t⟧ = false : Bool`
* `gnEqCert`, **`gnEq_of_eval`**  equal values: a certified derivation of `◇ ⊢ ⟦t⟧ = ⟦u⟧ : Bool`

Not proved here. That distinct values give non-derivable equations is in
`GatNbESem`, through the set model. Canonicity is proved for the image of the
simply typed fragment only: not for arbitrary closed terms of `TT.pres` of
sort `Tm ◇ Bool` (which may use dependent `Π` and `Σ`, the universe, `El`,
and terms that are not translations), and not for open terms or at higher
types, where `TT.pres` has no η-law for `Bool` and the relation gives no
normal forms. The certificates are large trees with much sharing; their size
is not bounded here.
-/
import TreeCalculus.GatNbESchemeApp
import TreeCalculus.GatNbESchemePair
import TreeCalculus.GatNbESchemeProj

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## The translation is well typed -/

def gnTy0_ty : (A : GnTy) → GnTy0 (gnTy0 A)
  | .bool => gnTyBoolD
  | .arr A B => gnI_tyArr (gnTy0_ty A) (gnTy0_ty B)
  | .prod A B => gnI_tyPrd (gnTy0_ty A) (gnTy0_ty B)

def gnCx_con : (Γ : List GnTy) → GnCon (gnCx Γ)
  | [] => gnConEmpD
  | A :: Γ => gnI_conExt (gnCx_con Γ) (gnTy0_ty A)

def gnVarT_ty : {Γ : List GnTy} → {A : GnTy} → (x : GnVar Γ A) → GnHas (gnVarT x) (gnSort Γ A)
  | _, _, @GnVar.zero Γ A => gnI_varZ (gnCx_con Γ) (gnTy0_ty A)
  | _, _, @GnVar.succ Γ A B x => gnI_varS (gnCx_con Γ) (gnTy0_ty B) (gnTy0_ty A) (gnVarT_ty x)

/-- **Every term of the fragment translates to a term of `TT.pres`**, with a
certified typing. -/
def gnTm_ty : {Γ : List GnTy} → {A : GnTy} → (t : GnTm Γ A) → GnHas (gnTm t) (gnSort Γ A)
  | _, _, .var x => gnVarT_ty x
  | _, _, @GnTm.lam Γ A B t => gnI_lam (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t)
  | _, _, @GnTm.app Γ A B t u =>
    gnI_app (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t) (gnTm_ty u)
  | _, _, @GnTm.pair Γ A B x y =>
    gnI_pair (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty x) (gnTm_ty y)
  | _, _, @GnTm.fst Γ A B t => gnI_fst (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t)
  | _, _, @GnTm.snd Γ A B t => gnI_snd (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t)
  | _, _, @GnTm.tt Γ => gnI_true (gnCx_con Γ)
  | _, _, @GnTm.ff Γ => gnI_false (gnCx_con Γ)
  | _, _, @GnTm.ite Γ A b x y =>
    gnI_ite (gnCx_con Γ) (gnTy0_ty A) (gnTm_ty b) (gnTm_ty x) (gnTm_ty y)

/-! ## The logical relation -/

/-- `t · u` over `◇`, annotated as the translation annotates it. -/
def gnApl0 (A B : GnTy) (t u : Tm) : Tm :=
  aplTm emp (gnA emp (gnTy0 A)) (gnA (gnE emp (gnTy0 A)) (gnTy0 B)) t u
/-- `fst t` over `◇`. -/
def gnFst0 (A B : GnTy) (t : Tm) : Tm :=
  fstTm emp (gnA emp (gnTy0 A)) (gnA (gnE emp (gnTy0 A)) (gnTy0 B)) t
/-- `snd t` over `◇`. -/
def gnSnd0 (A B : GnTy) (t : Tm) : Tm :=
  sndTm emp (gnA emp (gnTy0 A)) (gnA (gnE emp (gnTy0 A)) (gnTy0 B)) t

/-- **The logical relation** between closed terms of `TT.pres` and values, with
certified derivations as its evidence. -/
def GnR : (A : GnTy) → Tm → GnDen A → Type
  | .bool, t, b => GnHas t (gnSort [] .bool) × GnEq t (gnBoolTm b) (gnSort [] .bool)
  | .arr A B, t, f => GnHas t (gnSort [] (.arr A B)) ×
      ((u : Tm) → (a : GnDen A) → GnR A u a → GnR B (gnApl0 A B t u) (f a))
  | .prod A B, t, p => GnHas t (gnSort [] (.prod A B)) ×
      (GnR A (gnFst0 A B t) (Sigma.fst p) × GnR B (gnSnd0 A B t) (Sigma.snd p))

def gnRb_eq {t : Tm} {b : Bool} (h : GnR .bool t b) : GnEq t (gnBoolTm b) (gnSort [] .bool) :=
  (show GnHas t (gnSort [] .bool) × GnEq t (gnBoolTm b) (gnSort [] .bool) from h).2

def gnRa_app {A B : GnTy} {t : Tm} {f : GnDen (.arr A B)} (h : GnR (.arr A B) t f) :
    (u : Tm) → (a : GnDen A) → GnR A u a → GnR B (gnApl0 A B t u) (f a) :=
  (show GnHas t (gnSort [] (.arr A B)) ×
    ((u : Tm) → (a : GnDen A) → GnR A u a → GnR B (gnApl0 A B t u) (f a)) from h).2

def gnRp_fst {A B : GnTy} {t : Tm} {p : GnDen (.prod A B)} (h : GnR (.prod A B) t p) :
    GnR A (gnFst0 A B t) (Sigma.fst p) :=
  (show GnHas t (gnSort [] (.prod A B)) ×
    (GnR A (gnFst0 A B t) (Sigma.fst p) × GnR B (gnSnd0 A B t) (Sigma.snd p)) from h).2.1

def gnRp_snd {A B : GnTy} {t : Tm} {p : GnDen (.prod A B)} (h : GnR (.prod A B) t p) :
    GnR B (gnSnd0 A B t) (Sigma.snd p) :=
  (show GnHas t (gnSort [] (.prod A B)) ×
    (GnR A (gnFst0 A B t) (Sigma.fst p) × GnR B (gnSnd0 A B t) (Sigma.snd p)) from h).2.2

/-- A related term has the type. -/
def gnR_has : {A : GnTy} → {t : Tm} → {x : GnDen A} → GnR A t x → GnHas t (gnSort [] A)
  | .bool, _, _, h => (show GnHas _ _ × GnEq _ _ _ from h).1
  | .arr _ _, _, _, h => (show GnHas _ _ × _ from h).1
  | .prod _ _, _, _, h => (show GnHas _ _ × _ from h).1

/-- **The relation is closed under derivable equality.** -/
def gnR_closed : {A : GnTy} → {t t' : Tm} → {x : GnDen A} →
    GnR A t x → GnHas t' (gnSort [] A) → GnEq t' t (gnSort [] A) → GnR A t' x
  | .bool, _, _, _, h, ht', h' => (ht', gnD_trans h' (gnRb_eq h))
  | .arr A B, _, _, _, h, ht', h' => (ht', fun u a hu =>
      gnR_closed (gnRa_app h u a hu)
        (gnI_app gnConEmpD (gnTy0_ty A) (gnTy0_ty B) ht' (gnR_has hu))
        (gnDC_app (gnTy0_ty A) (gnTy0_ty B) h' (gnR_has hu)))
  | .prod A B, _, _, _, h, ht', h' => (ht',
      gnR_closed (gnRp_fst h) (gnI_fst gnConEmpD (gnTy0_ty A) (gnTy0_ty B) ht')
        (gnDC_fst (gnTy0_ty A) (gnTy0_ty B) h'),
      gnR_closed (gnRp_snd h) (gnI_snd gnConEmpD (gnTy0_ty A) (gnTy0_ty B) ht')
        (gnDC_snd (gnTy0_ty A) (gnTy0_ty B) ht' h'))

/-- Closing substitutions `s : Sub ◇ ⟦Γ⟧` built from related closed terms, and
the environments of their values. -/
inductive GnEnvR : (Γ : List GnTy) → Tm → GnEnv Γ → Type
  | nil : GnEnvR [] (idS emp) PUnit.unit
  | cons {Γ : List GnTy} {A : GnTy} {s u : Tm} {ρ : GnEnv Γ} {x : GnDen A} :
      GnEnvR Γ s ρ → GnR A u x →
      GnEnvR (A :: Γ) (pair emp (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) s u) (Sigma.mk ρ x)

def gnEnvR_has : {Γ : List GnTy} → {s : Tm} → {ρ : GnEnv Γ} → GnEnvR Γ s ρ →
    GnHas s (Sub emp (gnCx Γ))
  | _, _, _, .nil => gnEnvNilD
  | _, _, _, @GnEnvR.cons Γ A _ _ _ _ h hu =>
    gnI_envCons (gnCx_con Γ) (gnTy0_ty A) (gnEnvR_has h) (gnR_has hu)

/-! ## The fundamental lemma -/

def gnFundVar : {Γ : List GnTy} → {A : GnTy} → (x : GnVar Γ A) → {s : Tm} → {ρ : GnEnv Γ} →
    GnEnvR Γ s ρ → GnR A (tmSub emp (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) (gnVarT x) s) (gnLook x ρ)
  | _, _, @GnVar.zero Γ A, _, _, @GnEnvR.cons _ _ _ _ _ _ h hu =>
    gnR_closed hu
      (gnI_close (gnCx_con (A :: Γ)) (gnTy0_ty A) (gnVarT_ty (@GnVar.zero Γ A))
        (gnEnvR_has (GnEnvR.cons h hu)))
      (gnI_eVarZ (gnCx_con Γ) (gnTy0_ty A) (gnEnvR_has h) (gnR_has hu))
  | _, _, @GnVar.succ Γ A B x, _, _, @GnEnvR.cons _ _ _ _ _ _ h hu =>
    gnR_closed (gnFundVar x h)
      (gnI_close (gnCx_con (B :: Γ)) (gnTy0_ty A) (gnVarT_ty (@GnVar.succ Γ A B x))
        (gnEnvR_has (GnEnvR.cons h hu)))
      (gnI_eVarS (gnCx_con Γ) (gnTy0_ty B) (gnTy0_ty A) (gnVarT_ty x) (gnEnvR_has h) (gnR_has hu))

/-- The `if` case: by the value of the scrutinee, a β-law of `if`. -/
def gnFundIte {A : GnTy} {lhs xs ys bs : Tm} {vx vy : GnDen A} (hl : GnHas lhs (gnSort [] A))
    (e1 : GnEq lhs (ifTm emp (gnA (boolE emp) (gnTy0 A)) xs ys bs) (gnSort [] A))
    (hx : GnR A xs vx) (hy : GnR A ys vy) (hbs : GnHas bs (gnSort [] .bool)) :
    (v : Bool) → GnEq bs (gnBoolTm v) (gnSort [] .bool) → GnR A lhs (cond v vx vy)
  | true, hb => gnR_closed hx hl (gnD_trans e1 (gnD_trans
      (gnDC_ite (gnTy0_ty A) hbs hb (gnR_has hx) (gnR_has hy))
      (gnI_eIfT (gnTy0_ty A) (gnR_has hx) (gnR_has hy))))
  | false, hb => gnR_closed hy hl (gnD_trans e1 (gnD_trans
      (gnDC_ite (gnTy0_ty A) hbs hb (gnR_has hx) (gnR_has hy))
      (gnI_eIfF (gnTy0_ty A) (gnR_has hx) (gnR_has hy))))

/-- The translation of `t` closed by `s`. -/
abbrev gnClosedTm {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) (s : Tm) : Tm :=
  tmSub emp (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) (gnTm t) s

/-- Its typing. -/
def gnClose {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {s : Tm} {ρ : GnEnv Γ} (h : GnEnvR Γ s ρ) :
    GnHas (gnClosedTm t s) (gnSort [] A) :=
  gnI_close (gnCx_con Γ) (gnTy0_ty A) (gnTm_ty t) (gnEnvR_has h)

/-- **The fundamental lemma**, as a function: a term closed by a related
substitution is related to its value. -/
def gnFund : {Γ : List GnTy} → {A : GnTy} → (t : GnTm Γ A) → {s : Tm} → {ρ : GnEnv Γ} →
    GnEnvR Γ s ρ → GnR A (gnClosedTm t s) (gnEval t ρ)
  | _, _, .var x, _, _, h => gnFundVar x h
  | _, _, @GnTm.lam Γ A B t, _, _, h => (gnClose (.lam t) h, fun _ _ hu =>
      gnR_closed (gnFund t (GnEnvR.cons h hu))
        (gnI_app gnConEmpD (gnTy0_ty A) (gnTy0_ty B) (gnClose (.lam t) h) (gnR_has hu))
        (gnI_eBeta (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t) (gnEnvR_has h) (gnR_has hu)))
  | _, _, @GnTm.app Γ A B t u, _, _, h =>
    gnR_closed (gnRa_app (gnFund t h) _ _ (gnFund u h)) (gnClose (.app t u) h)
      (gnI_eApp (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t) (gnTm_ty u) (gnEnvR_has h))
  | _, _, @GnTm.pair Γ A B x y, _, _, h => (gnClose (.pair x y) h,
      gnR_closed (gnFund x h)
        (gnI_fst gnConEmpD (gnTy0_ty A) (gnTy0_ty B) (gnClose (.pair x y) h))
        (gnI_eFstPair (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty x) (gnTm_ty y) (gnEnvR_has h)),
      gnR_closed (gnFund y h)
        (gnI_snd gnConEmpD (gnTy0_ty A) (gnTy0_ty B) (gnClose (.pair x y) h))
        (gnI_eSndPair (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty x) (gnTm_ty y) (gnEnvR_has h)))
  | _, _, @GnTm.fst Γ A B t, _, _, h =>
    gnR_closed (gnRp_fst (gnFund t h)) (gnClose (.fst t) h)
      (gnI_eFst (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t) (gnEnvR_has h))
  | _, _, @GnTm.snd Γ A B t, _, _, h =>
    gnR_closed (gnRp_snd (gnFund t h)) (gnClose (.snd t) h)
      (gnI_eSnd (gnCx_con Γ) (gnTy0_ty A) (gnTy0_ty B) (gnTm_ty t) (gnEnvR_has h))
  | _, _, @GnTm.tt Γ, _, _, h => (gnClose .tt h, gnI_eTrue (gnCx_con Γ) (gnEnvR_has h))
  | _, _, @GnTm.ff Γ, _, _, h => (gnClose .ff h, gnI_eFalse (gnCx_con Γ) (gnEnvR_has h))
  | _, _, @GnTm.ite Γ A b x y, _, ρ, h =>
    gnFundIte (gnClose (.ite b x y) h)
      (gnI_eIte (gnCx_con Γ) (gnTy0_ty A) (gnTm_ty b) (gnTm_ty x) (gnTm_ty y) (gnEnvR_has h))
      (gnFund x h) (gnFund y h) (gnR_has (gnFund b h)) (gnEval b ρ) (gnRb_eq (gnFund b h))

/-! ## Canonicity, with certificates -/

/-- **The certificate** of `◇ ⊢ ⟦t⟧ = gnNorm t : Bool`, computed from `t`. -/
def gnCert (t : GnTm [] .bool) : GnEq (gnTm t) (gnNorm t) (TmS emp gnB0) :=
  gnD_convEq (gnD_trans (gnD_symm (gnI_eId (gnTy0_ty .bool) (gnTm_ty t))) (gnRb_eq (gnFund t .nil)))
    gnSBoolD

/-- **The certificate is always accepted.** -/
theorem gnCert_check (t : GnTm [] .bool) :
    check TT.pres (.tmEq [] (gnTm t) (gnNorm t) (TmS emp gnB0)) (gnCert t).1 = true :=
  (gnCert t).2

/-- **Canonicity.** Every closed term of type `Bool` of the fragment is
derivably equal in `TT.pres` to its normal form, the boolean it evaluates to. -/
theorem gnCanon (t : GnTm [] .bool) :
    Derivable TT.pres (.tmEq [] (gnTm t) (gnNorm t) (TmS emp gnB0)) :=
  check_sound _ (gnCert_check t)

/-- Every closed boolean of the fragment is derivably `true` or `false`. -/
theorem gnCanon_true_or_false (t : GnTm [] .bool) :
    Derivable TT.pres (.tmEq [] (gnTm t) (trueTm emp) (TmS emp gnB0)) ∨
      Derivable TT.pres (.tmEq [] (gnTm t) (falseTm emp) (TmS emp gnB0)) := by
  have h := gnCanon t
  unfold gnNorm at h
  cases hv : gnEval t PUnit.unit with
  | true => rw [hv] at h; exact .inl h
  | false => rw [hv] at h; exact .inr h

/-- A certified derivation of `◇ ⊢ ⟦t⟧ = ⟦u⟧ : Bool` when the values agree. -/
def gnEqCert (t u : GnTm [] .bool) (h : gnNorm t = gnNorm u) :
    GnEq (gnTm t) (gnTm u) (TmS emp gnB0) :=
  gnD_trans (gnCert t) (gnD_symm (show GnEq (gnTm u) (gnNorm t) (TmS emp gnB0) from h ▸ gnCert u))

/-- **Equal values give a derivable equation.** -/
theorem gnEq_of_eval {t u : GnTm [] .bool} (h : gnEval t PUnit.unit = gnEval u PUnit.unit) :
    Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (TmS emp gnB0)) :=
  check_sound _ (gnEqCert t u (by unfold gnNorm; rw [h])).2

end Gat
end TreeCalculus

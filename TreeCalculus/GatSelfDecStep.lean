/-
# Decoding inside the theory: one-step equations at `Σ ℕ ℕ` and in `J` motives

The equations over variables that the decoding proofs of `GatSelfDecPair`,
`GatSelfDecList` and `GatSelfDecVar` need beyond those of `GatSelfEqStep`.
Each is a judgement of `giPres` whose subterms are variables of the GAT
context, derived by the rewriting elaborator of `GatTTElab` without the η-rule
of `Σ` (`gslStepDNE`, which keeps the search small), checked by `check` in the
kernel, and instantiated at arbitrary terms through admissibility of
substitution (`gslInstE`), as in `GatSelfEqStep`.

With `A` an arbitrary type, `x[p]` the weakening along a type, `⟨u⟩` the
substitution of one term and `⟨⟨y⟩, e⟩` the substitution of a `J` motive:

* the variable of `Γ.(Σ ℕ ℕ)` at `⟨u⟩`: `q[⟨u⟩] = u` (`gsiS_qS`);
* a twice weakened constant of type `Σ ℕ ℕ` or `Bool` in a `J` motive:
  `c[p][p][⟨⟨y⟩, e⟩] = c` (`gsiS_jConstS`, `gsiS_jConstB`);
* a once weakened body of type `Σ ℕ ℕ`: `t[p][⟨⟨y⟩, e⟩] = t[⟨y⟩]` (`gsiS_jBodyS`).

* `gsiOK`                         a step derived without η for `Σ`, accepted by `check`
* `gsiWkS`, `gsiJWS`, `gsiAtS`     weakening and instantiation at `Σ ℕ ℕ`

Not proved here. Nothing about the elaborator; every step is checked by
`check` against `giPres` itself.
-/
import TreeCalculus.GatSelfEqStep

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- An equation over variables, derived by the elaborator without η for `Σ`
and accepted by `check`. -/
def gsiOK (G : Ctx) (l r : Tm) (A : Srt) : Prop :=
  check giPres (ginStepJ G l r A) (gslStepDNE G l r A) = true

/-- `t[p] : Tm (g.A) (Σ ℕ ℕ)`, the weakening of `t : Tm g (Σ ℕ ℕ)` along `A`. -/
def gsiWkS (g A t : Tm) : Tm := gseWk g A (ginST g) t
/-- The weakening in a `J` motive over `g.A.Id(A[p], x[p], q)`. -/
def gsiJWS (g A x t : Tm) : Tm := gsiWkS (ext g A) (giIdM g A x) t
/-- `t[⟨u⟩] : Tm g (Σ ℕ ℕ)` for `t : Tm (g.A) (Σ ℕ ℕ)` and `u : Tm g A`. -/
def gsiAtS (g A t u : Tm) : Tm := tmSub g (ext g A) (ginST (ext g A)) t (Examples.TT.sgS g A u)

/-! ## Contexts of the steps -/

/-- `Γ : Con, u : Tm Γ (Σ ℕ ℕ)`. -/
def gsiCtxS : Ctx := [Con, TmS (v 0) (ginST (v 0))]
/-- `Γ : Con, A : Ty Γ, x : Tm Γ A, c : Tm Γ (Σ ℕ ℕ), y : Tm Γ A, e : Tm Γ (Id A x y)`. -/
def gsiCtxJC : Ctx :=
  [Con, Ty (v 0), TmS (v 0) (v 1), TmS (v 0) (ginST (v 0)), TmS (v 0) (v 1),
   TmS (v 0) (giIdTy (v 0) (v 1) (v 2) (v 4))]
/-- The same with `c : Tm Γ Bool`. -/
def gsiCtxJCB : Ctx :=
  [Con, Ty (v 0), TmS (v 0) (v 1), TmS (v 0) (ginBo (v 0)), TmS (v 0) (v 1),
   TmS (v 0) (giIdTy (v 0) (v 1) (v 2) (v 4))]
/-- The same with a body `t : Tm (Γ.A) (Σ ℕ ℕ)`. -/
def gsiCtxJT : Ctx :=
  [Con, Ty (v 0), TmS (v 0) (v 1), TmS (ext (v 0) (v 1)) (ginST (ext (v 0) (v 1))), TmS (v 0) (v 1),
   TmS (v 0) (giIdTy (v 0) (v 1) (v 2) (v 4))]

/-! ## The steps -/

theorem gsiS_qS_c : gsiOK gsiCtxS
    (tmSub (v 0) (ext (v 0) (ginST (v 0))) (ginST (ext (v 0) (ginST (v 0)))) (qS (v 0) (ginST (v 0)))
      (Examples.TT.sgS (v 0) (ginST (v 0)) (v 1)))
    (v 1) (TmS (v 0) (ginST (v 0))) := by unfold gsiOK; decide +kernel

theorem gsiS_jConstS_c : gsiOK gsiCtxJC
    (tmSub (v 0) (giJE (v 0) (v 1) (v 2)) (ginST (giJE (v 0) (v 1) (v 2)))
      (gsiJWS (v 0) (v 1) (v 2) (gsiWkS (v 0) (v 1) (v 3))) (giJS (v 0) (v 1) (v 2) (v 4) (v 5)))
    (v 3) (TmS (v 0) (ginST (v 0))) := by unfold gsiOK; decide +kernel

theorem gsiS_jConstB_c : gsiOK gsiCtxJCB
    (tmSub (v 0) (giJE (v 0) (v 1) (v 2)) (ginBo (giJE (v 0) (v 1) (v 2)))
      (gseJWB (v 0) (v 1) (v 2) (gseWkB (v 0) (v 1) (v 3))) (giJS (v 0) (v 1) (v 2) (v 4) (v 5)))
    (v 3) (TmS (v 0) (ginBo (v 0))) := by unfold gsiOK; decide +kernel

theorem gsiS_jBodyS_c : gsiOK gsiCtxJT
    (tmSub (v 0) (giJE (v 0) (v 1) (v 2)) (ginST (giJE (v 0) (v 1) (v 2)))
      (gsiJWS (v 0) (v 1) (v 2) (v 3)) (giJS (v 0) (v 1) (v 2) (v 4) (v 5)))
    (gsiAtS (v 0) (v 1) (v 3) (v 4)) (TmS (v 0) (ginST (v 0))) := by unfold gsiOK; decide +kernel

/-! ## Instances -/

section
variable {g x y u t c e A : Tm}

theorem gsiS_qS (hg : GinT g Con) (hu : GinT u (TmS g (ginST g))) :
    GinE (tmSub g (ext g (ginST g)) (ginST (ext g (ginST g))) (qS g (ginST g)) (Examples.TT.sgS g (ginST g) u)) u
      (TmS g (ginST g)) :=
  gslInstE gsiS_qS_c [g, u] (.argsCons hg (.argsCons hu (.argsNil .teleNil)))

theorem gsiS_jConstS (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g A))
    (hc : GinT c (TmS g (ginST g))) (hy : GinT y (TmS g A)) (he : GinT e (TmS g (giIdTy g A x y))) :
    GinE (tmSub g (giJE g A x) (ginST (giJE g A x)) (gsiJWS g A x (gsiWkS g A c)) (giJS g A x y e)) c
      (TmS g (ginST g)) :=
  gslInstE gsiS_jConstS_c [g, A, x, c, y, e]
    (.argsCons hg (.argsCons hA (.argsCons hx (.argsCons hc (.argsCons hy (.argsCons he
      (.argsNil .teleNil)))))))

theorem gsiS_jConstB (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g A))
    (hc : GinT c (TmS g (ginBo g))) (hy : GinT y (TmS g A)) (he : GinT e (TmS g (giIdTy g A x y))) :
    GinE (tmSub g (giJE g A x) (ginBo (giJE g A x)) (gseJWB g A x (gseWkB g A c)) (giJS g A x y e)) c
      (TmS g (ginBo g)) :=
  gslInstE gsiS_jConstB_c [g, A, x, c, y, e]
    (.argsCons hg (.argsCons hA (.argsCons hx (.argsCons hc (.argsCons hy (.argsCons he
      (.argsNil .teleNil)))))))

theorem gsiS_jBodyS (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g A))
    (ht : GinT t (TmS (ext g A) (ginST (ext g A)))) (hy : GinT y (TmS g A))
    (he : GinT e (TmS g (giIdTy g A x y))) :
    GinE (tmSub g (giJE g A x) (ginST (giJE g A x)) (gsiJWS g A x t) (giJS g A x y e)) (gsiAtS g A t y)
      (TmS g (ginST g)) :=
  gslInstE gsiS_jBodyS_c [g, A, x, t, y, e]
    (.argsCons hg (.argsCons hA (.argsCons hx (.argsCons ht (.argsCons hy (.argsCons he
      (.argsNil .teleNil)))))))

end

end Gat
end TreeCalculus

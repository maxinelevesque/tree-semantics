/-
# Deciding equality in the type theory: examples

Closed boolean terms of the simply typed fragment (`GatNbE`), their normal
forms, derivable equations given by canonicity (`GatNbECanon`), answers of
the decision procedure with their proofs (`GatNbESem`), and certificates:
the computed derivation trees of `gnCert`, and one found by the elaborator's
search and checked by `check` in the kernel.

* `gnEx_beta`   `(λx. x) true`, β: `◇ ⊢ ⟦(λx. x) true⟧ = true : Bool`
* `gnEx_not`    `(λx. if x then false else true) true`, β and `if`
* `gnEx_hof`    `(λf. f true) (λx. if x then false else true)`, a higher-order argument
* `gnEx_k`      `(λx. λy. x) false true`, a variable under a binder (`q[p]`)
* `gnEx_snd`    `(λp. snd p) (true, false)`, pairs
* `gnEx_eta`    `(λf. f true) (λx. (λy. y) x)`, an η-expanded identity as an argument (the
                η-laws themselves are used inside the scheme derivations of `GatNbESchemeApp`
                and `GatNbESchemeProj`, read backwards)
* **`gnEx_hof_canon`**, …         canonicity at each example (`gnCanon`)
* **`gnEx_hof_eq_k`**             `◇ ⊢ ⟦hof⟧ = ⟦k⟧ : Bool` is derivable (both are `false`), and
                                  `◇ ⊢ ⟦beta⟧ = ⟦not⟧ : Bool` is not (`gnEx_beta_ne_not`)
* `gnEx_hof_cert`, `gnEx_decideD`   the computed certificate, and the certifying decision
                                  procedure's answers
* `gnSearchCert`, `gnSearch_beta_check`, `gnSearch_beta_wrong`   a certificate found by the
                                  elaborator's search instead, accepted by `check` in the kernel; offered
                                  for `false`, rejected

Not proved here. The polymorphic identity `λA. λx. x` of `GatTT` and
`id bool true` use the universe, which the fragment does not have; their
simply typed shadow `(λx. x) true` is `gnEx_beta`. The elaborator's
certificates are checked for the examples shown only (it is not shown to
succeed in general; `gnCert` always does). The certificates of `gnCert` are
not re-checked in the kernel here: computing one unfolds the scheme
derivations, which the kernel builds by running the elaborator, minutes per
scheme; their acceptance is the theorem `gnCert_check`.
-/
import TreeCalculus.GatNbESem

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-- `(λx. x) true`. -/
def gnEx_beta : GnTm [] .bool := .app (.lam (.var .zero)) .tt
/-- `λx. if x then false else true`. -/
def gnEx_notF : GnTm [] (.arr .bool .bool) := .lam (.ite (.var .zero) .ff .tt)
/-- `(λx. if x then false else true) true`. -/
def gnEx_not : GnTm [] .bool := .app gnEx_notF .tt
/-- `(λf. f true) (λx. if x then false else true)`. -/
def gnEx_hof : GnTm [] .bool := .app (.lam (.app (.var .zero) .tt)) gnEx_notF
/-- `(λx. λy. x) false true`. -/
def gnEx_k : GnTm [] .bool := .app (.app (.lam (.lam (.var (.succ .zero)))) .ff) .tt
/-- `(λp. snd p) (true, false)`. -/
def gnEx_snd : GnTm [] .bool := .app (.lam (.snd (.var .zero))) (.pair .tt .ff)
/-- `(λf. f true) (λx. (λy. y) x)`. -/
def gnEx_eta : GnTm [] .bool :=
  .app (.lam (.app (.var .zero) .tt)) (.lam (.app (.lam (.var .zero)) (.var .zero)))

/-! ## Normal forms and canonicity -/

theorem gnEx_norms : gnNorm gnEx_beta = trueTm emp ∧ gnNorm gnEx_not = falseTm emp ∧
    gnNorm gnEx_hof = falseTm emp ∧ gnNorm gnEx_k = falseTm emp ∧ gnNorm gnEx_snd = falseTm emp ∧
    gnNorm gnEx_eta = trueTm emp := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem gnEx_beta_canon : Derivable TT.pres (.tmEq [] (gnTm gnEx_beta) (trueTm emp) (TmS emp gnB0)) :=
  gnCanon gnEx_beta

theorem gnEx_hof_canon : Derivable TT.pres (.tmEq [] (gnTm gnEx_hof) (falseTm emp) (TmS emp gnB0)) :=
  gnCanon gnEx_hof

theorem gnEx_k_canon : Derivable TT.pres (.tmEq [] (gnTm gnEx_k) (falseTm emp) (TmS emp gnB0)) :=
  gnCanon gnEx_k

theorem gnEx_snd_canon : Derivable TT.pres (.tmEq [] (gnTm gnEx_snd) (falseTm emp) (TmS emp gnB0)) :=
  gnCanon gnEx_snd

theorem gnEx_eta_canon : Derivable TT.pres (.tmEq [] (gnTm gnEx_eta) (trueTm emp) (TmS emp gnB0)) :=
  gnCanon gnEx_eta

/-! ## Decisions -/

/-- Both evaluate to `false`, so the equation is derivable. -/
theorem gnEx_hof_eq_k : Derivable TT.pres (.tmEq [] (gnTm gnEx_hof) (gnTm gnEx_k) (TmS emp gnB0)) :=
  (gnDecide_iff _ _).1 rfl

/-- `true` and `false`: not derivable. -/
theorem gnEx_beta_ne_not :
    ¬ Derivable TT.pres (.tmEq [] (gnTm gnEx_beta) (gnTm gnEx_not) (TmS emp gnB0)) :=
  gnNot_derivable (by decide)

/-! ## Certificates -/

/-- The certified derivation of `◇ ⊢ ⟦hof⟧ = false : Bool`, computed by
`gnCert`; accepted by `check` by `gnCert_check`. -/
theorem gnEx_hof_cert :
    check TT.pres (.tmEq [] (gnTm gnEx_hof) (falseTm emp) (TmS emp gnB0)) (gnCert gnEx_hof).1 = true :=
  gnCert_check gnEx_hof

/-- The certifying decision procedure answers with a derivation for
`⟦hof⟧ = ⟦k⟧`, and with nothing for `⟦beta⟧ = ⟦not⟧`. -/
theorem gnEx_decideD : (gnDecideD gnEx_hof gnEx_k).isSome = true ∧
    gnDecideD gnEx_beta gnEx_not = none := by
  constructor
  · unfold gnDecideD
    split
    · rfl
    · next hne => exact absurd rfl hne
  · unfold gnDecideD
    split
    · next heq => exact absurd heq (by decide)
    · rfl

/-- A certificate found independently, by the rewriting elaborator's search
(`gnNfEqD`), with no proof that the search succeeds. -/
def gnSearchCert (t : GnTm [] .bool) : Deriv := gnNfEqD [] (gnTm t) (gnNorm t) (TmS emp gnB0)

/-- The search finds one for `(λx. x) true`, and `check`, evaluated in the
kernel, accepts it. -/
theorem gnSearch_beta_check :
    check TT.pres (.tmEq [] (gnTm gnEx_beta) (gnNorm gnEx_beta) (TmS emp gnB0)) (gnSearchCert gnEx_beta) =
      true := by
  decide +kernel

/-- The same tree offered for the wrong boolean is rejected. -/
theorem gnSearch_beta_wrong :
    check TT.pres (.tmEq [] (gnTm gnEx_beta) (falseTm emp) (TmS emp gnB0)) (gnSearchCert gnEx_beta) =
      false := by
  decide +kernel

end Gat
end TreeCalculus

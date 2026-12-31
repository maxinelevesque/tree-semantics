/-
# Generalized algebraic theories: the term model of monoids

Two uses of the term model of `GatTermModel` on the theory of monoids
(`Examples.Mon.pres`).

**The initial monoid is trivial** (`gqMon_closed`, `gqMon_closed_eq`). Every
closed term of sort `M` is derivably equal to the unit `e`, so the closed term
model, the initial model (`gq_initial`), has one element up to its equality.
The proof is an induction on the term with inversion (`gq_inv`): a typed
closed term is `e` or a product `a b` of typed closed terms, and
`a b = e e = e` by congruence and the left unit law (the last step checked by
`check`). Inversion is needed because typing goes through conversions; the
only operation symbols of `Mon.pres` are `e` and the product (`gqMon_ops`).

**Commutativity, both ways** (`gqMon_comm_not`, `gqMon_comm_term`).
`x, y : M ⊢ x y = y x : M` is not derivable: it fails in the monoid of lists
of natural numbers under concatenation (`gqListMon`, a model in sets), by
soundness. Completeness turns this around: since it is not derivable, it also
fails in the term model over `x, y : M` (`gq_tmEq_not_iff`), so that one model
refutes every non-derivable scoped equation in this context. And by `gq_tmEq_iff` the
equation is derivable iff it holds in every model, so "non-derivable" and
"has a countermodel" are the same statement.

* `gqMon_ops`                     the operation symbols of `Mon.pres` are `e` and the product
* `gqMon_ee`                      `⊢ e e = e : M` (checked)
* **`gqMon_closed`**, `gqMon_closed_eq`   **every closed `⊢ t : M` has `⊢ t = e : M`**: the
                                  initial monoid is trivial
* `gqListMon`, `gqListMon_isModel`   lists of naturals under concatenation, a model in sets
* **`gqMon_comm_not`**            `x, y : M ⊢ x y = y x : M` is not derivable
* **`gqMon_comm_term`**           so it fails in the term model over `x, y : M`

Not proved here. The term model over a context of `n` generators is not
identified with the free monoid on `n` generators (lists over `n` letters):
that needs a normal form for monoid terms (flattening products), which is
standard but not formalized. Σ_F, and other theories, are not treated.
-/
import TreeCalculus.GatTermInit
import TreeCalculus.GatExamples

namespace TreeCalculus
namespace Gat

/-! ## The initial monoid is trivial -/

/-- The operation symbols of `Mon.pres`: `e` (position 1) and the product
(position 2). -/
theorem gqMon_ops : ∀ {f : Nat} {Δ : Ctx} {B : Srt},
    Examples.Mon.pres[f]? = some (.op Δ B) →
    (f = 1 ∧ Δ = [] ∧ B = Examples.Mon.M) ∨
      (f = 2 ∧ Δ = [Examples.Mon.M, Examples.Mon.M] ∧ B = Examples.Mon.M)
  | 0, _, _, h => by simp [Examples.Mon.pres] at h
  | 1, _, _, h => by
    simp [Examples.Mon.pres] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    exact .inl ⟨rfl, rfl, rfl⟩
  | 2, _, _, h => by
    simp [Examples.Mon.pres] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    subst h2
    exact .inr ⟨rfl, rfl, rfl⟩
  | 3, _, _, h => by simp [Examples.Mon.pres] at h
  | 4, _, _, h => by simp [Examples.Mon.pres] at h
  | 5, _, _, h => by simp [Examples.Mon.pres] at h
  | n + 6, _, _, h => by
    rw [List.getElem?_eq_none (by simp only [Examples.Mon.pres, List.length_cons, List.length_nil]; omega)] at h
    cases h

theorem gqMon_M_subst (σ : List Tm) : Examples.Mon.M.subst σ = Examples.Mon.M := by
  simp [Examples.Mon.M, Srt.subst, Tm.substL]

theorem gqMon_ee_check : check Examples.Mon.pres
    (.tmEq [] (Examples.Mon.mul Examples.Mon.e Examples.Mon.e) Examples.Mon.e Examples.Mon.M)
    (axD Examples.Mon.pres [] 3 [Examples.Mon.e]) = true := by
  decide +kernel

/-- `⊢ e e = e : M`, an instance of the left unit law. -/
theorem gqMon_ee : Derivable Examples.Mon.pres
    (.tmEq [] (Examples.Mon.mul Examples.Mon.e Examples.Mon.e) Examples.Mon.e Examples.Mon.M) :=
  check_sound _ gqMon_ee_check

mutual
/-- **Every closed term of sort `M` is derivably equal to `e`.** -/
theorem gqMon_closed : ∀ t : Tm, Derivable Examples.Mon.pres (.tm [] t Examples.Mon.M) →
    Derivable Examples.Mon.pres (.tmEq [] t Examples.Mon.e Examples.Mon.M)
  | .var i, h => by
    have hi := gq_inv Examples.Mon.pres_wf h
    simp [gqInvM] at hi
  | .op f σ, h => by
    have ih := gqMon_closedL σ
    have hi := gq_inv Examples.Mon.pres_wf h
    simp only [gqInvM] at hi
    obtain ⟨Δ, B, hf, hσ, _⟩ := hi
    rcases gqMon_ops hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · cases hσ with
      | argsNil _ => exact Derivable.refl h
    · cases hσ with
      | @argsCons _ _ a ts _ _ h1 h2 =>
        cases h2 with
        | @argsCons _ _ b ts' _ _ h2 h3 =>
          cases h3 with
          | argsNil _ =>
            rw [gqMon_M_subst] at h1 h2
            have ha : Derivable Examples.Mon.pres
                (.tmEq [] a Examples.Mon.e (Examples.Mon.M.subst [a, b])) := by
              rw [gqMon_M_subst]
              exact ih a (by simp) h1
            have hb : Derivable Examples.Mon.pres
                (.tmEq [] b Examples.Mon.e (Examples.Mon.M.subst [a, b])) := by
              rw [gqMon_M_subst]
              exact ih b (by simp) h2
            have hcong := Derivable.opCong hf
              (Derivable.argsEqCons ha (Derivable.argsEqCons hb (Derivable.argsEqNil Derivable.teleNil)))
            rw [gqMon_M_subst] at hcong
            exact Derivable.trans hcong gqMon_ee
/-- `gqMon_closed` on the entries of a list. -/
theorem gqMon_closedL : ∀ σ : List Tm, ∀ t ∈ σ,
    Derivable Examples.Mon.pres (.tm [] t Examples.Mon.M) →
    Derivable Examples.Mon.pres (.tmEq [] t Examples.Mon.e Examples.Mon.M)
  | [], t, ht, _ => by simp at ht
  | a :: σ, t, ht, h => by
    rcases List.mem_cons.1 ht with e | ht'
    · rw [e] at h ⊢
      exact gqMon_closed a h
    · exact gqMon_closedL σ t ht' h
end

/-- **The initial monoid is trivial**: any two closed terms of sort `M` are
derivably equal, so the closed term model has one element up to its
equality. -/
theorem gqMon_closed_eq {t u : Tm} (ht : Derivable Examples.Mon.pres (.tm [] t Examples.Mon.M))
    (hu : Derivable Examples.Mon.pres (.tm [] u Examples.Mon.M)) :
    Derivable Examples.Mon.pres (.tmEq [] t u Examples.Mon.M) :=
  Derivable.trans (gqMon_closed t ht) (Derivable.symm (gqMon_closed u hu))

/-! ## Commutativity -/

/-- Lists of natural numbers under concatenation, as a model in sets: every
list is in the sort, `e` is the empty list, the product is `++`. -/
def gqListMon : SetModel (List Nat) where
  mem _ _ _ := True
  op f xs := if f = 2 then xs.headD [] ++ xs.tail.headD [] else []

theorem gqListMon_isModel : gqListMon.IsModel Examples.Mon.pres := by
  intro k D hk
  rcases k with _ | _ | _ | _ | _ | _ | k
  · simp [Examples.Mon.pres] at hk
    subst hk
    trivial
  · simp [Examples.Mon.pres] at hk
    subst hk
    intro ρ _
    trivial
  · simp [Examples.Mon.pres] at hk
    subst hk
    intro ρ _
    trivial
  · simp [Examples.Mon.pres] at hk
    subst hk
    intro ρ _
    refine ⟨trivial, ?_⟩
    simp [gqListMon, SetModel.toModel, Examples.Mon.mul, Examples.Mon.e]
  · simp [Examples.Mon.pres] at hk
    subst hk
    intro ρ _
    refine ⟨trivial, ?_⟩
    simp [gqListMon, SetModel.toModel, Examples.Mon.mul, Examples.Mon.e]
  · simp [Examples.Mon.pres] at hk
    subst hk
    intro ρ _
    refine ⟨trivial, ?_⟩
    simp [gqListMon, SetModel.toModel, Examples.Mon.mul]
  · rw [List.getElem?_eq_none (by simp only [Examples.Mon.pres, List.length_cons, List.length_nil]; omega)]
      at hk
    cases hk

/-- **`x, y : M ⊢ x y = y x : M` is not derivable**: it fails for `[0]` and
`[1]` in `gqListMon`. -/
theorem gqMon_comm_not :
    ¬ Derivable Examples.Mon.pres (.tmEq [Examples.Mon.M, Examples.Mon.M]
      (Examples.Mon.mul (.var 0) (.var 1)) (Examples.Mon.mul (.var 1) (.var 0)) Examples.Mon.M) := by
  intro h
  have H := SetModel.gat_sound_of_WF Examples.Mon.pres_wf gqListMon_isModel h
  have h2 := (H [[0], [1]] (by simp [SetModel.inCtx, SetModel.argsIn, SetModel.inSort, gqListMon])).2
  simp [gqListMon, SetModel.toModel, Examples.Mon.mul] at h2

theorem gqMon_ctx2 : Derivable Examples.Mon.pres (.ctx [Examples.Mon.M, Examples.Mon.M]) :=
  check_sound Examples.Mon.dCtx2 (by decide +kernel)

/-- **Commutativity fails in the term model over `x, y : M`**, by
completeness (`gq_tmEq_not_iff`) from `gqMon_comm_not`. -/
theorem gqMon_comm_term :
    ¬ (gqModel Examples.Mon.pres [Examples.Mon.M, Examples.Mon.M]).Holds
      (.tmEq [Examples.Mon.M, Examples.Mon.M]
        (Examples.Mon.mul (.var 0) (.var 1)) (Examples.Mon.mul (.var 1) (.var 0)) Examples.Mon.M) :=
  (gq_tmEq_not_iff Examples.Mon.pres_wf gqMon_ctx2
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩).1 gqMon_comm_not

end Gat
end TreeCalculus

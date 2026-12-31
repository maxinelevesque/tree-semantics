/-
# The assistant completed: examples

Normal forms read back by the normalizing model (`gjaNorm`, raw terms with de
Bruijn levels; `#eval`), the two equations round 7 could not decide, now
refuted, and runs of the decision *tree* `gjaDecT` in the kernel, on open
terms, with the derivability (or non-derivability) they establish.

* `x : Bool ⊢ (λy. y) x = x`: the tree answers `tt` (`gjaRun_beta`), so the
  equation is derivable (`gjaRun_beta_derivable`);
* `x : Bool ⊢ if x then true else false = x`: the tree answers `ff`
  (`gjaRun_etaBool`), so the equation is not derivable
  (`gjaRun_etaBool_not`); round 7 had no answer here;
* `f : Bool ⇒ Bool ⊢ f = λy. f y`: `tt` (`gjaRun_etaArr`).

Not proved here. The runs are examples; the general statements are
`gjaDecT_iff` and `gjaDecT_ff_iff` (`GatAsst2Prog`).
-/
import TreeCalculus.GatAsst2Prog

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## Normal forms in the model -/

#eval gjaNorm gjEx_betaL       -- var 0
#eval gjaNorm gjEx_etaArrL     -- λ Bool. (var 0) (var 1)
#eval gjaNorm gjEx_etaBoolL    -- if (var 0) then true else false
#eval gjaNorm gjEx_etaHiR      -- λ (Bool ⇒ Bool). (var 0) (λ Bool. (var 1) (var 2))

/-! ## The decision tree in the kernel -/

-- Steps the stack machine takes on the three examples: 30885, 39538, 75323.
#eval (Tree.fxRun 200000 gjaDecT (gjaDecIn gjEx_betaL gjEx_betaR)).map Prod.snd
#eval (Tree.fxRun 200000 gjaDecT (gjaDecIn gjEx_etaBoolL gjEx_etaBoolR)).map Prod.snd
#eval (Tree.fxRun 200000 gjaDecT (gjaDecIn gjEx_etaArrL gjEx_etaArrR)).map Prod.snd

/-- **The kernel runs the decision tree on an open β-redex**: answer `tt`. -/
theorem gjaRun_beta :
    (Tree.fxRun 200000 gjaDecT (gjaDecIn gjEx_betaL gjEx_betaR)).map Prod.fst = some Tree.tt := by
  decide +kernel

/-- **On η for `Bool`**: answer `ff`. -/
theorem gjaRun_etaBool :
    (Tree.fxRun 200000 gjaDecT (gjaDecIn gjEx_etaBoolL gjEx_etaBoolR)).map Prod.fst = some Tree.ff := by
  decide +kernel

/-- **On η for functions**: answer `tt`. -/
theorem gjaRun_etaArr :
    (Tree.fxRun 200000 gjaDecT (gjaDecIn gjEx_etaArrL gjEx_etaArrR)).map Prod.fst = some Tree.tt := by
  decide +kernel

/-- What a run's answer means, by the exactness of the stack machine and of the tree. -/
theorem gjaRun_meaning {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A} {n : Nat} {r : Tree}
    (h : (Tree.fxRun n gjaDecT (gjaDecIn t u)).map Prod.fst = some r) :
    (r = Tree.tt → Derivable TT.pres (gjEqJ t u)) ∧ (r = Tree.ff → ¬ Derivable TT.pres (gjEqJ t u)) := by
  cases hr : Tree.fxRun n gjaDecT (gjaDecIn t u) with
  | none => rw [hr] at h; cases h
  | some p =>
    obtain ⟨r', k⟩ := p
    rw [hr] at h
    have e : r' = r := by simpa using h
    subst e
    have hE := (Tree.fxRun_sound hr).eval
    exact ⟨fun e => (gjaDecT_iff t u).1 (e ▸ hE), fun e => (gjaDecT_ff_iff t u).1 (e ▸ hE)⟩

theorem gjaRun_beta_derivable : Derivable TT.pres (gjEqJ gjEx_betaL gjEx_betaR) :=
  (gjaRun_meaning gjaRun_beta).1 rfl

/-- **`x : Bool ⊢ if x then true else false = x` is not derivable, by a tree run.** -/
theorem gjaRun_etaBool_not : ¬ Derivable TT.pres (gjEqJ gjEx_etaBoolL gjEx_etaBoolR) :=
  (gjaRun_meaning gjaRun_etaBool).2 rfl

theorem gjaRun_etaArr_derivable : Derivable TT.pres (gjEqJ gjEx_etaArrL gjEx_etaArrR) :=
  (gjaRun_meaning gjaRun_etaArr).1 rfl

#print axioms gjaConservative
#print axioms gjaDecide_iff
#print axioms gjaDecT_iff
#print axioms gjaRun_etaBool_not

end Gat
end TreeCalculus

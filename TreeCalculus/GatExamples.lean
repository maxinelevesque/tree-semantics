/-
# Generalized algebraic theories: examples

Monoids, categories and a fragment of categories with families as GAT
presentations, with derivations checked by evaluating `check` in the kernel
(`decide +kernel`), and two models of the theory of categories in sets.
Most derivation trees are assembled by the untrusted elaborator of
`GatCore` (`tmD`, `reflD`, `axD`, `eqsD`); `Mon.unitMid` is written out by
hand.

* `Mon.pres`, `Mon.pres_wf`       monoids, well formed by `checkPres`
* `Mon.unitMid_check`             `x, y : M ⊢ (x e) y = x y : M`, by a tree written by hand
* `Mon.unitBoth_check`, `Mon.assoc_symm_check`   `x ⊢ e (x e) = x`; associativity backwards
* `Mon.wrong_rejected`            the checker rejects an axiom instance offered for the wrong
                                  equation
* `Cat.pres`, `Cat.pres_wf`       categories: `Ob`, `Hom (a b : Ob)`, identities, composition,
                                  unit laws, associativity
* **`Cat.idId_check`**, `Cat.idId_derivable`, `Cat.lhs_typed`
                                  **`a b : Ob, f : Hom a b ⊢ id ∘ (id ∘ f) = f : Hom a b`**
* **`Cat.idId_holds`**            so it holds in every model in sets (`gat_sound_of_WF`)
* `Cat.monCat_model`              `(ℕ, +, 0)` as a one-object category
* **`Cat.preCat_model`**          `(ℕ, ≤)` as a thin category: `Hom a b` is empty unless `a ≤ b`,
                                  so the dependency of `Hom` on its arguments is used
* `CwF.pres`, **`CwF.pres_wf`**   categories with families (a fragment, see `CwF.pres`): well
                                  formed, with two declarations whose conditions need conversions
                                  along derived sort equations (`CwF.d13`, `CwF.d19`)
* `CwF.auto_fails`                without those conversions the presentation check fails

Not proved here. A model of the CwF presentation, and the CwF axioms left out
of it (terminal object, the η-law of comprehension, functoriality of
substitution in terms under composition). None of the examples has a sort
axiom (`Decl.sortAx`); those are covered only by the general theorems.
-/
import TreeCalculus.GatModel

namespace TreeCalculus
namespace Gat
namespace Examples

/-- The `i`-th variable. -/
abbrev v (i : Nat) : Tm := .var i

/-! ## Monoids -/

namespace Mon

/-- The carrier sort. -/
def M : Srt := ⟨0, []⟩
/-- The unit. -/
def e : Tm := .op 1 []
/-- Multiplication. -/
def mul (a b : Tm) : Tm := .op 2 [a, b]

/-- **The theory of monoids**, a one-sorted GAT. -/
def pres : Pres :=
  [ .sort [],                                                         -- 0  M
    .op [] M,                                                         -- 1  e
    .op [M, M] M,                                                     -- 2  mul
    .ax [M] (mul e (v 0)) (v 0) M,                                    -- 3  e x = x
    .ax [M] (mul (v 0) e) (v 0) M,                                    -- 4  x e = x
    .ax [M, M, M] (mul (mul (v 0) (v 1)) (v 2)) (mul (v 0) (mul (v 1) (v 2))) M ]  -- 5

theorem pres_scoped : pres.scoped = true := by decide +kernel

theorem pres_wf : pres.WF := checkPres_sound (dss := autoPres pres) (by decide +kernel)

/-- `⊢ M` (no elaborator: written out by hand). -/
def dM : Deriv := .sortSym (.argsNil .teleNil)
/-- `⊢ [M] ctx`. -/
def dCtx1 : Deriv := .teleCons dM .teleNil
/-- `⊢ [M, M] ctx`. -/
def dCtx2 : Deriv := .teleCons dM (.teleCons (.sortSym (.argsNil dCtx1)) .teleNil)

/-- A derivation of `x, y : M ⊢ (x e) y = x y : M`, written out by hand:
congruence of `mul` with the right unit law at `x` and reflexivity at `y`. -/
def unitMid : Deriv :=
  .opCong (.argsEqCons (.ax 4 [v 0] (.argsCons (.var dCtx2) (.argsNil dCtx2)))
    (.argsEqCons (.refl (.var dCtx2)) (.argsEqNil dCtx2)))

theorem unitMid_check :
    check pres (.tmEq [M, M] (mul (mul (v 0) e) (v 1)) (mul (v 0) (v 1)) M) unitMid = true := by
  decide +kernel

theorem unitMid_derivable :
    Derivable pres (.tmEq [M, M] (mul (mul (v 0) e) (v 1)) (mul (v 0) (v 1)) M) :=
  check_sound _ unitMid_check

/-- `x ⊢ e (x e) = x : M`: congruence, then the left unit law. -/
def unitBoth : Deriv :=
  .trans (mul e (v 0))
    (.opCong (eqsD pres [M] [reflD pres [M] e, axD pres [M] 4 [v 0]]))
    (axD pres [M] 3 [v 0])

theorem unitBoth_check : check pres (.tmEq [M] (mul e (mul (v 0) e)) (v 0) M) unitBoth = true := by
  decide +kernel

/-- `x, y, z ⊢ x (y z) = (x y) z : M`, by symmetry from associativity. -/
theorem assoc_symm_check :
    check pres (.tmEq [M, M, M] (mul (v 0) (mul (v 1) (v 2))) (mul (mul (v 0) (v 1)) (v 2)) M)
      (.symm (axD pres [M, M, M] 5 [v 0, v 1, v 2])) = true := by
  decide +kernel

/-- The checker rejects a wrong conclusion: the left unit law at `x` does not
derive `e x = e`. -/
theorem wrong_rejected : check pres (.tmEq [M] (mul e (v 0)) e M) (axD pres [M] 3 [v 0]) = false := by
  decide +kernel

end Mon

/-! ## Categories -/

namespace Cat

/-- Objects. -/
def Ob : Srt := ⟨0, []⟩
/-- Morphisms, a sort depending on two objects. -/
def Hom (a b : Tm) : Srt := ⟨1, [a, b]⟩
/-- Identities. -/
def idt (a : Tm) : Tm := .op 2 [a]
/-- Composition: `comp a b c f g` is `g ∘ f` for `f : a → b`, `g : b → c`. -/
def comp (a b c f g : Tm) : Tm := .op 3 [a, b, c, f, g]

/-- **The theory of categories**: `Ob`, `Hom (a b : Ob)`, identities,
composition, the two unit laws and associativity. -/
def pres : Pres :=
  [ .sort [],                                                         -- 0  Ob
    .sort [Ob, Ob],                                                   -- 1  Hom a b
    .op [Ob] (Hom (v 0) (v 0)),                                       -- 2  id a
    .op [Ob, Ob, Ob, Hom (v 0) (v 1), Hom (v 1) (v 2)] (Hom (v 0) (v 2)),  -- 3  g ∘ f
    .ax [Ob, Ob, Hom (v 0) (v 1)]
      (comp (v 0) (v 0) (v 1) (idt (v 0)) (v 2)) (v 2) (Hom (v 0) (v 1)),  -- 4  f ∘ id = f
    .ax [Ob, Ob, Hom (v 0) (v 1)]
      (comp (v 0) (v 1) (v 1) (v 2) (idt (v 1))) (v 2) (Hom (v 0) (v 1)),  -- 5  id ∘ f = f
    .ax [Ob, Ob, Ob, Ob, Hom (v 0) (v 1), Hom (v 1) (v 2), Hom (v 2) (v 3)]
      (comp (v 0) (v 2) (v 3) (comp (v 0) (v 1) (v 2) (v 4) (v 5)) (v 6))
      (comp (v 0) (v 1) (v 3) (v 4) (comp (v 1) (v 2) (v 3) (v 5) (v 6)))
      (Hom (v 0) (v 3)) ]                                             -- 6  associativity

theorem pres_scoped : pres.scoped = true := by decide +kernel

theorem pres_wf : pres.WF := checkPres_sound (dss := autoPres pres) (by decide +kernel)

/-- The context `a b : Ob, f : Hom a b`. -/
def Γf : Ctx := [Ob, Ob, Hom (v 0) (v 1)]

/-- `id ∘ (id ∘ f)`. -/
def lhs : Tm := comp (v 0) (v 1) (v 1) (comp (v 0) (v 1) (v 1) (v 2) (idt (v 1))) (idt (v 1))

/-- `id ∘ f`. -/
def mid : Tm := comp (v 0) (v 1) (v 1) (v 2) (idt (v 1))

/-- **A derivation of `a b : Ob, f : Hom a b ⊢ id ∘ (id ∘ f) = f : Hom a b`**:
congruence of composition with the unit law inside, then the unit law. -/
def idId : Deriv :=
  .trans mid
    (.opCong (eqsD pres Γf [reflD pres Γf (v 0), reflD pres Γf (v 1), reflD pres Γf (v 1),
      axD pres Γf 5 [v 0, v 1, v 2], reflD pres Γf (idt (v 1))]))
    (axD pres Γf 5 [v 0, v 1, v 2])

theorem idId_check : check pres (.tmEq Γf lhs (v 2) (Hom (v 0) (v 1))) idId = true := by
  decide +kernel

theorem idId_derivable : Derivable pres (.tmEq Γf lhs (v 2) (Hom (v 0) (v 1))) :=
  check_sound _ idId_check

/-- The typing half: `id ∘ (id ∘ f) : Hom a b`, built by the elaborator. -/
theorem lhs_typed : check pres (.tm Γf lhs (Hom (v 0) (v 1))) (tmD pres Γf lhs) = true := by
  decide +kernel

/-- **In every model of the theory of categories in sets, `id ∘ (id ∘ f) = f`**,
by soundness. -/
theorem idId_holds {V : Type} [Inhabited V] (N : SetModel V) (hN : N.IsModel pres)
    (ρ : List V) (hρ : N.inCtx Γf ρ) : N.ev ρ lhs = N.ev ρ (v 2) :=
  (SetModel.gat_sound_of_WF pres_wf hN idId_derivable ρ hρ).2

/-! ### Two models -/

/-- **The monoid `(ℕ, +, 0)` as a one-object category.** -/
def monCat : SetModel Nat where
  mem S _ x := match S with
    | 0 => x = 0
    | 1 => True
    | _ => False
  op f as := match f, as with
    | 3, [_, _, _, x, y] => x + y
    | _, _ => 0

theorem monCat_model : monCat.IsModel pres := by
  intro k D hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [pres] at hk <;> subst hk
  all_goals first
    | trivial
    | (intro ρ hρ
       rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, _ | ⟨g, _ | ⟨h, _ | ⟨x, ρ⟩⟩⟩⟩⟩⟩⟩⟩ <;>
         simp [SetModel.inCtx, SetModel.argsIn, SetModel.inSort, SetModel.toModel, monCat, Ob, Hom,
           comp, idt, v] at hρ ⊢ <;> omega)

/-- **The preorder `(ℕ, ≤)` as a thin category**: `Hom a b` has one element
when `a ≤ b` and none otherwise, so here the sort `Hom` genuinely depends on
its arguments. -/
def preCat : SetModel Nat where
  mem S as x := match S, as with
    | 0, [] => True
    | 1, [a, b] => a ≤ b ∧ x = 0
    | _, _ => False
  op _ _ := 0

theorem preCat_model : preCat.IsModel pres := by
  intro k D hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [pres] at hk <;> subst hk
  all_goals first
    | trivial
    | (intro ρ hρ
       rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, _ | ⟨g, _ | ⟨h, _ | ⟨x, ρ⟩⟩⟩⟩⟩⟩⟩⟩ <;>
         simp [SetModel.inCtx, SetModel.argsIn, SetModel.inSort, SetModel.toModel, preCat, Ob, Hom,
           comp, idt, v] at hρ ⊢ <;> omega)

end Cat

/-! ## Categories with families -/

namespace CwF

/-- Contexts. -/
def Con : Srt := ⟨0, []⟩
/-- Substitutions `Sub Γ Δ`, from `Γ` to `Δ`. -/
def Sub (a b : Tm) : Srt := ⟨1, [a, b]⟩
/-- Types in a context. -/
def Ty (g : Tm) : Srt := ⟨2, [g]⟩
/-- Terms of a type. -/
def TmS (g a : Tm) : Srt := ⟨3, [g, a]⟩
/-- Identity substitution. -/
def idS (g : Tm) : Tm := .op 4 [g]
/-- Composition `u ∘ s` for `s : Sub g d`, `u : Sub d t`. -/
def compS (g d t s u : Tm) : Tm := .op 5 [g, d, t, s, u]
/-- Substitution in a type, `A[σ]`. -/
def tySub (g d a s : Tm) : Tm := .op 9 [g, d, a, s]
/-- Substitution in a term, `t[σ]`. -/
def tmSub (g d a t s : Tm) : Tm := .op 12 [g, d, a, t, s]
/-- Context extension `Γ.A`. -/
def ext (g a : Tm) : Tm := .op 14 [g, a]
/-- The projection `p : Sub (Γ.A) Γ`. -/
def pS (g a : Tm) : Tm := .op 15 [g, a]
/-- The last variable `q : Tm (Γ.A) (A[p])`. -/
def qS (g a : Tm) : Tm := .op 16 [g, a]
/-- Substitution extension `⟨σ, t⟩ : Sub Γ (Δ.A)`. -/
def pair (g d a s t : Tm) : Tm := .op 17 [g, d, a, s, t]

/-- The context of `⟨σ, t⟩`: `Γ Δ : Con, A : Ty Δ, σ : Sub Γ Δ, t : Tm Γ (A[σ])`. -/
def pairCtx : Ctx :=
  [Con, Con, Ty (v 1), Sub (v 0) (v 1), TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 3))]

/-- **A presentation of categories with families** (a fragment of the
axioms): the category of contexts with its unit and associativity laws, types
and terms with substitution, functoriality of substitution in types, the unit
law for substitution in terms, comprehension (`Γ.A`, `p`, `q`, `⟨σ, t⟩`) and
its two β-laws. Not included: terminal object, functoriality of substitution
in terms under composition, the η-law of comprehension. -/
def pres : Pres :=
  [ .sort [],                                                         -- 0  Con
    .sort [Con, Con],                                                 -- 1  Sub Γ Δ
    .sort [Con],                                                      -- 2  Ty Γ
    .sort [Con, Ty (v 0)],                                            -- 3  Tm Γ A
    .op [Con] (Sub (v 0) (v 0)),                                      -- 4  id
    .op [Con, Con, Con, Sub (v 0) (v 1), Sub (v 1) (v 2)] (Sub (v 0) (v 2)),  -- 5  ∘
    .ax [Con, Con, Sub (v 0) (v 1)]
      (compS (v 0) (v 0) (v 1) (idS (v 0)) (v 2)) (v 2) (Sub (v 0) (v 1)),     -- 6
    .ax [Con, Con, Sub (v 0) (v 1)]
      (compS (v 0) (v 1) (v 1) (v 2) (idS (v 1))) (v 2) (Sub (v 0) (v 1)),     -- 7
    .ax [Con, Con, Con, Con, Sub (v 0) (v 1), Sub (v 1) (v 2), Sub (v 2) (v 3)]
      (compS (v 0) (v 2) (v 3) (compS (v 0) (v 1) (v 2) (v 4) (v 5)) (v 6))
      (compS (v 0) (v 1) (v 3) (v 4) (compS (v 1) (v 2) (v 3) (v 5) (v 6)))
      (Sub (v 0) (v 3)),                                              -- 8
    .op [Con, Con, Ty (v 1), Sub (v 0) (v 1)] (Ty (v 0)),             -- 9  A[σ]
    .ax [Con, Ty (v 0)] (tySub (v 0) (v 0) (v 1) (idS (v 0))) (v 1) (Ty (v 0)),  -- 10 A[id] = A
    .ax [Con, Con, Con, Ty (v 2), Sub (v 0) (v 1), Sub (v 1) (v 2)]
      (tySub (v 0) (v 2) (v 3) (compS (v 0) (v 1) (v 2) (v 4) (v 5)))
      (tySub (v 0) (v 1) (tySub (v 1) (v 2) (v 3) (v 5)) (v 4)) (Ty (v 0)),  -- 11 A[τ∘σ] = A[τ][σ]
    .op [Con, Con, Ty (v 1), TmS (v 1) (v 2), Sub (v 0) (v 1)]
      (TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 4))),                    -- 12 t[σ]
    .ax [Con, Ty (v 0), TmS (v 0) (v 1)]
      (tmSub (v 0) (v 0) (v 1) (v 2) (idS (v 0))) (v 2) (TmS (v 0) (v 1)),  -- 13 t[id] = t
    .op [Con, Ty (v 0)] Con,                                          -- 14 Γ.A
    .op [Con, Ty (v 0)] (Sub (ext (v 0) (v 1)) (v 0)),                -- 15 p
    .op [Con, Ty (v 0)]
      (TmS (ext (v 0) (v 1)) (tySub (ext (v 0) (v 1)) (v 0) (v 1) (pS (v 0) (v 1)))),  -- 16 q
    .op pairCtx (Sub (v 0) (ext (v 1) (v 2))),                        -- 17 ⟨σ, t⟩
    .ax pairCtx
      (compS (v 0) (ext (v 1) (v 2)) (v 1) (pair (v 0) (v 1) (v 2) (v 3) (v 4)) (pS (v 1) (v 2)))
      (v 3) (Sub (v 0) (v 1)),                                        -- 18 p ∘ ⟨σ, t⟩ = σ
    .ax pairCtx
      (tmSub (v 0) (ext (v 1) (v 2)) (tySub (ext (v 1) (v 2)) (v 1) (v 2) (pS (v 1) (v 2)))
        (qS (v 1) (v 2)) (pair (v 0) (v 1) (v 2) (v 3) (v 4)))
      (v 4) (TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 3))) ]             -- 19 q[⟨σ, t⟩] = t

theorem pres_scoped : pres.scoped = true := by decide +kernel

/-- Well-formedness of `t[id] = t` needs a conversion: `t[id]` has sort
`Tm Γ (A[id])`, which is `Tm Γ A` by congruence and `A[id] = A`. -/
def d13 : List Deriv :=
  let Q := pres.take 13
  let Δ : Ctx := [Con, Ty (v 0), TmS (v 0) (v 1)]
  [ctxD Q Δ, sortD Q Δ (TmS (v 0) (v 1)),
   .conv (TmS (v 0) (tySub (v 0) (v 0) (v 1) (idS (v 0))))
     (tmD Q Δ (tmSub (v 0) (v 0) (v 1) (v 2) (idS (v 0))))
     (.sortCong (eqsD Q Δ [reflD Q Δ (v 0), axD Q Δ 10 [v 0, v 1]])),
   tmD Q Δ (v 2)]

/-- Well-formedness of `q[⟨σ, t⟩] = t` needs the conversion
`Tm Γ (A[p][⟨σ, t⟩]) = Tm Γ (A[σ])`: `A[p][⟨σ, t⟩] = A[p ∘ ⟨σ, t⟩]` by
functoriality (read backwards), `= A[σ]` by congruence and `p ∘ ⟨σ, t⟩ = σ`. -/
def d19 : List Deriv :=
  let Q := pres.take 19
  let Δ := pairCtx
  let E := ext (v 1) (v 2)
  let AP := tySub E (v 1) (v 2) (pS (v 1) (v 2))
  let PR := pair (v 0) (v 1) (v 2) (v 3) (v 4)
  let midTy := tySub (v 0) (v 1) (v 2) (compS (v 0) E (v 1) PR (pS (v 1) (v 2)))
  let tyEq : Deriv :=
    .trans midTy (.symm (axD Q Δ 11 [v 0, E, v 1, v 2, PR, pS (v 1) (v 2)]))
      (.opCong (eqsD Q Δ [reflD Q Δ (v 0), reflD Q Δ (v 1), reflD Q Δ (v 2),
        axD Q Δ 18 [v 0, v 1, v 2, v 3, v 4]]))
  [ctxD Q Δ, sortD Q Δ (TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 3))),
   .conv (TmS (v 0) (tySub (v 0) E AP PR)) (tmD Q Δ (tmSub (v 0) E AP (qS (v 1) (v 2)) PR))
     (.sortCong (eqsD Q Δ [reflD Q Δ (v 0), tyEq])),
   tmD Q Δ (v 4)]

/-- Derivations for all twenty declarations. -/
def dss : List (List Deriv) := ((autoPres pres).set 13 d13).set 19 d19

/-- **The presentation of categories with families is well formed**, checked
by `checkPres`. -/
theorem pres_wf : pres.WF := checkPres_sound (dss := dss) (by decide +kernel)

/-- Without the two conversions the check fails. -/
theorem auto_fails : checkPres pres (autoPres pres) = false := by decide +kernel

end CwF

end Examples
end Gat
end TreeCalculus

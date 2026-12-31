/-
# Generalized algebraic theories: realized models in the realizability topos

A realized model (`GrModel`, from `GatRealSound`) of a *simply sorted*
theory, one whose sorts take no arguments, gives objects and morphisms of the
realizability topos over trees (`RObj`, `Mor` from `ToposCore` and
`Category`), and every derivable equation becomes an equation of morphisms.

* A closed sort symbol `S` gives the object `sortObj S`: carrier `V`, equality
  `E S []`, symmetry and transitivity realized by `symR S`, `transR S`.
* A context `Γ` of closed sorts gives the object `ctxObj Γ` of its
  environments: carrier `List V`, equality realized by nested pairs
  (`argsE`), with symmetry and transitivity realized entrywise
  (`symEnvT`, `transEnvT`).
* A function between carriers that some tree tracks (sends realizers of
  `x = x'` to realizers of `g x = g x'`) is a functional relation
  (`grTracked`, which holds in any `RObj`); two such functions equal up to a
  realizer give the same morphism (`grTracked_equiv`).
* An operation `f : Δ → B` gives the morphism `opMor f`, tracked by the
  declaration's realizer `declR f`; a term `Γ ⊢ t : A` gives the morphism
  `termMor t`, tracked by the realizer that `realize` extracts from its
  derivation.

* `grTracked`, `grTracked_equiv`   tracked functions as morphisms of the topos
* `GrModel.SimpleCtx`, `GrModel.sortObj`, `GrModel.ctxObj`   closed sorts and their contexts
                                  as objects
* `GrModel.opMor`, `GrModel.termMor`   operations and terms as morphisms
* **`GrModel.termMor_eq`**        **a derivable `Γ ⊢ t = u : A` gives `termMor t = termMor u`
                                  in `Mor (ctxObj Γ) (sortObj A)`**
* `grNatMon`, **`grNatMon_isRModel`**   the monoid `(ℕ, +, 0)` as a realized model of
                                  `Examples.Mon.pres` in which `x = y` is realized only by the
                                  numeral `num x` (an assembly: realizers carry the data)
* **`grNatMon_unitMid`**          the tree extracted from the hand-written derivation
                                  `Mon.unitMid` of `(x e) y = x y` maps the realizer
                                  `fork (num x) (fork (num y) △)` to `num (x + y)`
* `grNatMon_mulMor`, **`grNatMon_unitMid_mor`**, **`grNatMon_assoc_mor`**   multiplication as a
                                  morphism of the topos, and two monoid equations as equations
                                  of morphisms

Not proved here. Dependent sorts in the topos: a sort with arguments, such as
`Hom a b`, should be an object over the object of its arguments (a family,
or a morphism into it), and a dependent context an iterated dependent sum;
only closed sorts are treated. That `sortObj` and `ctxObj` are the
interpretation of a GAT *in the internal logic* of the topos (for example that
`ctxObj (A :: Δ)` is a product, or that an operation's morphism is its
interpretation as a term in context) is not stated beyond `termMor_eq`.
-/
import TreeCalculus.GatRealSound
import TreeCalculus.GatExamples
import TreeCalculus.Category

namespace TreeCalculus
namespace Gat

open Tree Tree.RObj

/-! ## Tracked functions are morphisms of the topos -/

/-- **A tracked function as a functional relation.** If one tree `t` sends
every realizer of `x = x'` in `X` to a realizer of `g x = g x'` in `Y`, then
`F x y (fork a b)`, for `a` realizing `x = x` and `b` realizing `g x = y`, is a
functional relation from `X` to `Y`. -/
def grTracked {X Y : RObj} (g : X.carrier → Y.carrier)
    (hg : ∃ t, ∀ x x' a, X.E x x' a → ∃ b, Eval t a b ∧ Y.E (g x) (g x') b) : FRel X Y where
  F x y c := ∃ a b, c = Tree.fork a b ∧ X.E x x a ∧ Y.E (g x) y b
  strict := by
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨tY, htY⟩ := Y.trans
    refine ⟨pairT fstT (compT tY (pairT (compT sY sndT) sndT)), ?_⟩
    rintro x y c ⟨a, b, rfl, ha, hb⟩
    obtain ⟨b', hb', hyg⟩ := hsY _ _ b hb
    obtain ⟨q, hq, hyy⟩ := htY _ _ _ b' b hyg hb
    exact ⟨a, q, pairT_eval (fstT_eval _ _)
      (compT_eval (pairT_eval (compT_eval (sndT_eval _ _) hb') (sndT_eval _ _)) hq), ha, hyy⟩
  rel := by
    obtain ⟨t, ht⟩ := hg
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨tY, htY⟩ := Y.trans
    refine ⟨pairT (compT tX (pairT (compT sX fstT) fstT))
      (compT tY (pairT (compT tY (pairT (compT sY (compT t fstT))
        (compT sndT (compT sndT sndT)))) (compT fstT sndT))), ?_⟩
    rintro x x' y y' a b c ha hb ⟨a0, b0, rfl, -, hb0⟩
    obtain ⟨sa, hsa, hx'x⟩ := hsX _ _ a ha
    obtain ⟨u, hu, hx'x'⟩ := htX _ _ _ sa a hx'x ha
    obtain ⟨v, hv, hgg⟩ := ht _ _ a ha
    obtain ⟨sv, hsv, hg'g⟩ := hsY _ _ v hgg
    obtain ⟨w, hw, hg'y⟩ := htY _ _ _ sv b0 hg'g hb0
    obtain ⟨z, hz, hg'y'⟩ := htY _ _ _ w b hg'y hb
    refine ⟨Tree.fork u z, ?_, u, z, rfl, hx'x', hg'y'⟩
    exact pairT_eval
      (compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hsa) (fstT_eval _ _)) hu)
      (compT_eval (pairT_eval (compT_eval (pairT_eval
        (compT_eval (compT_eval (fstT_eval _ _) hv) hsv)
        (compT_eval (compT_eval (sndT_eval _ _) (sndT_eval _ _)) (sndT_eval _ _))) hw)
        (compT_eval (sndT_eval _ _) (fstT_eval _ _))) hz)
  sv := by
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨tY, htY⟩ := Y.trans
    refine ⟨compT tY (pairT (compT sY (compT sndT fstT)) (compT sndT sndT)), ?_⟩
    rintro x y y' _ _ ⟨a, b, rfl, -, hb⟩ ⟨a', b', rfl, -, hb'⟩
    obtain ⟨sb, hsb, hyg⟩ := hsY _ _ b hb
    obtain ⟨c, hc, hyy'⟩ := htY _ _ _ sb b' hyg hb'
    exact ⟨c, compT_eval (pairT_eval (compT_eval (compT_eval (fstT_eval _ _) (sndT_eval _ _)) hsb)
      (compT_eval (sndT_eval _ _) (sndT_eval _ _))) hc, hyy'⟩
  tot := by
    obtain ⟨t, ht⟩ := hg
    refine ⟨pairT idT t, fun x a ha => ?_⟩
    obtain ⟨b, hb, hgg⟩ := ht x x a ha
    exact ⟨Tree.fork a b, g x, pairT_eval (idT_eval a) hb, a, b, rfl, ha, hgg⟩

/-- **Tracked functions equal up to a realizer are the same morphism.** -/
theorem grTracked_equiv {X Y : RObj} {g h : X.carrier → Y.carrier}
    (hg : ∃ t, ∀ x x' a, X.E x x' a → ∃ b, Eval t a b ∧ Y.E (g x) (g x') b)
    (hh : ∃ t, ∀ x x' a, X.E x x' a → ∃ b, Eval t a b ∧ Y.E (h x) (h x') b)
    (he : ∃ e, ∀ x a, X.E x x a → ∃ b, Eval e a b ∧ Y.E (g x) (h x) b) :
    (grTracked g hg).Equiv (grTracked h hh) := by
  obtain ⟨e, he⟩ := he
  obtain ⟨sY, hsY⟩ := Y.sym
  obtain ⟨tY, htY⟩ := Y.trans
  constructor
  · refine ⟨pairT fstT (compT tY (pairT (compT sY (compT e fstT)) sndT)), ?_⟩
    rintro x y _ ⟨a, b, rfl, ha, hb⟩
    obtain ⟨u, hu, hgh⟩ := he x a ha
    obtain ⟨su, hsu, hhg⟩ := hsY _ _ u hgh
    obtain ⟨c, hc, hhy⟩ := htY _ _ _ su b hhg hb
    exact ⟨Tree.fork a c, pairT_eval (fstT_eval _ _)
      (compT_eval (pairT_eval (compT_eval (compT_eval (fstT_eval _ _) hu) hsu) (sndT_eval _ _)) hc),
      a, c, rfl, ha, hhy⟩
  · refine ⟨pairT fstT (compT tY (pairT (compT e fstT) sndT)), ?_⟩
    rintro x y _ ⟨a, b, rfl, ha, hb⟩
    obtain ⟨u, hu, hgh⟩ := he x a ha
    obtain ⟨c, hc, hgy⟩ := htY _ _ _ u b hgh hb
    exact ⟨Tree.fork a c, pairT_eval (fstT_eval _ _)
      (compT_eval (pairT_eval (compT_eval (fstT_eval _ _) hu) (sndT_eval _ _)) hc),
      a, c, rfl, ha, hgy⟩

namespace GrModel

/-! ## Closed sorts and their contexts as objects -/

section
variable {V : Type} (M : GrModel V)

/-- Symmetry of realized environments, entrywise. -/
def symEnvT : Ctx → Tree
  | [] => idT
  | A :: Δ => pairT (compT (M.symR A.sym) fstT) (compT (symEnvT Δ) sndT)

/-- Transitivity of realized environments, entrywise, on `fork r s`. -/
def transEnvT : Ctx → Tree
  | [] => idT
  | A :: Δ => pairT (compT (M.transR A.sym) (pairT (compT fstT fstT) (compT fstT sndT)))
      (compT (transEnvT Δ) (pairT (compT sndT fstT) (compT sndT sndT)))

/-- A context is simple when none of its sorts takes arguments. -/
def SimpleCtx (Γ : Ctx) : Prop := ∀ A ∈ Γ, A.args = []

theorem SimpleCtx.tail {A : Srt} {Δ : Ctx} (h : SimpleCtx (A :: Δ)) : SimpleCtx Δ :=
  fun B hB => h B (List.mem_cons_of_mem _ hB)

theorem SimpleCtx.head {A : Srt} {Δ : Ctx} (h : SimpleCtx (A :: Δ)) : A.args = [] :=
  h A (List.mem_cons_self ..)

end

variable {V : Type} [Inhabited V] (M : GrModel V)

/-- In a closed sort, realized equality does not depend on the environment. -/
theorem sE_closed {A : Srt} (hA : A.args = []) (η : List V) (x y : V) (a : Tree) :
    M.sE A η x y a ↔ M.E A.sym [] x y a := by
  simp only [sE, hA, Model.evL_nil]

theorem argsE_cons_self (A : Srt) (Δ : Ctx) (η xs : List V) (r : Tree) :
    M.argsE (A :: Δ) η xs xs r ↔ ∃ x xs' a r', xs = x :: xs' ∧ r = .fork a r' ∧
      M.sE A η x x a ∧ M.argsE Δ η xs' xs' r' := by
  rw [argsE_cons]
  constructor
  · rintro ⟨x, xs', y, ys', a, r', rfl, h2, rfl, ha, h⟩
    cases h2
    exact ⟨x, xs', a, r', rfl, rfl, ha, h⟩
  · rintro ⟨x, xs', a, r', rfl, rfl, ha, h⟩
    exact ⟨x, xs', x, xs', a, r', rfl, rfl, rfl, ha, h⟩

/-- In a simple context, realized equality of environments does not depend on
the environment at which the sorts are evaluated. -/
theorem argsE_simple : ∀ {Δ : Ctx}, SimpleCtx Δ → ∀ {η η' xs ys : List V} {r : Tree},
    M.argsE Δ η xs ys r → M.argsE Δ η' xs ys r
  | [], _, _, _, _, _, _, h => by
    rw [argsE_nil] at h ⊢
    exact h
  | _ :: _, hΔ, _, _, _, _, _, h => by
    rw [argsE_cons] at h ⊢
    obtain ⟨x, xs', y, ys', a, r', rfl, rfl, rfl, ha, h⟩ := h
    refine ⟨x, xs', y, ys', a, r', rfl, rfl, rfl, ?_, argsE_simple hΔ.tail h⟩
    rw [M.sE_closed hΔ.head] at ha ⊢
    exact ha

theorem argsE_symm {P : Pres} (hM : M.IsRModel P) : ∀ {Δ : Ctx}, SimpleCtx Δ →
    ∀ {η η' xs ys : List V} {r : Tree},
    M.argsE Δ η xs ys r → ∃ r', Eval (M.symEnvT Δ) r r' ∧ M.argsE Δ η' ys xs r'
  | [], _, _, _, _, _, r, h => by
    rw [argsE_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨r, idT_eval r, by simp⟩
  | _ :: _, hΔ, _, _, _, _, _, h => by
    rw [argsE_cons] at h
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h⟩ := h
    rw [M.sE_closed hΔ.head] at ha
    obtain ⟨b, hb, hyx⟩ := hM.symm _ _ _ _ _ ha
    obtain ⟨r', hr', h'⟩ := argsE_symm hM hΔ.tail h
    refine ⟨.fork b r', pairT_eval (compT_eval (fstT_eval _ _) hb)
      (compT_eval (sndT_eval _ _) hr'), ?_⟩
    rw [argsE_cons_cons, M.sE_closed hΔ.head]
    exact ⟨hyx, h'⟩

theorem argsE_trans {P : Pres} (hM : M.IsRModel P) : ∀ {Δ : Ctx}, SimpleCtx Δ →
    ∀ {η η' η'' xs ys zs : List V} {r s : Tree},
    M.argsE Δ η xs ys r → M.argsE Δ η' ys zs s →
    ∃ c, Eval (M.transEnvT Δ) (.fork r s) c ∧ M.argsE Δ η'' xs zs c
  | [], _, _, _, _, _, _, _, r, s, h1, h2 => by
    rw [argsE_nil] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨-, rfl⟩ := h2
    exact ⟨_, idT_eval _, by simp⟩
  | _ :: _, hΔ, _, _, _, _, _, _, _, _, h1, h2 => by
    rw [argsE_cons] at h1 h2
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h1⟩ := h1
    obtain ⟨y', ys', z, zs, b, s, h3, rfl, rfl, hb, h2⟩ := h2
    cases h3
    rw [M.sE_closed hΔ.head] at ha hb
    obtain ⟨c, hc, hxz⟩ := hM.trans _ _ _ _ _ _ _ ha hb
    obtain ⟨c', hc', h'⟩ := argsE_trans hM hΔ.tail h1 h2
    refine ⟨.fork c c', pairT_eval
      (compT_eval (pairT_eval (compT_eval (fstT_eval _ _) (fstT_eval _ _))
        (compT_eval (sndT_eval _ _) (fstT_eval _ _))) hc)
      (compT_eval (pairT_eval (compT_eval (fstT_eval _ _) (sndT_eval _ _))
        (compT_eval (sndT_eval _ _) (sndT_eval _ _))) hc'), ?_⟩
    rw [argsE_cons_cons, M.sE_closed hΔ.head]
    exact ⟨hxz, h'⟩

/-- **A closed sort as an object of the topos**: the carrier of the model,
with the realized equality of the sort. -/
def sortObj {P : Pres} (hM : M.IsRModel P) (S : Nat) : RObj where
  carrier := V
  E x y a := M.E S [] x y a
  sym := ⟨M.symR S, fun x y a h => hM.symm S [] x y a h⟩
  trans := ⟨M.transR S, fun x y z a b h1 h2 => hM.trans S [] x y z a b h1 h2⟩

/-- **A simple context as an object of the topos**: environments, with
realized equality by nested pairs of realizers. -/
def ctxObj {P : Pres} (hM : M.IsRModel P) (Γ : Ctx) (hΓ : SimpleCtx Γ) : RObj where
  carrier := List V
  E ρ ρ' r := M.argsE Γ ρ ρ ρ' r
  sym := ⟨M.symEnvT Γ, fun _ _ _ h => M.argsE_symm hM hΓ h⟩
  trans := ⟨M.transEnvT Γ, fun _ _ _ _ _ h1 h2 => M.argsE_trans hM hΓ h1 h2⟩

/-! ## Operations and terms as morphisms -/

theorem op_tracked {P : Pres} (hM : M.IsRModel P) {f : Nat} {Δ : Ctx} {B : Srt}
    (hf : P[f]? = some (.op Δ B)) (hB : B.args = []) (ρ ρ' : List V) (r : Tree)
    (hr : M.argsE Δ ρ ρ ρ' r) :
    ∃ b, Eval (M.declR f) r b ∧ M.E B.sym [] (M.op f ρ) (M.op f ρ') b := by
  obtain ⟨b, hb, hE⟩ := hM.decl f _ hf ρ ρ' r hr
  exact ⟨b, hb, (M.sE_closed hB _ _ _ _).1 hE⟩

/-- **An operation as a morphism of the topos**, from the object of
environments of its arguments to the object of its result sort, tracked by
its declaration's realizer. -/
def opMor {P : Pres} (hM : M.IsRModel P) {f : Nat} {Δ : Ctx} {B : Srt}
    (hf : P[f]? = some (.op Δ B)) (hΔ : SimpleCtx Δ) (hB : B.args = []) :
    Mor (M.ctxObj hM Δ hΔ) (M.sortObj hM B.sym) :=
  Mor.of (grTracked (fun ρ => M.op f ρ) ⟨M.declR f, M.op_tracked hM hf hB⟩)

theorem term_tracked {P : Pres} (hP : P.scoped = true) (hM : M.IsRModel P) {Γ : Ctx}
    (hΓ : SimpleCtx Γ) {A : Srt} (hA : A.args = []) {t : Tm} (ht : Derivable P (.tm Γ t A)) :
    ∃ e, ∀ ρ ρ' r, (M.ctxObj hM Γ hΓ).E ρ ρ' r →
      ∃ b, Eval e r b ∧ (M.sortObj hM A.sym).E (M.toModel.ev ρ t) (M.toModel.ev ρ' t) b := by
  obtain ⟨e, he⟩ := rsound hP hM ht
  refine ⟨e, fun ρ ρ' r hr => ?_⟩
  obtain ⟨b, hb, hE⟩ := he ρ ρ' r hr
  exact ⟨b, hb, (M.sE_closed hA _ _ _ _).1 hE⟩

/-- **A term as a morphism of the topos**: the evaluation of a term `t` with
`Γ ⊢ t : A`, tracked by a realizer of its typing derivation. -/
def termMor {P : Pres} (hP : P.scoped = true) (hM : M.IsRModel P) (Γ : Ctx)
    (hΓ : SimpleCtx Γ) (A : Srt) (hA : A.args = []) (t : Tm) (ht : Derivable P (.tm Γ t A)) :
    Mor (M.ctxObj hM Γ hΓ) (M.sortObj hM A.sym) :=
  Mor.of (grTracked (fun ρ => M.toModel.ev ρ t) (M.term_tracked hP hM hΓ hA ht))

/-- **Derivable equations are equations of morphisms in the topos.** In a
simply sorted part of a scoped presentation, for a realized model, a derivable
`Γ ⊢ t = u : A` makes the two term morphisms from the object of environments
of `Γ` to the object of `A` equal in `Mor`. -/
theorem termMor_eq {P : Pres} (hP : P.scoped = true) (hM : M.IsRModel P) {Γ : Ctx}
    (hΓ : SimpleCtx Γ) {A : Srt} (hA : A.args = []) {t u : Tm}
    (ht : Derivable P (.tm Γ t A)) (hu : Derivable P (.tm Γ u A))
    (h : Derivable P (.tmEq Γ t u A)) :
    M.termMor hP hM Γ hΓ A hA t ht = M.termMor hP hM Γ hΓ A hA u hu := by
  unfold termMor
  apply Mor.sound
  apply grTracked_equiv
  obtain ⟨e, he⟩ := rsound hP hM h
  refine ⟨e, fun ρ r hr => ?_⟩
  obtain ⟨b, hb, hE⟩ := he ρ r hr
  exact ⟨b, hb, (M.sE_closed hA _ _ _ _).1 hE⟩

end GrModel

/-! ## The monoid of numbers, realized by numerals -/

/-- Addition of numerals: on `fork (num x) (fork (num y) _)` it gives
`num (x + y)`, by iterating the successor `△`. -/
noncomputable def grAddT : Tree :=
  Expr.lam ρ0 (.app (.app (.app (.const iterT) (.app (.const fstT) (.var none))) (.const .leaf))
    (.app (.const fstT) (.app (.const sndT) (.var none))))

theorem grNIter_add (x : Nat) : ∀ y, NIter .leaf (num x) y (num (x + y))
  | 0 => .zero
  | y + 1 => .succ (grNIter_add x y) (Eval.leaf _)

theorem grAddT_eval (x y : Nat) (rest : Tree) :
    Eval grAddT (.fork (num x) (.fork (num y) rest)) (num (x + y)) := by
  apply Expr.lam_spec
  exact (iterT_ev (Expr.Ev.app (.const _) (Expr.Ev.var none) (fstT_eval _ _)) (.const _)
    (Expr.Ev.app (.const _) (Expr.Ev.app (.const _) (Expr.Ev.var none) (sndT_eval _ _))
      (fstT_eval _ _)) _).2 (grNIter_add x y)

/-- **The monoid `(ℕ, +, 0)` as a realized model** of `Examples.Mon.pres`:
`x = y` holds, with realizer `a`, when `x = y` and `a` is the numeral of `x`
(so equality is that of an assembly whose realizers are the numerals). The
realizer of multiplication adds numerals (`grAddT`), the unit laws are
realized by projecting the numeral of `x`, associativity by adding twice. -/
noncomputable def grNatMon : GrModel Nat where
  E S _ x y a := S = 0 ∧ x = y ∧ a = num x
  op f as := if f = 2 then as.getD 0 0 + as.getD 1 0 else 0
  symR _ := idT
  transR _ := fstT
  declR k :=
    if k = 0 then .fork sndT sndT
    else if k = 1 then .fork .leaf .leaf
    else if k = 2 then grAddT
    else if k = 3 then fstT
    else if k = 4 then fstT
    else compT grAddT (pairT grAddT (compT sndT sndT))

@[simp] theorem grNatMon_E (S : Nat) (as : List Nat) (x y : Nat) (a : Tree) :
    grNatMon.E S as x y a ↔ S = 0 ∧ x = y ∧ a = num x := Iff.rfl
@[simp] theorem grNatMon_op1 : grNatMon.op 1 [] = 0 := rfl
@[simp] theorem grNatMon_op2 (x y : Nat) : grNatMon.op 2 [x, y] = x + y := rfl
theorem grNatMon_declR0 : grNatMon.declR 0 = .fork sndT sndT := rfl
theorem grNatMon_declR1 : grNatMon.declR 1 = .fork .leaf .leaf := rfl
theorem grNatMon_declR2 : grNatMon.declR 2 = grAddT := rfl
theorem grNatMon_declR3 : grNatMon.declR 3 = fstT := rfl
theorem grNatMon_declR4 : grNatMon.declR 4 = fstT := rfl
theorem grNatMon_declR5 : grNatMon.declR 5 = compT grAddT (pairT grAddT (compT sndT sndT)) := rfl

/-- **The numeral monoid is a realized model of the theory of monoids.** -/
theorem grNatMon_isRModel : grNatMon.IsRModel Examples.Mon.pres where
  symm := by
    rintro S as x y a ⟨hS, rfl, rfl⟩
    exact ⟨_, idT_eval _, hS, rfl, rfl⟩
  trans := by
    rintro S as x y z a b ⟨hS, rfl, rfl⟩ ⟨-, rfl, rfl⟩
    exact ⟨_, fstT_eval _ _, hS, rfl, rfl⟩
  decl := by
    intro k D hk
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [Examples.Mon.pres] at hk <;> subst hk
    · -- the carrier
      refine ⟨fun η η' r hr x y a ha => ?_, fun η η' r hr x y a ha => ?_⟩
      · rw [GrModel.argsE_nil] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [grNatMon_declR0]
        exact ⟨a, sndT_eval _ _, ha⟩
      · rw [GrModel.argsE_nil] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [grNatMon_declR0]
        exact ⟨a, sndT_eval _ _, ha⟩
    · -- the unit
      intro η η' r hr
      rw [GrModel.argsE_nil] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [grNatMon_declR1]
      refine ⟨.leaf, Eval.k _ _, ?_⟩
      simp [Examples.Mon.M, num]
    · -- multiplication
      intro η η' r hr
      rw [GrModel.argsE_cons] at hr
      obtain ⟨x, xs, x', xs', a, r1, rfl, rfl, rfl, ha, hr⟩ := hr
      rw [GrModel.argsE_cons] at hr
      obtain ⟨y, ys, y', ys', b, r2, rfl, rfl, rfl, hb, hr⟩ := hr
      rw [GrModel.argsE_nil] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp [Examples.Mon.M] at ha hb
      obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨rfl, rfl⟩ := hb
      rw [grNatMon_declR2]
      refine ⟨num (x + y), grAddT_eval x y r2, ?_⟩
      simp [Examples.Mon.M]
    · -- `e x = x`
      intro η e he
      rw [GrModel.argsE_cons_self] at he
      obtain ⟨x, xs, a, r1, rfl, rfl, ha, he⟩ := he
      rw [GrModel.argsE_nil] at he
      obtain ⟨rfl, -⟩ := he
      simp [Examples.Mon.M] at ha
      subst ha
      rw [grNatMon_declR3]
      refine ⟨num x, fstT_eval _ _, ?_⟩
      simp [Examples.Mon.M, Examples.Mon.mul, Examples.Mon.e]
    · -- `x e = x`
      intro η e he
      rw [GrModel.argsE_cons_self] at he
      obtain ⟨x, xs, a, r1, rfl, rfl, ha, he⟩ := he
      rw [GrModel.argsE_nil] at he
      obtain ⟨rfl, -⟩ := he
      simp [Examples.Mon.M] at ha
      subst ha
      rw [grNatMon_declR4]
      refine ⟨num x, fstT_eval _ _, ?_⟩
      simp [Examples.Mon.M, Examples.Mon.mul, Examples.Mon.e]
    · -- associativity
      intro η e he
      rw [GrModel.argsE_cons_self] at he
      obtain ⟨x, xs, a, r1, rfl, rfl, ha, he⟩ := he
      rw [GrModel.argsE_cons_self] at he
      obtain ⟨y, ys, b, r2, rfl, rfl, hb, he⟩ := he
      rw [GrModel.argsE_cons_self] at he
      obtain ⟨z, zs, c, r3, rfl, rfl, hc, he⟩ := he
      rw [GrModel.argsE_nil] at he
      obtain ⟨rfl, -⟩ := he
      simp [Examples.Mon.M] at ha hb hc
      subst ha hb hc
      rw [grNatMon_declR5]
      refine ⟨num (x + y + z), compT_eval (pairT_eval (grAddT_eval x y _)
        (compT_eval (sndT_eval _ _) (sndT_eval _ _))) (grAddT_eval (x + y) z _), ?_⟩
      simp [Examples.Mon.M, Examples.Mon.mul, Nat.add_assoc]

/-- **The tree extracted from a derivation computes.** The hand-written
derivation `Examples.Mon.unitMid` of `x, y : M ⊢ (x e) y = x y : M`, read in
the numeral monoid by `realize`, is a tree that sends the realizer
`fork (num x) (fork (num y) △)` of the environment `(x, y)` to `num (x + y)`. -/
theorem grNatMon_unitMid (x y : Nat) :
    Eval (grNatMon.realize Examples.Mon.pres
      (.tmEq [Examples.Mon.M, Examples.Mon.M]
        (Examples.Mon.mul (Examples.Mon.mul (Examples.v 0) Examples.Mon.e) (Examples.v 1))
        (Examples.Mon.mul (Examples.v 0) (Examples.v 1)) Examples.Mon.M)
      Examples.Mon.unitMid)
      (.fork (num x) (.fork (num y) .leaf)) (num (x + y)) := by
  have henv : grNatMon.argsE [Examples.Mon.M, Examples.Mon.M] [x, y] [x, y] [x, y]
      (.fork (num x) (.fork (num y) .leaf)) := by
    rw [GrModel.argsE_cons_cons, GrModel.argsE_cons_cons]
    simp [Examples.Mon.M]
  obtain ⟨b, hb, hE⟩ := GrModel.realize_tmEq Examples.Mon.pres_scoped grNatMon_isRModel
    Examples.Mon.unitMid_check [x, y] _ henv
  simp [Examples.Mon.M, Examples.Mon.mul, Examples.Mon.e] at hE
  obtain ⟨-, rfl⟩ := hE
  exact hb

/-! ### The numeral monoid in the topos -/

/-- The context `x, y : M`. -/
theorem grSimpleMM : GrModel.SimpleCtx [Examples.Mon.M, Examples.Mon.M] := by
  intro A hA
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hA
  subst hA
  rfl

/-- The context `x, y, z : M`. -/
theorem grSimpleMMM : GrModel.SimpleCtx [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M] := by
  intro A hA
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hA
  subst hA
  rfl

/-- **Multiplication of the numeral monoid as a morphism of the topos**, from
the object of pairs of numbers to the object of numbers, tracked by `grAddT`. -/
noncomputable def grNatMon_mulMor :
    Mor (grNatMon.ctxObj grNatMon_isRModel [Examples.Mon.M, Examples.Mon.M] grSimpleMM)
      (grNatMon.sortObj grNatMon_isRModel Examples.Mon.M.sym) :=
  grNatMon.opMor grNatMon_isRModel (f := 2) rfl grSimpleMM rfl

/-- The morphism of a term in context `x, y : M`. -/
noncomputable def grNatMon_mor2 (t : Tm)
    (ht : Derivable Examples.Mon.pres (.tm [Examples.Mon.M, Examples.Mon.M] t Examples.Mon.M)) :
    Mor (grNatMon.ctxObj grNatMon_isRModel [Examples.Mon.M, Examples.Mon.M] grSimpleMM)
      (grNatMon.sortObj grNatMon_isRModel Examples.Mon.M.sym) :=
  grNatMon.termMor Examples.Mon.pres_scoped grNatMon_isRModel _ grSimpleMM _ rfl t ht

/-- The morphism of a term in context `x, y, z : M`. -/
noncomputable def grNatMon_mor3 (t : Tm)
    (ht : Derivable Examples.Mon.pres
      (.tm [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M] t Examples.Mon.M)) :
    Mor (grNatMon.ctxObj grNatMon_isRModel [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M]
        grSimpleMMM)
      (grNatMon.sortObj grNatMon_isRModel Examples.Mon.M.sym) :=
  grNatMon.termMor Examples.Mon.pres_scoped grNatMon_isRModel _ grSimpleMMM _ rfl t ht

/-- **`(x e) y = x y` as an equation of morphisms of the topos**, from the
derivation `Examples.Mon.unitMid`; the typing derivations are built by the
elaborator `tmD` and checked by `check`. -/
theorem grNatMon_unitMid_mor :
    grNatMon_mor2 (Examples.Mon.mul (Examples.Mon.mul (Examples.v 0) Examples.Mon.e) (Examples.v 1))
      (check_sound (Gat.tmD Examples.Mon.pres [Examples.Mon.M, Examples.Mon.M]
        (Examples.Mon.mul (Examples.Mon.mul (Examples.v 0) Examples.Mon.e) (Examples.v 1)))
        (by decide +kernel)) =
    grNatMon_mor2 (Examples.Mon.mul (Examples.v 0) (Examples.v 1))
      (check_sound (Gat.tmD Examples.Mon.pres [Examples.Mon.M, Examples.Mon.M]
        (Examples.Mon.mul (Examples.v 0) (Examples.v 1))) (by decide +kernel)) := by
  unfold grNatMon_mor2
  exact grNatMon.termMor_eq _ _ _ _ _ _ Examples.Mon.unitMid_derivable

/-- **Associativity as an equation of morphisms of the topos**, from the
axiom instance `axD` at the variables. -/
theorem grNatMon_assoc_mor :
    grNatMon_mor3
      (Examples.Mon.mul (Examples.Mon.mul (Examples.v 0) (Examples.v 1)) (Examples.v 2))
      (check_sound (Gat.tmD Examples.Mon.pres [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M]
        (Examples.Mon.mul (Examples.Mon.mul (Examples.v 0) (Examples.v 1)) (Examples.v 2)))
        (by decide +kernel)) =
    grNatMon_mor3
      (Examples.Mon.mul (Examples.v 0) (Examples.Mon.mul (Examples.v 1) (Examples.v 2)))
      (check_sound (Gat.tmD Examples.Mon.pres [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M]
        (Examples.Mon.mul (Examples.v 0) (Examples.Mon.mul (Examples.v 1) (Examples.v 2))))
        (by decide +kernel)) := by
  have h : Derivable Examples.Mon.pres
      (.tmEq [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M]
        (Examples.Mon.mul (Examples.Mon.mul (Examples.v 0) (Examples.v 1)) (Examples.v 2))
        (Examples.Mon.mul (Examples.v 0) (Examples.Mon.mul (Examples.v 1) (Examples.v 2)))
        Examples.Mon.M) :=
    check_sound (Gat.axD Examples.Mon.pres [Examples.Mon.M, Examples.Mon.M, Examples.Mon.M] 5
      [Examples.v 0, Examples.v 1, Examples.v 2]) (by decide +kernel)
  unfold grNatMon_mor3
  exact grNatMon.termMor_eq _ _ _ _ _ _ h

end Gat
end TreeCalculus

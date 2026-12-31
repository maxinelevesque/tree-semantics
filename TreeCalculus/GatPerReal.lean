/-
# Realized models whose realizers are the values: derivations as programs computing their terms

`GatRealSound` defines realized models (`GrModel`): equality in a sort is
realized by trees, the model's conditions are given by trees working
uniformly, and the Lean function `realize` sends every accepted derivation to
a tree realizing its judgement (`GrModel.realize_sound`). This module builds,
from any PER model `M` whose universe is `Tree` and whose operations are
*built by trees*, a realized model `gkR P M opE` with the same equality and
operations, in which **a realizer of `x = y` is the pair `fork x y` itself**.
Then the realizer of a derivation is a program computing the meaning of what
it derives: for `Γ ⊢ t : A`, it maps the pairing of two related environments
`ρ`, `ρ'` to `fork ⟦t⟧ρ ⟦t⟧ρ'` (`gkR_realize_tm`); for `Γ ⊢ t = u : A`, it
maps the pairing of `ρ` with itself to `fork ⟦t⟧ρ ⟦u⟧ρ` (`gkR_realize_tmEq`).
`GatPerRealTT` instantiates this with the program model `gpModel` of the whole
type theory `TT.pres`.

**What the realizers carry.** They carry the two elements, computed. They
carry no evidence for the equality: that `x` and `y` are related is still the
Lean proposition `M.rel S as x y`, which no tree checks. This is between the
two extremes: realizers that carry nothing (`Model.grToR`, any tree realizes a
true equality) and realizers that compute evidence (programs transporting
witnesses, as in a realizability model whose PERs are themselves realized).

**Operations built by trees.** An operation is given by a constructor
expression `GkCE` over its argument slots (`arg i`, constant trees, `stem`,
`fork`); `GkCE.den` is the tree it denotes at a list of arguments and
`GkCE.prog` a program that builds that tree from programs computing the
arguments (`GkCE.prog_spec`). The combinators of the repository (`compT`,
`pairT`, `curryT`, `uncurryT`) are closures produced by `Expr.lam` and
`Expr.abs`, so they are constructor expressions in their arguments; `GkEx`
mirrors `Expr` with constructor expressions as constants, and `gkLam`,
`gkAbs` mirror `lam ρ0` and `abs` (`gkLam_den`, `gkInst_abs`). From these,
`gkTmP` compiles a term into a program computing its value from programs for
its variables (`gkTmP_spec`).

* `GkCE`, `GkCE.den`, `GkCE.prog`, `gkRuns`, **`GkCE.prog_spec`**   constructor
                                  expressions and the programs building them
* `GkEx`, `gkInst`, `gkAbs`, `gkLam`, `gkInst_abs`, `gkLam_den`, `gkCompE`, `gkPairE`,
  `gkCurryE`, `gkUncurryE` (with `_den`)   `compT`, `pairT`, `curryT`, `uncurryT` as
                                  constructor expressions
* `gkTmP`, **`gkTmP_spec`**       a scoped term as a program from its variables to its value
* `gkSideP`, `gkSides`, `gkDeclR`, **`gkR`**   the realized model: `E S as x y a` iff
                                  `M.rel S as x y ∧ a = fork x y`; symmetry swaps, transitivity
                                  takes the outer components, an operation builds both sides
                                  from the two sides of its arguments, an axiom evaluates both
                                  sides, sort symbols and sort axioms transport by `sndT`
* **`gkR_toModel`**               `(gkR P M opE).toModel = M`: forgetting realizers gives `M` back
* **`gkR_isRModel`**              `M.IsModel P → P.scoped → (∀ f as, M.op f as = (opE f).den as) →
                                  (gkR P M opE).IsRModel P`
* `gkEnvT`, `gkEnvT_argsE`        related environments, paired entrywise, realize their equality
* **`gkR_realize_tm`**, **`gkR_realize_tmEq`**   `check P J d = true` gives
                                  `Eval (realize P J d) (gkEnvT ρ ρ') (fork ⟦t⟧ρ ⟦t⟧ρ')`, and
                                  `Eval (realize P J d) (gkEnvT ρ ρ) (fork ⟦t⟧ρ ⟦u⟧ρ)`

Not proved here. The realizers carry values, not evidence: equality stays a
Lean proposition, so this is not a realizability model in which the PERs
themselves are realized. `realize` is the Lean function of `GatRealSound`; it
is not compiled to a tree. Realizers of sort judgements and sort equations are
the transports `fork sndT sndT` and their compositions, which carry nothing.
Operations must be constructor expressions in their arguments (no case
analysis on arguments, no recursion); that covers every operation of
`gpModel`, but not models whose operations compute.
-/
import TreeCalculus.GatRealSound

namespace TreeCalculus
namespace Gat

open Tree Tree.Expr

/-! ## Constructor expressions and the programs building them -/

/-- **Constructor expressions** over argument slots: the `i`-th argument, a
constant tree, `stem` and `fork`. -/
inductive GkCE where
  | arg : Nat → GkCE
  | cst : Tree → GkCE
  | st : GkCE → GkCE
  | fk : GkCE → GkCE → GkCE

/-- The tree a constructor expression denotes at a list of arguments (a
missing argument is `△`, as in `List.getD`). -/
def GkCE.den (as : List Tree) : GkCE → Tree
  | .arg i => as.getD i .leaf
  | .cst c => c
  | .st e => .stem (GkCE.den as e)
  | .fk e1 e2 => .fork (GkCE.den as e1) (GkCE.den as e2)

/-- The program building it, from programs `ps` computing the arguments (a
missing one is the constant `K △`). -/
def GkCE.prog (ps : List Tree) : GkCE → Tree
  | .arg i => ps.getD i (.fork .leaf .leaf)
  | .cst c => .fork .leaf c
  | .st e => compT .leaf (GkCE.prog ps e)
  | .fk e1 e2 => pairT (GkCE.prog ps e1) (GkCE.prog ps e2)

/-- `gkRuns z ps vs`: the programs `ps` compute the values `vs` at `z`,
entrywise; the two lists have the same length. -/
def gkRuns (z : Tree) : List Tree → List Tree → Prop
  | [], [] => True
  | p :: ps, v :: vs => Eval p z v ∧ gkRuns z ps vs
  | _, _ => False

theorem gkRuns_cons {z p v : Tree} {ps vs : List Tree} (h1 : Eval p z v) (h2 : gkRuns z ps vs) :
    gkRuns z (p :: ps) (v :: vs) :=
  And.intro h1 h2

theorem gkRuns_getD {z : Tree} : ∀ {ps vs : List Tree}, gkRuns z ps vs →
    ∀ i, Eval (ps.getD i (.fork .leaf .leaf)) z (vs.getD i .leaf)
  | [], [], _, i => by
    simp only [List.getD_nil]
    exact Eval.k _ _
  | p :: ps, v :: vs, h, 0 => by
    have h' : Eval p z v ∧ gkRuns z ps vs := h
    simp only [List.getD_cons_zero]
    exact h'.1
  | p :: ps, v :: vs, h, i + 1 => by
    have h' : Eval p z v ∧ gkRuns z ps vs := h
    simp only [List.getD_cons_succ]
    exact gkRuns_getD h'.2 i
  | [], _ :: _, h, _ => by simp [gkRuns] at h
  | _ :: _, [], h, _ => by simp [gkRuns] at h

/-- **The program builds the tree**: if `ps` compute `vs` at `z`, then
`e.prog ps` computes `e.den vs` at `z`. -/
theorem GkCE.prog_spec {z : Tree} {ps vs : List Tree} (h : gkRuns z ps vs) :
    ∀ e : GkCE, Eval (e.prog ps) z (e.den vs)
  | .arg i => gkRuns_getD h i
  | .cst _ => Eval.k _ _
  | .st e => compT_eval (GkCE.prog_spec h e) (Eval.leaf _)
  | .fk e1 e2 => pairT_eval (GkCE.prog_spec h e1) (GkCE.prog_spec h e2)

/-! ## The closures of `Expr.lam` as constructor expressions -/

/-- Expressions whose constants are constructor expressions. -/
inductive GkEx (V : Type) where
  | var : V → GkEx V
  | cst : GkCE → GkEx V
  | app : GkEx V → GkEx V → GkEx V

/-- The expression at a list of arguments. -/
def gkInst {V : Type} (as : List Tree) : GkEx V → Expr V
  | .var x => .var x
  | .cst e => .const (e.den as)
  | .app p q => .app (gkInst as p) (gkInst as q)

/-- Bracket abstraction (`Expr.abs`), on expressions with constructor constants. -/
def gkAbs {V : Type} : GkEx (Option V) → GkEx V
  | .var none => .cst (.cst (.fork (.stem (.stem .leaf)) .leaf))
  | .var (some x) => .app (.cst (.cst (.stem .leaf))) (.var x)
  | .cst a => .cst (.fk (.cst .leaf) a)
  | .app p q => .app (.app (.cst (.cst .leaf)) (.app (.cst (.cst .leaf)) (gkAbs p))) (gkAbs q)

theorem gkInst_abs {V : Type} (as : List Tree) :
    ∀ e : GkEx (Option V), gkInst as (gkAbs e) = Tree.Expr.abs (gkInst as e)
  | .var none => rfl
  | .var (some _) => rfl
  | .cst _ => rfl
  | .app p q => by
    simp only [gkAbs, gkInst, GkCE.den, gkInst_abs as p, gkInst_abs as q, Tree.Expr.abs]

/-- The closure `Expr.lam ρ0`, as a constructor expression. -/
def gkLam : GkEx (Option Empty) → GkCE
  | .var none => .cst (.fork (.stem (.stem .leaf)) .leaf)
  | .var (some x) => nomatch x
  | .cst a => .fk (.cst .leaf) a
  | .app p q => .fk (.st (gkLam p)) (gkLam q)

theorem gkLam_den (as : List Tree) :
    ∀ e : GkEx (Option Empty), (gkLam e).den as = Tree.Expr.lam ρ0 (gkInst as e)
  | .var none => rfl
  | .var (some x) => nomatch x
  | .cst _ => rfl
  | .app p q => by
    simp only [gkLam, gkInst, GkCE.den, gkLam_den as p, gkLam_den as q, Tree.Expr.lam]

/-- `compT g f` as a constructor expression in `g` and `f`. -/
def gkCompE (g f : GkCE) : GkCE := gkLam (.app (.cst g) (.app (.cst f) (.var none)))

theorem gkCompE_den (as : List Tree) (g f : GkCE) :
    (gkCompE g f).den as = compT (g.den as) (f.den as) :=
  (gkLam_den as (.app (.cst g) (.app (.cst f) (.var none)))).trans rfl

/-- `pairT f g`. -/
def gkPairE (f g : GkCE) : GkCE :=
  gkLam (.app (.app (.cst (.cst .leaf)) (.app (.cst f) (.var none))) (.app (.cst g) (.var none)))

theorem gkPairE_den (as : List Tree) (f g : GkCE) :
    (gkPairE f g).den as = pairT (f.den as) (g.den as) :=
  (gkLam_den as (.app (.app (.cst (.cst .leaf)) (.app (.cst f) (.var none)))
    (.app (.cst g) (.var none)))).trans rfl

/-- The body of `curryT f`, before abstraction. -/
def gkCurryB (f : GkCE) : GkEx (Option (Option Empty)) :=
  .app (.cst f) (.app (.app (.cst (.cst .leaf)) (.var (some none))) (.var none))

/-- `curryT f`. -/
def gkCurryE (f : GkCE) : GkCE := gkLam (gkAbs (gkCurryB f))

theorem gkCurryE_den (as : List Tree) (f : GkCE) : (gkCurryE f).den as = curryT (f.den as) := by
  show (gkLam (gkAbs (gkCurryB f))).den as = _
  rw [gkLam_den, gkInst_abs] <;> rfl

/-- `uncurryT g`. -/
def gkUncurryE (g : GkCE) : GkCE :=
  gkLam (.app (.app (.cst g) (.app (.cst (.cst fstT)) (.var none)))
    (.app (.cst (.cst sndT)) (.var none)))

theorem gkUncurryE_den (as : List Tree) (g : GkCE) :
    (gkUncurryE g).den as = uncurryT (g.den as) :=
  (gkLam_den as (.app (.app (.cst g) (.app (.cst (.cst fstT)) (.var none)))
    (.app (.cst (.cst sndT)) (.var none)))).trans rfl

/-! ## Terms as programs -/

mutual
/-- **A term as a program**: variables are the programs `pr i`, an operation
`f` builds its result from its arguments by `(opE f).prog`. -/
def gkTmP (opE : Nat → GkCE) (pr : Nat → Tree) : Tm → Tree
  | .var i => pr i
  | .op f ts => (opE f).prog (gkTmPL opE pr ts)
/-- The programs of a list of terms. -/
def gkTmPL (opE : Nat → GkCE) (pr : Nat → Tree) : List Tm → List Tree
  | [] => []
  | t :: ts => gkTmP opE pr t :: gkTmPL opE pr ts
end

mutual
/-- **The program of a term computes its value**: if the operations of `N` are
the constructor expressions `opE`, and `pr i` computes the `i`-th entry of `ρ`
at `z` for every `i < n`, then the program of a term scoped in `n` computes
its value in `ρ`. -/
theorem gkTmP_spec (N : Model Tree) (opE : Nat → GkCE)
    (hop : ∀ f as, N.op f as = (opE f).den as) (pr : Nat → Tree) (ρ : List Tree) (n : Nat)
    (z : Tree) (hpr : ∀ i, i < n → Eval (pr i) z (ρ.getD i default)) :
    ∀ t : Tm, t.scoped n = true → Eval (gkTmP opE pr t) z (N.ev ρ t)
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp only [gkTmP, Model.ev_var]
    exact hpr i h
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    simp only [gkTmP, Model.ev_op, hop]
    exact GkCE.prog_spec (gkTmPL_spec N opE hop pr ρ n z hpr ts h) _
/-- The same, for a list of terms. -/
theorem gkTmPL_spec (N : Model Tree) (opE : Nat → GkCE)
    (hop : ∀ f as, N.op f as = (opE f).den as) (pr : Nat → Tree) (ρ : List Tree) (n : Nat)
    (z : Tree) (hpr : ∀ i, i < n → Eval (pr i) z (ρ.getD i default)) :
    ∀ ts : List Tm, Tm.scopedL n ts = true → gkRuns z (gkTmPL opE pr ts) (N.evL ρ ts)
  | [], _ => by
    simp only [gkTmPL, Model.evL_nil]
    exact trivial
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [gkTmPL, Model.evL_cons]
    exact gkRuns_cons (gkTmP_spec N opE hop pr ρ n z hpr t h.1)
      (gkTmPL_spec N opE hop pr ρ n z hpr ts h.2)
end

/-! ## The realized model -/

/-- The left (`side = fstT`) or right (`side = sndT`) value of the `i`-th
entry of a realizer of an environment. -/
def gkSideP (side : Tree) (i : Nat) : Tree := compT side (grProjT i)

/-- The programs of `m` consecutive entries, from the `k`-th. -/
def gkSides (side : Tree) (k : Nat) : Nat → List Tree
  | 0 => []
  | m + 1 => gkSideP side k :: gkSides side (k + 1) m

/-- The realizer of a declaration: an operation builds both sides of its
result from both sides of its arguments; an axiom evaluates its two sides at
the left values; a sort symbol or sort axiom transports by `sndT` (the
realizer `fork x y` does not change). -/
def gkDeclR (opE : Nat → GkCE) (k : Nat) : Option Decl → Tree
  | some (.op Δ _) => pairT ((opE k).prog (gkSides fstT 0 Δ.length))
      ((opE k).prog (gkSides sndT 0 Δ.length))
  | some (.ax _ l r _) => pairT (gkTmP opE (gkSideP fstT) l) (gkTmP opE (gkSideP fstT) r)
  | _ => .fork sndT sndT

/-- **The realized model whose realizers are the values.** `a` realizes
`x = y` in `S as` when `x`, `y` are related in `M` and `a = fork x y`. -/
def gkR (P : Pres) (M : Model Tree) (opE : Nat → GkCE) : GrModel Tree where
  E S as x y a := M.rel S as x y ∧ a = .fork x y
  op := M.op
  symR _ := pairT sndT fstT
  transR _ := pairT (compT fstT fstT) (compT sndT sndT)
  declR k := gkDeclR opE k P[k]?

section
variable {P : Pres} {M : Model Tree} {opE : Nat → GkCE}

theorem gkR_E (S : Nat) (as : List Tree) (x y a : Tree) :
    (gkR P M opE).E S as x y a ↔ M.rel S as x y ∧ a = .fork x y := Iff.rfl

/-- **Forgetting realizers gives the model back.** -/
theorem gkR_toModel : (gkR P M opE).toModel = M := by
  cases M with
  | mk rel op =>
    show Model.mk (fun S as x y => ∃ a, rel S as x y ∧ a = Tree.fork x y) op = Model.mk rel op
    congr 1
    funext S as x y
    exact propext ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem gkR_sE (A : Srt) (ρ : List Tree) (x y a : Tree) :
    (gkR P M opE).sE A ρ x y a ↔ M.srel A ρ x y ∧ a = .fork x y := by
  show (gkR P M opE).E A.sym ((gkR P M opE).toModel.evL ρ A.args) x y a ↔ _
  rw [gkR_toModel]
  exact Iff.rfl

/-- A realizer of `xs = ys` relates them in `M`. -/
theorem gkR_argsRel {η : List Tree} : ∀ {Δ : Ctx} {xs ys : List Tree} {r : Tree},
    (gkR P M opE).argsE Δ η xs ys r → M.argsRel Δ η xs ys
  | [], xs, ys, r, h => by
    rw [GrModel.argsE_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | A :: Δ, _, _, _, h => by
    rw [GrModel.argsE_cons] at h
    obtain ⟨x, xs, y, ys, a, r, rfl, rfl, rfl, ha, h⟩ := h
    rw [Model.argsRel_cons_cons]
    exact ⟨((gkR_sE A η x y a).1 ha).1, gkR_argsRel h⟩

/-- The `i`-th entry of a realizer of `xs = ys` is `fork xsᵢ ysᵢ`. -/
theorem gkR_proj {η xs ys : List Tree} {Δ : Ctx} {r : Tree} (h : (gkR P M opE).argsE Δ η xs ys r)
    {i : Nat} (hi : i < Δ.length) :
    Eval (grProjT i) r (.fork (xs.getD i default) (ys.getD i default)) := by
  obtain ⟨b, hb, hE⟩ := (gkR P M opE).argsE_get h (List.getElem?_eq_getElem hi)
  obtain ⟨-, rfl⟩ := (gkR_sE _ _ _ _ _).1 hE
  exact hb

theorem gkR_left {η xs ys : List Tree} {Δ : Ctx} {r : Tree} (h : (gkR P M opE).argsE Δ η xs ys r)
    {i : Nat} (hi : i < Δ.length) : Eval (gkSideP fstT i) r (xs.getD i default) :=
  compT_eval (gkR_proj h hi) (fstT_eval _ _)

theorem gkR_right {η xs ys : List Tree} {Δ : Ctx} {r : Tree} (h : (gkR P M opE).argsE Δ η xs ys r)
    {i : Nat} (hi : i < Δ.length) : Eval (gkSideP sndT i) r (ys.getD i default) :=
  compT_eval (gkR_proj h hi) (sndT_eval _ _)

end

theorem gkSides_runs {side z : Tree} : ∀ (ws : List Tree) (k : Nat),
    (∀ i, i < ws.length → Eval (gkSideP side (k + i)) z (ws.getD i default)) →
    gkRuns z (gkSides side k ws.length) ws
  | [], _, _ => trivial
  | w :: ws, k, hs => by
    have h0 := hs 0 (by simp only [List.length_cons]; omega)
    rw [Nat.add_zero, List.getD_cons_zero] at h0
    have h1 : ∀ i, i < ws.length → Eval (gkSideP side (k + 1 + i)) z (ws.getD i default) := by
      intro i hi
      have h := hs (i + 1) (by simp only [List.length_cons]; omega)
      rw [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by omega] at h
      exact h
    exact gkRuns_cons h0 (gkSides_runs ws (k + 1) h1)

theorem gkSides_runs0 {side z : Tree} {ws : List Tree}
    (hs : ∀ i, i < ws.length → Eval (gkSideP side i) z (ws.getD i default)) :
    gkRuns z (gkSides side 0 ws.length) ws :=
  gkSides_runs ws 0 (fun i hi => by rw [Nat.zero_add]; exact hs i hi)

/-- **The realized model is a realized model of `P`**, when `M` is a model
of the scoped presentation `P` whose operations are the constructor
expressions `opE`. -/
theorem gkR_isRModel {P : Pres} {M : Model Tree} {opE : Nat → GkCE} (hP : P.scoped = true)
    (hM : M.IsModel P) (hop : ∀ f as, M.op f as = (opE f).den as) :
    (gkR P M opE).IsRModel P where
  symm := by
    intro S as x y a h
    obtain ⟨hr, rfl⟩ := (gkR_E S as x y a).1 h
    exact ⟨.fork y x, pairT_eval (sndT_eval _ _) (fstT_eval _ _),
      (gkR_E S as y x _).2 ⟨hM.symm _ _ _ _ hr, rfl⟩⟩
  trans := by
    intro S as x y z a b h1 h2
    obtain ⟨hr1, rfl⟩ := (gkR_E S as x y a).1 h1
    obtain ⟨hr2, rfl⟩ := (gkR_E S as y z b).1 h2
    exact ⟨.fork x z, pairT_eval (compT_eval (fstT_eval _ _) (fstT_eval _ _))
      (compT_eval (sndT_eval _ _) (sndT_eval _ _)),
      (gkR_E S as x z _).2 ⟨hM.trans _ _ _ _ _ hr1 hr2, rfl⟩⟩
  decl := by
    intro k D hk
    have hD := Pres.scoped_get hP hk
    have hdecl := hM.decl k D hk
    have hR : (gkR P M opE).declR k = gkDeclR opE k (some D) := by
      show gkDeclR opE k P[k]? = _
      rw [hk]
    cases D with
    | sort Δ =>
      have hR' : (gkR P M opE).declR k = .fork sndT sndT := hR.trans rfl
      simp only [GrModel.DeclR, hR', grFst_fork, grSnd_fork]
      constructor
      · intro η η' r hr x y a ha
        obtain ⟨hxy, rfl⟩ := (gkR_E k η x y a).1 ha
        exact ⟨_, sndT_eval _ _, (gkR_E k η' x y _).2
          ⟨(hdecl η η' (gkR_argsRel hr) x y).1 hxy, rfl⟩⟩
      · intro η η' r hr x y a ha
        obtain ⟨hxy, rfl⟩ := (gkR_E k η' x y a).1 ha
        exact ⟨_, sndT_eval _ _, (gkR_E k η x y _).2
          ⟨(hdecl η η' (gkR_argsRel hr) x y).2 hxy, rfl⟩⟩
    | op Δ B =>
      have hR' : (gkR P M opE).declR k = pairT ((opE k).prog (gkSides fstT 0 Δ.length))
          ((opE k).prog (gkSides sndT 0 Δ.length)) := hR.trans rfl
      simp only [GrModel.DeclR, hR']
      intro η η' r hr
      obtain ⟨hl1, hl2⟩ := (gkR P M opE).argsE_length hr
      have h1 : gkRuns r (gkSides fstT 0 Δ.length) η := by
        rw [← hl1]
        exact gkSides_runs0 (fun i hi => gkR_left hr (by omega))
      have h2 : gkRuns r (gkSides sndT 0 Δ.length) η' := by
        rw [← hl2]
        exact gkSides_runs0 (fun i hi => gkR_right hr (by omega))
      refine ⟨.fork (M.op k η) (M.op k η'), pairT_eval ?_ ?_, ?_⟩
      · rw [hop]
        exact GkCE.prog_spec h1 _
      · rw [hop]
        exact GkCE.prog_spec h2 _
      · exact (gkR_sE _ _ _ _ _).2 ⟨hdecl η η' (gkR_argsRel hr), rfl⟩
    | ax Δ l r A =>
      have hR' : (gkR P M opE).declR k =
          pairT (gkTmP opE (gkSideP fstT) l) (gkTmP opE (gkSideP fstT) r) := hR.trans rfl
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      simp only [GrModel.DeclR, hR']
      intro η e he
      have hpr : ∀ i, i < Δ.length → Eval (gkSideP fstT i) e (η.getD i default) :=
        fun i hi => gkR_left he hi
      refine ⟨_, pairT_eval (gkTmP_spec M opE hop _ η Δ.length e hpr l hD.1.1.2)
        (gkTmP_spec M opE hop _ η Δ.length e hpr r hD.1.2), ?_⟩
      rw [gkR_sE, gkR_toModel]
      exact ⟨hdecl η (gkR_argsRel he), rfl⟩
    | sortAx Δ A B =>
      have hR' : (gkR P M opE).declR k = .fork sndT sndT := hR.trans rfl
      simp only [GrModel.DeclR, hR', grFst_fork, grSnd_fork]
      constructor
      · intro η e he x y a ha
        obtain ⟨hxy, rfl⟩ := (gkR_sE A η x y a).1 ha
        exact ⟨_, sndT_eval _ _, (gkR_sE B η x y _).2
          ⟨(hdecl η (gkR_argsRel he) x y).1 hxy, rfl⟩⟩
      · intro η e he x y a ha
        obtain ⟨hxy, rfl⟩ := (gkR_sE B η x y a).1 ha
        exact ⟨_, sndT_eval _ _, (gkR_sE A η x y _).2
          ⟨(hdecl η (gkR_argsRel he) x y).2 hxy, rfl⟩⟩

/-! ## Realizers of environments, and what a derivation computes -/

/-- Two environments paired entrywise: `fork (fork x₀ y₀) (fork (fork x₁ y₁) …)`. -/
def gkEnvT : List Tree → List Tree → Tree
  | x :: xs, y :: ys => .fork (.fork x y) (gkEnvT xs ys)
  | _, _ => .leaf

section
variable {P : Pres} {M : Model Tree} {opE : Nat → GkCE}

/-- Related environments, paired entrywise, realize their equality. -/
theorem gkEnvT_argsE {η : List Tree} : ∀ {Δ : Ctx} {xs ys : List Tree},
    M.argsRel Δ η xs ys → (gkR P M opE).argsE Δ η xs ys (gkEnvT xs ys)
  | [], xs, ys, h => by
    cases xs with
    | nil =>
      cases ys with
      | nil => simp
      | cons => simp [Model.argsRel] at h
    | cons => cases ys <;> simp [Model.argsRel] at h
  | A :: Δ, x :: xs, y :: ys, h => by
    rw [Model.argsRel_cons_cons] at h
    show (gkR P M opE).argsE (A :: Δ) η (x :: xs) (y :: ys) (.fork (.fork x y) (gkEnvT xs ys))
    rw [GrModel.argsE_cons_cons, gkR_sE]
    exact ⟨⟨h.1, rfl⟩, gkEnvT_argsE h.2⟩
  | _ :: _, [], _, h => by simp [Model.argsRel] at h
  | _ :: _, _ :: _, [], h => by simp [Model.argsRel] at h

/-- **A typing derivation computes its term.** If the checker accepts `d` as
a derivation of `Γ ⊢ t : A`, the one tree `realize P (Γ ⊢ t : A) d` maps the
pairing of any two related environments `ρ`, `ρ'` to `fork ⟦t⟧ρ ⟦t⟧ρ'`. -/
theorem gkR_realize_tm (hP : P.scoped = true) (hM : M.IsModel P)
    (hop : ∀ f as, M.op f as = (opE f).den as) {Γ : Ctx} {t : Tm} {A : Srt} {d : Deriv}
    (h : check P (.tm Γ t A) d = true) {ρ ρ' : List Tree} (hρ : M.envRel Γ ρ ρ') :
    Eval ((gkR P M opE).realize P (.tm Γ t A) d) (gkEnvT ρ ρ') (.fork (M.ev ρ t) (M.ev ρ' t)) ∧
      M.srel A ρ (M.ev ρ t) (M.ev ρ' t) := by
  have H := GrModel.realize_sound hP (gkR_isRModel hP hM hop) d h
  simp only [GrModel.RHolds] at H
  obtain ⟨b, hb, hE⟩ := H ρ ρ' _ (gkEnvT_argsE hρ)
  rw [gkR_sE, gkR_toModel] at hE
  obtain ⟨hr, rfl⟩ := hE
  exact ⟨hb, hr⟩

/-- **An equational derivation computes both sides.** If the checker accepts
`d` as a derivation of `Γ ⊢ t = u : A`, then `realize P (Γ ⊢ t = u : A) d`
maps the pairing of any environment `ρ` of `Γ` with itself to
`fork ⟦t⟧ρ ⟦u⟧ρ`. -/
theorem gkR_realize_tmEq (hP : P.scoped = true) (hM : M.IsModel P)
    (hop : ∀ f as, M.op f as = (opE f).den as) {Γ : Ctx} {t u : Tm} {A : Srt} {d : Deriv}
    (h : check P (.tmEq Γ t u A) d = true) {ρ : List Tree} (hρ : M.envRel Γ ρ ρ) :
    Eval ((gkR P M opE).realize P (.tmEq Γ t u A) d) (gkEnvT ρ ρ) (.fork (M.ev ρ t) (M.ev ρ u)) ∧
      M.srel A ρ (M.ev ρ t) (M.ev ρ u) := by
  have H := GrModel.realize_sound hP (gkR_isRModel hP hM hop) d h
  simp only [GrModel.RHolds] at H
  obtain ⟨b, hb, hE⟩ := H ρ _ (gkEnvT_argsE hρ)
  rw [gkR_sE, gkR_toModel] at hE
  obtain ⟨hr, rfl⟩ := hE
  exact ⟨hb, hr⟩

end

end Gat
end TreeCalculus

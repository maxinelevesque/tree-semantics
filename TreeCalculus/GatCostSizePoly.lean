/-
# A polynomial upper bound on the checker's cost, for linear presentations

`GatCostFO` bounds the cost of the checker tree `gxCheckT` on `(P, J, d)` by
`437 (gcChkB P J d + 100) + 18`, where `gcChkB` is linear in the total size of
the goals `check` assigns to the nodes of `d`. Those goals are not part of the
input: `check` builds them by substitution, at `argsCons` and `argsEqCons`,
where a sort `A` of a declared argument context becomes `A[σ]`. Here the goals
are bounded by the input, for a syntactic class of presentations, and the cost
becomes a polynomial (cubic) in the size of the input tree.

**Linear presentations.** A sort is linear when no variable occurs twice in
its arguments (`gzLinS`), and a presentation is linear when every sort of
every declared argument context is (`gzLinP`; result sorts and the two sides
of axioms are unrestricted, since `check` only compares them). Substituting
into a linear sort adds at most the size of the substitution
(`gzLinS_subst`): `|A[σ]| ≤ |A| + |σ|`, sizes being those of the codes
(`Tree.gcSz`). The theories of monoids and of categories are linear
(`gzLin_mon`, `gzLin_cat`); the CwF fragment is not (`gzLin_cwf`): the
argument context of `⟨σ, t⟩` contains `Tm Γ (A[σ])`, where `Γ` occurs twice.

**Goals grow additively.** Measure a judgement by the largest of its
components (`gzW`: the context, each term and sort, each list of terms; for a
telescope `Γ ⊢ Δ` the sum `|Γ| + |Δ|`), leaving out the declared context `Δ`
of `args` and `argsEq` judgements, which is bounded separately by the largest
declaration. Then every premise `check` builds has measure at most that of its
conclusion plus `K`, where `K` bounds the size of the code of `d` and of the
declarations: premises take components apart, add data recorded at the node,
or add a declared context, and for a linear presentation substitution adds at
most `|A| ≤ K`. Along a branch of `d` the measure grows by at most `K` per
node, so every goal has measure at most `|J| + n K` (`n` the number of nodes),
and every node costs at most `gzL K (|J| + n K)`, linear in that
(`gzChkB_ub`, an induction on `d` that follows `gcChkB`).

**The bound.** With `N` the size of the input tree `gtEnc P J d`:

  `gcChkB P J d ≤ N (980 + 280 N + 160 N²)`   (`gzChkB_poly`)

and so, for every linear presentation and every judgement whose own declared
context (if it is an `args` or `argsEq` judgement) is linear,

  `∃ m, EvalC gxCheckT (gtEnc P J d) (gtBool (check P J d)) m ∧
     m ≤ 437 (N (980 + 280 N + 160 N²) + 100) + 18`   (`gzCheckT_poly`).

This holds for all derivations, accepted or not, and needs no well-formedness.

* `gzVars`, `gzVarsL`, **`gzLinS`**, `gzLinC`, `gzDeclCtx`, **`gzLinP`**, `gzWt`
* `gzSubst_sz`, `gzSubstL_sz`, `gzShift`, `gzZeros`, `gzSum_cons`, `gzSum_le`
* **`gzLinS_subst`**              **`gzLinS A = true → |A.subst σ| ≤ |A| + |σ|`**
* `gzW`, `gzDl`, `gzJ_sz`, `gzNode_sz`, `gzL`, `gzUBH`, `gzLoc_le`, `gzKid`
* **`gzChkB_ub`**                 every goal of `check` has measure at most `|J| + n K`
* **`gzChkB_poly`**               **`gzLinP P = true → gzLinC (gzDl J) = true →
                                  gcChkB P J d ≤ N * (980 + 280 * N + 160 * (N * N))`**
* **`gzCheckT_poly`**             the cost of the tree, cubic in `N`
* `gzLin_mon`, `gzLin_cat`, `gzLin_cwf`

Not proved here. Anything for presentations that are not linear, which
include the CwF fragment (`gzLin_cwf`) and, by inspection (not checked here),
the type theory of `GatTT`, whose `codeCtx` contains `Tm Γ (U Γ)`. There each
round of substitution can multiply sizes, and a sort built by substitution
can be taken apart by `sortCong` and substituted again. In a well-formed
presentation each such round should lower the sort symbol, bounding the
number of rounds by the number of sort symbols; that argument is not
formalized, and the bound it would give is exponential in the number of sort
symbols. Whether the checker is polynomial in the input for every
well-formed presentation (or for every presentation) is open, and no
counterexample family is given. The constants are generous: on the examples
the cubic bound is 10⁸ to 10¹⁰ times the measured cost (`GatCostSizeDemo`);
its point is the degree, not the constants.
-/
import TreeCalculus.GatCostFO

namespace TreeCalculus
namespace Gat
open Examples

/-! ## Linear sorts, and substitution into them -/

mutual
/-- The variable occurrences of a term, left to right. -/
def gzVars : Tm → List Nat
  | .var i => [i]
  | .op _ ts => gzVarsL ts
/-- The variable occurrences of a list of terms. -/
def gzVarsL : List Tm → List Nat
  | [] => []
  | t :: ts => gzVars t ++ gzVarsL ts
end

/-- **A linear sort**: no variable occurs twice among its arguments. -/
def gzLinS (A : Srt) : Bool := decide (gzVarsL A.args).Nodup

/-- A context of linear sorts. -/
def gzLinC (Δ : Ctx) : Bool := Δ.all gzLinS

/-- The argument context of a declaration. -/
def gzDeclCtx : Decl → Ctx
  | .sort Δ => Δ
  | .op Δ _ => Δ
  | .ax Δ _ _ _ => Δ
  | .sortAx Δ _ _ => Δ

/-- **A linear presentation**: every declared argument context consists of
linear sorts. -/
def gzLinP (P : Pres) : Bool := P.all fun D => gzLinC (gzDeclCtx D)

/-- The size of what `var i` becomes under `σ`, or 0 if `σ` leaves it alone. -/
def gzWt (σ : List Tm) (i : Nat) : Nat :=
  match σ[i]? with
  | some s => Tree.gcSz (gtTm s)
  | none => 0

mutual
/-- Substitution adds at most the sizes of what each occurrence becomes. -/
theorem gzSubst_sz (σ : List Tm) : ∀ t : Tm,
    Tree.gcSz (gtTm (t.subst σ)) ≤ Tree.gcSz (gtTm t) + ((gzVars t).map (gzWt σ)).sum
  | .var i => by
    cases h : σ[i]? with
    | none =>
      have e : (Tm.var i).subst σ = .var i := by simp [List.getD_eq_getElem?_getD, h]
      rw [e]
      omega
    | some s =>
      have e : (Tm.var i).subst σ = s := by simp [List.getD_eq_getElem?_getD, h]
      have w : gzWt σ i = Tree.gcSz (gtTm s) := by simp [gzWt, h]
      rw [e]
      simp only [gzVars, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, w]
      omega
  | .op f ts => by
    have ih := gzSubstL_sz σ ts
    have e : (Tm.op f ts).subst σ = .op f (Tm.substL σ ts) := by simp only [Tm.subst]
    rw [e]
    simp only [gtTm, Tree.gcSz, gzVars]
    omega
theorem gzSubstL_sz (σ : List Tm) : ∀ ts : List Tm,
    Tree.gcSz (gtTms (Tm.substL σ ts)) ≤ Tree.gcSz (gtTms ts) + ((gzVarsL ts).map (gzWt σ)).sum
  | [] => by
    have e : Tm.substL σ [] = [] := by simp only [Tm.substL]
    rw [e]
    simp only [gzVarsL, List.map_nil, List.sum_nil]
    omega
  | t :: ts => by
    have ih1 := gzSubst_sz σ t
    have ih2 := gzSubstL_sz σ ts
    have e : Tm.substL σ (t :: ts) = t.subst σ :: Tm.substL σ ts := by simp only [Tm.substL]
    rw [e]
    simp only [gtTms, Tree.gcSz, gzVarsL, List.map_append, List.sum_append_nat]
    omega
end

/-- Drop the occurrences of `0` and lower the others by one. -/
def gzShift : List Nat → List Nat
  | [] => []
  | 0 :: l => gzShift l
  | (i + 1) :: l => i :: gzShift l

/-- The number of occurrences of `0`. -/
def gzZeros : List Nat → Nat
  | [] => 0
  | 0 :: l => gzZeros l + 1
  | (_ + 1) :: l => gzZeros l

theorem gzShift_mem : ∀ (l : List Nat) (i : Nat), i ∈ gzShift l → i + 1 ∈ l
  | [], i, h => by simp [gzShift] at h
  | 0 :: l, i, h => by
    simp only [gzShift] at h
    exact List.mem_cons_of_mem _ (gzShift_mem l i h)
  | (j + 1) :: l, i, h => by
    simp only [gzShift, List.mem_cons] at h
    rcases h with h | h
    · subst h; simp
    · exact List.mem_cons_of_mem _ (gzShift_mem l i h)

theorem gzShift_nodup : ∀ l : List Nat, l.Nodup → (gzShift l).Nodup
  | [], _ => by simp [gzShift]
  | 0 :: l, h => by
    simp only [gzShift]
    exact gzShift_nodup l (List.nodup_cons.1 h).2
  | (j + 1) :: l, h => by
    simp only [gzShift]
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 h
    exact List.nodup_cons.2 ⟨fun hm => hj (gzShift_mem l j hm), gzShift_nodup l hl⟩

theorem gzZeros_zero : ∀ l : List Nat, 0 ∉ l → gzZeros l = 0
  | [], _ => rfl
  | 0 :: _, h => absurd (by simp) h
  | (j + 1) :: l, h => by
    simp only [gzZeros]
    exact gzZeros_zero l (fun hm => h (List.mem_cons_of_mem _ hm))

theorem gzZeros_le : ∀ l : List Nat, l.Nodup → gzZeros l ≤ 1
  | [], _ => by simp [gzZeros]
  | 0 :: l, h => by
    simp only [gzZeros]
    have := gzZeros_zero l (List.nodup_cons.1 h).1
    omega
  | (j + 1) :: l, h => by
    simp only [gzZeros]
    exact gzZeros_le l (List.nodup_cons.1 h).2

theorem gzSum_cons (s : Tm) (σ : List Tm) : ∀ l : List Nat,
    (l.map (gzWt (s :: σ))).sum = gzZeros l * Tree.gcSz (gtTm s) + ((gzShift l).map (gzWt σ)).sum
  | [] => by simp [gzZeros, gzShift]
  | 0 :: l => by
    have ih := gzSum_cons s σ l
    have w : gzWt (s :: σ) 0 = Tree.gcSz (gtTm s) := by simp [gzWt]
    simp only [List.map_cons, List.sum_cons, gzZeros, gzShift, ih, w, Nat.add_mul, Nat.one_mul]
    omega
  | (j + 1) :: l => by
    have ih := gzSum_cons s σ l
    have w : gzWt (s :: σ) (j + 1) = gzWt σ j := by simp [gzWt]
    simp only [List.map_cons, List.sum_cons, gzZeros, gzShift, ih, w]
    omega

/-- Over distinct indices, what the variables become weighs at most `σ`. -/
theorem gzSum_le : ∀ (σ : List Tm) (l : List Nat), l.Nodup →
    (l.map (gzWt σ)).sum ≤ Tree.gcSz (gtTms σ)
  | [], l, _ => by
    have z : ∀ l : List Nat, (l.map (gzWt [])).sum = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons x l ih => simp [gzWt, ih]
    rw [z]
    exact Nat.zero_le _
  | s :: σ, l, h => by
    rw [gzSum_cons]
    have h1 := gzSum_le σ (gzShift l) (gzShift_nodup l h)
    have h2 : gzZeros l * Tree.gcSz (gtTm s) ≤ 1 * Tree.gcSz (gtTm s) :=
      Nat.mul_le_mul_right _ (gzZeros_le l h)
    simp only [gtTms, Tree.gcSz]
    omega

/-- **Substituting into a linear sort adds at most the substitution.** -/
theorem gzLinS_subst (σ : List Tm) (A : Srt) (h : gzLinS A = true) :
    Tree.gcSz (gtSrt (A.subst σ)) ≤ Tree.gcSz (gtSrt A) + Tree.gcSz (gtTms σ) := by
  have hn : (gzVarsL A.args).Nodup := by simpa [gzLinS] using h
  have h1 := gzSubstL_sz σ A.args
  have h2 := gzSum_le σ _ hn
  simp only [Srt.subst, gtSrt, Tree.gcSz]
  omega

/-! ## Sizes of judgements -/

/-- **The measure of a judgement**: its largest component, a telescope
counting as one; the declared context of `args` and `argsEq` is left out. -/
def gzW : Judgement → Nat
  | .tele Γ Δ => Tree.gcSz (gtCtx Γ) + Tree.gcSz (gtCtx Δ)
  | .sort Γ A => max (Tree.gcSz (gtCtx Γ)) (Tree.gcSz (gtSrt A))
  | .tm Γ t A => max (Tree.gcSz (gtCtx Γ)) (max (Tree.gcSz (gtTm t)) (Tree.gcSz (gtSrt A)))
  | .tmEq Γ t u A => max (Tree.gcSz (gtCtx Γ))
      (max (Tree.gcSz (gtTm t)) (max (Tree.gcSz (gtTm u)) (Tree.gcSz (gtSrt A))))
  | .sortEq Γ A B => max (Tree.gcSz (gtCtx Γ)) (max (Tree.gcSz (gtSrt A)) (Tree.gcSz (gtSrt B)))
  | .args Γ σ ts _ => max (Tree.gcSz (gtCtx Γ)) (max (Tree.gcSz (gtTms σ)) (Tree.gcSz (gtTms ts)))
  | .argsEq Γ σ ss ts _ => max (Tree.gcSz (gtCtx Γ))
      (max (Tree.gcSz (gtTms σ)) (max (Tree.gcSz (gtTms ss)) (Tree.gcSz (gtTms ts))))

/-- The declared context of an `args` or `argsEq` judgement (empty otherwise). -/
def gzDl : Judgement → Ctx
  | .args _ _ _ Δ => Δ
  | .argsEq _ _ _ _ Δ => Δ
  | _ => []

theorem gzCtx_nil : Tree.gcSz (gtCtx []) = 1 := rfl

theorem gzCtx_cons (A : Srt) (Δ : Ctx) :
    Tree.gcSz (gtCtx (A :: Δ)) = Tree.gcSz (gtSrt A) + Tree.gcSz (gtCtx Δ) + 1 := rfl

theorem gzCtx_app : ∀ Γ Δ : Ctx,
    Tree.gcSz (gtCtx (Γ ++ Δ)) + 1 = Tree.gcSz (gtCtx Γ) + Tree.gcSz (gtCtx Δ)
  | [], Δ => by rw [List.nil_append, gzCtx_nil]; omega
  | A :: Γ, Δ => by
    have ih := gzCtx_app Γ Δ
    rw [List.cons_append, gzCtx_cons, gzCtx_cons]
    omega

theorem gzTms_cons (t : Tm) (ts : List Tm) :
    Tree.gcSz (gtTms (t :: ts)) = Tree.gcSz (gtTm t) + Tree.gcSz (gtTms ts) + 1 := rfl

theorem gzTm_op (f : Nat) (σ : List Tm) :
    Tree.gcSz (gtTm (.op f σ)) = f + 1 + Tree.gcSz (gtTms σ) + 1 := by
  simp only [gtTm, Tree.gcSz, Tree.gcSz_num]

theorem gzSrt_mk (S : Nat) (σ : List Tm) :
    Tree.gcSz (gtSrt ⟨S, σ⟩) = S + 1 + Tree.gcSz (gtTms σ) + 1 := by
  simp only [gtSrt, Tree.gcSz, Tree.gcSz_num]

theorem gzSz_pos : ∀ t : Tree, 1 ≤ Tree.gcSz t
  | .leaf => by simp [Tree.gcSz]
  | .stem _ => by simp [Tree.gcSz]
  | .fork _ _ => by simp [Tree.gcSz]

/-- A judgement's code is at most four times its measure, plus its declared
context, plus 12. -/
theorem gzJ_sz (J : Judgement) :
    Tree.gcSz (gtJ J) ≤ 4 * gzW J + Tree.gcSz (gtCtx (gzDl J)) + 12 := by
  cases J <;> simp only [gtJ, gzW, gzDl, Tree.gcSz, Tree.gcSz_num] <;> omega

theorem gzW_le (J : Judgement) : gzW J ≤ Tree.gcSz (gtJ J) := by
  cases J <;> simp only [gtJ, gzW, Tree.gcSz, Tree.gcSz_num] <;> omega

theorem gzDl_le (J : Judgement) : Tree.gcSz (gtCtx (gzDl J)) ≤ Tree.gcSz (gtJ J) := by
  cases J <;> simp only [gtJ, gzDl, gzCtx_nil, Tree.gcSz, Tree.gcSz_num] <;> omega

/-- The data at a node is part of the code of the derivation. -/
theorem gzNode_sz (d : Deriv) : gcNodeSz d ≤ Tree.gcSz (gtDeriv d) := by
  cases d <;> simp only [gcNodeSz, gtDeriv, Tree.gcSz, Tree.gcSz_num] <;> omega

theorem gzSize_le (d : Deriv) : gxDerivSize d ≤ Tree.gcSz (gtDeriv d) := by
  induction d <;> simp only [gxDerivSize, gtDeriv, Tree.gcSz, Tree.gcSz_num] <;> omega

theorem gzMaxDecl_le : ∀ P : Pres, gcMaxDecl P ≤ Tree.gcSz (gtPres P)
  | [] => by simp [gcMaxDecl]
  | D :: P => by
    have ih := gzMaxDecl_le P
    simp only [gcMaxDecl, gtPres, List.map_cons, List.foldr_cons, Tree.encEnv, Tree.gcSz] at ih ⊢
    omega

theorem gzDecl_ctx {P : Pres} {k : Nat} {D : Decl} (h : P[k]? = some D) :
    Tree.gcSz (gtCtx (gzDeclCtx D)) ≤ gcMaxDecl P := by
  have := gcDecl_le h
  have : Tree.gcSz (gtCtx (gzDeclCtx D)) ≤ Tree.gcSz (gtDecl D) := by
    cases D <;> simp only [gzDeclCtx, gtDecl, Tree.gcSz] <;> omega
  omega

theorem gzLinP_get {P : Pres} {k : Nat} {D : Decl} (hP : gzLinP P = true) (h : P[k]? = some D) :
    gzLinC (gzDeclCtx D) = true := by
  simp only [gzLinP, List.all_eq_true] at hP
  exact hP D (List.mem_of_getElem? h)

theorem gzLinC_cons {A : Srt} {Δ : Ctx} (h : gzLinC (A :: Δ) = true) :
    gzLinS A = true ∧ gzLinC Δ = true := by
  simp only [gzLinC, List.all_cons, Bool.and_eq_true] at h
  exact h

/-! ## The goals along a derivation -/

/-- The bound on one node, for goals of measure at most `V`. -/
def gzL (K V : Nat) : Nat := 500 + 40 * (4 * V + 3 * K + 12)

/-- **The induction hypothesis**: on a goal of measure `w`, a derivation of
`n` nodes costs at most `n · gzL K V` whenever `w + n K ≤ V`. -/
def gzUBH (P : Pres) (X K : Nat) (d : Deriv) : Prop :=
  ∀ (J : Judgement) (V : Nat), gzW J + gxDerivSize d * K ≤ V →
    Tree.gcSz (gtCtx (gzDl J)) ≤ X → gzLinC (gzDl J) = true →
    Tree.gcSz (gtDeriv d) + X + 1 ≤ K → gcChkB P J d ≤ gxDerivSize d * gzL K V

theorem gzLoc_le {P : Pres} {X K V : Nat} {J : Judgement} {d : Deriv} (hX : gcMaxDecl P ≤ X)
    (hV : gzW J + gxDerivSize d * K ≤ V) (hD : Tree.gcSz (gtCtx (gzDl J)) ≤ X)
    (hK : Tree.gcSz (gtDeriv d) + X + 1 ≤ K) : gcLoc P J d ≤ gzL K V := by
  have h1 := gzJ_sz J
  have h2 := gzNode_sz d
  unfold gcLoc gzL
  omega

/-- A premise whose goal grows by at most `K` costs at most its share. -/
theorem gzKid {P : Pres} {X K : Nat} {c : Deriv} (ih : gzUBH P X K c) (J' : Judgement)
    {w n V : Nat} (hw : gzW J' ≤ w + K) (hV : w + n * K ≤ V) (hn : gxDerivSize c + 1 ≤ n)
    (hD : Tree.gcSz (gtCtx (gzDl J')) ≤ X) (hL : gzLinC (gzDl J') = true)
    (hK : Tree.gcSz (gtDeriv c) + X + 1 ≤ K) :
    gcChkB P J' c ≤ gxDerivSize c * gzL K V := by
  apply ih J' V _ hD hL hK
  have := Nat.mul_le_mul_right K hn
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- Close a step: unfold the node count and add up. -/
syntax "gz_fin" : tactic
macro_rules
  | `(tactic| gz_fin) => `(tactic| (simp only [gxDerivSize, Nat.add_mul, Nat.one_mul]; omega))

/-- Side conditions on the size of a premise. -/
syntax "gz_w" : tactic
macro_rules
  | `(tactic| gz_w) => `(tactic| (simp only [gzW, Judgement.ctx]; omega))

/-- Side conditions on the declared context and node count of a premise. -/
syntax "gz_n" : tactic
macro_rules
  | `(tactic| gz_n) => `(tactic| (simp only [gxDerivSize]; omega))

syntax "gz_d" : tactic
macro_rules
  | `(tactic| gz_d) => `(tactic| (simp only [gzDl, Judgement.ctx, gzCtx_nil]; omega))

/-- **Every goal grows by at most `K` per node**, so a derivation of `n`
nodes on a goal of measure `w` costs at most `n · gzL K (w + n K)`. -/
theorem gzChkB_ub (P : Pres) (X K : Nat) (hP : gzLinP P = true) (hX : gcMaxDecl P ≤ X)
    (hX1 : 1 ≤ X) (d : Deriv) : gzUBH P X K d := by
  induction d with
  | teleNil =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gcChkB]
    gz_fin
  | teleCons dA dΔ ihA ihΔ =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tele Γ Δ =>
      cases Δ with
      | nil => simp only [gcChkB]; gz_fin
      | cons A Δ =>
        have e1 := gzCtx_cons A Δ
        have e2 := gzCtx_app Γ [A]
        have e3 := gzCtx_cons A []
        have e4 := gzCtx_nil
        have h1 := gzKid ihA (.sort Γ A) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
        have h2 := gzKid ihΔ (.tele (Γ ++ [A]) Δ) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
        simp only [gcChkB]
        gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | sortSym dσ ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | sort Γ A =>
      obtain ⟨S, σ⟩ := A
      cases hS : P[S]? with
      | none => simp only [gcChkB, hS]; gz_fin
      | some D =>
        cases D with
        | sort Δ =>
          have hd := gzDecl_ctx hS
          have hl := gzLinP_get hP hS
          simp only [gzDeclCtx] at hd hl
          have es := gzSrt_mk S σ
          have h := gzKid ih (.args Γ σ σ Δ) (by gz_w) hV (by gz_n) (by simp only [gzDl]; omega)
            hl (by omega)
          simp only [gcChkB, hS]
          gz_fin
        | _ => simp only [gcChkB, hS]; gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | var dΓ ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tm Γ t A =>
      cases t with
      | var i =>
        have e4 := gzCtx_nil
        have h := gzKid ih (.ctx Γ) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
        simp only [gcChkB]
        gz_fin
      | op f σ => simp only [gcChkB]; gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | op dσ ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tm Γ t A =>
      cases t with
      | op f σ =>
        cases hf : P[f]? with
        | none => simp only [gcChkB, hf]; gz_fin
        | some D =>
          cases D with
          | op Δ B =>
            have hd := gzDecl_ctx hf
            have hl := gzLinP_get hP hf
            simp only [gzDeclCtx] at hd hl
            have es := gzTm_op f σ
            have h := gzKid ih (.args Γ σ σ Δ) (by gz_w) hV (by gz_n) (by simp only [gzDl]; omega)
              hl (by omega)
            simp only [gcChkB, hf]
            gz_fin
          | _ => simp only [gcChkB, hf]; gz_fin
      | var i => simp only [gcChkB]; gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | conv A dt dAB iht ihAB =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tm Γ t B =>
      have h1 := gzKid iht (.tm Γ t A) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      have h2 := gzKid ihAB (.sortEq Γ A B) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      simp only [gcChkB]
      gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | refl dt ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tmEq Γ t u A =>
      have h := gzKid ih (.tm Γ t A) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      simp only [gcChkB]
      gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | symm d ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tmEq Γ t u A =>
      have h := gzKid ih (.tmEq Γ u t A) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      simp only [gcChkB]
      gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | trans u d1 d2 ih1 ih2 =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tmEq Γ t v A =>
      have h1 := gzKid ih1 (.tmEq Γ t u A) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      have h2 := gzKid ih2 (.tmEq Γ u v A) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      simp only [gcChkB]
      gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | convEq A d dAB ih ihAB =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tmEq Γ t u B =>
      have h1 := gzKid ih (.tmEq Γ t u A) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      have h2 := gzKid ihAB (.sortEq Γ A B) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      simp only [gcChkB]
      gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | opCong d ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tmEq Γ t u A =>
      cases t with
      | op f σ =>
        cases u with
        | op g τ =>
          cases hf : P[f]? with
          | none => simp only [gcChkB, hf]; gz_fin
          | some D =>
            cases D with
            | op Δ B =>
              have hd := gzDecl_ctx hf
              have hl := gzLinP_get hP hf
              simp only [gzDeclCtx] at hd hl
              have es1 := gzTm_op f σ
              have es2 := gzTm_op g τ
              have h := gzKid ih (.argsEq Γ σ σ τ Δ) (by gz_w) hV (by gz_n)
                (by simp only [gzDl]; omega) hl (by omega)
              simp only [gcChkB, hf]
              gz_fin
            | _ => simp only [gcChkB, hf]; gz_fin
        | var j => simp only [gcChkB]; gz_fin
      | var i => cases u <;> (simp only [gcChkB]; gz_fin)
    | _ => simp only [gcChkB]; gz_fin
  | ax k σ dσ ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | tmEq Γ t u A =>
      cases hk : P[k]? with
      | none => simp only [gcChkB, hk]; gz_fin
      | some D =>
        cases D with
        | ax Δ l r B =>
          have hd := gzDecl_ctx hk
          have hl := gzLinP_get hP hk
          simp only [gzDeclCtx] at hd hl
          have h := gzKid ih (.args Γ σ σ Δ) (by gz_w) hV (by gz_n) (by simp only [gzDl]; omega)
            hl (by omega)
          simp only [gcChkB, hk]
          gz_fin
        | _ => simp only [gcChkB, hk]; gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | sortRefl d ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | sortEq Γ A B =>
      have h := gzKid ih (.sort Γ A) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      simp only [gcChkB]
      gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | sortSymm d ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | sortEq Γ A B =>
      have h := gzKid ih (.sortEq Γ B A) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      simp only [gcChkB]
      gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | sortTrans B d1 d2 ih1 ih2 =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | sortEq Γ A C =>
      have h1 := gzKid ih1 (.sortEq Γ A B) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      have h2 := gzKid ih2 (.sortEq Γ B C) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      simp only [gcChkB]
      gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | sortCong d ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | sortEq Γ A B =>
      obtain ⟨S, σ⟩ := A
      obtain ⟨S', τ⟩ := B
      cases hS : P[S]? with
      | none => simp only [gcChkB, hS]; gz_fin
      | some D =>
        cases D with
        | sort Δ =>
          have hd := gzDecl_ctx hS
          have hl := gzLinP_get hP hS
          simp only [gzDeclCtx] at hd hl
          have es1 := gzSrt_mk S σ
          have es2 := gzSrt_mk S' τ
          have h := gzKid ih (.argsEq Γ σ σ τ Δ) (by gz_w) hV (by gz_n)
            (by simp only [gzDl]; omega) hl (by omega)
          simp only [gcChkB, hS]
          gz_fin
        | _ => simp only [gcChkB, hS]; gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | sortAx k σ dσ ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | sortEq Γ A B =>
      cases hk : P[k]? with
      | none => simp only [gcChkB, hk]; gz_fin
      | some D =>
        cases D with
        | sortAx Δ A' B' =>
          have hd := gzDecl_ctx hk
          have hl := gzLinP_get hP hk
          simp only [gzDeclCtx] at hd hl
          have h := gzKid ih (.args Γ σ σ Δ) (by gz_w) hV (by gz_n) (by simp only [gzDl]; omega)
            hl (by omega)
          simp only [gcChkB, hk]
          gz_fin
        | _ => simp only [gcChkB, hk]; gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | argsNil dΓ ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | args Γ σ ts Δ =>
      have e4 := gzCtx_nil
      have h := gzKid ih (.ctx Γ) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      cases ts <;> cases Δ <;> (simp only [gcChkB]; gz_fin)
    | _ => simp only [gcChkB]; gz_fin
  | argsCons d ds ih1 ih2 =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | args Γ σ ts Δ =>
      cases ts with
      | nil => simp only [gcChkB]; gz_fin
      | cons t ts =>
        cases Δ with
        | nil => simp only [gcChkB]; gz_fin
        | cons A Δ =>
          simp only [gzDl] at hD hL
          obtain ⟨hlA, hlΔ⟩ := gzLinC_cons hL
          have e1 := gzCtx_cons A Δ
          have e2 := gzTms_cons t ts
          have hs := gzLinS_subst σ A hlA
          have h1 := gzKid ih1 (.tm Γ t (A.subst σ)) (by gz_w) hV (by gz_n) (by gz_d) rfl
            (by omega)
          have h2 := gzKid ih2 (.args Γ σ ts Δ) (by gz_w) hV (by gz_n)
            (by simp only [gzDl]; omega) hlΔ (by omega)
          simp only [gcChkB]
          gz_fin
    | _ => simp only [gcChkB]; gz_fin
  | argsEqNil dΓ ih =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | argsEq Γ σ ss ts Δ =>
      have e4 := gzCtx_nil
      have h := gzKid ih (.ctx Γ) (by gz_w) hV (by gz_n) (by gz_d) rfl (by omega)
      cases ss <;> cases ts <;> cases Δ <;> (simp only [gcChkB]; gz_fin)
    | _ => simp only [gcChkB]; gz_fin
  | argsEqCons d ds ih1 ih2 =>
    intro J V hV hD hL hK
    have hloc := gzLoc_le hX hV hD hK
    simp only [gtDeriv, Tree.gcSz, Tree.gcSz_num] at hK
    cases J with
    | argsEq Γ σ ss ts Δ =>
      cases ss with
      | nil => cases ts <;> cases Δ <;> (simp only [gcChkB]; gz_fin)
      | cons s ss =>
        cases ts with
        | nil => cases Δ <;> (simp only [gcChkB]; gz_fin)
        | cons t ts =>
          cases Δ with
          | nil => simp only [gcChkB]; gz_fin
          | cons A Δ =>
            simp only [gzDl] at hD hL
            obtain ⟨hlA, hlΔ⟩ := gzLinC_cons hL
            have e1 := gzCtx_cons A Δ
            have e2 := gzTms_cons s ss
            have e3 := gzTms_cons t ts
            have hs := gzLinS_subst σ A hlA
            have h1 := gzKid ih1 (.tmEq Γ s t (A.subst σ)) (by gz_w) hV (by gz_n) (by gz_d) rfl
              (by omega)
            have h2 := gzKid ih2 (.argsEq Γ σ ss ts Δ) (by gz_w) hV (by gz_n)
              (by simp only [gzDl]; omega) hlΔ (by omega)
            simp only [gcChkB]
            gz_fin
    | _ => simp only [gcChkB]; gz_fin

/-! ## In the size of the input -/

/-- **For a linear presentation, `gcChkB` is cubic in the size `N` of the
input tree**, for judgements whose argument data is linear too (`gzLinC`,
automatic unless `J` is an `args` or `argsEq` judgement). -/
theorem gzChkB_poly (P : Pres) (J : Judgement) (d : Deriv) (hP : gzLinP P = true)
    (hJ : gzLinC (gzDl J) = true) :
    gcChkB P J d ≤ Tree.gcSz (gtEnc P J d) *
      (980 + 280 * Tree.gcSz (gtEnc P J d) +
        160 * (Tree.gcSz (gtEnc P J d) * Tree.gcSz (gtEnc P J d))) := by
  have hX := gzMaxDecl_le P
  have hX1 := gzSz_pos (gtPres P)
  have hD := gzDl_le J
  have hUB := gzChkB_ub P (Tree.gcSz (gtPres P) + Tree.gcSz (gtJ J))
    (Tree.gcSz (gtDeriv d) + (Tree.gcSz (gtPres P) + Tree.gcSz (gtJ J)) + 1) hP (by omega)
    (by omega) d J _ (Nat.le_refl _) (by omega) hJ (Nat.le_refl _)
  have hN : Tree.gcSz (gtEnc P J d) =
      Tree.gcSz (gtPres P) + (Tree.gcSz (gtJ J) + Tree.gcSz (gtDeriv d) + 1) + 1 := by
    simp only [gtEnc, Tree.gcSz]
  have hn := gzSize_le d
  have hw := gzW_le J
  have h1 : gxDerivSize d * (Tree.gcSz (gtDeriv d) + (Tree.gcSz (gtPres P) + Tree.gcSz (gtJ J)) + 1)
      ≤ Tree.gcSz (gtEnc P J d) * Tree.gcSz (gtEnc P J d) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : gzL (Tree.gcSz (gtDeriv d) + (Tree.gcSz (gtPres P) + Tree.gcSz (gtJ J)) + 1)
      (gzW J + gxDerivSize d *
        (Tree.gcSz (gtDeriv d) + (Tree.gcSz (gtPres P) + Tree.gcSz (gtJ J)) + 1)) ≤
      980 + 280 * Tree.gcSz (gtEnc P J d) +
        160 * (Tree.gcSz (gtEnc P J d) * Tree.gcSz (gtEnc P J d)) := by
    unfold gzL
    omega
  exact Nat.le_trans hUB (Nat.mul_le_mul (by omega) h2)

/-- **The checker tree is cubic in the size of its input**, for linear
presentations and judgements whose argument data is linear (`gzLinC`): on the code of `(P, J, d)`, of size `N`, it answers within
`437 (N (980 + 280 N + 160 N²) + 100) + 18` steps. -/
theorem gzCheckT_poly (P : Pres) (J : Judgement) (d : Deriv) (hP : gzLinP P = true)
    (hJ : gzLinC (gzDl J) = true) :
    ∃ m, Tree.EvalC gxCheckT (gtEnc P J d) (gtBool (check P J d)) m ∧
      m ≤ 437 * (Tree.gcSz (gtEnc P J d) *
        (980 + 280 * Tree.gcSz (gtEnc P J d) +
          160 * (Tree.gcSz (gtEnc P J d) * Tree.gcSz (gtEnc P J d))) + 100) + 18 := by
  obtain ⟨m, hm, hle⟩ := gcCheckT_upper P J d
  have := gzChkB_poly P J d hP hJ
  exact ⟨m, hm, by omega⟩

/-! ## Which presentations are linear -/

/-- Monoids are linear. -/
theorem gzLin_mon : gzLinP Mon.pres = true := by decide +kernel

/-- Categories are linear. -/
theorem gzLin_cat : gzLinP Cat.pres = true := by decide +kernel

/-- The CwF fragment is not: the context of `⟨σ, t⟩` has `Tm Γ (A[σ])`. -/
theorem gzLin_cwf : gzLinP CwF.pres = false := by decide +kernel

end Gat
end TreeCalculus

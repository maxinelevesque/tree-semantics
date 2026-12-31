/-
# Lowering grades to trees: grade 1 compiles to routing only

`Tree.Usage` proves that grades bound reads in a language with real closures;
`Tree.Essential` counts the copies of the tree substrate that duplicate data.
This module joins them through a compiler from the graded language to tree
expressions: λ goes to the affine bracket abstraction `Expr.lamA`.

* `Expr.rename`, `Expr.ev_rename`   renaming variables, and evaluation under it
* `Expr.absA`, `Expr.absA_ev`       the abstraction macro for `lamA`
* `tr`                              the compiler from `Usage.Tm` to `Expr Nat`
* `Sim`, `tr_sim`                   **the compiler is correct**: whatever a source program
                                    computes on its heap, the compiled expression computes
                                    on trees, with corresponding values
* `UTyped.occ_le`                   the grade of a variable bounds its occurrences
* `lam_routes_only`, `graded_closure`   **a λ whose binder has grade at most 1 compiles to a
                                    closure that adds no essential copy**: it makes exactly
                                    the essential copies of its body
* `twoUses_copies`                  a body that uses its variable twice makes one

The theorem is per closure, as `Expr.lamA_ecopies` is. Copies of a closure
made elsewhere, for instance because a variable of grade ω holds it, are made
at that variable's binder; `Usage.inputs_bounded` is what rules them out for
an input of grade 1.
-/
import TreeCalculus.Essential

namespace TreeCalculus
namespace Tree
open Expr

namespace Expr
variable {V W : Type}

/-- Rename the variables of an expression. -/
def rename (f : V → W) : Expr V → Expr W
  | var x => var (f x)
  | const t => const t
  | app p q => app (rename f p) (rename f q)

theorem ev_rename {f : V → W} {σ : W → Tree} :
    ∀ {e : Expr V} {r : Tree}, Ev σ (rename f e) r ↔ Ev (fun x => σ (f x)) e r
  | var x, r => by
    constructor
    · intro h; cases h; exact .var x
    · intro h; cases h; exact .var (f x)
  | const t, r => by
    constructor
    · intro h; cases h; exact .const t
    · intro h; cases h; exact .const t
  | app p q, r => by
    constructor
    · intro h
      cases h with
      | app h1 h2 h3 => exact .app (ev_rename.mp h1) (ev_rename.mp h2) h3
    · intro h
      cases h with
      | app h1 h2 h3 => exact .app (ev_rename.mpr h1) (ev_rename.mpr h2) h3

/-- The abstraction macro whose value is `lamA`. -/
def absA : Expr (Option V) → Expr V
  | var none => const (fork (fork leaf leaf) leaf)
  | var (some x) => app (const (stem leaf)) (var x)
  | const a => const (fork leaf a)
  | app p q => app (app (const leaf) (app (const leaf) (absA p))) (absA q)

theorem absA_ev (ρ : V → Tree) : ∀ e : Expr (Option V), Ev ρ (absA e) (lamA ρ e)
  | var none => .const _
  | var (some x) => .app (.const _) (.var x) (Eval.stem _ _)
  | const _ => .const _
  | app p q =>
    .app (.app (.const _) (.app (.const _) (absA_ev ρ p) (Eval.leaf _)) (Eval.leaf _))
      (absA_ev ρ q) (Eval.stem _ _)

/-- Uses of variables picked out by `P`. -/
def vcount (P : V → Bool) : Expr V → Nat
  | var x => if P x then 1 else 0
  | const _ => 0
  | app p q => vcount P p + vcount P q

/-- Lift a test on variables under a binder; the bound variable fails it. -/
def liftP (P : V → Bool) : Option V → Bool
  | none => false
  | some x => P x

theorem vcount_rename (P : W → Bool) (f : V → W) :
    ∀ e : Expr V, vcount P (rename f e) = vcount (fun x => P (f x)) e
  | var _ => rfl
  | const _ => rfl
  | app p q => by simp only [rename, vcount, vcount_rename P f p, vcount_rename P f q]

theorem vcount_absA (P : V → Bool) : ∀ e : Expr (Option V), vcount P (absA e) = vcount (liftP P) e
  | var none => rfl
  | var (some x) => by cases h : P x <;> simp [absA, vcount, liftP, h]
  | const _ => rfl
  | app p q => by simp [absA, vcount, vcount_absA P p, vcount_absA P q]

theorem occ_eq_vcount : ∀ e : Expr (Option V), occ e = vcount (fun x => x.isNone) e
  | var none => rfl
  | var (some _) => rfl
  | const _ => rfl
  | app p q => by simp only [occ, vcount, occ_eq_vcount p, occ_eq_vcount q]

end Expr

namespace Usage
open Gr

/-! ## The compiler -/

/-- The de Bruijn index `0` becomes the bound variable. -/
def shift : Nat → Option Nat
  | 0 => none
  | i + 1 => some i

/-- Compile a graded term to a tree expression; λ goes to `lamA`. -/
def tr : Tm → Expr Nat
  | .var i => .var i
  | .const t => .const t
  | .app e1 e2 => .app (tr e1) (tr e2)
  | .lam b => absA (rename shift (tr b))

/-- The body of a compiled λ. -/
def body (b : Tm) : Expr (Option Nat) := rename shift (tr b)

/-! ## The compiler is correct -/

/-- A heap value and a tree that correspond: a tree is itself; a closure is
the compiled closure over trees that correspond to its captured locations. -/
inductive Sim (H : List Val) : Val → Tree → Prop where
  | tree (t : Tree) : Sim H (.tree t) t
  | clo {env : List Nat} {b : Tm} {ρ : Nat → Tree} :
      (∀ i ℓ : Nat, env[i]? = some ℓ → ℓ < H.length) →
      (∀ (i ℓ : Nat) (v : Val), env[i]? = some ℓ → H[ℓ]? = some v → Sim H v (ρ i)) →
      Sim H (.clo env b) (lamA ρ (body b))

/-- An environment of locations and an environment of trees correspond. -/
def EnvSim (H : List Val) (env : List Nat) (ρ : Nat → Tree) : Prop :=
  (∀ i ℓ : Nat, env[i]? = some ℓ → ℓ < H.length) ∧
    ∀ (i ℓ : Nat) (v : Val), env[i]? = some ℓ → H[ℓ]? = some v → Sim H v (ρ i)

theorem Ext.get_old {H H' : List Val} (hx : Ext H H') {ℓ : Nat} (hl : ℓ < H.length) :
    H'[ℓ]? = H[ℓ]? := by
  obtain ⟨T, rfl⟩ := hx
  exact List.getElem?_append_left hl

theorem Sim.ext {H H' : List Val} (hx : Ext H H') {v : Val} {t : Tree} (h : Sim H v t) :
    Sim H' v t := by
  induction h with
  | tree t => exact .tree t
  | clo hb _ ih =>
    refine .clo (fun i ℓ hi => Nat.lt_of_lt_of_le (hb i ℓ hi) hx.length_le) ?_
    intro i ℓ v hi hv
    rw [hx.get_old (hb i ℓ hi)] at hv
    exact ih i ℓ v hi hv

theorem EnvSim.ext {H H' : List Val} {env : List Nat} {ρ : Nat → Tree} (hx : Ext H H')
    (h : EnvSim H env ρ) : EnvSim H' env ρ := by
  refine ⟨fun i ℓ hi => Nat.lt_of_lt_of_le (h.1 i ℓ hi) hx.length_le, ?_⟩
  intro i ℓ v hi hv
  rw [hx.get_old (h.1 i ℓ hi)] at hv
  exact (h.2 i ℓ v hi hv).ext hx

/-- Extend a tree environment at index `0`. -/
def cons (t : Tree) (ρ : Nat → Tree) : Nat → Tree
  | 0 => t
  | i + 1 => ρ i

/-- **The compiler is correct.** -/
theorem tr_sim {H env e v H' L} (hev : Ev H env e v H' L) :
    ∀ {ρ : Nat → Tree}, EnvSim H env ρ → ∃ t, Expr.Ev ρ (tr e) t ∧ Sim H' v t := by
  induction hev with
  | var hi hv =>
    intro ρ hρ
    exact ⟨_, .var _, hρ.2 _ _ _ hi hv⟩
  | const H env t =>
    intro ρ _
    exact ⟨t, .const t, .tree t⟩
  | lam H env b =>
    intro ρ hρ
    exact ⟨_, absA_ev ρ _, .clo hρ.1 hρ.2⟩
  | @app H env e1 e2 env' b a r H1 H2 H3 L1 L2 L3 he1 he2 he3 ih1 ih2 ih3 =>
    intro ρ hρ
    obtain ⟨t1, ht1, hs1⟩ := ih1 hρ
    obtain ⟨t2, ht2, hs2⟩ := ih2 (hρ.ext he1.ext)
    cases hs1 with
    | @clo _ _ ρ' hb' hs' =>
      have hx2 : Ext H1 (H2 ++ [a]) := he2.ext.trans ⟨[a], rfl⟩
      have hρ'' : EnvSim (H2 ++ [a]) (H2.length :: env') (cons t2 ρ') := by
        refine ⟨fun i ℓ hi => ?_, fun i ℓ v hi hv => ?_⟩
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            simp
          | succ i =>
            simp only [List.getElem?_cons_succ] at hi
            exact Nat.lt_of_lt_of_le (hb' i ℓ hi) hx2.length_le
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            simp at hv
            subst hv
            exact hs2.ext ⟨[_], rfl⟩
          | succ i =>
            simp only [List.getElem?_cons_succ] at hi
            rw [hx2.get_old (hb' i ℓ hi)] at hv
            exact (hs' i ℓ v hi hv).ext hx2
      obtain ⟨t3, ht3, hs3⟩ := ih3 hρ''
      have hb : Expr.Ev (ext ρ' t2) (body b) t3 := by
        refine ev_rename.mpr ?_
        have e : (fun x => ext ρ' t2 (shift x)) = cons t2 ρ' := by
          funext x; cases x <;> rfl
        rw [e]
        exact ht3
      exact ⟨t3, .app ht1 ht2 (lamA_spec hb), hs3⟩
  | tapp he1 he2 hf ih1 ih2 =>
    intro ρ hρ
    obtain ⟨t1, ht1, hs1⟩ := ih1 hρ
    obtain ⟨t2, ht2, hs2⟩ := ih2 (hρ.ext he1.ext)
    cases hs1
    cases hs2
    exact ⟨_, .app ht1 ht2 hf, .tree _⟩

/-! ## Grades bound occurrences -/

/-- Occurrences of the de Bruijn variables picked out by `P`, shifting under λ. -/
def tcnt (P : Nat → Bool) : Tm → Nat
  | .var i => if P i then 1 else 0
  | .const _ => 0
  | .app e1 e2 => tcnt P e1 + tcnt P e2
  | .lam b => tcnt (fun j => liftP P (shift j)) b

theorem tcnt_congr {P Q : Nat → Bool} (h : ∀ j, P j = Q j) : ∀ e : Tm, tcnt P e = tcnt Q e
  | .var i => by simp [tcnt, h i]
  | .const _ => rfl
  | .app e1 e2 => by simp only [tcnt, tcnt_congr h e1, tcnt_congr h e2]
  | .lam b => by
    simp only [tcnt]
    exact tcnt_congr (fun j => by cases j <;> simp [shift, liftP, h]) b

theorem vcount_tr : ∀ (P : Nat → Bool) (e : Tm), vcount P (tr e) = tcnt P e
  | P, .var _ => rfl
  | P, .const _ => rfl
  | P, .app e1 e2 => by simp only [tr, vcount, tcnt, vcount_tr P e1, vcount_tr P e2]
  | P, .lam b => by
    simp only [tr, tcnt, vcount_absA, vcount_rename]
    exact vcount_tr _ b

theorem le_atLeastOne_mul (q x : Gr) : x ≤ q.atLeastOne * x := by
  cases q <;> cases x <;> decide

/-- **The grade of a variable bounds its occurrences**, counting an occurrence
inside a λ once. -/
theorem UTyped.occ_le {Γ : List UTy} {e : Tm} {A : UTy} {U : Nat → Gr} (h : UTyped Γ e A U) :
    ∀ i, ofCount (tcnt (fun j => j == i) e) ≤ U i := by
  induction h with
  | @var Γ j A _ =>
    intro i
    by_cases hj : j = i
    · subst hj; simp [tcnt, ofCount]; exact le_refl _
    · simp only [tcnt, beq_iff_eq, hj, ite_false, ofCount]
      exact zero_le _
  | const => intro i; exact zero_le _
  | lam _ _ ih =>
    intro i
    simp only [tcnt]
    rw [tcnt_congr (Q := fun j => j == i + 1) (fun j => by cases j <;> simp [shift, liftP])]
    exact ih (i + 1)
  | app _ _ ih1 ih2 =>
    intro i
    simp only [tcnt, ofCount_add]
    exact add_le_add (ih1 i) (le_trans (ih2 i) (le_atLeastOne_mul _ _))
  | tapp _ _ ih1 ih2 =>
    intro i
    simp only [tcnt, ofCount_add]
    exact add_le_add (ih1 i) (ih2 i)
  | sub _ hU ih => intro i; exact le_trans (ih i) (hU i)

/-- Inverting the λ rule through subsumption. -/
theorem UTyped.lam_inv {Γ : List UTy} {b : Tm} {T : UTy} {U : Nat → Gr}
    (h : UTyped Γ (.lam b) T U) :
    ∀ {q A B}, T = .arr q A B → ∃ U', UTyped (A :: Γ) b B U' ∧ U' 0 ≤ q := by
  generalize he : Tm.lam b = e at h
  induction h with
  | lam hb hq =>
    intro q A B hT
    cases he
    cases hT
    exact ⟨_, hb, hq⟩
  | sub _ _ ih => exact ih he
  | var => cases he
  | const => cases he
  | app => cases he
  | tapp => cases he

/-! ## Grade 1 compiles to routing only -/

theorem occ_body (b : Tm) : occ (body b) = tcnt (fun j => j == 0) b := by
  rw [occ_eq_vcount, body, vcount_rename, vcount_tr]
  exact tcnt_congr (fun j => by cases j <;> rfl) b

/-- **A λ whose binder has grade at most 1 compiles to a body with no
application node that uses the variable on both sides.** -/
theorem lam_routes_only {Γ : List UTy} {b : Tm} {q : Gr} {A B : UTy} {U : Nat → Gr}
    (h : UTyped Γ (.lam b) (.arr q A B) U) (hq : q ≤ one) : ecopies (body b) = 0 := by
  obtain ⟨U', hb, hU'⟩ := h.lam_inv rfl
  have h0 := le_trans (hb.occ_le 0) (le_trans hU' hq)
  apply ecopies_affine
  rw [occ_body]
  exact ofCount_le_one h0

/-- **So its compiled closure adds no essential copy**: calling it makes
exactly the essential copies its body makes (the count is determined,
`EvalE.det`), whatever environment it was built in and whatever it is applied
to. -/
theorem graded_closure {Γ : List UTy} {b : Tm} {q : Gr} {A B : UTy} {U : Nat → Gr}
    (h : UTyped Γ (.lam b) (.arr q A B) U) (hq : q ≤ one) {ρ : Nat → Tree} {v r : Tree}
    {n : Nat} (hb : EvE (ext ρ v) (body b) r n) : EvalE (lamA ρ (body b)) v r n :=
  lamA_ecopies_zero (lam_routes_only h hq) hb

/-- A body that uses its variable on both sides of an application, `△ x x`,
makes an essential copy. -/
theorem twoUses_copies :
    ecopies (body (.app (.app (.const leaf) (.var 0)) (.var 0))) = 1 := by
  decide

end Usage
end Tree
end TreeCalculus

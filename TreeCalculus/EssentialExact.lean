/-
# When the compiler's essential-copy count is exact

`Tree.Expr.lamA_ecopies` bounds the essential copies `m` of a compiled closure
`lamA ρ e` by `n ≤ m ≤ n + ecopies e`, where `n` counts the body's own
essential copies and `ecopies e` the application nodes of `e` that use the
bound variable on both sides. The upper bound can be strict
(`Tree.Expr.lamA_ecopies_strict`). This module says exactly where the gap
comes from and gives checkable conditions that close it.

First, the count is exact for a semantic reason: the closure charges an
application node `p q` exactly when neither compiled side `lamA ρ p`,
`lamA ρ q` ignores its argument (`lamA_ecopies_exact`), so `m = n + ecopies e`
exactly when every node using the variable on both sides has two
non-ignoring sides (`lamA_count_eq_iff`).

Second, ignoring is a property of compiled trees, but it can be refuted at
the source. If a sub-expression `p` evaluates at the current argument and is
not *constant in the variable* (`ConstIn`: one value for every argument),
then `lamA ρ p` does not ignore its argument (`not_ignores_of_not_constIn`).
So a closure makes exactly `n + ecopies e` essential copies when both sides of
each such node compute a non-constant function of the variable
(`lamA_ecopies_nonconst`).

Third, a syntactic class of such sub-expressions: `Rigid` expressions, the
bound variable in head position applied to any arguments (`HeadSpine`), and
anything an injective constant or the tree constructors `△ ·`, `△ · ·` build
from a rigid expression. A rigid expression is never constant in the variable
(`Rigid.not_constIn`): on the arguments `K^k △` and `K^k (△ △)` the head spine
gives two different results if both runs terminate, and otherwise it is not
total, so not constant; injective contexts preserve this. The criterion that
excludes ignoring (`not_ignores_of_not_constIn`) needs the expression to
evaluate at some argument. Hence
`lamA_ecopies_rigid`: when both sides of every node that uses the variable on
both sides are rigid, the count is exactly `n + ecopies e`; and in general
every node whose two sides are rigid is charged (`lamA_ecopies_ge_rigid`), a
lower bound that sits between `n` and the exact count.

* `lamA_eval_conv`               running a compiled closure runs its body
* `ecount`, `AllBoth`            nodes using the variable on both sides whose two sides
                                 satisfy a predicate; all such nodes do
* `ecount_le_ecopies`, `ecount_eq_ecopies_iff`   `ecount P e ≤ ecopies e`, with equality
                                 iff `AllBoth P e`
* `lamA_ecopies_exact`           **exact formula: the closure makes `n` plus the number of
                                 nodes with two non-ignoring compiled sides**
* `lamA_count_eq_iff`            **the count is `n + ecopies e` iff no compiled side of a
                                 both-sides node ignores its argument**
* `lamA_ecopies_ge`, `lamA_ecopies_eq_of`   lower bound and exactness from any predicate
                                 that refutes ignoring on sub-expressions evaluated at `v`
* `ConstIn`, `not_ignores_of_not_constIn`   a sub-expression that evaluates and is not
                                 constant in the variable compiles to a non-ignoring tree
* `lamA_ecopies_nonconst`        **exactness when both sides of each both-sides node are
                                 non-constant in the variable**
* `HeadSpine`, `Rigid`, `Rigid.not_constIn`   head-variable spines and injective contexts
                                 of them are never constant in the variable
* `InjFn`, `injFn_leaf`, `injFn_stem`, `injFn_id`   injective constants: `△`, `△ u`, and
                                 the triage identity (a variable scrutinized by triage)
* `lamA_ecopies_rigid`, `lamA_ecopies_ge_rigid`   **exactness for rigid both-sides nodes,
                                 and a lower bound counting the rigid ones**
* `iterApp_exact`, `iterApp_exact_leaf`, `selfApp_rigid`, `ecopies_selfApp`   infinite
                                 families where the count is exact and positive
* `pair_exact`                   kernel-checked example: `λx. △ x x` makes exactly one
                                 essential copy
* `occ_pos_not_sufficient`, `RoutingShare.p_not_rigid`, `RoutingShare.e_not_allBoth`
                                 using the variable (`occ > 0`) does not prevent ignoring,
                                 and the strict example of `lamA_ecopies_strict` is not rigid

Not proved: a decision procedure for the exact count. `Ignores` and `ConstIn`
quantify over all arguments, and I give no algorithm for either; `Rigid` is a
sufficient condition, not a characterization, and its clause `inj` carries a
semantic side condition `InjFn` on the constant (discharged here for `△`,
`△ u` and the triage identity). `ConstIn` refutes ignoring only through the
value: a side whose value is constant in the variable but whose cost is not
also fails to ignore its argument, and the `ConstIn` criterion does not see
it; I exhibit no such side. Nor do I connect `Rigid` to the interval types of
`TreeCalculus.Relevance` or the judgements of `TreeCalculus.Judgement`; the
only connection is negative and informal: `occ_pos_not_sufficient` shows that
a positive count of uses of the variable in an `Expr`, the analogue of what a
usage lower bound `lo ≥ 1` certifies, does not prevent ignoring.
-/
import TreeCalculus.Essential

namespace TreeCalculus
namespace Tree
open Expr

namespace Expr
variable {V : Type}

/-! ## Running a compiled closure runs its body -/

/-- **Inversion**: if the compiled closure returns `r` on `v`, the body
evaluates to `r` with the variable bound to `v`. -/
theorem lamA_eval_conv {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree},
    Eval (lamA ρ e) v r → Ev (ext ρ v) e r
  | var none, v, r, h => by
    have e := Eval.det h (id_evalE v).eval
    subst e
    exact .var none
  | var (some x), v, r, h => by
    have h' : Eval (fork leaf (ρ x)) v r := h
    cases h'
    exact .var (some x)
  | const a, v, r, h => by
    have h' : Eval (fork leaf a) v r := h
    cases h'
    exact .const a
  | app p q, v, r, h => by
    have h' : Eval (fork (stem (lamA ρ p)) (lamA ρ q)) v r := h
    cases h' with
    | s h1 h2 h3 => exact .app (lamA_eval_conv h1) (lamA_eval_conv h2) h3

theorem EvE.ev {ρ : V → Tree} {e : Expr V} {r : Tree} {n : Nat} (h : EvE ρ e r n) :
    Ev ρ e r := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ h3 ih1 ih2 => exact .app ih1 ih2 h3.eval

/-! ## Counting nodes that satisfy a predicate on both sides -/

open Classical in
/-- Application nodes `p q` that use the bound variable on both sides and
whose two sides both satisfy `P`. -/
noncomputable def ecount (P : Expr (Option V) → Prop) : Expr (Option V) → Nat
  | var _ => 0
  | const _ => 0
  | app p q => ecount P p + ecount P q + (if 0 < occ p ∧ 0 < occ q ∧ P p ∧ P q then 1 else 0)

/-- Every application node that uses the bound variable on both sides has two
sides satisfying `P`. -/
def AllBoth (P : Expr (Option V) → Prop) : Expr (Option V) → Prop
  | var _ => True
  | const _ => True
  | app p q => AllBoth P p ∧ AllBoth P q ∧ (0 < occ p → 0 < occ q → P p ∧ P q)

theorem ecount_le_ecopies (P : Expr (Option V) → Prop) :
    ∀ e : Expr (Option V), ecount P e ≤ ecopies e
  | var _ => by simp [ecount, ecopies]
  | const _ => by simp [ecount, ecopies]
  | app p q => by
    have hp := ecount_le_ecopies P p
    have hq := ecount_le_ecopies P q
    simp only [ecount, ecopies]
    split <;> split <;> rename_i h1 h2
    · omega
    · exact absurd ⟨h1.1, h1.2.1⟩ h2
    · omega
    · omega

/-- `ecount P e` reaches `ecopies e` exactly when all both-sides nodes
satisfy `P` on both sides. -/
theorem ecount_eq_ecopies_iff (P : Expr (Option V) → Prop) :
    ∀ e : Expr (Option V), ecount P e = ecopies e ↔ AllBoth P e
  | var _ => by simp [ecount, ecopies, AllBoth]
  | const _ => by simp [ecount, ecopies, AllBoth]
  | app p q => by
    have hp := ecount_eq_ecopies_iff P p
    have hq := ecount_eq_ecopies_iff P q
    have lp := ecount_le_ecopies P p
    have lq := ecount_le_ecopies P q
    simp only [ecount, ecopies, AllBoth]
    by_cases hb : 0 < occ p ∧ 0 < occ q
    · rw [ite_eq_left hb]
      by_cases hc : 0 < occ p ∧ 0 < occ q ∧ P p ∧ P q
      · rw [ite_eq_left hc]
        constructor
        · intro h
          exact ⟨hp.1 (by omega), hq.1 (by omega), fun _ _ => ⟨hc.2.2.1, hc.2.2.2⟩⟩
        · rintro ⟨ap, aq, _⟩
          rw [hp.2 ap, hq.2 aq]
      · rw [ite_eq_right hc]
        constructor
        · intro h; omega
        · rintro ⟨_, _, hn⟩
          exact absurd ⟨hb.1, hb.2, hn hb.1 hb.2⟩ hc
    · have hc : ¬ (0 < occ p ∧ 0 < occ q ∧ P p ∧ P q) := fun hc => hb ⟨hc.1, hc.2.1⟩
      rw [ite_eq_right hb, ite_eq_right hc]
      constructor
      · intro h
        exact ⟨hp.1 (by omega), hq.1 (by omega), fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
      · rintro ⟨ap, aq, _⟩
        rw [hp.2 ap, hq.2 aq]

/-! ## The exact count -/

theorem EvalE.cast' {a b r : Tree} {k k' : Nat} (h : EvalE a b r k) (e : k = k') :
    EvalE a b r k' :=
  e ▸ h


/-- **The exact count of a compiled closure.** If the body makes `n`
essential copies with the variable bound to `v`, the closure on `v` makes
`n` plus the number of application nodes that use the variable on both sides
and whose two compiled sides both do not ignore their argument. -/
theorem lamA_ecopies_exact {ρ : V → Tree} {e : Expr (Option V)} {v r : Tree} {n : Nat}
    (h : EvE (ext ρ v) e r n) :
      EvalE (lamA ρ e) v r (n + ecount (fun p => ¬ Ignores (lamA ρ p)) e) := by
  induction e generalizing r n with
  | var x =>
    cases x with
    | none => cases h; exact id_evalE v
    | some x => cases h; exact .k _ _
  | const a =>
    cases h
    exact .k _ _
  | app p q ihp ihq =>
    cases h with
    | @app _ _ a b _ n1 n2 n3 h1 h2 h3 =>
      have hp := ihp h1
      have hq := ihq h2
      simp only [ecount]
      by_cases hig : Ignores (lamA ρ p) ∨ Ignores (lamA ρ q)
      · split
        · rename_i hc; exact absurd hig (fun hh => hh.elim hc.2.2.1 hc.2.2.2)
        · exact EvalE.cast' (EvalE.sr hig hp hq h3) (by omega)
      · have hx : ¬ Ignores (lamA ρ p) := fun hx => hig (.inl hx)
        have hy : ¬ Ignores (lamA ρ q) := fun hy => hig (.inr hy)
        have ho := occ_pos_of_not_ignores (ρ := ρ) hig
        split
        · exact EvalE.cast' (EvalE.s hx hy hp hq h3) (by omega)
        · rename_i hc; exact absurd ⟨ho.1, ho.2, hx, hy⟩ hc

/-- **The count is `n + ecopies e` exactly when no compiled side of a node
that uses the variable on both sides ignores its argument.** Here `m` is the
closure's (determined) count on `v` and `n` the body's. -/
theorem lamA_count_eq_iff {ρ : V → Tree} {e : Expr (Option V)} {v r r' : Tree} {n m : Nat}
    (hb : EvE (ext ρ v) e r n) (hm : EvalE (lamA ρ e) v r' m) :
    m = n + ecopies e ↔ AllBoth (fun p => ¬ Ignores (lamA ρ p)) e := by
  have hx := lamA_ecopies_exact hb
  rw [(EvalE.det hm hx).2, ← ecount_eq_ecopies_iff]
  omega

/-- On the sub-expressions of a body that evaluates at `v`, a predicate that
refutes ignoring counts no more nodes than the exact count. -/
theorem ecount_le_of_sound {ρ : V → Tree} {v : Tree} {P : Expr (Option V) → Prop}
    (hP : ∀ p r, P p → Ev (ext ρ v) p r → ¬ Ignores (lamA ρ p)) :
    ∀ {e : Expr (Option V)} {r : Tree}, Ev (ext ρ v) e r →
      ecount P e ≤ ecount (fun p => ¬ Ignores (lamA ρ p)) e
  | var _, _, _ => by simp [ecount]
  | const _, _, _ => by simp [ecount]
  | app p q, _, h => by
    cases h with
    | app h1 h2 _ =>
      have ip := ecount_le_of_sound hP h1
      have iq := ecount_le_of_sound hP h2
      simp only [ecount]
      split
      · rename_i hc
        split
        · omega
        · rename_i hd
          exact absurd ⟨hc.1, hc.2.1, hP _ _ hc.2.2.1 h1, hP _ _ hc.2.2.2 h2⟩ hd
      · split <;> omega

/-- **Lower bound from any predicate that refutes ignoring.** If `P` holds
only of sub-expressions whose compiled closure does not ignore its argument
(whenever they evaluate at `v`), the closure's count `m` on `v` is at least
`n` plus the both-sides nodes with `P` on both sides. -/
theorem lamA_ecopies_ge {ρ : V → Tree} {v : Tree} {P : Expr (Option V) → Prop}
    (hP : ∀ p r, P p → Ev (ext ρ v) p r → ¬ Ignores (lamA ρ p))
    {e : Expr (Option V)} {r r' : Tree} {n m : Nat}
    (hb : EvE (ext ρ v) e r n) (hm : EvalE (lamA ρ e) v r' m) :
    n + ecount P e ≤ m := by
  have hx := lamA_ecopies_exact hb
  rw [(EvalE.det hm hx).2]
  have := ecount_le_of_sound hP hb.ev
  omega

/-- **Exactness from any predicate that refutes ignoring**: if both sides of
every node that uses the variable on both sides satisfy `P`, the closure makes
exactly `n + ecopies e` essential copies. -/
theorem lamA_ecopies_eq_of {ρ : V → Tree} {v : Tree} {P : Expr (Option V) → Prop}
    (hP : ∀ p r, P p → Ev (ext ρ v) p r → ¬ Ignores (lamA ρ p))
    {e : Expr (Option V)} (hall : AllBoth P e) {r : Tree} {n : Nat}
    (hb : EvE (ext ρ v) e r n) : EvalE (lamA ρ e) v r (n + ecopies e) := by
  have hx := lamA_ecopies_exact hb
  have l1 := ecount_le_of_sound hP hb.ev
  have l2 := ecount_le_ecopies (fun p => ¬ Ignores (lamA ρ p)) e
  have l3 := (ecount_eq_ecopies_iff P e).2 hall
  have : ecount (fun p => ¬ Ignores (lamA ρ p)) e = ecopies e := by omega
  rw [this] at hx
  exact hx

/-! ## Refuting ignoring at the source -/

/-- `e` is constant in the bound variable: it evaluates to the same value
whatever the variable holds. -/
def ConstIn (ρ : V → Tree) (e : Expr (Option V)) : Prop := ∃ r, ∀ v, Ev (ext ρ v) e r

/-- **A sub-expression that evaluates at `v` and is not constant in the
variable compiles to a closure that does not ignore its argument.** -/
theorem not_ignores_of_not_constIn {ρ : V → Tree} {e : Expr (Option V)} {v r : Tree}
    (hv : Ev (ext ρ v) e r) (hc : ¬ ConstIn ρ e) : ¬ Ignores (lamA ρ e) := by
  intro hig
  obtain ⟨n, hn⟩ := (lamA_spec hv).cost
  exact hc ⟨r, fun v' => lamA_eval_conv (hig v v' r n hn).eval⟩

/-- **Exactness for non-constant sides.** If both sides of every node that
uses the variable on both sides are not constant in the variable, the
closure makes exactly `n + ecopies e` essential copies on every argument on
which the body evaluates. -/
theorem lamA_ecopies_nonconst {ρ : V → Tree} {e : Expr (Option V)}
    (hall : AllBoth (fun p => ¬ ConstIn ρ p) e) {v r : Tree} {n : Nat}
    (hb : EvE (ext ρ v) e r n) : EvalE (lamA ρ e) v r (n + ecopies e) :=
  lamA_ecopies_eq_of (fun _ _ hc hv => not_ignores_of_not_constIn hv hc) hall hb

/-! ## Rigid expressions -/

/-- The bound variable in head position, applied to any arguments:
`x q₁ … qₖ`. -/
inductive HeadSpine : Expr (Option V) → Prop where
  | var : HeadSpine (var none)
  | app {p} (q) : HeadSpine p → HeadSpine (app p q)

/-- The number of arguments of a head spine. -/
def spineLen : Expr (Option V) → Nat
  | app p _ => spineLen p + 1
  | _ => 0

/-- `f` is injective as a function: equal results come from equal arguments. -/
def InjFn (f : Tree) : Prop := ∀ b b' r, Eval f b r → Eval f b' r → b = b'

theorem injFn_leaf : InjFn leaf := by
  intro b b' r h h'
  cases h; cases h'; rfl

theorem injFn_stem (u : Tree) : InjFn (stem u) := by
  intro b b' r h h'
  cases h; cases h'; rfl

/-- The triage identity `△ (△ △ △) △` is injective: a variable scrutinized
by it stays rigid. -/
theorem injFn_id : InjFn (fork (fork leaf leaf) leaf) := by
  intro b b' r h h'
  exact (Eval.det h (id_evalE b).eval).symm.trans (Eval.det h' (id_evalE b').eval)

/-- Rigid expressions: head spines of the variable, and injective constants
and the constructors `△ · ·` applied to a rigid expression. -/
inductive Rigid : Expr (Option V) → Prop where
  | spine {e} : HeadSpine e → Rigid e
  | inj {f q} : InjFn f → Rigid q → Rigid (app (const f) q)
  | left {p} (q) : Rigid p → Rigid (app (app (const leaf) p) q)
  | right (p) {q} : Rigid q → Rigid (app (app (const leaf) p) q)

/-- `K^k c`: a function of `k` arguments that returns `c`. -/
def kTower (c : Tree) : Nat → Tree
  | 0 => c
  | k + 1 => fork leaf (kTower c k)

theorem HeadSpine.ev_kTower {ρ : V → Tree} {c : Tree} :
    ∀ {e : Expr (Option V)}, HeadSpine e → ∀ {j : Nat} {r : Tree},
      Ev (ext ρ (kTower c (j + spineLen e))) e r → r = kTower c j
  | _, .var, j, r, h => by cases h; rfl
  | _, @HeadSpine.app _ p q hp, j, r, h => by
    cases h with
    | @app _ _ a b _ h1 h2 h3 =>
      have h1' : Ev (ext ρ (kTower c ((j + 1) + spineLen p))) p a := by
        simp only [spineLen] at h1
        rw [show j + 1 + spineLen p = j + (spineLen p + 1) by omega]
        exact h1
      have e1 := HeadSpine.ev_kTower hp h1'
      subst e1
      cases h3
      rfl

theorem HeadSpine.not_constIn {ρ : V → Tree} {e : Expr (Option V)} (h : HeadSpine e) :
    ¬ ConstIn ρ e := by
  rintro ⟨r, hr⟩
  have e1 := h.ev_kTower (ρ := ρ) (c := leaf) (j := 0) (hr _)
  have e2 := h.ev_kTower (ρ := ρ) (c := stem leaf) (j := 0) (hr _)
  rw [e1] at e2
  cases e2

theorem constIn_of_inj {ρ : V → Tree} {f : Tree} {q : Expr (Option V)} (hf : InjFn f)
    (h : ConstIn ρ (app (const f) q)) : ConstIn ρ q := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨b0, hb0, hf0⟩ : ∃ b, Ev (ext ρ leaf) q b ∧ Eval f b r := by
    cases hr leaf with
    | app h1 h2 h3 => cases h1; exact ⟨_, h2, h3⟩
  refine ⟨b0, fun v => ?_⟩
  cases hr v with
  | app h1 h2 h3 =>
    cases h1
    rw [← hf _ _ _ h3 hf0]
    exact h2

theorem constIn_of_pair {ρ : V → Tree} {p q : Expr (Option V)}
    (h : ConstIn ρ (app (app (const leaf) p) q)) : ConstIn ρ p ∧ ConstIn ρ q := by
  obtain ⟨r, hr⟩ := h
  have key : ∀ v, ∃ a b, Ev (ext ρ v) p a ∧ Ev (ext ρ v) q b ∧ r = fork a b := by
    intro v
    cases hr v with
    | app h1 h2 h3 =>
      cases h1 with
      | app h1' h2' h3' =>
        cases h1'; cases h3'; cases h3
        exact ⟨_, _, h2', h2, rfl⟩
  obtain ⟨a0, b0, _, _, e0⟩ := key leaf
  refine ⟨⟨a0, fun v => ?_⟩, ⟨b0, fun v => ?_⟩⟩
  · obtain ⟨a, b, ha, _, e⟩ := key v
    rw [e0] at e
    cases e
    exact ha
  · obtain ⟨a, b, _, hb, e⟩ := key v
    rw [e0] at e
    cases e
    exact hb

/-- **A rigid expression is never constant in the variable.** -/
theorem Rigid.not_constIn {ρ : V → Tree} {e : Expr (Option V)} (h : Rigid e) :
    ¬ ConstIn ρ e := by
  induction h with
  | spine hs => exact hs.not_constIn
  | inj hf _ ih => exact fun hc => ih (constIn_of_inj hf hc)
  | left _ _ ih => exact fun hc => ih (constIn_of_pair hc).1
  | right _ _ ih => exact fun hc => ih (constIn_of_pair hc).2

theorem HeadSpine.occ_pos {e : Expr (Option V)} (h : HeadSpine e) : 0 < occ e := by
  induction h with
  | var => simp [occ]
  | app _ _ ih => simp only [occ]; omega

theorem Rigid.occ_pos {e : Expr (Option V)} (h : Rigid e) : 0 < occ e := by
  induction h with
  | spine hs => exact hs.occ_pos
  | inj _ _ ih => simp only [occ]; omega
  | left _ _ ih => simp only [occ]; omega
  | right _ _ ih => simp only [occ]; omega

/-- **Exactness for rigid sides.** If both sides of every node that uses the
variable on both sides are rigid, the closure makes exactly
`n + ecopies e` essential copies on every argument on which the body
evaluates. -/
theorem lamA_ecopies_rigid {ρ : V → Tree} {e : Expr (Option V)} (hall : AllBoth Rigid e)
    {v r : Tree} {n : Nat} (hb : EvE (ext ρ v) e r n) : EvalE (lamA ρ e) v r (n + ecopies e) :=
  lamA_ecopies_eq_of (fun _ _ hc hv => not_ignores_of_not_constIn hv hc.not_constIn) hall hb

/-- **Lower bound counting rigid nodes**: every node whose two sides are
rigid is charged, so the closure's count `m` satisfies
`n + ecount Rigid e ≤ m ≤ n + ecopies e`. -/
theorem lamA_ecopies_ge_rigid {ρ : V → Tree} {e : Expr (Option V)} {v r r' : Tree}
    {n m : Nat} (hb : EvE (ext ρ v) e r n) (hm : EvalE (lamA ρ e) v r' m) :
    n + ecount Rigid e ≤ m ∧ m ≤ n + ecopies e := by
  refine ⟨lamA_ecopies_ge (fun _ _ hc hv => not_ignores_of_not_constIn hv hc.not_constIn) hb hm,
    ?_⟩
  obtain ⟨m', hm', _, u⟩ := lamA_ecopies hb
  rw [(EvalE.det hm hm').2]
  exact u

/-! ## Families where the count is exact -/

/-- `x (x (… (x c)))` with `k` applications of the variable. -/
def iterApp (c : Tree) : Nat → Expr (Option V)
  | 0 => const c
  | k + 1 => app (var none) (iterApp c k)

theorem iterApp_headSpine (c : Tree) (k : Nat) : HeadSpine (iterApp (V := V) c (k + 1)) :=
  .app _ .var

theorem occ_iterApp (c : Tree) : ∀ k, occ (iterApp (V := V) c k) = k
  | 0 => rfl
  | k + 1 => by simp only [iterApp, occ, occ_iterApp c k]; omega

theorem ecopies_iterApp (c : Tree) : ∀ k, ecopies (iterApp (V := V) c (k + 1)) = k
  | 0 => by simp [iterApp, ecopies, occ]
  | k + 1 => by
    have ih := ecopies_iterApp c k
    simp only [iterApp] at ih ⊢
    simp only [ecopies] at ih ⊢
    rw [ih]
    simp [occ, occ_iterApp]

theorem iterApp_allBoth (c : Tree) : ∀ k, AllBoth Rigid (iterApp (V := V) c k)
  | 0 => trivial
  | k + 1 => ⟨trivial, iterApp_allBoth c k, fun _ hq => by
      cases k with
      | zero => simp [iterApp, occ] at hq
      | succ k => exact ⟨.spine .var, .spine (iterApp_headSpine c k)⟩⟩

/-- **Iterating the argument `k + 1` times costs exactly `k` essential copies
more than the body**, on every argument on which the body evaluates. -/
theorem iterApp_exact {ρ : V → Tree} {c v r : Tree} {k n : Nat}
    (hb : EvE (ext ρ v) (iterApp c (k + 1)) r n) :
    EvalE (lamA ρ (iterApp c (k + 1))) v r (n + k) := by
  have := lamA_ecopies_rigid (iterApp_allBoth c (k + 1)) hb
  rwa [ecopies_iterApp] at this

/-- `stem` iterated. -/
def stemPow (c : Tree) : Nat → Tree
  | 0 => c
  | k + 1 => stem (stemPow c k)

theorem iterApp_leaf_evE {ρ : V → Tree} (c : Tree) :
    ∀ k, EvE (ext ρ leaf) (iterApp c k) (stemPow c k) 0
  | 0 => .const c
  | k + 1 => .app (.var none) (iterApp_leaf_evE c k) (.leaf _)

/-- **The family is not vacuous**: on the argument `△`, the closure of
`x (x (… (x c)))` with `k + 1` applications makes exactly `k` essential
copies, and no other count. -/
theorem iterApp_exact_leaf {ρ : V → Tree} (c : Tree) (k : Nat) :
    EvalE (lamA ρ (iterApp c (k + 1))) leaf (stemPow c (k + 1)) k ∧
      ∀ m, EvalE (lamA ρ (iterApp c (k + 1))) leaf (stemPow c (k + 1)) m → m = k := by
  have h := iterApp_exact (ρ := ρ) (iterApp_leaf_evE c (k + 1))
  rw [Nat.zero_add] at h
  exact ⟨h, fun m hm => (EvalE.det hm h).2⟩

/-- Repeated self-application: `x`, `x x`, `(x x) (x x)`, … -/
def selfApp : Nat → Expr (Option V)
  | 0 => var none
  | k + 1 => app (selfApp k) (selfApp k)

theorem selfApp_headSpine : ∀ k, HeadSpine (selfApp (V := V) k)
  | 0 => .var
  | k + 1 => .app _ (selfApp_headSpine k)

theorem selfApp_rigid : ∀ k, AllBoth Rigid (selfApp (V := V) k)
  | 0 => trivial
  | k + 1 => ⟨selfApp_rigid k, selfApp_rigid k,
      fun _ _ => ⟨.spine (selfApp_headSpine k), .spine (selfApp_headSpine k)⟩⟩

theorem ecopies_selfApp : ∀ k, ecopies (selfApp (V := V) k) + 1 = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    have ih := ecopies_selfApp k
    have ho := (selfApp_headSpine (V := V) k).occ_pos
    simp only [selfApp, ecopies, ite_eq_left (And.intro ho ho)]
    rw [Nat.pow_succ]
    omega

/-- **Self-application `k` levels deep makes exactly `2^k - 1` essential
copies more than its body**, on every argument on which the body evaluates. -/
theorem selfApp_exact {ρ : V → Tree} {v r : Tree} {k n : Nat}
    (hb : EvE (ext ρ v) (selfApp k) r n) :
    EvalE (lamA ρ (selfApp k)) v r (n + (2 ^ k - 1)) := by
  have := lamA_ecopies_rigid (selfApp_rigid k) hb
  rwa [show ecopies (selfApp (V := V) k) = 2 ^ k - 1 by have := ecopies_selfApp (V := V) k; omega]
    at this

/-- The pair `△ x x`. -/
def pairE : Expr (Option Empty) := app (app (const leaf) (var none)) (var none)

/-- **Kernel-checked example**: `λx. △ x x` on `△` returns `△ △ △` with
exactly one essential copy; the count is that of `lamA_ecopies_rigid`. -/
theorem pair_exact :
    EvalE (lamA Empty.elim pairE) leaf (fork leaf leaf) 1 ∧
      (∀ m, EvalE (lamA Empty.elim pairE) leaf (fork leaf leaf) m → m = 1) ∧
      ecopies pairE = 1 ∧ AllBoth Rigid pairE := by
  have hall : AllBoth Rigid pairE :=
    ⟨⟨trivial, trivial, fun h _ => by simp [occ] at h⟩, trivial,
      fun _ _ => ⟨.inj injFn_leaf (.spine .var), .spine .var⟩⟩
  have hb : EvE (ext Empty.elim leaf) pairE (fork leaf leaf) 0 :=
    .app (.app (.const _) (.var none) (.leaf _)) (.var none) (.stem _ _)
  have h1 : EvalE (lamA Empty.elim pairE) leaf (fork leaf leaf) 1 :=
    lamA_ecopies_rigid hall hb
  exact ⟨h1, fun m hm => (EvalE.det hm h1).2, by decide, hall⟩

end Expr

/-! ## The conditions cannot be weakened to "uses the variable" -/

/-- **Using the variable does not prevent ignoring.** The sub-expression
`RoutingShare.p` mentions the variable once (`occ = 1`), and its compiled
closure ignores its argument. -/
theorem Expr.occ_pos_not_sufficient :
    0 < occ RoutingShare.p ∧ Ignores (lamA ρ0 RoutingShare.p) :=
  ⟨by decide, RoutingShare.p_ignores⟩

/-- The strict example of `lamA_ecopies_strict` is outside the rigid class:
its sides have a constant in head position. -/
theorem RoutingShare.p_not_rigid : ¬ Expr.Rigid RoutingShare.p := by
  intro h
  have hn := h.not_constIn (ρ := ρ0)
  exact hn ⟨leaf, fun v => (lamA_eval_conv
    ((RoutingShare.p_ignores leaf v leaf 12 (RoutingShare.p_cost leaf))).eval)⟩

/-- Hence the exactness hypothesis of `lamA_ecopies_rigid` fails there, as it
must: the count is `0`, not `ecopies = 1`. -/
theorem RoutingShare.e_not_allBoth : ¬ Expr.AllBoth Expr.Rigid RoutingShare.e := by
  rintro ⟨_, _, h⟩
  exact RoutingShare.p_not_rigid (h (by decide) (by decide)).1

end Tree
end TreeCalculus

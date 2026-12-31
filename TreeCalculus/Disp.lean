/-
# disp's step count, and scheduling a disp run on `p` cores

disp's eager evaluator counts one step for each K, S or triage dispatch on a
fork head; leaf and stem heads only build and are free (`lib/machine.disp`,
lines 4–6; `src/core/tree.ts`, `counters.steps++`). With the memo off, which
is how `lib/machine.disp` pins the count, the S rule has two further
shortcuts (`src/core/tree.ts`, the S rule and `SAfterCx`):

* if the first branch is written as a constant function `△ △ v`, its value
  `v` is read off without an application;
* if the second branch is written as `△ △ u`, its value `u` is used without
  an application (the "C fast-path").

`Tree.EvalDC` counts every rule, so it is not disp's count. This module
defines disp's count exactly and restates the scheduling results in it.

* `EvalDisp`                        disp's evaluation with its step count, memo off
* `EvalDisp.evalD`, `EvalD.disp`, `EvalDisp.det`   it is `EvalD`, with a determined count
* `EvalDisp.le_evalDC`              disp's count never exceeds the count of every rule
* `EvalG`                           a disp run under a speculation certificate, with its
                                    cost graph
* `EvalG.evalDisp`, `evalG_of_evalDisp`   with a correct certificate the graph's work is
                                    exactly disp's count, and every disp run has one
* `disp_schedule`                   **every disp run, scheduled greedily on `p + 1` cores with
                                    a correct certificate, finishes within
                                    `steps / (p + 1) + span` rounds and no sooner than
                                    `span` or `steps / (p + 1)`; and `steps ≤ (forks + 1) · span`**
* `typed_schedule`                  the same with the usage-interval certificate of
                                    `Tree.Usage.relCert`
* `EvalG.never_sequential`          without a certificate a disp run is one chain
* `fixT_unfold_disp`, `slob_disp`   the unfolding of the fixed point is paid for in disp's
                                    units too, so the Löb rule holds for disp's evaluator
-/
import TreeCalculus.Schedule

namespace TreeCalculus
namespace Tree
open Expr

/-! ## disp's step count -/

/-- A constant function written out: `△ △ v`. -/
def isKLit : Tree → Bool
  | fork leaf _ => true
  | _ => false

/-- What applying `x` costs disp inside an S step: nothing if `x` is written
as a constant function, otherwise the application's own cost. -/
def kc (x : Tree) (n : Nat) : Nat := if isKLit x then 0 else n

/-- disp's eager evaluation with its step count, memo off. -/
inductive EvalDisp : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalDisp leaf z (stem z) 0
  | stem (u z) : EvalDisp (stem u) z (fork u z) 0
  | k (y z) : EvalDisp (fork leaf y) z y 1
  | sk {x y z w n} : EvalDisp x z (fork leaf w) n → EvalDisp (fork (stem x) y) z w (kc x n + 1)
  | s {x y z xz yz r n1 n2 n3} : EvalDisp x z xz n1 → (∀ w, xz ≠ fork leaf w) →
      EvalDisp y z yz n2 → EvalDisp xz yz r n3 →
      EvalDisp (fork (stem x) y) z r (kc x n1 + kc y n2 + n3 + 1)
  | tleaf (w x y) : EvalDisp (fork (fork w x) y) leaf w 1
  | tstem {w x y u r n} : EvalDisp x u r n → EvalDisp (fork (fork w x) y) (stem u) r (n + 1)
  | tfork {w x y u v yu r n1 n2} :
      EvalDisp y u yu n1 → EvalDisp yu v r n2 →
      EvalDisp (fork (fork w x) y) (fork u v) r (n1 + n2 + 1)

theorem EvalDisp.evalD {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) : EvalD a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | sk _ ih => exact .sk ih
  | s _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem EvalD.disp {a b r : Tree} (h : EvalD a b r) : ∃ n, EvalDisp a b r n := by
  induction h with
  | leaf z => exact ⟨_, .leaf z⟩
  | stem u z => exact ⟨_, .stem u z⟩
  | k y z => exact ⟨_, .k y z⟩
  | sk _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .sk h⟩
  | s _ hne _ _ ih1 ih2 ih3 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    obtain ⟨_, h3⟩ := ih3
    exact ⟨_, .s h1 hne h2 h3⟩
  | tleaf w x y => exact ⟨_, .tleaf w x y⟩
  | tstem _ ih => obtain ⟨n, h⟩ := ih; exact ⟨_, .tstem h⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1
    obtain ⟨_, h2⟩ := ih2
    exact ⟨_, .tfork h1 h2⟩

/-- **The count is determined.** -/
theorem EvalDisp.det {a b r r' : Tree} {n m : Nat} (h : EvalDisp a b r n)
    (h' : EvalDisp a b r' m) : r = r' ∧ n = m := by
  induction h generalizing r' m with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | sk _ ih =>
    cases h' with
    | sk h1 =>
      obtain ⟨e, e'⟩ := ih h1
      cases e; cases e'
      exact ⟨rfl, rfl⟩
    | s h1 hne _ _ => exact absurd (ih h1).1.symm (hne _)
  | s _ hne _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1).1 (hne _)
    | s h1 _ h2 h3 =>
      obtain ⟨e1, f1⟩ := ih1 h1
      obtain ⟨e2, f2⟩ := ih2 h2
      subst e1 e2 f1 f2
      obtain ⟨e3, f3⟩ := ih3 h3
      exact ⟨e3, by omega⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 => obtain ⟨e, f⟩ := ih h1; exact ⟨e, by omega⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, f1⟩ := ih1 h1
      subst e1 f1
      obtain ⟨e2, f2⟩ := ih2 h2
      exact ⟨e2, by omega⟩

theorem kc_le (x : Tree) (n : Nat) : kc x n ≤ n := by
  unfold kc; split <;> omega

/-- **disp's count never exceeds the count of every rule.** -/
theorem EvalDisp.le_evalDC {a b r r' : Tree} {n m : Nat} (h : EvalDisp a b r n)
    (h' : EvalDC a b r' m) : n ≤ m := by
  induction h generalizing r' m with
  | leaf z => cases h'; omega
  | stem u z => cases h'; omega
  | k y z => cases h'; omega
  | @sk x y z w n h1 ih =>
    have := kc_le x n
    cases h' with
    | sk h1' => have := ih h1'; omega
    | s h1' hne _ _ => exact absurd (h1.evalD.det h1'.evalD).symm (hne _)
  | @s x y z xz yz r n1 n2 n3 h1 hne h2 h3 ih1 ih2 ih3 =>
    have := kc_le x n1
    have := kc_le y n2
    cases h' with
    | sk h1' => exact absurd (h1.evalD.det h1'.evalD) (hne _)
    | s h1' _ h2' h3' =>
      have e1 := h1.evalD.det h1'.evalD
      have e2 := h2.evalD.det h2'.evalD
      subst e1 e2
      have := ih1 h1'
      have := ih2 h2'
      have := ih3 h3'
      omega
  | tleaf w x y => cases h'; omega
  | tstem _ ih => cases h' with | tstem h1' => have := ih h1'; omega
  | tfork h1 _ ih1 ih2 =>
    cases h' with
    | tfork h1' h2' =>
      have e1 := h1.evalD.det h1'.evalD
      subst e1
      have := ih1 h1'
      have := ih2 h2'
      omega

theorem EvalDisp.s_pos {x y z r : Tree} {n : Nat} (h : EvalDisp (fork (Tree.stem x) y) z r n) :
    1 ≤ n := by
  cases h <;> omega

/-! ## A disp run under a speculation certificate, with its cost graph -/

/-- The graph of a branch: nothing if disp reads it off a written constant
function. -/
def kg (x : Tree) (g : SP) : SP := if isKLit x then .nil else g

theorem work_kg (x : Tree) (g : SP) : (kg x g).work = kc x g.work := by
  unfold kg kc; split <;> rfl

/-- A disp run under the certificate `c`, with its cost graph in disp's
units. The S step is one unit, followed by its branches: in parallel where
`c` marks the node (`sPar`, `skSpec`), one after the other where it does not
(`s`), and the second not at all when the first is a constant function and
the node is unmarked (`sk`). -/
inductive EvalG (c : Tree → Tree → Tree → Prop) : Tree → Tree → Tree → SP → Prop where
  | leaf (z) : EvalG c leaf z (stem z) .nil
  | stem (u z) : EvalG c (stem u) z (fork u z) .nil
  | k (y z) : EvalG c (fork leaf y) z y .step
  | sk {x y z w g} : ¬ c x y z → EvalG c x z (fork leaf w) g →
      EvalG c (fork (stem x) y) z w (.seq .step (kg x g))
  | skSpec {x y z w yz g1 g2} : c x y z → EvalG c x z (fork leaf w) g1 → EvalG c y z yz g2 →
      EvalG c (fork (stem x) y) z w (.seq .step (.par (kg x g1) (kg y g2)))
  | s {x y z xz yz r g1 g2 g3} : ¬ c x y z → EvalG c x z xz g1 → (∀ w, xz ≠ fork leaf w) →
      EvalG c y z yz g2 → EvalG c xz yz r g3 →
      EvalG c (fork (stem x) y) z r (.seq .step (.seq (.seq (kg x g1) (kg y g2)) g3))
  | sPar {x y z xz yz r g1 g2 g3} : c x y z → EvalG c x z xz g1 → (∀ w, xz ≠ fork leaf w) →
      EvalG c y z yz g2 → EvalG c xz yz r g3 →
      EvalG c (fork (stem x) y) z r (.seq .step (.seq (.par (kg x g1) (kg y g2)) g3))
  | tleaf (w x y) : EvalG c (fork (fork w x) y) leaf w .step
  | tstem {w x y u r g} : EvalG c x u r g → EvalG c (fork (fork w x) y) (stem u) r (.seq .step g)
  | tfork {w x y u v yu r g1 g2} :
      EvalG c y u yu g1 → EvalG c yu v r g2 →
      EvalG c (fork (fork w x) y) (fork u v) r (.seq .step (.seq g1 g2))

variable {c : Tree → Tree → Tree → Prop}

theorem EvalG.evalD {a b r : Tree} {g : SP} (h : EvalG c a b r g) : EvalD a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | sk _ _ ih => exact .sk ih
  | skSpec _ _ _ ih _ => exact .sk ih
  | s _ _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | sPar _ _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **With a correct certificate, the graph's work is disp's count.** -/
theorem EvalG.evalDisp (hc : CertOK c) {a b r : Tree} {g : SP} (h : EvalG c a b r g) :
    EvalDisp a b r g.work := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | @sk x y z w g _ _ ih =>
    have := EvalDisp.sk (y := y) ih
    simp only [SP.work, work_kg]
    rwa [Nat.add_comm]
  | @skSpec x y z w _ _ _ hxy h1 _ _ _ => exact absurd h1.evalD (hc x y z w hxy)
  | @s x y z _ _ _ g1 g2 g3 _ _ hne _ _ ih1 ih2 ih3 =>
    have := EvalDisp.s ih1 hne ih2 ih3
    simp only [SP.work, work_kg]
    rw [show 1 + (kc x g1.work + kc y g2.work + g3.work)
      = kc x g1.work + kc y g2.work + g3.work + 1 by omega]
    exact this
  | @sPar x y z _ _ _ g1 g2 g3 _ _ hne _ _ ih1 ih2 ih3 =>
    have := EvalDisp.s ih1 hne ih2 ih3
    simp only [SP.work, work_kg]
    rw [show 1 + (kc x g1.work + kc y g2.work + g3.work)
      = kc x g1.work + kc y g2.work + g3.work + 1 by omega]
    exact this
  | tleaf w x y => exact .tleaf w x y
  | @tstem w x y u r g _ ih =>
    have := EvalDisp.tstem (w := w) (y := y) ih
    simp only [SP.work]; rwa [Nat.add_comm]
  | @tfork w x y u v yu r g1 g2 _ _ ih1 ih2 =>
    have := EvalDisp.tfork (w := w) (x := x) ih1 ih2
    simp only [SP.work]
    rw [show 1 + (g1.work + g2.work) = g1.work + g2.work + 1 by omega]
    exact this

/-- **With a correct certificate, every disp run has a cost graph**, with
work exactly disp's count: speculation adds neither divergence nor work. -/
theorem evalG_of_evalDisp (hc : CertOK c) {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) :
    ∃ g, EvalG c a b r g ∧ g.work = n := by
  induction h with
  | leaf z => exact ⟨_, .leaf z, rfl⟩
  | stem u z => exact ⟨_, .stem u z, rfl⟩
  | k y z => exact ⟨_, .k y z, rfl⟩
  | @sk x y z w n h1 ih =>
    obtain ⟨g, hg, hw⟩ := ih
    by_cases hxy : c x y z
    · exact absurd h1.evalD (hc x y z w hxy)
    · refine ⟨_, .sk hxy hg, ?_⟩
      simp only [SP.work, work_kg, hw]
      omega
  | @s x y z xz yz r n1 n2 n3 _ hne _ _ ih1 ih2 ih3 =>
    obtain ⟨g1, hg1, hw1⟩ := ih1
    obtain ⟨g2, hg2, hw2⟩ := ih2
    obtain ⟨g3, hg3, hw3⟩ := ih3
    by_cases hxy : c x y z
    · refine ⟨_, .sPar hxy hg1 hne hg2 hg3, ?_⟩
      simp only [SP.work, work_kg, hw1, hw2, hw3]
      omega
    · refine ⟨_, .s hxy hg1 hne hg2 hg3, ?_⟩
      simp only [SP.work, work_kg, hw1, hw2, hw3]
      omega
  | tleaf w x y => exact ⟨_, .tleaf w x y, rfl⟩
  | tstem _ ih =>
    obtain ⟨g, hg, hw⟩ := ih
    exact ⟨_, .tstem hg, by simp only [SP.work, hw]; omega⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨g1, hg1, hw1⟩ := ih1
    obtain ⟨g2, hg2, hw2⟩ := ih2
    exact ⟨_, .tfork hg1 hg2, by simp only [SP.work, hw1, hw2]; omega⟩

/-- **Scheduling a disp run.** For every run of disp's evaluator costing `n`
steps and every correct certificate, there is a cost graph whose work is `n`
such that a greedy scheduler with `p + 1` cores finishes within
`n / (p + 1) + span` rounds, needs at least `span` and `n / (p + 1)` rounds,
and `n ≤ (forks + 1) · span`: the parallelism is bounded by the forks the
certificate opens. -/
theorem disp_schedule (hc : CertOK c) {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) (p : Nat) :
    ∃ g, EvalG c a b r g ∧ g.work = n
      ∧ (p + 1) * SP.greedy p g ≤ n + (p + 1) * g.span
      ∧ g.span ≤ SP.greedy p g
      ∧ n ≤ (p + 1) * SP.greedy p g
      ∧ n ≤ (g.pars + 1) * g.span := by
  obtain ⟨g, hg, hw⟩ := evalG_of_evalDisp hc h
  subst hw
  exact ⟨g, hg, rfl, SP.brent p g, SP.span_le_greedy p g, SP.work_le_greedy p g, SP.work_le_pars g⟩

/-- **Scheduling a run of typed code**, speculating exactly at applications
whose function has usage at least 1 and whose argument is well typed. -/
theorem typed_schedule {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) (p : Nat) :
    ∃ g, EvalG Usage.relCert a b r g ∧ g.work = n
      ∧ (p + 1) * SP.greedy p g ≤ n + (p + 1) * g.span
      ∧ g.span ≤ SP.greedy p g
      ∧ n ≤ (p + 1) * SP.greedy p g
      ∧ n ≤ (g.pars + 1) * g.span :=
  disp_schedule Usage.relCert_ok h p

/-- **Without a certificate, a disp run is one chain**: no forks, so its
span is its work. -/
theorem EvalG.never_sequential {a b r : Tree} {g : SP} (h : EvalG (fun _ _ _ => False) a b r g) :
    g.pars = 0 ∧ g.span = g.work := by
  have hp : g.pars = 0 := by
    induction h with
    | leaf => rfl
    | stem => rfl
    | k => rfl
    | sk _ _ ih => simp only [SP.pars, kg]; split <;> simp_all [SP.pars]
    | skSpec hxy => exact absurd hxy id
    | s _ _ _ _ _ ih1 ih2 ih3 =>
      simp only [SP.pars, kg]; split <;> split <;> simp_all [SP.pars]
    | sPar hxy => exact absurd hxy id
    | tleaf => rfl
    | tstem _ ih => simp [SP.pars, ih]
    | tfork _ _ ih1 ih2 => simp [SP.pars, ih1, ih2]
  have h1 := SP.work_le_pars g
  have h2 := SP.span_le_work g
  rw [hp] at h1
  exact ⟨hp, by omega⟩

/-! ## The Löb rule in disp's units -/

namespace Expr
variable {V : Type}

/-- Evaluation of an expression with the K-discard and disp's step count. -/
inductive EvKD (ρ : V → Tree) : Expr V → Tree → Nat → Prop where
  | var (x) : EvKD ρ (var x) (ρ x) 0
  | const (t) : EvKD ρ (const t) t 0
  | appK {e1 e2 w m} : EvKD ρ e1 (fork leaf w) m → EvKD ρ (app e1 e2) w m
  | app {e1 e2 a b r m1 m2 m3} : EvKD ρ e1 a m1 → (∀ w, a ≠ fork leaf w) → EvKD ρ e2 b m2 →
      EvalDisp a b r m3 → EvKD ρ (app e1 e2) r (m1 + m2 + m3)

theorem EvKD.evK {ρ : V → Tree} {e : Expr V} {r : Tree} {m : Nat} (h : EvKD ρ e r m) :
    EvK ρ e r := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | appK _ ih => exact .appK ih
  | app _ hne _ h3 ih1 ih2 => exact .app ih1 hne ih2 h3.evalD

theorem EvKD.var_inv {ρ : V → Tree} {x : V} {r : Tree} {m : Nat} (h : EvKD ρ (Expr.var x) r m) :
    r = ρ x ∧ m = 0 := by
  cases h; exact ⟨rfl, rfl⟩

theorem abs_evK (ρ : V → Tree) : ∀ e : Expr (Option V), EvK ρ (abs e) (lam ρ e)
  | var none => .const _
  | var (some x) => .app (.const _) (fun _ h => by cases h) (.var x) (EvalD.stem _ _)
  | const _ => .const _
  | app p q =>
    .app (.app (.const _) (fun _ h => by cases h)
        (.app (.const _) (fun _ h => by cases h) (abs_evK ρ p) (EvalD.leaf _))
        (EvalD.leaf _))
      (fun _ h => by cases h) (abs_evK ρ q) (EvalD.stem _ _)

/-- A closure written as a constant function has a body that costs nothing. -/
theorem EvKD.zero_of_isK {ρ : V → Tree} {σ : Option V → Tree} {e : Expr (Option V)} {r : Tree}
    {m : Nat} (hk : isKLit (lam ρ e) = true) (h : EvKD σ e r m) : m = 0 := by
  cases e with
  | var x =>
    cases x with
    | none => simp [lam, isKLit] at hk
    | some x => exact h.var_inv.2
  | const t => cases h; rfl
  | app p q => simp [lam, isKLit] at hk

theorem le_kc {ρ : V → Tree} {σ : Option V → Tree} {e : Expr (Option V)} {r : Tree} {m n : Nat}
    (h : EvKD σ e r m) (hm : m < n) : m ≤ kc (lam ρ e) n := by
  unfold kc
  split
  · rename_i hk; exact Nat.le_of_eq (h.zero_of_isK hk)
  · omega

/-- **A closure costs disp strictly more than its body.** -/
theorem lam_disp_conv {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    EvalDisp (lam ρ e) v r n → ∃ m, EvKD (ext ρ v) e r m ∧ m < n
  | var none, v, r, n, h => by
    have h' : EvalDisp (fork (stem (stem leaf)) leaf) v r n := h
    cases h' with
    | sk h1 => cases h1; exact ⟨0, .var none, by simp [kc, isKLit]⟩
    | s h1 hne _ _ => cases h1; exact absurd rfl (hne v)
  | var (some x), v, r, n, h => by
    have h' : EvalDisp (fork leaf (ρ x)) v r n := h
    cases h'
    exact ⟨0, .var (some x), by omega⟩
  | const a, v, r, n, h => by
    have h' : EvalDisp (fork leaf a) v r n := h
    cases h'
    exact ⟨0, .const a, by omega⟩
  | app p q, v, r, n, h => by
    have h' : EvalDisp (fork (stem (lam ρ p)) (lam ρ q)) v r n := h
    cases h' with
    | sk h1 =>
      obtain ⟨m1, e1, l1⟩ := lam_disp_conv h1
      have := le_kc (ρ := ρ) e1 l1
      exact ⟨m1, .appK e1, by omega⟩
    | s h1 hne h2 h3 =>
      obtain ⟨m1, e1, l1⟩ := lam_disp_conv h1
      obtain ⟨m2, e2, l2⟩ := lam_disp_conv h2
      have := le_kc (ρ := ρ) e1 l1
      have := le_kc (ρ := ρ) e2 l2
      exact ⟨_, .app e1 hne e2 h3, by omega⟩

end Expr

theorem omegaOf_not_K (f w : Tree) : omegaOf f ≠ fork leaf w := by
  simp [omegaOf, omegaBody, lam]

/-- **Unfolding, in disp's units.** On disp's evaluator, a call of the fixed
point runs `f` on the fixed point and then calls the result, which costs disp
strictly fewer steps than the call. -/
theorem fixT_unfold_disp {f v r : Tree} {m : Nat} (h : EvalDisp (fixOf f) v r m) :
    ∃ fx m', EvalD f (fixOf f) fx ∧ EvalDisp fx v r m' ∧ m' < m := by
  obtain ⟨m0, hev, hm0⟩ := lam_disp_conv h
  -- the self-application `ω ω` inside, and what `f` does with the fixed point
  have omega_step : ∀ {t1 : Tree} {n : Nat}, EvalDisp (omegaOf f) (omegaOf f) t1 n →
      1 ≤ n ∧ EvalD f (fixOf f) t1 := by
    intro t1 n hω
    obtain ⟨k, hk, hkn⟩ := lam_disp_conv hω
    refine ⟨by omega, ?_⟩
    cases hk with
    | appK h5 =>
      obtain ⟨e5, _⟩ := h5.var_inv
      have e5' : f = fork leaf t1 := e5.symm
      rw [e5']
      exact .k _ _
    | app h5 _ h6 h7 =>
      obtain ⟨e5, _⟩ := h5.var_inv
      have e6 := h6.evK.det (abs_evK _ selfApp)
      have e5' := e5
      simp only [ext] at e5'
      subst e6 e5'
      exact h7.evalD
  cases hev with
  | appK h1 =>
    cases h1 with
    | appK h2 => exact absurd h2.var_inv.1 (omegaOf_not_K f _).symm
    | app h2 _ h3 h4 =>
      obtain ⟨e2, f2⟩ := h2.var_inv
      obtain ⟨e3, f3⟩ := h3.var_inv
      have e2' : _ = omegaOf f := e2
      have e3' : _ = omegaOf f := e3
      subst e2' e3'
      obtain ⟨hn, hf⟩ := omega_step h4
      exact ⟨_, 1, hf, .k _ _, by omega⟩
  | app h1 hne h2 h3 =>
    obtain ⟨e2, f2⟩ := h2.var_inv
    subst e2
    cases h1 with
    | appK h4 => exact absurd h4.var_inv.1 (omegaOf_not_K f _).symm
    | app h4 _ h5 h6 =>
      obtain ⟨e4, f4⟩ := h4.var_inv
      obtain ⟨e5, f5⟩ := h5.var_inv
      have e4' : _ = omegaOf f := e4
      have e5' : _ = omegaOf f := e5
      subst e4' e5'
      obtain ⟨hn, hf⟩ := omega_step h6
      exact ⟨_, _, hf, h3, by omega⟩

/-- Dependent functions in disp's units: a call spends disp's count from the
index. -/
def SType.piD (A : SType) (B : Tree → SType) : SType where
  P := fun n f => ∀ j, j ≤ n → ∀ a, A.P j a → ∀ r m, EvalDisp f a r m → m ≤ j → (B a).P (j - m) r
  mono := fun h j hj => h j (by omega)

/-- **The fixed point, in disp's units.** -/
theorem slob_disp_le {A : SType} {B : Tree → SType} {f : Tree} {N : Nat}
    (hf : ∀ n, n ≤ N → ∀ X, (A.piD B).P n X → ∃ fx, EvalD f X fx ∧ (A.piD B).P n fx) :
    ∀ n, n ≤ N → (A.piD B).P n (fixOf f) := by
  intro n
  induction n with
  | zero =>
    intro _ j hj a _ r m hev hmj
    have := EvalDisp.s_pos
      (x := lam (ext (ext ρ0 f) (omegaOf f)) (.app (.var (some none)) (.var (some none))))
      (y := lam (ext (ext ρ0 f) (omegaOf f)) (.var none)) hev
    omega
  | succ n ih =>
    intro hn
    obtain ⟨fx, hfx, hP⟩ := hf n (by omega) _ (ih (by omega))
    intro j hj a ha r m hev hmj
    obtain ⟨fx', m', hfx', hev', hm'⟩ := fixT_unfold_disp hev
    cases hfx.det hfx'
    exact (B a).mono_le (by omega)
      (hP (j - 1) (by omega) a (A.mono_le (by omega) ha) r m' hev' (by omega))

/-- **The Löb rule on disp's evaluator, in disp's units**: if `f` turns a
function correct up to any budget into one correct up to the same budget,
its fixed point is correct up to every budget. -/
theorem slob_disp {A : SType} {B : Tree → SType} {f : Tree}
    (hf : ∀ n X, (A.piD B).P n X → ∃ fx, EvalD f X fx ∧ (A.piD B).P n fx) :
    ∀ n, (A.piD B).P n (fixOf f) :=
  fun N => slob_disp_le (N := N) (fun n _ X hX => hf n X hX) N (Nat.le_refl N)

/-- What that means: partial correctness on disp's evaluator. -/
theorem piD_ofPred_iff {C : Tree → Prop} {D : Tree → Tree → Prop} {f : Tree} :
    (∀ n, ((SType.ofPred C).piD fun a => SType.ofPred (D a)).P n f)
      ↔ ∀ a r, C a → EvalD f a r → D a r := by
  constructor
  · intro h a r ha hev
    obtain ⟨m, hm⟩ := hev.disp
    exact h m m (Nat.le_refl m) a ha r m hm (Nat.le_refl m)
  · intro h n j _ a ha r m hm _
    exact h a r ha hm.evalD

end Tree
end TreeCalculus

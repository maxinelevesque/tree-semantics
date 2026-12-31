/-
# Usage grades in any grade algebra

`Tree.Usage` fixes the grades `0 ≤ 1 ≤ ω`. Nothing in its soundness proof
needs that choice: it needs an ordered semiring of grades, a way to read a
count of reads as a grade, and a `charge` saying what passing an argument at
grade `q` costs when evaluation is call by value (the argument is evaluated
once and used `q` times). This module proves the theorem for any such
algebra, and allows inputs of function type.

* `GradeAlg`                      the laws a grade algebra must satisfy
* `WTy`, `WTyped`, `WTyped.sound`  the judgement over any grade algebra, and its soundness
* `inputs_bounded`                 **each input, of any type with no footprint, is read at most
                                   its grade**
* `closed_fn_input`                closed functions are such inputs
* instances: `Usage.Gr` (`0 ≤ 1 ≤ ω`), `Nat` (exact counts: "read at most `n` times",
                                   the number of outputs a duplicator needs), and `Both`
                                   (two grades at once, the "one ledger" of disp's design)
* `Usage.UTyped.toG`               `Tree.Usage` is the instance at `Usage.Gr`
-/
import TreeCalculus.Relational

namespace TreeCalculus
namespace Tree
namespace Graded


/-- A grade algebra: an ordered semiring with a reading of counts and a
charge for call-by-value arguments. -/
class GradeAlg (R : Type) extends Add R, Mul R, LE R where
  zero : R
  one : R
  ofCount : Nat → R
  charge : R → R
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  zero_le : ∀ a : R, zero ≤ a
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  zero_add : ∀ a : R, zero + a = a
  mul_zero : ∀ a : R, a * zero = zero
  zero_mul : ∀ a : R, zero * a = zero
  one_mul : ∀ a : R, one * a = a
  mul_one : ∀ a : R, a * one = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  add_le_add : ∀ {a b c d : R}, a ≤ b → c ≤ d → a + c ≤ b + d
  mul_le_mul : ∀ {a b c d : R}, a ≤ b → c ≤ d → a * c ≤ b * d
  ofCount_zero : ofCount 0 = zero
  ofCount_one : ofCount 1 = one
  ofCount_add : ∀ a b, ofCount (a + b) = ofCount a + ofCount b
  app_charge : ∀ q c f : R, c + q * f ≤ charge q * (c + f)

namespace GradeAlg
variable {R : Type} [GradeAlg R]

theorem add_zero (a : R) : a + zero = a := by rw [add_comm]; exact zero_add a

theorem le_add_right (a b : R) : a ≤ a + b := by
  have := add_le_add (le_refl a) (zero_le b)
  rwa [add_zero] at this

instance : @Trans R R R LE.le LE.le LE.le := ⟨le_trans⟩

/-- Finite sums. -/
def sum : Nat → (Nat → R) → R
  | 0, _ => zero
  | n + 1, f => sum n f + f n

theorem sum_add (n : Nat) (f g : Nat → R) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => exact (zero_add _).symm
  | succ n ih =>
    simp only [sum, ih]
    rw [add_assoc, add_assoc, ← add_assoc (f n), add_comm (f n) (sum n g), add_assoc]

theorem sum_mul (n : Nat) (q : R) (f : Nat → R) : sum n (fun i => q * f i) = q * sum n f := by
  induction n with
  | zero => exact (mul_zero q).symm
  | succ n ih => simp only [sum, ih, mul_add]

theorem sum_le {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem sum_succ (n : Nat) (f : Nat → R) : sum (n + 1) f = f 0 + sum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [sum]; rw [zero_add, add_zero]
  | succ n ih => rw [sum, ih, sum, add_assoc]

theorem sum_zero_of {n : Nat} {f : Nat → R} (h : ∀ i, i < n → f i = zero) : sum n f = zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih (fun i hi => h i (by omega)), h n (by omega), add_zero]

theorem sum_single {n i : Nat} (hi : i < n) (f : Nat → R) :
    sum n (fun j => (if j = i then one else zero) * f j) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases h : n = i
    · subst h
      rw [sum_zero_of (fun j hj => by rw [ite_eq_right (show j ≠ n by omega), zero_mul]),
        ite_eq_left rfl, one_mul, zero_add]
    · rw [ih (by omega), ite_eq_right h, zero_mul, add_zero]

end GradeAlg

open GradeAlg

variable {R : Type} [GradeAlg R]

/-! ## The judgement -/

/-- Types: trees, and functions that use their argument with grade `q`. -/
inductive WTy (R : Type) where
  | base : WTy R
  | arr : R → WTy R → WTy R → WTy R

/-- The graded judgement over a grade algebra. -/
inductive WTyped : List (WTy R) → Usage.Tm → WTy R → (Nat → R) → Prop where
  | var {Γ : List (WTy R)} {i : Nat} {A : WTy R} :
      Γ[i]? = some A → WTyped Γ (.var i) A (fun j => if j = i then one else zero)
  | const (Γ : List (WTy R)) (t : Tree) : WTyped Γ (.const t) .base (fun _ => (zero : R))
  | lam {Γ : List (WTy R)} {b : Usage.Tm} {A B : WTy R} {q : R} {U : Nat → R} :
      WTyped (A :: Γ) b B U → U 0 ≤ q → WTyped Γ (.lam b) (.arr q A B) (fun i => U (i + 1))
  | app {Γ : List (WTy R)} {e1 e2 : Usage.Tm} {q : R} {A B : WTy R} {U1 U2 : Nat → R} :
      WTyped Γ e1 (.arr q A B) U1 → WTyped Γ e2 A U2 →
      WTyped Γ (.app e1 e2) B (fun i => U1 i + charge q * U2 i)
  | tapp {Γ : List (WTy R)} {e1 e2 : Usage.Tm} {U1 U2 : Nat → R} :
      WTyped Γ e1 .base U1 → WTyped Γ e2 .base U2 →
      WTyped Γ (.app e1 e2) .base (fun i => U1 i + U2 i)
  | sub {Γ : List (WTy R)} {e : Usage.Tm} {A : WTy R} {U U' : Nat → R} :
      WTyped Γ e A U → (∀ i, U i ≤ U' i) → WTyped Γ e A U'

/-! ## Semantics -/

/-- Reads of `ℓ` in a log, as a grade. -/
def cnt (L : List Nat) (ℓ : Nat) : R := ofCount (L.count ℓ)

theorem cnt_append (L L' : List Nat) (ℓ : Nat) :
    (cnt (L ++ L') ℓ : R) = cnt L ℓ + cnt L' ℓ := by
  simp only [cnt, List.count_append, ofCount_add]

theorem cnt_nil (ℓ : Nat) : (cnt [] ℓ : R) = zero := by
  simp only [cnt, List.count_nil, ofCount_zero]

/-- Values with footprints, as in `Tree.Usage.VR`. -/
def VR : WTy R → List Usage.Val → Usage.Val → (Nat → R) → Prop
  | .base, _, v, _ => ∃ t, v = .tree t
  | .arr q A B, H, v, F => ∃ env b, v = .clo env b ∧
      ∀ H1, Usage.Ext H H1 → ∀ a Fa, VR A H1 a Fa → ∀ r H2 L,
        Usage.Ev (H1 ++ [a]) (H1.length :: env) b r H2 L →
        ∃ Fr, VR B H2 r Fr ∧ ∀ ℓ, ℓ < H1.length → cnt L ℓ + Fr ℓ ≤ F ℓ + q * Fa ℓ

theorem VR.ext : ∀ {A : WTy R} {H H' : List Usage.Val} {v : Usage.Val} {F : Nat → R},
    VR A H v F → Usage.Ext H H' → VR A H' v F
  | .base, _, _, _, _, h, _ => h
  | .arr _ _ _, _, _, _, _, ⟨env, b, hv, h⟩, hx => ⟨env, b, hv, fun H1 h1 => h H1 (hx.trans h1)⟩

def pt (env : List Nat) (i ℓ : Nat) : R := cnt (env[i]?.toList) ℓ

def CtxR (H : List Usage.Val) (Γ : List (WTy R)) (env : List Nat) (Fs : Nat → Nat → R) : Prop :=
  ∀ i A, Γ[i]? = some A → ∃ ℓ v, env[i]? = some ℓ ∧ H[ℓ]? = some v ∧ VR A H v (Fs i)

theorem CtxR.ext {H H' : List Usage.Val} {Γ : List (WTy R)} {env : List Nat} {Fs : Nat → Nat → R}
    (h : CtxR H Γ env Fs) (hx : Usage.Ext H H') : CtxR H' Γ env Fs := by
  intro i A hA
  obtain ⟨ℓ, v, h1, h2, h3⟩ := h i A hA
  exact ⟨ℓ, v, h1, hx.get h2, h3.ext hx⟩

def cost (n : Nat) (U : Nat → R) (env : List Nat) (Fs : Nat → Nat → R) (ℓ : Nat) : R :=
  sum n (fun i => U i * (pt env i ℓ + Fs i ℓ))

def SemW (Γ : List (WTy R)) (e : Usage.Tm) (A : WTy R) (U : Nat → R) : Prop :=
  ∀ H env Fs, CtxR H Γ env Fs → ∀ v H' L, Usage.Ev H env e v H' L →
    ∃ Fr, VR A H' v Fr ∧ ∀ ℓ, ℓ < H.length → cnt L ℓ + Fr ℓ ≤ cost Γ.length U env Fs ℓ

theorem cost_mono {n : Nat} {U U' : Nat → R} (h : ∀ i, U i ≤ U' i) (env : List Nat)
    (Fs : Nat → Nat → R) (ℓ : Nat) : cost n U env Fs ℓ ≤ cost n U' env Fs ℓ :=
  sum_le fun i _ => mul_le_mul (h i) (le_refl _)

theorem cost_app (n : Nat) (U1 U2 : Nat → R) (q : R) (env : List Nat) (Fs : Nat → Nat → R)
    (ℓ : Nat) : cost n (fun i => U1 i + q * U2 i) env Fs ℓ
      = cost n U1 env Fs ℓ + q * cost n U2 env Fs ℓ := by
  simp only [cost, add_mul, mul_assoc]
  rw [sum_add, sum_mul]

theorem pt_cons_zero {n ℓ : Nat} {env : List Nat} (h : ℓ < n) : (pt (n :: env) 0 ℓ : R) = zero := by
  simp only [pt, cnt, List.getElem?_cons_zero, Option.toList, List.count_cons, List.count_nil]
  rw [ite_eq_right (by simp; omega)]
  exact ofCount_zero

/-! ## Soundness -/

/-- The value of a λ, with the footprint its captured variables cost. -/
theorem lam_value {Γ : List (WTy R)} {b : Usage.Tm} {A B : WTy R} {q : R} {U : Nat → R}
    (h : SemW (A :: Γ) b B U) (hq : U 0 ≤ q) {H : List Usage.Val} {env : List Nat}
    {Fs : Nat → Nat → R} (hρ : CtxR H Γ env Fs) :
    VR (.arr q A B) H (.clo env b) (fun ℓ => cost Γ.length (fun i => U (i + 1)) env Fs ℓ) := by
  refine ⟨env, b, rfl, fun H1 hx a Fa ha r H2 L hev => ?_⟩
  let Fs' : Nat → Nat → R := fun i => match i with
    | 0 => Fa
    | i + 1 => Fs i
  have hρ' : CtxR (H1 ++ [a]) (A :: Γ) (H1.length :: env) Fs' := by
    intro i A' hA'
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hA'
      subst hA'
      exact ⟨H1.length, a, rfl, by simp, ha.ext ⟨[a], rfl⟩⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hA'
      obtain ⟨ℓ, v, e1, e2, hv⟩ := hρ i A' hA'
      have hx' : Usage.Ext H (H1 ++ [a]) := hx.trans ⟨[a], rfl⟩
      exact ⟨ℓ, v, by simpa using e1, hx'.get e2, hv.ext hx'⟩
  obtain ⟨Fr, hr, hb⟩ := h _ _ _ hρ' r H2 L hev
  refine ⟨Fr, hr, fun ℓ hℓ => ?_⟩
  have hb' := hb ℓ (by simp; omega)
  simp only [cost, List.length_cons] at hb'
  rw [sum_succ] at hb'
  simp only [pt_cons_zero hℓ, zero_add] at hb'
  refine le_trans hb' ?_
  rw [add_comm]
  exact add_le_add (le_refl _) (mul_le_mul hq (le_refl _))

/-- **Soundness, for any grade algebra.** -/
theorem WTyped.sound {Γ : List (WTy R)} {e : Usage.Tm} {A : WTy R} {U : Nat → R}
    (h : WTyped Γ e A U) : SemW Γ e A U := by
  induction h with
  | @var Γ i A hA =>
    intro H env Fs hρ v H' L hev
    cases hev with
    | var h1 h2 =>
      obtain ⟨ℓ, v', e1, e2, hv⟩ := hρ i A hA
      rw [h1] at e1; cases e1
      rw [h2] at e2; cases e2
      refine ⟨Fs i, hv, fun ℓ' _ => ?_⟩
      have hi : i < Γ.length := by
        rcases Nat.lt_or_ge i Γ.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hA; cases hA
      simp only [cost]
      rw [sum_single hi (fun j => pt env j ℓ' + Fs j ℓ')]
      simp only [pt, h1, Option.toList]
      exact le_refl _
  | const Γ t =>
    intro H env Fs _ v H' L hev
    cases hev
    exact ⟨fun _ => zero, ⟨t, rfl⟩, fun ℓ _ => by
      show cnt [] ℓ + zero ≤ _
      rw [cnt_nil, zero_add]
      exact zero_le _⟩
  | lam _ hq ih =>
    intro H env Fs hρ v H' L hev
    cases hev
    refine ⟨_, lam_value ih hq hρ, fun ℓ _ => ?_⟩
    show cnt [] ℓ + _ ≤ _
    rw [cnt_nil, zero_add]
    exact le_refl _
  | @app Γ e1 e2 q A B U1 U2 _ _ ih1 ih2 =>
    intro H env Fs hρ v H' L hev
    cases hev with
    | app he1 he2 he3 =>
      obtain ⟨Ff, ⟨env', b', hv, hf⟩, hb1⟩ := ih1 _ _ _ hρ _ _ _ he1
      cases hv
      have hx1 := he1.ext
      have hx2 := he2.ext
      obtain ⟨Fa, ha, hb2⟩ := ih2 _ _ _ (hρ.ext hx1) _ _ _ he2
      obtain ⟨Fr, hr, hb3⟩ := hf _ hx2 _ _ ha _ _ _ he3
      refine ⟨Fr, hr, fun ℓ hℓ => ?_⟩
      have l1 := hx1.length_le
      have l2 := hx2.length_le
      have b1 := hb1 ℓ hℓ
      have b2 := hb2 ℓ (by omega)
      have b3 := hb3 ℓ (by omega)
      rw [cost_app, cnt_append, cnt_append]
      calc cnt _ ℓ + cnt _ ℓ + cnt _ ℓ + Fr ℓ
          ≤ cnt _ ℓ + cnt _ ℓ + (Ff ℓ + q * Fa ℓ) := by
            rw [add_assoc (cnt _ ℓ + cnt _ ℓ)]; exact add_le_add (le_refl _) b3
        _ = (cnt _ ℓ + Ff ℓ) + (cnt _ ℓ + q * Fa ℓ) := by
            rw [add_assoc, add_assoc, ← add_assoc (cnt _ ℓ) (Ff ℓ), add_comm (cnt _ ℓ) (Ff ℓ),
              add_assoc]
        _ ≤ _ := add_le_add b1 (le_trans (app_charge q _ _) (mul_le_mul (le_refl _) b2))
    | tapp he1 _ _ =>
      obtain ⟨_, ⟨_, _, hv, _⟩, _⟩ := ih1 _ _ _ hρ _ _ _ he1
      cases hv
  | @tapp Γ e1 e2 U1 U2 _ _ ih1 ih2 =>
    intro H env Fs hρ v H' L hev
    cases hev with
    | app he1 _ _ =>
      obtain ⟨_, ⟨_, hv⟩, _⟩ := ih1 _ _ _ hρ _ _ _ he1
      cases hv
    | tapp he1 he2 _ =>
      obtain ⟨F1, _, hb1⟩ := ih1 _ _ _ hρ _ _ _ he1
      have hx1 := he1.ext
      obtain ⟨F2, _, hb2⟩ := ih2 _ _ _ (hρ.ext hx1) _ _ _ he2
      refine ⟨fun _ => zero, ⟨_, rfl⟩, fun ℓ hℓ => ?_⟩
      have l1 := hx1.length_le
      have b1 := le_trans (le_add_right _ _) (hb1 ℓ hℓ)
      have b2 := le_trans (le_add_right _ _) (hb2 ℓ (by omega))
      have e : cost Γ.length (fun i => U1 i + U2 i) env Fs ℓ
          = cost Γ.length U1 env Fs ℓ + cost Γ.length U2 env Fs ℓ := by
        have := cost_app Γ.length U1 U2 one env Fs ℓ
        simp only [one_mul] at this
        exact this
      rw [e, cnt_append, add_zero]
      exact add_le_add b1 b2
  | sub _ hU ih =>
    intro H env Fs hρ v H' L hev
    obtain ⟨Fr, hr, hb⟩ := ih _ _ _ hρ _ _ _ hev
    exact ⟨Fr, hr, fun ℓ hℓ => le_trans (hb ℓ hℓ) (cost_mono hU env Fs ℓ)⟩

/-! ## What it guarantees -/

/-- **Each input is read at most its grade.** Inputs may have any type, as
long as their values carry no footprint of their own: trees, and closed
functions (`closed_fn_input`). -/
theorem inputs_bounded {vs : List Usage.Val} {Γ : List (WTy R)} (hΓ : Γ.length = vs.length)
    (hv : ∀ (i : Nat) A, Γ[i]? = some A → ∀ v, vs[i]? = some v → VR A vs v (fun _ => (zero : R)))
    {e : Usage.Tm} {A : WTy R} {U : Nat → R} (h : WTyped Γ e A U) {v : Usage.Val} {H : List Usage.Val}
    {L : List Nat} (hev : Usage.Ev vs (List.range vs.length) e v H L) :
    ∀ i, i < vs.length → (ofCount (L.count i) : R) ≤ U i := by
  intro i hi
  have hρ : CtxR vs Γ (List.range vs.length) (fun _ _ => (zero : R)) := by
    intro j A hA
    have hj : j < vs.length := by
      rw [← hΓ]
      rcases Nat.lt_or_ge j Γ.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hA; cases hA
    exact ⟨j, vs[j], by simp [hj], by simp [hj], hv j A hA _ (by simp [hj])⟩
  obtain ⟨Fr, _, hb⟩ := h.sound _ _ _ hρ _ _ _ hev
  have hb' := le_trans (le_add_right _ _) (hb i hi)
  have e : cost Γ.length U (List.range vs.length) (fun _ _ => (zero : R)) i = U i := by
    simp only [cost, hΓ]
    have step : ∀ j, j < vs.length →
        U j * (pt (List.range vs.length) j i + zero) = (if j = i then one else zero) * U j := by
      intro j hj
      simp only [pt, cnt, List.getElem?_range hj, Option.toList, List.count_cons, List.count_nil,
        add_zero]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl, one_mul]
        simp only [beq_self_eq_true, ite_true, Nat.zero_add, ofCount_one, mul_one]
      · rw [ite_eq_right (by simpa using hji), ite_eq_right hji, zero_mul]
        simp only [Nat.zero_add, ofCount_zero, mul_zero]
    have hs : ∀ m, m ≤ vs.length → sum m (fun j => U j * (pt (List.range vs.length) j i + zero))
        = sum m (fun j => (if j = i then one else zero) * U j) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih => simp only [sum, ih (by omega), step m (by omega)]
    rw [hs _ (Nat.le_refl _), sum_single hi U]
  rw [e] at hb'
  exact hb'

/-- **Closed functions are inputs with no footprint.** A λ typed in the empty
context is a closure that captures nothing. -/
theorem closed_fn_input {b : Usage.Tm} {A B : WTy R} {q : R} {U : Nat → R}
    (h : WTyped [A] b B U) (hq : U 0 ≤ q) (H : List Usage.Val) :
    VR (.arr q A B) H (.clo [] b) (fun _ => (zero : R)) := by
  have hv := lam_value h.sound hq (H := H) (env := []) (Fs := fun _ _ => zero)
    (fun i A hA => by simp at hA)
  simpa [cost, sum] using hv

/-- Trees as inputs. -/
theorem tree_inputs_bounded {ts : List Tree} {e : Usage.Tm} {A : WTy R} {U : Nat → R}
    (h : WTyped (List.replicate ts.length .base) e A U) {v : Usage.Val} {H : List Usage.Val} {L : List Nat}
    (hev : Usage.Ev (ts.map .tree) (List.range ts.length) e v H L) :
    ∀ i, i < ts.length → (ofCount (L.count i) : R) ≤ U i := by
  have := inputs_bounded (vs := ts.map .tree) (Γ := List.replicate ts.length .base)
    (by simp) (fun i A hA v hv => by
      simp only [List.getElem?_replicate] at hA
      split at hA
      · cases hA
        simp only [List.getElem?_map] at hv
        obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp hv
        exact ⟨t, rfl⟩
      · cases hA) h (by simpa using hev)
  simpa using this

/-! ## Instances -/

/-- `0 ≤ 1 ≤ ω`, with the call-by-value charge of `Tree.Usage`. -/
instance : GradeAlg Usage.Gr where
  zero := .zero
  one := .one
  ofCount := Usage.Gr.ofCount
  charge := Usage.Gr.atLeastOne
  le_refl := Usage.Gr.le_refl
  le_trans := Usage.Gr.le_trans
  zero_le := Usage.Gr.zero_le
  add_comm := Usage.Gr.add_comm
  add_assoc := Usage.Gr.add_assoc
  zero_add := Usage.Gr.zero_add
  mul_zero := Usage.Gr.mul_zero
  zero_mul := Usage.Gr.zero_mul
  one_mul := Usage.Gr.one_mul
  mul_one := fun a => by cases a <;> rfl
  mul_add := Usage.Gr.mul_add
  add_mul := Usage.Gr.add_mul
  mul_assoc := Usage.Gr.mul_assoc
  add_le_add := Usage.Gr.add_le_add
  mul_le_mul := Usage.Gr.mul_le_mul
  ofCount_zero := rfl
  ofCount_one := rfl
  ofCount_add := Usage.Gr.ofCount_add
  app_charge := Usage.Gr.app_charge

/-- **Exact counts.** A grade `n` bounds the reads by `n`: the number of
outputs a duplicator for that variable needs. -/
instance : GradeAlg Nat where
  zero := 0
  one := 1
  ofCount := id
  charge := fun q => max 1 q
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  zero_le := Nat.zero_le
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  mul_zero := Nat.mul_zero
  zero_mul := Nat.zero_mul
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul
  mul_assoc := Nat.mul_assoc
  add_le_add := Nat.add_le_add
  mul_le_mul := Nat.mul_le_mul
  ofCount_zero := rfl
  ofCount_one := rfl
  ofCount_add := fun _ _ => rfl
  app_charge := fun q c f => by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp
    · rw [Nat.max_eq_right h, Nat.mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left c h) _

/-- Exact counts: an input of grade `n` is read at most `n` times. -/
theorem exact_counts {ts : List Tree} {e : Usage.Tm} {A : WTy Nat} {U : Nat → Nat}
    (h : WTyped (List.replicate ts.length .base) e A U) {v : Usage.Val} {H : List Usage.Val} {L : List Nat}
    (hev : Usage.Ev (ts.map .tree) (List.range ts.length) e v H L) :
    ∀ i, i < ts.length → L.count i ≤ U i :=
  tree_inputs_bounded h hev

/-- Two grades at once. -/
structure Both (R S : Type) where
  fst : R
  snd : S

omit [GradeAlg R] in
theorem Both.ext' {S : Type} {a b : Both R S} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b := by
  cases a; cases b; simp only at h1 h2; subst h1 h2; rfl

instance {S : Type} [GradeAlg S] : GradeAlg (Both R S) where
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  mul a b := ⟨a.fst * b.fst, a.snd * b.snd⟩
  le a b := a.fst ≤ b.fst ∧ a.snd ≤ b.snd
  zero := ⟨zero, zero⟩
  one := ⟨one, one⟩
  ofCount n := ⟨ofCount n, ofCount n⟩
  charge q := ⟨charge q.fst, charge q.snd⟩
  le_refl _ := ⟨le_refl _, le_refl _⟩
  le_trans h1 h2 := ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩
  zero_le _ := ⟨zero_le _, zero_le _⟩
  add_comm _ _ := Both.ext' (add_comm _ _) (add_comm _ _)
  add_assoc _ _ _ := Both.ext' (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Both.ext' (zero_add _) (zero_add _)
  mul_zero _ := Both.ext' (mul_zero _) (mul_zero _)
  zero_mul _ := Both.ext' (zero_mul _) (zero_mul _)
  one_mul _ := Both.ext' (one_mul _) (one_mul _)
  mul_one _ := Both.ext' (mul_one _) (mul_one _)
  mul_add _ _ _ := Both.ext' (mul_add _ _ _) (mul_add _ _ _)
  add_mul _ _ _ := Both.ext' (add_mul _ _ _) (add_mul _ _ _)
  mul_assoc _ _ _ := Both.ext' (mul_assoc _ _ _) (mul_assoc _ _ _)
  add_le_add h1 h2 := ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩
  mul_le_mul h1 h2 := ⟨mul_le_mul h1.1 h2.1, mul_le_mul h1.2 h2.2⟩
  ofCount_zero := Both.ext' ofCount_zero ofCount_zero
  ofCount_one := Both.ext' ofCount_one ofCount_one
  ofCount_add _ _ := Both.ext' (ofCount_add _ _) (ofCount_add _ _)
  app_charge _ _ _ := ⟨app_charge _ _ _, app_charge _ _ _⟩

/-! ## `Tree.Usage` is the instance at `0 ≤ 1 ≤ ω` -/

/-- Types of `Tree.Usage` as types over `Usage.Gr`. -/
def ofU : Usage.UTy → WTy Usage.Gr
  | .base => .base
  | .arr q A B => .arr q (ofU A) (ofU B)

theorem _root_.TreeCalculus.Tree.Usage.UTyped.toG {Γ : List Usage.UTy} {e : Usage.Tm} {A : Usage.UTy}
    {U : Nat → Usage.Gr} (h : Usage.UTyped Γ e A U) : WTyped (Γ.map ofU) e (ofU A) U := by
  induction h with
  | var hA => exact .var (by simp [hA])
  | const Γ t => exact .const _ t
  | lam _ hU ih => exact .lam ih hU
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | tapp _ _ ih1 ih2 => exact .tapp ih1 ih2
  | sub _ hU ih => exact .sub ih hU

end Graded
end Tree
end TreeCalculus

/-
# Usage grades: an input of grade 1 is read at most once

disp's design puts a usage grade on function types (`RUST_IC_NET_DESIGN.md`
§7: 0 erase, 1 linear, ω shared) and lowers it to the kind of duplicator the
interaction net uses. This module proves the property that lowering relies
on, for a small call-by-value language whose constants are trees.

The point is closures. A variable that occurs once in the source can still be
read many times at run time, if a closure that captures it is called many
times; in a net, that is a duplicator arriving through the closure. So the
evaluator records every read of the heap, closures capture locations rather
than values, and the theorem counts reads made from inside closures however
often they are called.

* `Gr`                      grades `0 ≤ 1 ≤ ω`, with saturating `+` and `·`
* `Tm`, `Val`, `Ev`         terms, values, evaluation with a heap and a log of reads
* `UTy`, `UTyped`           types `A →q B` and the graded judgement: application
                            charges the argument's usage `q` times (at least once,
                            since evaluation is call by value)
* `UTyped.sound`            every derivation is sound for the read-counting semantics
* `inputs_bounded`          **each input is read at most as often as its grade allows**
* `twice_not_linear`        a closure that captures an input and is called twice
                            reads the input twice, so no derivation gives that input grade 1
-/
import TreeCalculus.Parallel

namespace TreeCalculus
namespace Tree
namespace Usage

/-! ## Grades -/

/-- Usage grades: not used, used at most once, used any number of times. -/
inductive Gr where
  | zero
  | one
  | omega
  deriving DecidableEq

namespace Gr

def rank : Gr → Nat
  | zero => 0
  | one => 1
  | omega => 2

/-- Addition saturates: two uses of something used once is many uses. -/
def add : Gr → Gr → Gr
  | zero, q => q
  | q, zero => q
  | _, _ => omega

def mul : Gr → Gr → Gr
  | zero, _ => zero
  | _, zero => zero
  | one, q => q
  | omega, _ => omega

instance : Add Gr := ⟨add⟩
instance : Mul Gr := ⟨mul⟩
instance : LE Gr := ⟨fun a b => a.rank ≤ b.rank⟩
instance (a b : Gr) : Decidable (a ≤ b) := Nat.decLe a.rank b.rank

/-- A count of reads, as a grade. -/
def ofCount : Nat → Gr
  | 0 => zero
  | 1 => one
  | _ + 2 => omega

/-- Call by value evaluates an argument once even when it is not used. -/
def atLeastOne : Gr → Gr
  | zero => one
  | q => q

theorem le_refl (a : Gr) : a ≤ a := Nat.le_refl _
theorem le_trans {a b c : Gr} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Nat.le_trans h1 h2
theorem zero_le (a : Gr) : zero ≤ a := Nat.zero_le _
theorem add_comm (a b : Gr) : a + b = b + a := by cases a <;> cases b <;> rfl
theorem add_assoc (a b c : Gr) : a + b + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem zero_add (a : Gr) : zero + a = a := by cases a <;> rfl
theorem add_zero (a : Gr) : a + zero = a := by cases a <;> rfl
theorem mul_zero (a : Gr) : a * zero = zero := by cases a <;> rfl
theorem zero_mul (a : Gr) : zero * a = zero := by cases a <;> rfl
theorem one_mul (a : Gr) : one * a = a := by cases a <;> rfl
theorem mul_add (a b c : Gr) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem add_mul (a b c : Gr) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem mul_assoc (a b c : Gr) : a * b * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl
instance : @Trans Gr Gr Gr LE.le LE.le LE.le := ⟨le_trans⟩

theorem add_le_add {a b c d : Gr} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem mul_le_mul {a b c d : Gr} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  revert h1 h2; cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem le_add_right (a b : Gr) : a ≤ a + b := by cases a <;> cases b <;> decide

/-- What one evaluation and `q` uses cost, at most what `atLeastOne q` uses do. -/
theorem app_charge (q c f : Gr) : c + q * f ≤ q.atLeastOne * (c + f) := by
  cases q <;> cases c <;> cases f <;> decide

theorem ofCount_add (a b : Nat) : ofCount (a + b) = ofCount a + ofCount b := by
  match a, b with
  | 0, b => rw [Nat.zero_add]; exact (zero_add _).symm
  | a + 2, b =>
    rw [show a + 2 + b = (a + b) + 2 by omega]
    cases ofCount b <;> rfl
  | a, b + 2 =>
    rw [show a + (b + 2) = (a + b) + 2 by omega]
    cases ofCount a <;> rfl
  | 1, 0 => rfl
  | 1, 1 => rfl

theorem ofCount_le_one {n : Nat} (h : ofCount n ≤ one) : n ≤ 1 := by
  match n, h with
  | 0, _ => omega
  | 1, _ => omega
  | _ + 2, h => exact absurd h (show ¬ (omega ≤ one) by decide)

/-- A grade, read as a bound on a count. -/
def Bound : Gr → Nat → Prop
  | zero, n => n = 0
  | one, n => n ≤ 1
  | omega, _ => True

theorem bound_of_le {n : Nat} {q : Gr} (h : ofCount n ≤ q) : Bound q n := by
  match q, n, h with
  | zero, 0, _ => rfl
  | zero, 1, h => exact absurd h (show ¬ (one ≤ zero) by decide)
  | zero, _ + 2, h => exact absurd h (show ¬ (omega ≤ zero) by decide)
  | one, n, h => exact ofCount_le_one h
  | omega, _, _ => trivial

/-- Finite sums of grades. -/
def sum : Nat → (Nat → Gr) → Gr
  | 0, _ => zero
  | n + 1, f => sum n f + f n

theorem sum_add (n : Nat) (f g : Nat → Gr) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum, ih]
    rw [add_assoc, add_assoc, ← add_assoc (f n), add_comm (f n) (sum n g), add_assoc]

theorem sum_mul (n : Nat) (q : Gr) (f : Nat → Gr) : sum n (fun i => q * f i) = q * sum n f := by
  induction n with
  | zero => exact (mul_zero q).symm
  | succ n ih => simp only [sum, ih, mul_add]

theorem sum_le {n : Nat} {f g : Nat → Gr} (h : ∀ i, i < n → f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

/-- Peeling off the first term. -/
theorem sum_succ (n : Nat) (f : Nat → Gr) : sum (n + 1) f = f 0 + sum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [sum]; rw [zero_add, add_zero]
  | succ n ih =>
    rw [sum, ih, sum, add_assoc]

/-- A sum against a unit vector picks out one term. -/
theorem sum_single {n i : Nat} (hi : i < n) (f : Nat → Gr) :
    sum n (fun j => (if j = i then one else zero) * f j) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sum]
    by_cases h : n = i
    · subst h
      have : sum n (fun j => (if j = n then one else zero) * f j) = zero := by
        have hz : ∀ m, m ≤ n → sum m (fun j => (if j = n then one else zero) * f j) = zero := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [sum, ihm (by omega), ite_eq_right (show m ≠ n by omega)]
            rfl
        exact hz n (Nat.le_refl n)
      rw [this, ite_eq_left rfl, one_mul, zero_add]
    · rw [ih (by omega), ite_eq_right h, zero_mul, add_zero]

end Gr

open Gr

/-! ## The language and its read-counting evaluator -/

/-- Terms, with de Bruijn indices. Constants are trees; a tree applied to a
tree runs `Tree.Eval`. -/
inductive Tm where
  | var : Nat → Tm
  | const : Tree → Tm
  | app : Tm → Tm → Tm
  | lam : Tm → Tm

/-- Values: trees, and closures that capture heap locations. -/
inductive Val where
  | tree : Tree → Val
  | clo : List Nat → Tm → Val

/-- Evaluation on a heap `H`, with an environment of heap locations. It
returns the value, the final heap and the list of locations read, in order.
Calling a closure stores the argument at a fresh location. -/
inductive Ev : List Val → List Nat → Tm → Val → List Val → List Nat → Prop where
  | var {H env i ℓ v} : env[i]? = some ℓ → H[ℓ]? = some v → Ev H env (.var i) v H [ℓ]
  | const (H env t) : Ev H env (.const t) (.tree t) H []
  | lam (H env b) : Ev H env (.lam b) (.clo env b) H []
  | app {H env e1 e2 env' b a r H1 H2 H3 L1 L2 L3} :
      Ev H env e1 (.clo env' b) H1 L1 → Ev H1 env e2 a H2 L2 →
      Ev (H2 ++ [a]) (H2.length :: env') b r H3 L3 →
      Ev H env (.app e1 e2) r H3 (L1 ++ L2 ++ L3)
  | tapp {H env e1 e2 f a r H1 H2 L1 L2} :
      Ev H env e1 (.tree f) H1 L1 → Ev H1 env e2 (.tree a) H2 L2 → Eval f a r →
      Ev H env (.app e1 e2) (.tree r) H2 (L1 ++ L2)

/-- The heap only grows. -/
def Ext (H H' : List Val) : Prop := ∃ T, H' = H ++ T

theorem Ext.refl (H : List Val) : Ext H H := ⟨[], (List.append_nil H).symm⟩

theorem Ext.trans {H1 H2 H3 : List Val} (h1 : Ext H1 H2) (h2 : Ext H2 H3) : Ext H1 H3 := by
  obtain ⟨T1, rfl⟩ := h1
  obtain ⟨T2, rfl⟩ := h2
  exact ⟨T1 ++ T2, List.append_assoc _ _ _⟩

theorem Ext.length_le {H H' : List Val} (h : Ext H H') : H.length ≤ H'.length := by
  obtain ⟨T, rfl⟩ := h
  simp

theorem Ext.get {H H' : List Val} (h : Ext H H') {ℓ : Nat} {v : Val} (hv : H[ℓ]? = some v) :
    H'[ℓ]? = some v := by
  obtain ⟨T, rfl⟩ := h
  have hl : ℓ < H.length := by
    rcases Nat.lt_or_ge ℓ H.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hv; cases hv
  rw [List.getElem?_append_left hl]
  exact hv

theorem Ev.ext {H env e v H' L} (h : Ev H env e v H' L) : Ext H H' := by
  induction h with
  | var _ _ => exact Ext.refl _
  | const => exact Ext.refl _
  | lam => exact Ext.refl _
  | app _ _ _ ih1 ih2 ih3 => exact ih1.trans (ih2.trans (Ext.trans ⟨_, rfl⟩ ih3))
  | tapp _ _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Types and the graded judgement -/

/-- Types: trees, and functions that use their argument with grade `q`. -/
inductive UTy where
  | base : UTy
  | arr : Gr → UTy → UTy → UTy

/-- The graded judgement `Γ ⊢ e : A` with usage `U`: `U i` bounds how much `e`
uses variable `i`. -/
inductive UTyped : List UTy → Tm → UTy → (Nat → Gr) → Prop where
  | var {Γ : List UTy} {i : Nat} {A : UTy} :
      Γ[i]? = some A → UTyped Γ (.var i) A (fun j => if j = i then one else zero)
  | const (Γ : List UTy) (t : Tree) : UTyped Γ (.const t) .base (fun _ => zero)
  | lam {Γ : List UTy} {b : Tm} {A B : UTy} {q : Gr} {U : Nat → Gr} :
      UTyped (A :: Γ) b B U → U 0 ≤ q → UTyped Γ (.lam b) (.arr q A B) (fun i => U (i + 1))
  | app {Γ : List UTy} {e1 e2 : Tm} {q : Gr} {A B : UTy} {U1 U2 : Nat → Gr} :
      UTyped Γ e1 (.arr q A B) U1 → UTyped Γ e2 A U2 →
      UTyped Γ (.app e1 e2) B (fun i => U1 i + q.atLeastOne * U2 i)
  | tapp {Γ : List UTy} {e1 e2 : Tm} {U1 U2 : Nat → Gr} :
      UTyped Γ e1 .base U1 → UTyped Γ e2 .base U2 →
      UTyped Γ (.app e1 e2) .base (fun i => U1 i + U2 i)
  | sub {Γ : List UTy} {e : Tm} {A : UTy} {U U' : Nat → Gr} :
      UTyped Γ e A U → (∀ i, U i ≤ U' i) → UTyped Γ e A U'

/-! ## The semantics: values with footprints -/

/-- Reads of `ℓ` in a log, as a grade. -/
def cnt (L : List Nat) (ℓ : Nat) : Gr := ofCount (L.count ℓ)

theorem cnt_nil (ℓ : Nat) : cnt [] ℓ = zero := rfl

theorem cnt_append (L L' : List Nat) (ℓ : Nat) : cnt (L ++ L') ℓ = cnt L ℓ + cnt L' ℓ := by
  simp only [cnt, List.count_append, ofCount_add]

/-- A value of type `A` on heap `H`, with footprint `F`: `F ℓ` bounds the reads
of `ℓ` that one use of the value can cause. A closure of type `A →q B` may be
called on any later heap; the call's reads of older locations, plus the
footprint of its result, are bounded by the closure's footprint plus `q`
times the argument's. -/
def VR : UTy → List Val → Val → (Nat → Gr) → Prop
  | .base, _, v, _ => ∃ t, v = .tree t
  | .arr q A B, H, v, F => ∃ env b, v = .clo env b ∧
      ∀ H1, Ext H H1 → ∀ a Fa, VR A H1 a Fa → ∀ r H2 L,
        Ev (H1 ++ [a]) (H1.length :: env) b r H2 L →
        ∃ Fr, VR B H2 r Fr ∧ ∀ ℓ, ℓ < H1.length → cnt L ℓ + Fr ℓ ≤ F ℓ + q * Fa ℓ

theorem VR.ext : ∀ {A : UTy} {H H' : List Val} {v : Val} {F : Nat → Gr},
    VR A H v F → Ext H H' → VR A H' v F
  | .base, _, _, _, _, h, _ => h
  | .arr _ _ _, _, _, _, _, ⟨env, b, hv, h⟩, hx => ⟨env, b, hv, fun H1 h1 => h H1 (hx.trans h1)⟩

/-- One read of variable `i`, at location `ℓ`. -/
def pt (env : List Nat) (i ℓ : Nat) : Gr := cnt (env[i]?.toList) ℓ

/-- Each variable carries a value of its type with a footprint. -/
def CtxR (H : List Val) (Γ : List UTy) (env : List Nat) (Fs : Nat → Nat → Gr) : Prop :=
  ∀ i A, Γ[i]? = some A → ∃ ℓ v, env[i]? = some ℓ ∧ H[ℓ]? = some v ∧ VR A H v (Fs i)

theorem CtxR.ext {H H' : List Val} {Γ : List UTy} {env : List Nat} {Fs : Nat → Nat → Gr}
    (h : CtxR H Γ env Fs) (hx : Ext H H') : CtxR H' Γ env Fs := by
  intro i A hA
  obtain ⟨ℓ, v, h1, h2, h3⟩ := h i A hA
  exact ⟨ℓ, v, h1, hx.get h2, h3.ext hx⟩

/-- What usage `U` costs at location `ℓ`: each use of variable `i` reads its
location once and may cause the reads in its value's footprint. -/
def cost (n : Nat) (U : Nat → Gr) (env : List Nat) (Fs : Nat → Nat → Gr) (ℓ : Nat) : Gr :=
  sum n (fun i => U i * (pt env i ℓ + Fs i ℓ))

/-- Semantic typing: the reads of older locations made by the evaluation,
plus the footprint of the result, are within what the usage pays for. -/
def SemU (Γ : List UTy) (e : Tm) (A : UTy) (U : Nat → Gr) : Prop :=
  ∀ H env Fs, CtxR H Γ env Fs → ∀ v H' L, Ev H env e v H' L →
    ∃ Fr, VR A H' v Fr ∧ ∀ ℓ, ℓ < H.length → cnt L ℓ + Fr ℓ ≤ cost Γ.length U env Fs ℓ

/-! ## Soundness -/

theorem lt_of_get {Γ : List UTy} {i : Nat} {A : UTy} (h : Γ[i]? = some A) : i < Γ.length := by
  rcases Nat.lt_or_ge i Γ.length with hl | hl
  · exact hl
  · rw [List.getElem?_eq_none hl] at h; cases h

theorem SemU.var {Γ : List UTy} {i : Nat} {A : UTy} (hA : Γ[i]? = some A) :
    SemU Γ (.var i) A (fun j => if j = i then one else zero) := by
  intro H env Fs hρ v H' L hev
  cases hev with
  | var h1 h2 =>
    obtain ⟨ℓ, v', e1, e2, hv⟩ := hρ i A hA
    rw [h1] at e1
    cases e1
    rw [h2] at e2
    cases e2
    refine ⟨Fs i, hv, fun ℓ' _ => ?_⟩
    simp only [cost]
    rw [sum_single (lt_of_get hA) (fun j => pt env j ℓ' + Fs j ℓ')]
    simp only [pt, h1, Option.toList]
    exact le_refl _

theorem SemU.const (Γ : List UTy) (t : Tree) : SemU Γ (.const t) .base (fun _ => zero) := by
  intro H env Fs _ v H' L hev
  cases hev
  exact ⟨fun _ => zero, ⟨t, rfl⟩, fun ℓ _ => by
    show cnt [] ℓ + zero ≤ _
    rw [cnt_nil, zero_add]
    exact zero_le _⟩

theorem pt_cons_zero {n ℓ : Nat} {env : List Nat} (h : ℓ < n) : pt (n :: env) 0 ℓ = zero := by
  simp only [pt, cnt, List.getElem?_cons_zero, Option.toList, List.count_cons, List.count_nil]
  rw [ite_eq_right (by simp; omega)]
  rfl

theorem SemU.lam {Γ : List UTy} {b : Tm} {A B : UTy} {q : Gr} {U : Nat → Gr}
    (h : SemU (A :: Γ) b B U) (hq : U 0 ≤ q) :
    SemU Γ (.lam b) (.arr q A B) (fun i => U (i + 1)) := by
  intro H env Fs hρ v H' L hev
  cases hev
  let F : Nat → Gr := fun ℓ => cost Γ.length (fun i => U (i + 1)) env Fs ℓ
  refine ⟨F, ⟨env, b, rfl, fun H1 hx a Fa ha r H2 L hev => ?_⟩, fun ℓ _ => ?_⟩
  · let Fs' : Nat → Nat → Gr := fun i => match i with
      | 0 => Fa
      | i + 1 => Fs i
    have hρ' : CtxR (H1 ++ [a]) (A :: Γ) (H1.length :: env) Fs' := by
      intro i A' hA'
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hA'
        subst hA'
        refine ⟨H1.length, a, rfl, by simp, ha.ext ⟨[a], rfl⟩⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hA'
        obtain ⟨ℓ, v, e1, e2, hv⟩ := hρ i A' hA'
        have hx' : Ext H (H1 ++ [a]) := hx.trans ⟨[a], rfl⟩
        exact ⟨ℓ, v, by simpa using e1, hx'.get e2, hv.ext hx'⟩
    obtain ⟨Fr, hr, hb⟩ := h _ _ _ hρ' r H2 L hev
    refine ⟨Fr, hr, fun ℓ hℓ => ?_⟩
    have hb' := hb ℓ (by simp; omega)
    simp only [cost, List.length_cons] at hb'
    rw [sum_succ] at hb'
    simp only [pt_cons_zero hℓ, zero_add] at hb'
    refine le_trans hb' ?_
    rw [add_comm]
    refine add_le_add (le_refl _) (mul_le_mul hq (le_refl _))
  · show cnt [] ℓ + F ℓ ≤ _
    rw [cnt_nil, zero_add]
    exact le_refl _

theorem cost_mono {n : Nat} {U U' : Nat → Gr} (h : ∀ i, U i ≤ U' i) (env : List Nat)
    (Fs : Nat → Nat → Gr) (ℓ : Nat) : cost n U env Fs ℓ ≤ cost n U' env Fs ℓ :=
  sum_le fun i _ => mul_le_mul (h i) (le_refl _)

theorem cost_app (n : Nat) (U1 U2 : Nat → Gr) (q : Gr) (env : List Nat) (Fs : Nat → Nat → Gr)
    (ℓ : Nat) : cost n (fun i => U1 i + q * U2 i) env Fs ℓ = cost n U1 env Fs ℓ + q * cost n U2 env Fs ℓ := by
  simp only [cost, add_mul, mul_assoc]
  rw [sum_add, sum_mul]

theorem SemU.app {Γ : List UTy} {e1 e2 : Tm} {q : Gr} {A B : UTy} {U1 U2 : Nat → Gr}
    (h1 : SemU Γ e1 (.arr q A B) U1) (h2 : SemU Γ e2 A U2) :
    SemU Γ (.app e1 e2) B (fun i => U1 i + q.atLeastOne * U2 i) := by
  intro H env Fs hρ v H' L hev
  cases hev with
  | app he1 he2 he3 =>
    obtain ⟨Ff, ⟨env', b', hv, hf⟩, hb1⟩ := h1 _ _ _ hρ _ _ _ he1
    cases hv
    have hx1 := he1.ext
    have hx2 := he2.ext
    obtain ⟨Fa, ha, hb2⟩ := h2 _ _ _ (hρ.ext hx1) _ _ _ he2
    obtain ⟨Fr, hr, hb3⟩ := hf _ hx2 _ _ ha _ _ _ he3
    refine ⟨Fr, hr, fun ℓ hℓ => ?_⟩
    have l1 := hx1.length_le
    have l2 := hx2.length_le
    have b1 := hb1 ℓ hℓ
    have b2 := hb2 ℓ (by omega)
    have b3 := hb3 ℓ (by omega)
    rw [cost_app, cnt_append, cnt_append]
    -- reads of e1, e2 and the call, plus the result's footprint
    calc cnt _ ℓ + cnt _ ℓ + cnt _ ℓ + Fr ℓ
        ≤ cnt _ ℓ + cnt _ ℓ + (Ff ℓ + q * Fa ℓ) := by
          rw [add_assoc (cnt _ ℓ + cnt _ ℓ)]; exact add_le_add (le_refl _) b3
      _ = (cnt _ ℓ + Ff ℓ) + (cnt _ ℓ + q * Fa ℓ) := by
          rw [add_assoc, add_assoc, ← add_assoc (cnt _ ℓ) (Ff ℓ), add_comm (cnt _ ℓ) (Ff ℓ),
            add_assoc]
      _ ≤ _ := add_le_add b1 (le_trans (app_charge q _ _) (mul_le_mul (le_refl _) b2))
  | tapp he1 _ _ =>
    obtain ⟨_, ⟨_, _, hv, _⟩, _⟩ := h1 _ _ _ hρ _ _ _ he1
    cases hv

theorem SemU.tapp {Γ : List UTy} {e1 e2 : Tm} {U1 U2 : Nat → Gr}
    (h1 : SemU Γ e1 .base U1) (h2 : SemU Γ e2 .base U2) :
    SemU Γ (.app e1 e2) .base (fun i => U1 i + U2 i) := by
  intro H env Fs hρ v H' L hev
  cases hev with
  | app he1 _ _ =>
    obtain ⟨_, ⟨_, hv⟩, _⟩ := h1 _ _ _ hρ _ _ _ he1
    cases hv
  | tapp he1 he2 _ =>
    obtain ⟨F1, _, hb1⟩ := h1 _ _ _ hρ _ _ _ he1
    have hx1 := he1.ext
    obtain ⟨F2, _, hb2⟩ := h2 _ _ _ (hρ.ext hx1) _ _ _ he2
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

theorem SemU.sub {Γ : List UTy} {e : Tm} {A : UTy} {U U' : Nat → Gr} (h : SemU Γ e A U)
    (hU : ∀ i, U i ≤ U' i) : SemU Γ e A U' := by
  intro H env Fs hρ v H' L hev
  obtain ⟨Fr, hr, hb⟩ := h _ _ _ hρ _ _ _ hev
  exact ⟨Fr, hr, fun ℓ hℓ => le_trans (hb ℓ hℓ) (cost_mono hU env Fs ℓ)⟩

/-- **Soundness of the graded judgement.** -/
theorem UTyped.sound {Γ : List UTy} {e : Tm} {A : UTy} {U : Nat → Gr} (h : UTyped Γ e A U) :
    SemU Γ e A U := by
  induction h with
  | var hA => exact SemU.var hA
  | const Γ t => exact SemU.const Γ t
  | lam _ hq ih => exact SemU.lam ih hq
  | app _ _ ih1 ih2 => exact SemU.app ih1 ih2
  | tapp _ _ ih1 ih2 => exact SemU.tapp ih1 ih2
  | sub _ hU ih => exact SemU.sub ih hU

/-! ## What it guarantees -/

/-- **Each input is read at most as often as its grade allows.** A program
typed with `n` tree inputs, run on a heap holding them at locations
`0, …, n - 1`, reads location `i` within the bound of `U i`: never if `U i` is
`0`, at most once if it is `1`. Reads made by closures count, however often
the closures are called. -/
theorem inputs_bounded {ts : List Tree} {e : Tm} {A : UTy} {U : Nat → Gr}
    (h : UTyped (List.replicate ts.length .base) e A U) {v : Val} {H : List Val} {L : List Nat}
    (hev : Ev (ts.map .tree) (List.range ts.length) e v H L) :
    ∀ i, i < ts.length → Bound (U i) (L.count i) := by
  intro i hi
  have hρ : CtxR (ts.map .tree) (List.replicate ts.length .base) (List.range ts.length)
      (fun _ _ => zero) := by
    intro j A hA
    have hj : j < ts.length := by simpa using lt_of_get hA
    simp only [List.getElem?_replicate, hj, ite_true, Option.some.injEq] at hA
    subst hA
    exact ⟨j, .tree ts[j], by simp [hj], by simp [hj], ts[j], rfl⟩
  obtain ⟨Fr, _, hb⟩ := h.sound _ _ _ hρ _ _ _ hev
  have hb' := le_trans (le_add_right _ _) (hb i (by simpa using hi))
  have e : cost (List.replicate ts.length UTy.base).length U (List.range ts.length)
      (fun _ _ => zero) i = U i := by
    simp only [cost, List.length_replicate]
    have : ∀ j, j < ts.length →
        U j * (pt (List.range ts.length) j i + zero) = (if j = i then one else zero) * U j := by
      intro j hj
      simp only [pt, cnt, List.getElem?_range hj, Option.toList, List.count_cons, List.count_nil,
        add_zero]
      by_cases hji : j = i
      · subst hji; simp only [beq_self_eq_true, ite_true, ofCount]
        cases U j <;> rfl
      · rw [ite_eq_right hji, ite_eq_right (by simpa using hji)]
        cases U j <;> rfl
    have hs : sum ts.length (fun j => U j * (pt (List.range ts.length) j i + zero))
        = sum ts.length (fun j => (if j = i then one else zero) * U j) := by
      have hgen : ∀ m, m ≤ ts.length → sum m (fun j => U j * (pt (List.range ts.length) j i + zero))
          = sum m (fun j => (if j = i then one else zero) * U j) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih => simp only [sum, ih (by omega), this m (by omega)]
      exact hgen _ (Nat.le_refl _)
    rw [hs, sum_single hi U]
  rw [e] at hb'
  exact bound_of_le hb'

/-! ## The bound has teeth: a closure called twice -/

/-- `λz. x`, where `x` is the input. -/
def captureX : Tm := .lam (.var 1)

/-- `λf. △ (f △) (f △)`: call the function twice and keep both answers. -/
def callTwice : Tm :=
  .lam (.app (.app (.const leaf) (.app (.var 0) (.const leaf))) (.app (.var 0) (.const leaf)))

/-- The input occurs once in the source, but this program reads it twice. -/
theorem callTwice_reads_twice (t : Tree) :
    ∃ v H L, Ev [.tree t] [0] (.app callTwice captureX) v H L ∧ L.count 0 = 2 := by
  let H2 : List Val := [.tree t, .clo [0] (.var 1)]
  let H3 : List Val := H2 ++ [.tree leaf]
  let H4 : List Val := H3 ++ [.tree leaf]
  have call1 : Ev H2 [1, 0] (.app (.var 0) (.const leaf)) (.tree t) H3 ([1] ++ [] ++ [0]) :=
    .app (.var rfl rfl) (.const _ _ _) (.var rfl rfl)
  have call2 : Ev H3 [1, 0] (.app (.var 0) (.const leaf)) (.tree t) H4 ([1] ++ [] ++ [0]) :=
    .app (.var rfl rfl) (.const _ _ _) (.var rfl rfl)
  have body : Ev H2 [1, 0]
      (.app (.app (.const leaf) (.app (.var 0) (.const leaf))) (.app (.var 0) (.const leaf)))
      (.tree (fork t t)) H4 (([] ++ ([1] ++ [] ++ [0])) ++ ([1] ++ [] ++ [0])) :=
    .tapp (.tapp (.const _ _ _) call1 (Eval.leaf _)) call2 (Eval.stem _ _)
  exact ⟨_, _, _, .app (.lam _ _ _) (.lam _ _ _) body, by decide⟩

/-- **So no derivation gives the input grade 1.** The input occurs once in the
source; the closure that captures it is called twice. -/
theorem twice_not_linear {A : UTy} {U : Nat → Gr}
    (h : UTyped [.base] (.app callTwice captureX) A U) : U 0 = omega := by
  obtain ⟨v, H, L, hev, hc⟩ := callTwice_reads_twice leaf
  have := inputs_bounded (ts := [leaf]) h hev 0 (by decide)
  rw [hc] at this
  revert this
  cases U 0 <;> simp [Bound]

end Usage
end Tree
end TreeCalculus

import TreeCalculus.Effective

namespace TreeCalculus

universe u v

/-! ## The resource reading: copying is the only source of growth

The S rule is the only rule that duplicates. An evaluation that never uses
it runs in time linear in its input and cannot produce anything larger than
its input. Each use of S at most doubles what can be produced. -/

theorem grow_fork {m r yu v A B S : Nat} (hA : 1 ≤ A) (h1 : m ≤ yu * A)
    (h2 : r ≤ (m + v) * B) (hS : yu + v ≤ S) : r ≤ S * (A * B) := by
  have h3 : m + v ≤ (yu + v) * A := by
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 (Nat.le_mul_of_pos_right v hA)
  calc r ≤ (m + v) * B := h2
    _ ≤ ((yu + v) * A) * B := Nat.mul_le_mul_right B h3
    _ = (yu + v) * (A * B) := Nat.mul_assoc _ _ _
    _ ≤ S * (A * B) := Nat.mul_le_mul_right _ hS

theorem grow_s {p q r xz yz A B C S : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) (h1 : p ≤ xz * A)
    (h2 : q ≤ yz * B) (h3 : r ≤ (p + q) * C) (hS : xz + yz ≤ 2 * S) :
    r ≤ S * (A * B * C * 2) := by
  have e1 : p ≤ xz * (A * B) :=
    Nat.le_trans h1 (Nat.mul_le_mul_left xz (Nat.le_mul_of_pos_right A hB))
  have e2 : q ≤ yz * (A * B) :=
    Nat.le_trans h2 (Nat.mul_le_mul_left yz (Nat.le_mul_of_pos_left B hA))
  have e3 : p + q ≤ (xz + yz) * (A * B) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add e1 e2
  calc r ≤ (p + q) * C := h3
    _ ≤ ((xz + yz) * (A * B)) * C := Nat.mul_le_mul_right C e3
    _ ≤ ((2 * S) * (A * B)) * C := Nat.mul_le_mul_right C (Nat.mul_le_mul_right _ hS)
    _ = S * (A * B * C * 2) := by ac_rfl

namespace Tree

/-- **Each copy at most doubles.** The size of a result is bounded by the
size of the input times two to the number of uses of the S rule. -/
theorem EvalS.size_le {a b r : Tree} {k : Nat} (h : EvalS a b r k) :
    size r ≤ (size a + size b) * 2 ^ k := by
  induction h with
  | leaf z => simp only [size, Nat.pow_zero, Nat.mul_one]; omega
  | stem u z => simp only [size, Nat.pow_zero, Nat.mul_one]; omega
  | k y z => simp only [size, Nat.pow_zero, Nat.mul_one]; omega
  | @s x y z xz yz r n1 n2 n3 _ _ _ ih1 ih2 ih3 =>
    have h := grow_s (S := size (Tree.fork (Tree.stem x) y) + size z) (Nat.one_le_two_pow (n := n1))
      (Nat.one_le_two_pow (n := n2)) ih1 ih2 ih3 (by simp only [size]; omega)
    rw [show 2 ^ (n1 + n2 + n3 + 1) = 2 ^ n1 * 2 ^ n2 * 2 ^ n3 * 2 by
      rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add]]
    exact h
  | tleaf w x y => simp only [size, Nat.pow_zero, Nat.mul_one]; omega
  | tstem _ ih => exact Nat.le_trans ih (Nat.mul_le_mul_right _ (by simp only [size]; omega))
  | tfork _ _ ih1 ih2 =>
    rw [Nat.pow_add]
    exact grow_fork Nat.one_le_two_pow ih1 ih2 (by simp only [size]; omega)

/-- Evaluation that never uses the S rule, with its number of steps. -/
inductive EvalL : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalL leaf z (stem z) 1
  | stem (u z) : EvalL (stem u) z (fork u z) 1
  | k (y z) : EvalL (fork leaf y) z y 1
  | tleaf (w x y) : EvalL (fork (fork w x) y) leaf w 1
  | tstem {w x y u r n} : EvalL x u r n → EvalL (fork (fork w x) y) (stem u) r (n + 1)
  | tfork {w x y u v yu r n1 n2} :
      EvalL y u yu n1 → EvalL yu v r n2 → EvalL (fork (fork w x) y) (fork u v) r (n1 + n2 + 1)

theorem EvalL.evalC {a b r : Tree} {n : Nat} (h : EvalL a b r n) : EvalC a b r n := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **Without copying, evaluation is linear.** The number of steps plus
twice the size of the result is at most twice the size of the input, plus
one. -/
theorem EvalL.linear {a b r : Tree} {n : Nat} (h : EvalL a b r n) :
    n + 2 * size r ≤ 2 * (size a + size b) + 1 := by
  induction h with
  | leaf z => simp only [size]; omega
  | stem u z => simp only [size]; omega
  | k y z => simp only [size]; omega
  | tleaf w x y => simp only [size]; omega
  | tstem _ ih => simp only [size] at ih ⊢; omega
  | tfork _ _ ih1 ih2 => simp only [size] at ih1 ih2 ⊢; omega

theorem EvalS.toL {a b r : Tree} {k : Nat} (h : EvalS a b r k) : k = 0 → ∃ n, EvalL a b r n := by
  induction h with
  | leaf z => exact fun _ => ⟨1, .leaf z⟩
  | stem u z => exact fun _ => ⟨1, .stem u z⟩
  | k y z => exact fun _ => ⟨1, .k y z⟩
  | s _ _ _ _ _ _ => intro hk; omega
  | tleaf w x y => exact fun _ => ⟨1, .tleaf w x y⟩
  | tstem _ ih =>
    intro hk
    obtain ⟨n, hn⟩ := ih hk
    exact ⟨n + 1, .tstem hn⟩
  | tfork _ _ ih1 ih2 =>
    intro hk
    obtain ⟨n1, h1⟩ := ih1 (by omega)
    obtain ⟨n2, h2⟩ := ih2 (by omega)
    exact ⟨n1 + n2 + 1, .tfork h1 h2⟩

/-- **The affine fragment.** An evaluation with no copies takes at most
`2 (|a| + |b|) + 1` steps, and its result is no larger than its input. -/
theorem affine_linear {a b r : Tree} (h : EvalS a b r 0) :
    ∃ n, EvalC a b r n ∧ n ≤ 2 * (size a + size b) + 1 ∧ size r ≤ size a + size b := by
  obtain ⟨n, hn⟩ := h.toL rfl
  have := hn.linear
  exact ⟨n, hn.evalC, by omega, by omega⟩

/-- The affine fragment is not trivial: the identity needs no copy. -/
theorem id_affine (v : Tree) : EvalS (fork (fork leaf leaf) leaf) v v 0 := by
  cases v with
  | leaf => exact .tleaf _ _ _
  | stem u => exact .tstem (.leaf u)
  | fork u w => exact .tfork (.leaf u) (.stem u w)

end Tree


/-! ## Recursion with a cost, and the Löb rule -/

namespace Tree
open Expr

/-- **The recursion theorem, with cost.** The tree `x` behaves as `f x`, and
each call of `x` costs strictly more than the corresponding call of `f x`. -/
theorem second_recursion_cost (f : Tree) :
    ∃ x : Tree, ∀ fx, Eval f x fx →
      (∀ v r, Eval fx v r → Eval x v r)
      ∧ (∀ v r n, EvalC x v r n → ∃ m, m < n ∧ EvalC fx v r m) := by
  let ω : Tree := lam ρ0 (.app (.const f)
    (abs (.app (.app (.var (some none)) (.var (some none))) (.var none))))
  refine ⟨lam (ext ρ0 ω) (.app (.app (.var (some none)) (.var (some none))) (.var none)),
    fun fx hfx => ?_⟩
  have hωω : Eval ω ω fx := lam_spec (Ev.app (.const f) (lam_ev (ext ρ0 ω) _) hfx)
  refine ⟨fun v r h => lam_spec (Ev.app (Ev.app (Ev.var (some none)) (Ev.var (some none)) hωω)
    (Ev.var none) h), fun v r n h => ?_⟩
  obtain ⟨m, hev, hm⟩ := lam_cost_conv
    (e := .app (.app (.var (some none)) (.var (some none))) (.var none)) h
  cases hev with
  | app h1 h2 h3 =>
    cases h2
    cases h1 with
    | app h4 h5 h6 =>
      cases h4; cases h5
      have e := h6.eval.det hωω
      subst e
      exact ⟨_, by omega, h3⟩

/-- Partial correctness up to a cost: every call on a good input that
finishes within `n` steps returns a good output. -/
def Approx (B C : Tree → Prop) (n : Nat) (t : Tree) : Prop :=
  ∀ b r m, B b → EvalC t b r m → m < n → C r

/-- **The Löb rule for partial correctness.** If `f` turns any tree that is
correct up to cost `n` into a tree correct up to cost `n`, for every `n`,
then its fixed point is correct outright. The step that pays for the
induction is the unfolding of the fixed point. -/
theorem lob {B C : Tree → Prop} {f : Tree}
    (hf : ∀ n t, Approx B C n t → ∃ ft, Eval f t ft ∧ Approx B C n ft) :
    ∃ x, (∀ b r, B b → Eval x b r → C r)
      ∧ ∀ fx, Eval f x fx → ∀ v r, Eval fx v r → Eval x v r := by
  obtain ⟨x, hx⟩ := second_recursion_cost f
  have happ : ∀ n, Approx B C n x := by
    intro n
    induction n with
    | zero => intro b r m _ _ hm; omega
    | succ n ih =>
      intro b r m hb hev hm
      obtain ⟨ft, hft, hapx⟩ := hf n x ih
      obtain ⟨m', hm', hev'⟩ := (hx ft hft).2 b r m hev
      exact hapx b r m' hb hev' (by omega)
  refine ⟨x, fun b r hb h => ?_, fun fx hfx => (hx fx hfx).1⟩
  obtain ⟨m, hm⟩ := h.cost
  exact happ (m + 1) b r m hb hm (Nat.lt_succ_self m)

/-- **The unrestricted Löb rule is unsound for total types.** There is a
type with an inhabitant of `□A → A` and no inhabitant of `A`. -/
theorem lob_total_fails :
    ∃ A : PER, (∃ f, (PER.arrow (PER.box A) A).rel f f) ∧ ¬ ∃ x, A.rel x x := by
  refine ⟨⟨fun _ _ => False, fun h => h, fun h _ => h⟩, ⟨leaf, ?_⟩, ?_⟩
  · rintro a b ⟨_, h⟩
    exact h.elim
  · rintro ⟨x, h⟩
    exact h

end Tree


/-! ## Dependent contexts

Contexts in which the type of a variable depends on the values of earlier
variables, and function types whose domain depends on the context.

A context is a relation on environments and a dependent type assigns a PER to
each environment. For this to be a context of PERs two conditions are needed:
the relation is symmetric and transitive (`CtxR.Coherent`), and each type
gives the same relation at environments the context relates (`DTy.Coh`, fibre
coherence). Extension preserves both (`CtxR.Coherent.snoc`). Without fibre
coherence, extension can produce an asymmetric relation whose right-hand
environments give the newest variable a value outside its declared type
(`snoc_incoherent`); so the judgement `DSemC` includes coherence of its type,
and the rules ask for coherence of the types they extend the context by.

* `CtxR.Coherent`, `DTy.Coh`        coherent contexts and fibre coherence
* **`CtxR.Coherent.snoc`**           extension preserves coherence
* `DSemC`                           typing in a dependent context, coherent type included
* **`DSemC.both`**                   the results lie in the type at both environments
* `dvar_last`, **`dlam`**, **`dapp`**   variable, abstraction, application
* `snoc_incoherent`                 without fibre coherence, extension breaks symmetry
* `DTyped.sound_coherent`           the judgement `DTyped` has coherent types below its types

Not proved: that the types of `DTyped` are themselves coherent (its
subsumption rule may enlarge a coherent type to an incoherent one; only a
coherent type below it is produced); and no syntax of dependent contexts is
given, so coherence is a hypothesis on semantic data rather than a consequence
of a formation judgement. -/

namespace Tree
open Expr

/-- A context: a relation on environments. It is a context of PERs only when
coherent (`CtxR.Coherent`). -/
def CtxR (V : Type) : Type := (V → Tree) → (V → Tree) → Prop

/-- A coherent context: the relation on environments is symmetric and
transitive. -/
structure CtxR.Coherent {V : Type} (Γ : CtxR V) : Prop where
  symm : ∀ {ρ ρ' : V → Tree}, Γ ρ ρ' → Γ ρ' ρ
  trans : ∀ {ρ ρ' ρ'' : V → Tree}, Γ ρ ρ' → Γ ρ' ρ'' → Γ ρ ρ''

/-- **Fibre coherence.** A dependent type is coherent over a context when it
gives the same relation at any two environments the context relates. -/
def DTy.Coh {V : Type} (Γ : CtxR V) (A : DTy V) : Prop :=
  ∀ ρ ρ' : V → Tree, Γ ρ ρ' → ∀ a b, (A ρ).rel a b ↔ (A ρ').rel a b

/-- The context relating any two environments. -/
def CtxR.top (V : Type) : CtxR V := fun _ _ => True

theorem CtxR.top_coherent (V : Type) : (CtxR.top V).Coherent :=
  ⟨fun _ => trivial, fun _ _ => trivial⟩

/-- The context of a non-dependent typing context: pointwise relatedness. -/
def CtxR.ofPER {V : Type} (Γ : V → PER) : CtxR V := fun ρ ρ' =>
  ∀ x, (Γ x).rel (ρ x) (ρ' x)

theorem CtxR.ofPER_coherent {V : Type} (Γ : V → PER) : (CtxR.ofPER Γ).Coherent :=
  ⟨fun h x => (Γ x).symm (h x), fun h h' x => (Γ x).trans (h x) (h' x)⟩

/-- **Semantic typing in a dependent context.** The type is coherent over the
context, and related environments give related results. -/
def DSemC {V : Type} (Γ : CtxR V) (e : Expr V) (T : DTy V) : Prop :=
  DTy.Coh Γ T ∧
    ∀ ρ ρ' : V → Tree, Γ ρ ρ' → ∃ r r', Ev ρ e r ∧ Ev ρ' e r' ∧ (T ρ).rel r r'

/-- **The results lie in the type at both environments.** For related
environments, the two results are related by the type taken at either of
them; in particular each result inhabits the type at its own environment. -/
theorem DSemC.both {V : Type} {Γ : CtxR V} {e : Expr V} {T : DTy V} (h : DSemC Γ e T)
    {ρ ρ' : V → Tree} (hρ : Γ ρ ρ') :
    ∃ r r', Ev ρ e r ∧ Ev ρ' e r' ∧ (T ρ).rel r r' ∧ (T ρ').rel r r'
      ∧ (T ρ).rel r r ∧ (T ρ').rel r' r' := by
  obtain ⟨r, r', hr, hr', hrr⟩ := h.2 ρ ρ' hρ
  have hrr' := (h.1 ρ ρ' hρ r r').mp hrr
  exact ⟨r, r', hr, hr', hrr, hrr', (T ρ).trans hrr ((T ρ).symm hrr),
    (T ρ').trans ((T ρ').symm hrr') hrr'⟩

/-- Extend a context by a variable whose type depends on the context: the
earlier values are related by `Γ` and the newest by `A` at the left-hand
environment. This is a coherent context when `Γ` is coherent and `A` is
coherent over `Γ` (`CtxR.Coherent.snoc`), and need not be otherwise
(`snoc_incoherent`). -/
def CtxR.snoc {V : Type} (Γ : CtxR V) (A : DTy V) : CtxR (Option V) := fun σ σ' =>
  Γ (fun x => σ (some x)) (fun x => σ' (some x))
    ∧ (A (fun x => σ (some x))).rel (σ none) (σ' none)

/-- A type of the earlier variables stays coherent in the extended context. -/
theorem DTy.Coh.weaken {V : Type} {Γ : CtxR V} {B : DTy V} (hB : DTy.Coh Γ B) (A : DTy V) :
    DTy.Coh (Γ.snoc A) (fun σ => B (fun x => σ (some x))) :=
  fun _ _ h => hB _ _ h.1

/-- **Extension preserves coherence.** If `Γ` is a coherent context and `A`
is coherent over `Γ`, the extended context is coherent: in particular it is
symmetric. -/
theorem CtxR.Coherent.snoc {V : Type} {Γ : CtxR V} {A : DTy V} (hΓ : Γ.Coherent)
    (hA : DTy.Coh Γ A) : (Γ.snoc A).Coherent where
  symm := by
    intro σ σ' h
    refine ⟨hΓ.symm h.1, ?_⟩
    exact (hA _ _ h.1 _ _).mp ((A _).symm h.2)
  trans := by
    intro σ σ' σ'' h h'
    refine ⟨hΓ.trans h.1 h'.1, ?_⟩
    exact (A _).trans h.2 ((hA _ _ h.1 _ _).mpr h'.2)

/-- A family over a dependent type respects the equality of its index. -/
def DTy.Resp {V : Type} (A : DTy V) (B : DTy (Option V)) : Prop :=
  ∀ ρ a a', (A ρ).rel a a' → ∀ r r', (B (ext ρ a)).rel r r' ↔ (B (ext ρ a')).rel r r'

/-- Dependent function type with a dependent domain. -/
def DPi {V : Type} (A : DTy V) (B : DTy (Option V)) (hB : DTy.Resp A B) : DTy V := fun ρ =>
  { rel := fun f f' => ∀ a a', (A ρ).rel a a' →
      ∃ r r', Eval f a r ∧ Eval f' a' r' ∧ (B (ext ρ a)).rel r r'
    symm := by
      intro f f' h a a' haa'
      obtain ⟨r, r', hr, hr', hrr'⟩ := h a' a ((A ρ).symm haa')
      exact ⟨r', r, hr', hr, (hB ρ a' a ((A ρ).symm haa') _ _).mp ((B _).symm hrr')⟩
    trans := by
      intro f g h hfg hgh a a' haa'
      have haa : (A ρ).rel a a := (A ρ).trans haa' ((A ρ).symm haa')
      obtain ⟨r, s, hr, hs, hrs⟩ := hfg a a haa
      obtain ⟨s', t, hs', ht, hst⟩ := hgh a a' haa'
      cases hs.det hs'
      exact ⟨r, t, hr, ht, (B _).trans hrs hst⟩ }

/-- Substituting an expression for the last variable of a type. -/
def DTy.inst {V : Type} (B : DTy (Option V)) (e : Expr V) : DTy V := fun ρ =>
  { rel := fun r r' => ∃ a, Ev ρ e a ∧ (B (ext ρ a)).rel r r'
    symm := by rintro r r' ⟨a, ha, h⟩; exact ⟨a, ha, (B _).symm h⟩
    trans := by
      rintro r r' r'' ⟨a, ha, h⟩ ⟨a', ha', h'⟩
      cases ha.det ha'
      exact ⟨a, ha, (B _).trans h h'⟩ }

/-- **The last variable has its declared type**, for a type coherent over the
context. -/
theorem dvar_last {V : Type} {Γ : CtxR V} {A : DTy V} (hA : DTy.Coh Γ A) :
    DSemC (Γ.snoc A) (.var none) (fun σ => A (fun x => σ (some x))) :=
  ⟨hA.weaken A, fun _ _ h => ⟨_, _, .var none, .var none, h.2⟩⟩

/-- In an extension by a coherent type, the newest value of each of two
related environments inhabits its declared type at its own environment. -/
theorem dvar_last_mem {V : Type} {Γ : CtxR V} {A : DTy V} (hA : DTy.Coh Γ A)
    {σ σ' : Option V → Tree} (h : Γ.snoc A σ σ') :
    (A (fun x => σ (some x))).rel (σ none) (σ none)
      ∧ (A (fun x => σ' (some x))).rel (σ' none) (σ' none) := by
  obtain ⟨_, _, h1, h2, _, _, h3, h4⟩ := (dvar_last hA).both h
  cases h1; cases h2
  exact ⟨h3, h4⟩

/-- **Abstraction over a dependent context.** The domain must be coherent
over the context; the function type is then coherent too. -/
theorem dlam {V : Type} {Γ : CtxR V} {A : DTy V} {B : DTy (Option V)} (hB : DTy.Resp A B)
    (hA : DTy.Coh Γ A) {e : Expr (Option V)} (h : DSemC (Γ.snoc A) e B) :
    DSemC Γ (abs e) (DPi A B hB) := by
  refine ⟨fun ρ ρ' hρ f f' => ?_, fun ρ ρ' hρ => ?_⟩
  · have key : ∀ a, (A ρ).rel a a → ∀ r r', (B (ext ρ a)).rel r r' ↔ (B (ext ρ' a)).rel r r' :=
      fun a ha => h.1 (ext ρ a) (ext ρ' a) ⟨hρ, ha⟩
    constructor
    · intro hf a a' haa
      have haa0 : (A ρ).rel a a' := (hA ρ ρ' hρ a a').mpr haa
      obtain ⟨r, r', hr, hr', hrr⟩ := hf a a' haa0
      exact ⟨r, r', hr, hr', (key a ((A ρ).trans haa0 ((A ρ).symm haa0)) r r').mp hrr⟩
    · intro hf a a' haa
      have haa1 : (A ρ').rel a a' := (hA ρ ρ' hρ a a').mp haa
      obtain ⟨r, r', hr, hr', hrr⟩ := hf a a' haa1
      exact ⟨r, r', hr, hr', (key a ((A ρ).trans haa ((A ρ).symm haa)) r r').mpr hrr⟩
  · refine ⟨lam ρ e, lam ρ' e, lam_ev _ _, lam_ev _ _, fun a a' haa' => ?_⟩
    obtain ⟨r, r', hr, hr', hrr'⟩ := h.2 (ext ρ a) (ext ρ' a') ⟨hρ, haa'⟩
    exact ⟨r, r', lam_spec hr, lam_spec hr', hrr'⟩

/-- **Application at a dependent type.** The type of the result is the
family with the argument substituted; it is coherent when the family is
coherent over the extended context. -/
theorem dapp {V : Type} {Γ : CtxR V} {A : DTy V} {B : DTy (Option V)} (hB : DTy.Resp A B)
    (hBc : DTy.Coh (Γ.snoc A) B) {e1 e2 : Expr V} (h1 : DSemC Γ e1 (DPi A B hB))
    (h2 : DSemC Γ e2 A) : DSemC Γ (.app e1 e2) (B.inst e2) := by
  refine ⟨fun ρ ρ' hρ r r' => ?_, fun ρ ρ' hρ => ?_⟩
  · obtain ⟨a0, a0', ha0, ha0', haa⟩ := h2.2 ρ ρ' hρ
    have key := hBc (ext ρ a0) (ext ρ' a0') ⟨hρ, haa⟩ r r'
    constructor
    · rintro ⟨a, ha, hr⟩
      cases ha.det ha0
      exact ⟨a0', ha0', key.mp hr⟩
    · rintro ⟨a, ha, hr⟩
      cases ha.det ha0'
      exact ⟨a0, ha0, key.mpr hr⟩
  · obtain ⟨f, f', hf, hf', hff⟩ := h1.2 ρ ρ' hρ
    obtain ⟨a, a', ha, ha', haa⟩ := h2.2 ρ ρ' hρ
    obtain ⟨c, d, hc, hd, hcd⟩ := hff a a' haa
    exact ⟨c, d, .app hf ha hc, .app hf' ha' hd, a, ha, hcd⟩

/-- The empty PER. -/
def PER.empty : PER := ⟨fun _ _ => False, fun h => h, fun h _ => h⟩

/-- A type over a one-variable context: the numbers when the variable is
`leaf`, empty otherwise. It is not coherent over `CtxR.top`. -/
def incoherentTy : DTy Unit := fun ρ =>
  match ρ () with
  | .leaf => natPER
  | _ => PER.empty

/-- **Without fibre coherence, extension breaks symmetry.** Extend the
coherent context `CtxR.top` by `incoherentTy`, and take environments whose
earlier values are `leaf` and `△ leaf` and whose newest values are both
`leaf`. The extended relation holds from left to right and not from right to
left; at the right-hand environment the newest variable's declared type is
empty; the old form of the judgement, without coherence of the type, still
types the newest variable; and the coherent judgement rejects it, because
`incoherentTy` is not coherent. -/
theorem snoc_incoherent :
    let σ : Option Unit → Tree := ext (fun _ => leaf) leaf
    let σ' : Option Unit → Tree := ext (fun _ => stem leaf) leaf
    (CtxR.top Unit).Coherent
      ∧ (CtxR.top Unit).snoc incoherentTy σ σ'
      ∧ ¬ (CtxR.top Unit).snoc incoherentTy σ' σ
      ∧ ¬ (incoherentTy (fun x => σ' (some x))).rel (σ' none) (σ' none)
      ∧ (∀ τ τ' : Option Unit → Tree, (CtxR.top Unit).snoc incoherentTy τ τ' →
          ∃ r r', Ev τ (.var none) r ∧ Ev τ' (.var none) r'
            ∧ (incoherentTy (fun x => τ (some x))).rel r r')
      ∧ ¬ DTy.Coh (CtxR.top Unit) incoherentTy
      ∧ ¬ DSemC ((CtxR.top Unit).snoc incoherentTy) (.var none)
          (fun τ => incoherentTy (fun x => τ (some x))) := by
  intro σ σ'
  have hnot : ¬ DSemC ((CtxR.top Unit).snoc incoherentTy) (.var none)
      (fun τ => incoherentTy (fun x => τ (some x))) := by
    intro h
    have hs : (CtxR.top Unit).snoc incoherentTy σ σ' := ⟨trivial, 0, rfl, rfl⟩
    exact ((h.1 σ σ' hs leaf leaf).mp ⟨0, rfl, rfl⟩ : False)
  refine ⟨CtxR.top_coherent Unit, ⟨trivial, 0, rfl, rfl⟩, fun h => (h.2 : False),
    fun h => (h : False), fun τ τ' h => ⟨_, _, .var none, .var none, h.2⟩,
    fun h => ?_, hnot⟩
  exact ((h (fun _ => leaf) (fun _ => stem leaf) trivial leaf leaf).mp ⟨0, rfl, rfl⟩ : False)

/-- **The dependent judgement `DTyped` and coherence.** Every derivable
`DTyped Γ e T` has, below `T`, a type coherent over the pointwise context of
`Γ` at which `e` is typed in the coherent sense. So its results lie in `T` at
both environments. -/
theorem DTyped.sound_coherent {V : Type} {Γ : V → PER} {e : Expr V} {T : DTy V}
    (h : DTyped Γ e T) : ∃ T0 : DTy V, (∀ ρ r r', (T0 ρ).rel r r' → (T ρ).rel r r')
      ∧ DSemC (CtxR.ofPER Γ) e T0 := by
  induction h with
  | var Γ x => exact ⟨_, fun _ _ _ h => h, fun _ _ _ _ _ => Iff.rfl, (DTyped.var Γ x).sound⟩
  | const Γ ht => exact ⟨_, fun _ _ _ h => h, fun _ _ _ _ _ => Iff.rfl, (DTyped.const Γ ht).sound⟩
  | @app V Γ e1 e2 A B h1 h2 _ _ =>
    refine ⟨_, fun _ _ _ h => h, fun ρ ρ' hρ r r' => ?_, (DTyped.app h1 h2).sound⟩
    obtain ⟨a0, a0', ha0, ha0', haa⟩ := h2.sound ρ ρ' hρ
    have key := B.resp haa r r'
    constructor
    · rintro ⟨a, ha, hr⟩
      cases ha.det ha0
      exact ⟨a0', ha0', key.mp hr⟩
    · rintro ⟨a, ha, hr⟩
      cases ha.det ha0'
      exact ⟨a0, ha0, key.mpr hr⟩
  | lam h _ => exact ⟨_, fun _ _ _ h => h, fun _ _ _ _ _ => Iff.rfl, (DTyped.lam h).sound⟩
  | sub hsub _ ih =>
    obtain ⟨T0, hT0, hs⟩ := ih
    exact ⟨T0, fun ρ r r' h => hsub ρ r r' (hT0 ρ r r' h), hs⟩

end Tree


end TreeCalculus

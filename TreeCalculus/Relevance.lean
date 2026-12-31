/-
# Strictness from usage: one interval grade drives sharing and speculation

disp's design lowers one pair of grades to the net's controls: the usage
grade picks the duplicator, the strictness bit picks which demands start in
parallel (`RUST_IC_NET_DESIGN.md` §7). This module shows that in tree
calculus the strictness bit is the lower end of the usage grade.

The reason is the K-discard. disp's evaluator skips `y z` in `△ (△ x) y z`
exactly when `x z` is a K-closure `△ △ w`, a constant function. In compiled
code, `x z` is the value of the function position of an application. A
compiled closure is a constant function only when its body never mentions
its variable. So if a function's type promises that its body mentions its
argument (usage at least 1), the argument of every application of it is
needed, and starting it early is safe.

* `ITy`, `ITyped`              function types with a usage interval `[lo, hi]`;
                               `lo` is checked on the source of each λ
* `ITyped.toU`                 forgetting `lo` gives the judgement of `Tree.Usage`, so
                               `hi` keeps its meaning (`ITyped.inputs_bounded`)
* `Expr.EvK`, `Expr.lamA_evalD_conv`   evaluation of expressions with disp's K-discard,
                               and what a compiled closure does under `EvalD`
* `TV`, `ITyped.tv`            values of a type with `lo ≥ 1` are never constant functions
* `relCert`, `relCert_ok`      **the certificate "the function position has `lo ≥ 1` and
                               the argument is well typed" is correct**
* `relevant_speculation`       so speculating there adds no divergence and no work
* `compiled_node_certified`    the S node compiled from such an application is certified
-/
import TreeCalculus.Strictness

namespace TreeCalculus
namespace Tree
open Expr

/-! ## Evaluation of expressions with the K-discard -/

namespace Expr
variable {V W : Type}

/-- Evaluation of an expression as disp's evaluator runs compiled code: when
the function position is a constant function, the argument is not evaluated. -/
inductive EvK (ρ : V → Tree) : Expr V → Tree → Prop where
  | var (x) : EvK ρ (var x) (ρ x)
  | const (t) : EvK ρ (const t) t
  | appK {e1 e2 w} : EvK ρ e1 (fork leaf w) → EvK ρ (app e1 e2) w
  | app {e1 e2 a b r} : EvK ρ e1 a → (∀ w, a ≠ fork leaf w) → EvK ρ e2 b → EvalD a b r →
      EvK ρ (app e1 e2) r

theorem EvK.det {ρ : V → Tree} {e : Expr V} {r r' : Tree} (h : EvK ρ e r) (h' : EvK ρ e r') :
    r = r' := by
  induction h generalizing r' with
  | var x => cases h'; rfl
  | const t => cases h'; rfl
  | appK _ ih =>
    cases h' with
    | appK h1 => exact (fork.inj (ih h1)).2
    | app h1 hne _ _ => exact absurd (ih h1).symm (hne _)
  | app _ hne _ h3 ih1 ih2 =>
    cases h' with
    | appK h1 => exact absurd (ih1 h1) (hne _)
    | app h1 _ h2 h3' =>
      cases ih1 h1
      cases ih2 h2
      exact h3.det h3'

theorem evK_rename {f : V → W} {σ : W → Tree} :
    ∀ {e : Expr V} {r : Tree}, EvK σ (rename f e) r → EvK (fun x => σ (f x)) e r
  | var x, _, h => by cases h; exact .var x
  | const t, _, h => by cases h; exact .const t
  | app p q, _, h => by
    cases h with
    | appK h1 => exact .appK (evK_rename h1)
    | app h1 hne h2 h3 => exact .app (evK_rename h1) hne (evK_rename h2) h3

theorem absA_evK (ρ : V → Tree) : ∀ e : Expr (Option V), EvK ρ (absA e) (lamA ρ e)
  | var none => .const _
  | var (some x) => .app (.const _) (fun _ h => by cases h) (.var x) (EvalD.stem _ _)
  | const _ => .const _
  | app p q =>
    .app (.app (.const _) (fun _ h => by cases h)
        (.app (.const _) (fun _ h => by cases h) (absA_evK ρ p) (EvalD.leaf _))
        (EvalD.leaf _))
      (fun _ h => by cases h) (absA_evK ρ q) (EvalD.stem _ _)

/-- **What a compiled closure does on disp's evaluator**: it runs its body
with the K-discard. -/
theorem lamA_evalD_conv {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree},
    EvalD (lamA ρ e) v r → EvK (ext ρ v) e r
  | var none, v, r, h => by
    have h' : EvalD (fork (fork leaf leaf) leaf) v r := h
    cases v with
    | leaf => cases h'; exact .var none
    | stem u => cases h' with | tstem h1 => cases h1; exact .var none
    | fork u w => cases h' with | tfork h1 h2 => cases h1; cases h2; exact .var none
  | var (some x), v, r, h => by cases h; exact .var (some x)
  | const a, v, r, h => by cases h; exact .const a
  | app p q, v, r, h => by
    have h' : EvalD (fork (stem (lamA ρ p)) (lamA ρ q)) v r := h
    cases h' with
    | sk h1 => exact .appK (lamA_evalD_conv h1)
    | s h1 hne h2 h3 => exact .app (lamA_evalD_conv h1) hne (lamA_evalD_conv h2) h3

/-- A compiled closure whose body mentions its variable is not a constant
function. -/
theorem lamA_not_const {ρ : V → Tree} : ∀ {e : Expr (Option V)}, 0 < occ e →
    ∀ w, lamA ρ e ≠ fork leaf w
  | var none, _, _, h => by cases h
  | var (some _), h, _, _ => by simp [occ] at h
  | const _, h, _, _ => by simp [occ] at h
  | app _ _, _, _, h => by cases h

end Expr

namespace Usage
open Gr

/-! ## Usage intervals -/

/-- Types whose functions carry a usage interval `[lo, hi]`: the body
mentions the argument at least `lo` times and uses it at most `hi` times. -/
inductive ITy where
  | base : ITy
  | arr : Gr → Gr → ITy → ITy → ITy
  deriving DecidableEq

/-- Forget the lower end. -/
def ITy.forget : ITy → UTy
  | .base => .base
  | .arr _ hi A B => .arr hi A.forget B.forget

/-- The graded judgement with intervals. The upper end is checked as in
`Usage.UTyped`; the lower end is checked on the source of each λ: its body
must mention the bound variable at least `lo` times. -/
inductive ITyped : List ITy → Tm → ITy → (Nat → Gr) → Prop where
  | var {Γ : List ITy} {i : Nat} {A : ITy} :
      Γ[i]? = some A → ITyped Γ (.var i) A (fun j => if j = i then one else zero)
  | const (Γ : List ITy) (t : Tree) : ITyped Γ (.const t) .base (fun _ => zero)
  | lam {Γ : List ITy} {b : Tm} {A B : ITy} {lo hi : Gr} {U : Nat → Gr} :
      ITyped (A :: Γ) b B U → U 0 ≤ hi → lo ≤ ofCount (tcnt (fun j => j == 0) b) →
      ITyped Γ (.lam b) (.arr lo hi A B) (fun i => U (i + 1))
  | app {Γ : List ITy} {e1 e2 : Tm} {lo hi : Gr} {A B : ITy} {U1 U2 : Nat → Gr} :
      ITyped Γ e1 (.arr lo hi A B) U1 → ITyped Γ e2 A U2 →
      ITyped Γ (.app e1 e2) B (fun i => U1 i + hi.atLeastOne * U2 i)
  | tapp {Γ : List ITy} {e1 e2 : Tm} {U1 U2 : Nat → Gr} :
      ITyped Γ e1 .base U1 → ITyped Γ e2 .base U2 →
      ITyped Γ (.app e1 e2) .base (fun i => U1 i + U2 i)
  | sub {Γ : List ITy} {e : Tm} {A : ITy} {U U' : Nat → Gr} :
      ITyped Γ e A U → (∀ i, U i ≤ U' i) → ITyped Γ e A U'

/-- **The upper end keeps its meaning.** -/
theorem ITyped.toU {Γ : List ITy} {e : Tm} {A : ITy} {U : Nat → Gr} (h : ITyped Γ e A U) :
    UTyped (Γ.map ITy.forget) e A.forget U := by
  induction h with
  | var hA => exact .var (by simp [hA])
  | const Γ t => exact .const _ t
  | lam _ hU _ ih => exact .lam ih hU
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | tapp _ _ ih1 ih2 => exact .tapp ih1 ih2
  | sub _ hU ih => exact .sub ih hU

/-- So each input is still read at most as often as its grade allows. -/
theorem ITyped.inputs_bounded {ts : List Tree} {e : Tm} {A : ITy} {U : Nat → Gr}
    (h : ITyped (List.replicate ts.length .base) e A U) {v : Val} {H : List Val} {L : List Nat}
    (hev : Ev (ts.map .tree) (List.range ts.length) e v H L) :
    ∀ i, i < ts.length → Bound (U i) (L.count i) := by
  have h' := h.toU
  simp only [List.map_replicate, ITy.forget] at h'
  exact Usage.inputs_bounded h' hev

/-! ## Values of a type on disp's evaluator -/

/-- Trees that behave as values of a type under `EvalD`. A function with
`lo ≥ 1` is never a constant function. -/
def TV : ITy → Tree → Prop
  | .base, _ => True
  | .arr lo _ A B, t => (lo ≠ zero → ∀ w, t ≠ fork leaf w) ∧
      ∀ a, TV A a → ∀ r, EvalD t a r → TV B r

/-- Every type has a value: for functions, `△ (△ (K (K b))) △`, which is not
a constant function but answers `b` to everything. -/
theorem TV.inhabited : ∀ A : ITy, ∃ t, TV A t
  | .base => ⟨leaf, trivial⟩
  | .arr lo hi A B => by
    obtain ⟨b, hb⟩ := TV.inhabited B
    refine ⟨fork (stem (fork leaf (fork leaf b))) leaf, ?_⟩
    show (lo ≠ zero → ∀ w, fork (stem (fork leaf (fork leaf b))) leaf ≠ fork leaf w) ∧
      ∀ a, TV A a → ∀ r, EvalD (fork (stem (fork leaf (fork leaf b))) leaf) a r → TV B r
    refine ⟨fun _ w h => (by injection h with h1; cases h1), ?_⟩
    intro a _ r h
    cases h with
    | sk h1 => cases h1; exact hb
    | s h1 hne _ _ => cases h1; exact absurd rfl (hne b)

/-- A typed environment. -/
def EnvTV (Γ : List ITy) (ρ : Nat → Tree) : Prop := ∀ i A, Γ[i]? = some A → TV A (ρ i)

theorem EnvTV.cons {Γ : List ITy} {ρ : Nat → Tree} {A : ITy} {a : Tree} (h : EnvTV Γ ρ)
    (ha : TV A a) : EnvTV (A :: Γ) (cons a ρ) := by
  intro i B hB
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hB; subst hB; exact ha
  | succ i => simp only [List.getElem?_cons_succ] at hB; exact h i B hB

theorem pos_of_lo {lo : Gr} {n : Nat} (hlo : lo ≠ zero) (h : lo ≤ ofCount n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    cases lo with
    | zero => exact absurd rfl hlo
    | one => exact absurd h (by decide)
    | omega => exact absurd h (by decide)
  · exact h0

theorem body_evK {ρ : Nat → Tree} {b : Tm} {a r : Tree} (h : EvK (ext ρ a) (body b) r) :
    EvK (cons a ρ) (tr b) r := by
  have h' := evK_rename h
  have e : (fun x => ext ρ a (shift x)) = cons a ρ := by funext x; cases x <;> rfl
  rwa [e] at h'

/-- **Typed programs compute typed values on disp's evaluator.** -/
theorem ITyped.tv {Γ : List ITy} {e : Tm} {A : ITy} {U : Nat → Gr} (h : ITyped Γ e A U) :
    ∀ {ρ : Nat → Tree}, EnvTV Γ ρ → ∀ {r : Tree}, EvK ρ (tr e) r → TV A r := by
  induction h with
  | var hA =>
    intro ρ hρ r hev
    cases hev
    exact hρ _ _ hA
  | const => intro _ _ _ _; trivial
  | @lam Γ b A B lo hi U _ _ hlo ih =>
    intro ρ hρ r hev
    have e := hev.det (absA_evK ρ (body b))
    subst e
    refine ⟨fun hz w => lamA_not_const ?_ w, fun a ha r hr => ?_⟩
    · rw [occ_body]
      exact pos_of_lo hz hlo
    · exact ih (hρ.cons ha) (body_evK (lamA_evalD_conv hr))
  | app _ _ ih1 ih2 =>
    intro ρ hρ r hev
    cases hev with
    | appK h1 =>
      have hf := ih1 hρ h1
      obtain ⟨a, ha⟩ := TV.inhabited _
      exact hf.2 a ha _ (.k _ _)
    | app h1 _ h2 h3 => exact (ih1 hρ h1).2 _ (ih2 hρ h2) _ h3
  | tapp => intro _ _ _ _; trivial
  | sub _ _ ih => exact ih

/-! ## The certificate -/

/-- Speculate at an S node whose first branch is the compiled function
position `p` of an application, when `p` has a type with `lo ≥ 1` and the
argument met there is well typed. -/
def relCert (x _y z : Tree) : Prop :=
  ∃ (Γ : List ITy) (A : ITy) (p : Tm) (lo hi : Gr) (C D : ITy) (U : Nat → Gr) (ρ : Nat → Tree),
    ITyped (A :: Γ) p (.arr lo hi C D) U ∧ lo ≠ zero ∧ EnvTV Γ ρ ∧ TV A z ∧ x = lamA ρ (body p)

/-- **The certificate is correct.** -/
theorem relCert_ok : CertOK relCert := by
  rintro x y z w ⟨Γ, A, p, lo, hi, C, D, U, ρ, hp, hlo, hρ, hz, rfl⟩ hev
  have hf := hp.tv (hρ.cons hz) (body_evK (lamA_evalD_conv hev))
  exact hf.1 hlo w rfl

/-- **Speculating past functions with `lo ≥ 1` adds no divergence and no
work**: every run of disp's evaluator is a run of the schedule that starts
those arguments early, with the same work, and every run of that schedule
costs exactly what disp's evaluator does. -/
theorem relevant_speculation {a b r : Tree} {n : Nat} (h : EvalDC a b r n) :
    ∃ s, EvalSp relCert a b r n s :=
  evalSp_of_evalDC relCert_ok h

theorem relevant_no_waste {a b r : Tree} {n s : Nat} (h : EvalSp relCert a b r n s) :
    EvalDC a b r n :=
  h.evalDC relCert_ok

/-- **The S node compiled from a relevant application is certified.** In a
compiled closure, the application `p q` becomes the S node
`△ (△ ⟦p⟧) ⟦q⟧`; met with a well-typed argument, it satisfies `relCert`. -/
theorem compiled_node_certified {Γ : List ITy} {A : ITy} {p q : Tm} {lo hi : Gr} {C D : ITy}
    {U : Nat → Gr} (hp : ITyped (A :: Γ) p (.arr lo hi C D) U) (hlo : lo ≠ zero)
    {ρ : Nat → Tree} (hρ : EnvTV Γ ρ) {z : Tree} (hz : TV A z) :
    lamA ρ (body (.app p q)) = fork (stem (lamA ρ (body p))) (lamA ρ (body q))
      ∧ relCert (lamA ρ (body p)) (lamA ρ (body q)) z :=
  ⟨rfl, Γ, A, p, lo, hi, C, D, U, ρ, hp, hlo, hρ, hz, rfl⟩

end Usage
end Tree
end TreeCalculus

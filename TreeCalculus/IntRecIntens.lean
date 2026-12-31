/-
# The tree model of Kavvos's calculus is genuinely intensional

Facts about `IntRecPer`'s total model and `IntRecCode`'s compiled programs
that make the code modality intensional, and what is and is not true of the
map `□A → A`.

**Equal functions, different codes.** `M₁ := λb. b` and
`M₂ := λb. if b then true else false` are semantically equal at
`Bool → Bool` (`ircM12_sem`), and so are `eval (box M₁)` and `eval (box M₂)`
(`ircEvalP12_sem`, through the `□`-β law of `IrcEq`). But their programs
are different trees (`ircCode12_ne`), so `box M₁` and `box M₂` are not equal
at `□(Bool → Bool)`: the congruence rule for `box`, which Kavvos's calculus
omits, fails in the model (`ircBoxCong_fails`). The closed term
`D := eqc box(M₁) : □(Bool → Bool) → Bool` separates them:
`D (box M₁)` returns `true` and `D (box M₂)` returns `false`
(`ircDistinguish`).

**The tree PCA is not weakly extensional** (Kavvos, thesis, Def. 41: if
`M ≃ N` then `λ*x.M ≃ λ*x.N`). Bracket abstraction `Expr.abs` of `I x` and
of `x` give two closures with the same behaviour, which are different trees
and which code equality tells apart (`ircNotWeaklyExtensional`). Kavvos
conjectures this for Kleene's first algebra; here it is a theorem for trees.
This is why the model reads `box` as compiled programs with literal pasting
(`IntRecCode`) rather than through weak extensionality.

**Self-inspection by intensional recursion.** `fix z in eqc z z : Bool`
returns `true` (`ircSelfEq_eval`): the program receives its own code and
compares it with itself.

**`□A → A` and its sections.** T is realized (`IntRecPer.ircT_sem`), but
`A → □A` is not uniformly available:
* the identity is not a map `(Bool → Bool) → □(Bool → Bool)`: two
  implementations of the identity function are equal as functions and
  different as codes (`ircId_not_quote`);
* for the type of all trees up to equality of behaviour (`ircBehPER`, not a
  type of the calculus), `□A → A` has no section realized by a tree
  (`ircBeh_no_section`): such a section would choose canonical codes, which
  `Tree.no_canonical_code` (Rice's theorem) forbids;
* but at `Bool` it does split, and by a term of the calculus,
  `λb. if b then box true else box false : Bool → □Bool`
  (`ircQuoteBool_typed`, `ircQuoteBool_section`). Whether `□A → A` splits
  thus depends on `A`. The obstruction is not cardinality (an infinite discrete
PER on trees has a section, `t ↦ K t`) but computably choosing a representative
of each behavioural equivalence class.

* `ircM12_sem`, `ircEvalP12_sem`, **`ircCode12_ne`**, **`ircBoxCong_fails`**, **`ircDistinguish`**
* **`ircNotWeaklyExtensional`**
* `ircSelfEq_eval`
* `ircId_not_quote`, `ircBehPER`, **`ircBeh_no_section`**, `ircQuoteBool_section`

Not proved here. At `Bool → Bool` and the other types built from `Bool`,
`×` and `→` the total model has finitely many elements up to equality, so
`□A → A` may well split there too (by testing a function on finitely many
arguments); this is not proved. No intensional operation other than code
equality is studied (Kavvos's `f̃ : □A → □B` for arbitrary functions on
closed terms are not added).
-/
import TreeCalculus.IntRecEq

namespace TreeCalculus

open Tree Tree.Expr

/-- `λb. b`. -/
def ircM1 : IrcTm := .lam .bool (.v 0)
/-- `λb. if b then true else false`. -/
def ircM2 : IrcTm := .lam .bool (.ite (.v 0) .tru .fls)

theorem ircM1_typed : IrcHas [] [] ircM1 (.arr .bool .bool) := .lam (.v rfl)
theorem ircM2_typed : IrcHas [] [] ircM2 (.arr .bool .bool) := .lam (.ite (.v rfl) .tru .fls)

/-- **The two functions are equal** in the model. -/
theorem ircM12_sem : ircSemEq [] [] ircM1 ircM2 (.arr .bool .bool) := by
  apply ircSem_lam
  intro δ _ γ γ' hγ
  obtain ⟨g, a, g', a', rfl, rfl, _, ha⟩ := hγ
  have h0 : ∀ g b, Eval (ircC δ (.v 0)) (.fork g b) b := fun g b => by
    rw [ircC_v]; exact ircProj_eval_zero g b
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨tt, tt, h0 g tt, ircIteT_eval (h0 g' tt) (ircTru_eval δ _), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨ff, ff, h0 g ff, ircIteF_eval (h0 g' ff) (ircFls_eval δ _), .inr ⟨rfl, rfl⟩⟩

/-- So are the results of running their codes. -/
theorem ircEvalP12_sem :
    ircSemEq [] [] (.letbox (.box ircM1) (.mv 0)) (.letbox (.box ircM2) (.mv 0)) (.arr .bool .bool) := by
  have h1 : IrcEq [] [] (.letbox (.box ircM1) (.mv 0)) ircM1 (.arr .bool .bool) :=
    IrcEq.betaBox ircM1_typed rfl (.mv rfl) rfl
  have h2 : IrcEq [] [] (.letbox (.box ircM2) (.mv 0)) ircM2 (.arr .bool .bool) :=
    IrcEq.betaBox ircM2_typed rfl (.mv rfl) rfl
  exact (h1.sound.trans ircM12_sem).trans h2.sound.symm

/-- **Their codes are different trees.** -/
theorem ircCode12_ne (δ : Nat → Tree) : ircC δ ircM1 ≠ ircC δ ircM2 := by
  simp only [ircM1, ircM2, ircC_lam, ircC_v, ircC_ite]
  simp [ircProj, sndT]

/-- **The congruence rule for `box` fails**: equal terms, unequal codes. -/
theorem ircBoxCong_fails :
    ¬ ircSemEq [] [] (.box ircM1) (.box ircM2) (.box (.arr .bool .bool)) := by
  intro h
  obtain ⟨r, r', h1, h2, e, _⟩ :=
    h (fun _ => .leaf) (fun i A hi => by simp at hi) .leaf .leaf trivial
  cases h1.det (ircBox_eval _ _ _)
  cases h2.det (ircBox_eval _ _ _)
  exact ircCode12_ne _ e

/-- The distinguishing term `eqc box(M₁) : □(Bool → Bool) → Bool`. -/
def ircDistTm : IrcTm := .app (.eqc (.arr .bool .bool)) (.box ircM1)

theorem ircDist_typed : IrcHas [] [] ircDistTm (.arr (.box (.arr .bool .bool)) .bool) :=
  .app .eqc (.box ircM1_typed)

/-- **A closed term of type `□(Bool → Bool) → Bool` separates the two
codes.** -/
theorem ircDistinguish (δ : Nat → Tree) (γ : Tree) :
    Eval (ircC δ (.app ircDistTm (.box ircM1))) γ tt
      ∧ Eval (ircC δ (.app ircDistTm (.box ircM2))) γ ff := by
  obtain ⟨p, hp, hs⟩ := eqT_spec (ircC δ ircM1)
  have hD : Eval (ircC δ ircDistTm) γ p :=
    ircApp_eval (ircEqc_eval δ _ γ) (ircBox_eval δ ircM1 γ) hp
  exact ⟨ircApp_eval hD (ircBox_eval δ ircM1 γ) ((hs _).1 rfl),
    ircApp_eval hD (ircBox_eval δ ircM2 γ) ((hs _).2 (ircCode12_ne δ))⟩

/-- **The tree PCA is not weakly extensional.** The bracket abstractions of
`I x` and of `x` agree on every argument, yet are different trees, told apart
by code equality. -/
theorem ircNotWeaklyExtensional :
    ∃ e1 e2 : Expr (Option Empty),
      (∀ v r, Ev (ext ρ0 v) e1 r ↔ Ev (ext ρ0 v) e2 r)
      ∧ lam ρ0 e1 ≠ lam ρ0 e2
      ∧ ∃ p, Eval eqT (lam ρ0 e1) p ∧ Eval p (lam ρ0 e2) ff := by
  refine ⟨.app (.const idT) (.var none), .var none, ?_, ?_, ?_⟩
  · intro v r
    constructor
    · intro h
      cases h with
      | app h1 h2 h3 =>
        cases h1; cases h2
        cases h3.det (idT_eval _)
        exact Ev.var none
    · intro h
      cases h
      exact Ev.app (.const _) (.var none) (idT_eval _)
  · simp [lam, idT]
  · obtain ⟨p, hp, hs⟩ := eqT_spec (lam ρ0 (.app (.const idT) (.var none)))
    exact ⟨p, hp, (hs _).2 (by simp [lam, idT])⟩

/-! ## Intensional recursion that inspects its own code -/

/-- `fix z in eqc z z`. -/
def ircSelfEqTm : IrcTm := .fix .bool (.app (.app (.eqc .bool) (.v 0)) (.v 0))

theorem ircSelfEq_typed : IrcHas [] [] ircSelfEqTm .bool :=
  .fix (.app (.app .eqc (.v rfl)) (.v rfl))

/-- **The program compares its own code with itself, and says `true`.** -/
theorem ircSelfEq_eval (δ : Nat → Tree) (γ : Tree) : Eval (ircC δ ircSelfEqTm) γ tt := by
  apply ircFix_unfold.mpr
  have hz : Eval (ircC δ (.v 0)) (.fork .leaf (ircC δ ircSelfEqTm)) (ircC δ ircSelfEqTm) := by
    rw [ircC_v]; exact ircProj_eval_zero _ _
  obtain ⟨p, hp, hs⟩ := eqT_spec (ircC δ ircSelfEqTm)
  exact ircApp_eval (ircApp_eval (ircEqc_eval δ _ _) hz hp) hz ((hs _).1 rfl)

/-! ## Sections of `□A → A` -/

/-- **The identity does not quote**: it is not a map
`(Bool → Bool) → □(Bool → Bool)`. -/
theorem ircId_not_quote :
    ¬ ((IrcTy.arr .bool .bool).per.arrow (IrcTy.box (.arr .bool .bool)).per).rel idT idT := by
  intro h
  obtain ⟨c, d, h1, h2, e, _⟩ := h idT idT' (idT_rel_idT' _)
  cases h1.det (idT_eval _)
  cases h2.det (idT_eval _)
  exact absurd e (by decide)

/-- All trees, equal when they behave alike. -/
def ircBehPER : PER where
  rel := BehEq
  symm := fun h => h.symm
  trans := fun h1 h2 => h1.trans h2

/-- **No section of `□A → A` for behaviours.** No tree maps every tree to a
code (a map `Beh → □Beh`) whose run behaves like that tree: it would choose
canonical codes (`Tree.no_canonical_code`). -/
theorem ircBeh_no_section :
    ¬ ∃ q : Tree, (ircBehPER.arrow (ircBoxPER ircBehPER)).rel q q
      ∧ ∀ t c, Eval q t c → ∀ r, Eval c .leaf r → BehEq r t := by
  rintro ⟨q, hq, hsec⟩
  apply no_canonical_code
  refine ⟨.fork (.stem q) (.fork .leaf .leaf), ?_, ?_⟩
  · intro t
    obtain ⟨c, _, hc, _, _, hrun⟩ := hq t t (fun _ _ => Iff.rfl)
    obtain ⟨r, _, hr, _, _⟩ := hrun .leaf .leaf
    exact ⟨r, Eval.s hc (Eval.k _ _) hr, hsec t c hc r hr⟩
  · intro t s c c' hts h1 h2
    obtain ⟨x, x', hx, hx', e, _⟩ := hq t s hts
    cases h1 with
    | s k1 k2 k3 =>
      cases h2 with
      | s l1 l2 l3 =>
        cases k2; cases l2
        cases k1.det hx
        cases l1.det hx'
        subst e
        exact k3.det l3

/-- `λb. if b then box true else box false : Bool → □Bool`. -/
def ircQuoteBool : IrcTm := .lam .bool (.ite (.v 0) (.box .tru) (.box .fls))

theorem ircQuoteBool_typed : IrcHas [] [] ircQuoteBool (.arr .bool (.box .bool)) :=
  .lam (.ite (.v rfl) (.box .tru) (.box .fls))

/-- **At `Bool`, `□A → A` splits**: the code returned for `b` runs to `b`
on every environment. -/
theorem ircQuoteBool_section (δ : Nat → Tree) (γ b : Tree) (hb : b = tt ∨ b = ff) :
    ∃ f c, Eval (ircC δ ircQuoteBool) γ f ∧ Eval f b c ∧ ∀ γ', Eval c γ' b := by
  have h0 : Eval (ircC δ (.v 0)) (.fork γ b) b := by
    rw [ircC_v]; exact ircProj_eval_zero γ b
  rcases hb with rfl | rfl
  · exact ⟨_, _, ircLam_eval δ _ _ γ, ircClo_apply (ircIteT_eval h0 (ircBox_eval δ .tru _)),
      fun γ' => ircTru_eval δ γ'⟩
  · exact ⟨_, _, ircLam_eval δ _ _ γ, ircClo_apply (ircIteF_eval h0 (ircBox_eval δ .fls _)),
      fun γ' => ircFls_eval δ γ'⟩

end TreeCalculus

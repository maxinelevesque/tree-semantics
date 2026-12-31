/-
# Stage-indexed boxes with a non-trivial equality, and their code universe

The code universe of `GatBoxCore` (`GbDec`), with the four modal codes given a
new meaning, for the model of `GatBoxFixModel`. In `GatBoxCore` an element of
the partial box `□ₙA` is a thunk correct up to `n` steps of `EvalC`, and all
elements are equal: no equation between boxes says anything. Here an element
of a box is a **stage program**: a tree `c` that, applied to the numeral
`gdNat k` of a stage `k`, returns an observation, `△` ("not finished at stage
`k`") or `stem r` ("finished, with `r`"). Two elements of `□ₙA` are equal
when they **agree at the first `n` stages**: at every `k < n` both return `△`,
or both return a result and the results are equal in `A` (`gblAg`). This is
modelled on the topos-of-trees reading of a guarded type, made of programs:
the grade `n` is the number of stages that can be observed. Only this
observational interface is built, not the categorical structure: the
observer `done?` is not natural across grade restriction (for
`later (now true)` it answers true at stage 1, and false at stage 0 after
`down`). The stages count guarded steps
(applications of `later`), not `EvalC` steps; the cost of computing an
observation is not counted. The equality is a partial equivalence relation
(`gblBox`), it is not trivial from grade `1` on, and it gets finer as the
grade grows (`gblAg_mono`).

The other modal codes:

* tag 1, **guarded steps** `gblStepP n A`: programs `s` that are
  *contractive* up to `n`: for every `j ≤ n`, inputs that agree at the first
  `j` stages give outputs that agree at the first `j + 1` (`gblStepRel`); two
  steps are equal when they send agreeing inputs to agreeing outputs;
* tag 2, **the total box** `gblTBox n A`: elements of `□ₙA` that have
  finished at some stage `k < n` (empty at grade `0`);
* tag 3, **total steps** `gblTStepP n A`: programs sending elements of the
  total box to elements of the total box.

Everything after the modalities is `GatBoxCore` verbatim, with `gb` renamed to
`gbl` (the code inductive cannot be shared: every later notion is defined
through it, and Lean inductives cannot be extended or re-parameterized after
the fact).

* `gblObs`, `gblAg`, **`gblBox`**, `gblAg_mono`, `gblAg_zero`   observations at a stage,
                                  agreement up to a stage, the box PER
* `gblStepRel`, **`gblStepP`**, `gblTAg`, `gblTBox`, `gblTStepRel`, `gblTStepP`   steps, the
                                  total box, total steps
* `gblMod`                        the meanings of the four modal tags
* **`GblDec`**, **`gblDec_det`**  codes with the modal constructor `md`; a code denotes at
                                  most one PER
* `gblDec_lift`, `gblU`, `gblL`, `gblAt`, `gblExt`, `gblCtxEl`, `gblTyU`, `gblTmRel`, …   as in
                                  `GatBoxCore`: the universe, programs denoting PERs, contexts,
                                  equality of types and of terms, Π, Σ, booleans, `El`

Not proved here. Anything about the programs of the box operations (in
`GatBoxFixSem`). The relations are Lean propositions, as in `GatPerCore`,
and are not decided by any tree. Stage programs are not required to be
monotone (an element may return a result at stage `k` and `△` at stage
`k + 1`): the box is the type of stage-indexed observation streams, of which
the delayed computations are a part; nothing below needs monotonicity.
-/
import TreeCalculus.GatGradeModel

namespace TreeCalculus
namespace Gat

open Tree Tree.Expr

/-! ## Observations and agreement up to a stage -/

/-- **Two observations agree**: both are "not finished" (`△`), or both are
results `stem r`, `stem r'` with `r` and `r'` equal in `S`. -/
def gblObs (S : PER) (o o' : Tree) : Prop :=
  (o = .leaf ∧ o' = .leaf) ∨ ∃ r r', o = .stem r ∧ o' = .stem r' ∧ S.rel r r'

theorem gblObs_symm {S : PER} {o o' : Tree} (h : gblObs S o o') : gblObs S o' o := by
  rcases h with ⟨h1, h2⟩ | ⟨r, r', h1, h2, hr⟩
  · exact .inl ⟨h2, h1⟩
  · exact .inr ⟨r', r, h2, h1, S.symm hr⟩

theorem gblObs_trans {S : PER} {o o' o'' : Tree} (h1 : gblObs S o o') (h2 : gblObs S o' o'') :
    gblObs S o o'' := by
  rcases h1 with ⟨h1, h2'⟩ | ⟨r, r', h1, h2', hr⟩
  · rcases h2 with ⟨-, h4⟩ | ⟨s, s', h3, -, -⟩
    · exact .inl ⟨h1, h4⟩
    · rw [h2'] at h3; cases h3
  · rcases h2 with ⟨h3, -⟩ | ⟨s, s', h3, h4, hs⟩
    · rw [h2'] at h3; cases h3
    · rw [h2'] at h3
      injection h3 with e
      subst e
      exact .inr ⟨r, s', h1, h4, S.trans hr hs⟩

/-- **Agreement at the first `n` stages**: at every stage `k < n` the two
stage programs return agreeing observations. -/
def gblAg (S : PER) (n : Nat) (c c' : Tree) : Prop :=
  ∀ k, k < n → ∃ o o', Eval c (gdNat k) o ∧ Eval c' (gdNat k) o' ∧ gblObs S o o'

theorem gblAg_symm {S : PER} {n : Nat} {c c' : Tree} (h : gblAg S n c c') : gblAg S n c' c := by
  intro k hk
  obtain ⟨o, o', e1, e2, ho⟩ := h k hk
  exact ⟨o', o, e2, e1, gblObs_symm ho⟩

theorem gblAg_trans {S : PER} {n : Nat} {c c' c'' : Tree} (h1 : gblAg S n c c')
    (h2 : gblAg S n c' c'') : gblAg S n c c'' := by
  intro k hk
  obtain ⟨o, o', e1, e2, ho⟩ := h1 k hk
  obtain ⟨p, p', f1, f2, hp⟩ := h2 k hk
  obtain rfl := e2.det f1
  exact ⟨o, p', e1, f2, gblObs_trans ho hp⟩

theorem gblAg_right {S : PER} {n : Nat} {c c' : Tree} (h : gblAg S n c c') : gblAg S n c' c' :=
  gblAg_trans (gblAg_symm h) h

theorem gblAg_left {S : PER} {n : Nat} {c c' : Tree} (h : gblAg S n c c') : gblAg S n c c :=
  gblAg_trans h (gblAg_symm h)

/-- Agreement at more stages implies agreement at fewer. -/
theorem gblAg_mono {S : PER} {m n : Nat} {c c' : Tree} (hmn : m ≤ n) (h : gblAg S n c c') :
    gblAg S m c c' :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk hmn)

/-- At grade `0` there is nothing to observe. -/
theorem gblAg_zero (S : PER) (c c' : Tree) : gblAg S 0 c c' :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

/-- Agreement depends only on the observations: a stage program may be
replaced by one with the same observations. -/
theorem gblAg_ext {S : PER} {n : Nat} {c c' d : Tree} (h : gblAg S n c c')
    (hd : ∀ k o, k < n → Eval c' (gdNat k) o → Eval d (gdNat k) o) : gblAg S n c d := by
  intro k hk
  obtain ⟨o, o', e1, e2, ho⟩ := h k hk
  exact ⟨o, o', e1, hd k o' hk e2, ho⟩

/-- **The box** `□ₙ S`: stage programs, equal when they agree at the first
`n` stages. -/
def gblBox (n : Nat) (S : PER) : PER where
  rel := gblAg S n
  symm := gblAg_symm
  trans := gblAg_trans

/-! ## Guarded steps, the total box, total steps -/

/-- **Contractive up to `n`**: for every `j ≤ n`, inputs agreeing at `j`
stages are sent to outputs agreeing at `j + 1` stages. -/
def gblStepRel (S : PER) (n : Nat) (s s' : Tree) : Prop :=
  ∀ j, j ≤ n → ∀ c c', gblAg S j c c' →
    ∃ q q', Eval s c q ∧ Eval s' c' q' ∧ gblAg S (j + 1) q q'

theorem gblStepRel_symm {S : PER} {n : Nat} {s s' : Tree} (h : gblStepRel S n s s') :
    gblStepRel S n s' s := by
  intro j hj c c' hc
  obtain ⟨q, q', e1, e2, hq⟩ := h j hj c' c (gblAg_symm hc)
  exact ⟨q', q, e2, e1, gblAg_symm hq⟩

theorem gblStepRel_trans {S : PER} {n : Nat} {s s' s'' : Tree} (h1 : gblStepRel S n s s')
    (h2 : gblStepRel S n s' s'') : gblStepRel S n s s'' := by
  intro j hj c c' hc
  obtain ⟨q, q', e1, e2, hq⟩ := h1 j hj c c' hc
  obtain ⟨p, p', f1, f2, hp⟩ := h2 j hj c' c' (gblAg_right hc)
  obtain rfl := e2.det f1
  exact ⟨q, p', e1, f2, gblAg_trans hq hp⟩

/-- **Guarded steps** up to `n`, with their equality. -/
def gblStepP (n : Nat) (S : PER) : PER where
  rel := gblStepRel S n
  symm := gblStepRel_symm
  trans := gblStepRel_trans

/-- Agreement at `n` stages, and a result at some stage `k < n`. -/
def gblTAg (S : PER) (n : Nat) (c c' : Tree) : Prop :=
  gblAg S n c c' ∧ ∃ k, k < n ∧ ∃ r, Eval c (gdNat k) (.stem r)

theorem gblTAg_symm {S : PER} {n : Nat} {c c' : Tree} (h : gblTAg S n c c') : gblTAg S n c' c := by
  obtain ⟨h, k, hk, r, e⟩ := h
  refine ⟨gblAg_symm h, k, hk, ?_⟩
  obtain ⟨o, o', e1, e2, ho⟩ := h k hk
  obtain rfl := e.det e1
  rcases ho with ⟨h1, -⟩ | ⟨r1, r2, -, h2, -⟩
  · cases h1
  · rw [h2] at e2
    exact ⟨r2, e2⟩

theorem gblTAg_trans {S : PER} {n : Nat} {c c' c'' : Tree} (h1 : gblTAg S n c c')
    (h2 : gblTAg S n c' c'') : gblTAg S n c c'' :=
  ⟨gblAg_trans h1.1 h2.1, h1.2⟩

/-- **The total box** `■ₙ S`: elements of `□ₙ S` with a result at some stage
below `n`. -/
def gblTBox (n : Nat) (S : PER) : PER where
  rel := gblTAg S n
  symm := gblTAg_symm
  trans := gblTAg_trans

/-- The total box at grade `0` is empty. -/
theorem gblTBox_zero (S : PER) (c c' : Tree) : ¬ (gblTBox 0 S).rel c c' := by
  rintro ⟨-, k, hk, -⟩
  exact absurd hk (Nat.not_lt_zero _)

/-- **Total steps**: total elements are sent to total elements. -/
def gblTStepRel (S : PER) (n : Nat) (s s' : Tree) : Prop :=
  ∀ c c', gblTAg S n c c' → ∃ q q', Eval s c q ∧ Eval s' c' q' ∧ gblTAg S n q q'

def gblTStepP (n : Nat) (S : PER) : PER where
  rel := gblTStepRel S n
  symm := by
    intro s s' h c c' hc
    obtain ⟨q, q', e1, e2, hq⟩ := h c' c (gblTAg_symm hc)
    exact ⟨q', q, e2, e1, gblTAg_symm hq⟩
  trans := by
    intro s s' s'' h1 h2 c c' hc
    obtain ⟨q, q', e1, e2, hq⟩ := h1 c c' hc
    obtain ⟨p, p', f1, f2, hp⟩ := h2 c' c' (gblTAg_trans (gblTAg_symm hc) hc)
    obtain rfl := e2.det f1
    exact ⟨q, p', e1, f2, gblTAg_trans hq hp⟩

/-! ## The modalities -/

/-- **What a modal code denotes**, by its tag: the box (0), guarded steps (1),
the total box (2), total steps (3), at grade `n` over `S`; other tags denote
nothing (the constructor `GblDec.md` excludes them). -/
def gblMod : Nat → Nat → PER → PER
  | 0, n, S => gblBox n S
  | 1, n, S => gblStepP n S
  | 2, n, S => gblTBox n S
  | 3, n, S => gblTStepP n S
  | _, _, _ => grEmpty

/-! ## Codes and what they denote -/

/-- **Codes of types and their meanings.** `GblDec u c S`: the tree `c` is a
code denoting the PER `S`.
* `△` codes the booleans;
* `stem △` codes the universe, whose meaning is `P` when `u = some P` (no
  meaning when `u = none`: small codes do not contain the universe);
* `fork △ (fork a f)` codes the dependent product of `A` (the meaning of `a`)
  and of the family whose fibre at `x` is the meaning of the code that the
  program `f` computes at `x`; the family must respect `A`;
* `fork (stem △) (fork a f)` codes the dependent sum, likewise;
* `fork (stem (stem k)) (fork n a)` codes the **modality** `gblMod` with tag
  `gdGrade k < 4` at grade `gdGrade n` over the meaning of `a`: the
  stage-indexed box (tag 0), guarded steps (1), the total box (2), total
  steps (3). It is
  small when `a` is. -/
inductive GblDec (uP : Option PER) : Tree → PER → Prop where
  | bool : GblDec uP .leaf boolPER
  | univ {P : PER} : uP = some P → GblDec uP (.stem .leaf) P
  | pi {a f : Tree} {A : PER} {B : Tree → PER} : GblDec uP a A →
      (∀ x, A.rel x x → ∃ c, Eval f x c) →
      (∀ x c, A.rel x x → Eval f x c → GblDec uP c (B x)) →
      (∀ x x', A.rel x x' → B x = B x') →
      GblDec uP (.fork .leaf (.fork a f)) (gpPi A B)
  | sg {a f : Tree} {A : PER} {B : Tree → PER} : GblDec uP a A →
      (∀ x, A.rel x x → ∃ c, Eval f x c) →
      (∀ x c, A.rel x x → Eval f x c → GblDec uP c (B x)) →
      (∀ x x', A.rel x x' → B x = B x') →
      GblDec uP (.fork (.stem .leaf) (.fork a f)) (gpSg A B)
  | md {k n a : Tree} {A : PER} : gdGrade k < 4 → GblDec uP a A →
      GblDec uP (.fork (.stem (.stem k)) (.fork n a)) (gblMod (gdGrade k) (gdGrade n) A)

/-- **A code denotes at most one PER**, at two levels whose universes agree. -/
theorem gblDec_det {u1 u2 : Option PER} (hu : ∀ P P', u1 = some P → u2 = some P' → P = P')
    {c : Tree} {S S' : PER} (h1 : GblDec u1 c S) (h2 : GblDec u2 c S') : S = S' := by
  induction h1 generalizing S' with
  | bool => cases h2; rfl
  | univ h =>
    cases h2 with
    | univ h' => exact hu _ _ h h'
  | pi ha hf hB hr iha ihB =>
    cases h2 with
    | pi ha' hf' hB' hr' =>
      obtain rfl := iha ha'
      apply gpPi_congr
      intro x hx
      obtain ⟨c, hc⟩ := hf x hx
      exact ihB x c hx hc (hB' x c hx hc)
  | sg ha hf hB hr iha ihB =>
    cases h2 with
    | sg ha' hf' hB' hr' =>
      obtain rfl := iha ha'
      apply gpSg_congr
      intro x hx
      obtain ⟨c, hc⟩ := hf x hx
      exact ihB x c hx hc (hB' x c hx hc)
  | md hk ha iha =>
    cases h2 with
    | md hk' ha' => obtain rfl := iha ha'; rfl

theorem gblSame_hu (u : Option PER) : ∀ P P', u = some P → u = some P' → P = P' := by
  intro P P' h1 h2
  rw [h1] at h2
  exact Option.some.inj h2

/-- Small codes are codes at every level, with the same meaning. -/
theorem gblDec_lift {u : Option PER} {c : Tree} {S : PER} (h : GblDec none c S) : GblDec u c S := by
  induction h with
  | bool => exact .bool
  | univ h => cases h
  | pi ha hf hB hr iha ihB => exact .pi iha hf ihB hr
  | sg ha hf hB hr iha ihB => exact .sg iha hf ihB hr
  | md hk ha iha => exact .md hk iha

/-- **The universe**: small codes, equal when they denote the same PER. -/
def gblU : PER where
  rel c c' := ∃ S, GblDec none c S ∧ GblDec none c' S
  symm := by
    intro c c' h
    obtain ⟨S, h1, h2⟩ := h
    exact ⟨S, h2, h1⟩
  trans := by
    intro c c' c'' h1 h2
    obtain ⟨S, d1, d2⟩ := h1
    obtain ⟨S', d2', d3⟩ := h2
    obtain rfl := gblDec_det (gblSame_hu none) d2 d2'
    exact ⟨_, d1, d3⟩

/-- The large level: the code `stem △` denotes the universe. -/
abbrev gblL : Option PER := some gblU

/-- The levels whose codes are large codes: `none` and `gblL`. -/
def gblUp (u : Option PER) : Prop := ∀ c S, GblDec u c S → GblDec gblL c S

theorem gblUp_L : gblUp gblL := fun _ _ d => d
theorem gblUp_none : gblUp none := fun _ _ d => gblDec_lift d

/-! ## Programs denoting PERs -/

/-- The program `t` at the input `x` computes a code denoting `S`. -/
def gblAt (u : Option PER) (t x : Tree) (S : PER) : Prop := ∃ c, Eval t x c ∧ GblDec u c S

theorem gblAt_det {u : Option PER} {t x : Tree} {S S' : PER} (h : gblAt u t x S)
    (h' : gblAt u t x S') : S = S' := by
  obtain ⟨c, e, d⟩ := h
  obtain ⟨c', e', d'⟩ := h'
  obtain rfl := e.det e'
  exact gblDec_det (gblSame_hu u) d d'

theorem gblAt_up {u : Option PER} {t x : Tree} {S : PER} (hl : gblUp u) (h : gblAt u t x S) :
    gblAt gblL t x S := by
  obtain ⟨c, e, d⟩ := h
  exact ⟨c, e, hl _ _ d⟩

theorem gblAt_comp {u : Option PER} {a s x y : Tree} {S : PER} (hs : Eval s x y)
    (h : gblAt u a y S) : gblAt u (compT a s) x S := by
  obtain ⟨c, e, d⟩ := h
  exact ⟨c, compT_eval hs e, d⟩

theorem gblAt_comp_inv {u : Option PER} {a s x y : Tree} {S : PER} (h : gblAt u (compT a s) x S)
    (hs : Eval s x y) : gblAt u a y S := by
  obtain ⟨c, e, d⟩ := h
  obtain ⟨b, h1, h2⟩ := grCompT_inv e
  obtain rfl := hs.det h1
  exact ⟨c, h2, d⟩

theorem gblAt_curry (u : Option PER) (b x z : Tree) (T : PER) :
    gblAt u (curryAt b x) z T ↔ gblAt u b (.fork x z) T := by
  constructor
  · intro h
    obtain ⟨c, e, d⟩ := h
    exact ⟨c, (curry_beta _ _ _ _).1 e, d⟩
  · intro h
    obtain ⟨c, e, d⟩ := h
    exact ⟨c, (curry_beta _ _ _ _).2 e, d⟩

theorem gblK_at {u : Option PER} {c x : Tree} {S : PER} (d : GblDec u c S) :
    gblAt u (.fork .leaf c) x S :=
  ⟨c, Eval.k _ _, d⟩

/-- The PER denoted by `t` at `x` (empty when there is none). Chosen
classically: it is used in proofs only, never computed. -/
noncomputable def gblDen (u : Option PER) (t x : Tree) : PER :=
  open Classical in if h : ∃ S, gblAt u t x S then h.choose else grEmpty

theorem gblDen_spec {u : Option PER} {t x : Tree} {S : PER} (h : gblAt u t x S) :
    gblDen u t x = S := by
  have hex : ∃ S, gblAt u t x S := ⟨S, h⟩
  unfold gblDen
  split
  · next h' => exact gblAt_det h'.choose_spec h
  · next h' => exact absurd hex h'

/-- The fibre at `z` of the family that `b` computes over the environment `x`. -/
noncomputable def gblFib (u : Option PER) (b x z : Tree) : PER := gblDen u b (.fork x z)

/-! ## Contexts -/

/-- **Context extension**: pairs `fork x y` with `x` an environment of `R` and
`y` an element of the type that the program `a` computes at `x`. -/
def gblExt (R : PER) (a : Tree) : PER where
  rel p q := ∃ x y x' y' S, p = .fork x y ∧ q = .fork x' y' ∧ R.rel x x' ∧
    gblAt gblL a x S ∧ gblAt gblL a x' S ∧ S.rel y y'
  symm := by
    intro p q h
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    exact ⟨x', y', x, y, S, rfl, rfl, R.symm hx, h2, h1, S.symm hy⟩
  trans := by
    intro p q r h h'
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    obtain ⟨x2, y2, x'', y'', S', e, rfl, hx', h1', h2', hy'⟩ := h'
    injection e with e1 e2
    subst e1 e2
    obtain rfl := gblAt_det h2 h1'
    exact ⟨x, y, x'', y'', _, rfl, rfl, R.trans hx hx', h1, h2', PER.trans _ hy hy'⟩

theorem gblExt_mk {R A : PER} {a x x' z z' : Tree} (hx : R.rel x x') (h1 : gblAt gblL a x A)
    (h2 : gblAt gblL a x' A) (hz : A.rel z z') : (gblExt R a).rel (.fork x z) (.fork x' z') :=
  ⟨x, z, x', z', A, rfl, rfl, hx, h1, h2, hz⟩

/-- **Environments of a context**, by structural recursion on the tree: `△`
is the empty context, `fork Γ A` extends `Γ` by `A`; any other tree is a
context with no environments. -/
def gblCtxEl : Tree → PER
  | .leaf => grUnit
  | .stem _ => grEmpty
  | .fork g a => gblExt (gblCtxEl g) a

@[simp] theorem gblCtxEl_leaf : gblCtxEl .leaf = grUnit := rfl
@[simp] theorem gblCtxEl_fork (g a : Tree) : gblCtxEl (.fork g a) = gblExt (gblCtxEl g) a := rfl

/-- Equality of contexts: the same environments. -/
def gblConRel (g g' : Tree) : Prop := ∀ p q, (gblCtxEl g).rel p q ↔ (gblCtxEl g').rel p q

theorem gblCtxEl_congr {g g' : Tree} (h : gblConRel g g') : gblCtxEl g = gblCtxEl g' := grPER_eq h

/-! ## Types and terms -/

/-- **Equality of types over `R`** at level `u`: at related environments the
two programs compute codes denoting the same PER. -/
def gblTyU (u : Option PER) (R : PER) (a a' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ S, gblAt u a x S ∧ gblAt u a' x' S

/-- Equality of types of the model (large codes). -/
abbrev gblTyRel (R : PER) (a a' : Tree) : Prop := gblTyU gblL R a a'

/-- **Equality of terms of type `a` over `R`**: at related environments the
type denotes one PER at both, and the two programs compute elements related
by it. -/
def gblTmRel (R : PER) (a t t' : Tree) : Prop :=
  ∀ x x', R.rel x x' → ∃ S y y', gblAt gblL a x S ∧ gblAt gblL a x' S ∧ Eval t x y ∧
    Eval t' x' y' ∧ S.rel y y'

theorem gblTyU_symm {u : Option PER} {R : PER} {a a' : Tree} (h : gblTyU u R a a') :
    gblTyU u R a' a := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := h x' x (R.symm hx)
  exact ⟨S, h2, h1⟩

theorem gblTyU_trans {u : Option PER} {R : PER} {a a' a'' : Tree} (h1 : gblTyU u R a a')
    (h2 : gblTyU u R a' a'') : gblTyU u R a a'' := by
  intro x x' hx
  obtain ⟨S, e1, e2⟩ := h1 x x' hx
  obtain ⟨S', f1, f2⟩ := h2 x' x' (grRel_right hx)
  obtain rfl := gblAt_det e2 f1
  exact ⟨_, e1, f2⟩

theorem gblTyU_left {u : Option PER} {R : PER} {a a' : Tree} (h : gblTyU u R a a') :
    gblTyU u R a a :=
  gblTyU_trans h (gblTyU_symm h)

theorem gblTyU_right {u : Option PER} {R : PER} {a a' : Tree} (h : gblTyU u R a a') :
    gblTyU u R a' a' :=
  gblTyU_trans (gblTyU_symm h) h

theorem gblTyU_up {u : Option PER} {R : PER} {a a' : Tree} (hl : gblUp u) (h : gblTyU u R a a') :
    gblTyRel R a a' := by
  intro x x' hx
  obtain ⟨S, h1, h2⟩ := h x x' hx
  exact ⟨S, gblAt_up hl h1, gblAt_up hl h2⟩

/-- Equal types denote one PER at both of two related environments. -/
theorem gblTyU_pt {u : Option PER} {R : PER} {a a' x x' : Tree} (h : gblTyU u R a a')
    (hx : R.rel x x') :
    ∃ S, gblAt u a x S ∧ gblAt u a x' S ∧ gblAt u a' x S ∧ gblAt u a' x' S := by
  obtain ⟨S, e1, e2⟩ := h x x' hx
  obtain ⟨S2, f1, f2⟩ := h x' x' (grRel_right hx)
  obtain ⟨S3, g1, g2⟩ := h x x (grRel_left hx)
  obtain rfl := gblAt_det e2 f2
  obtain rfl := gblAt_det e1 g1
  exact ⟨_, e1, f1, g2, e2⟩

theorem gblTmRel_symm {R : PER} {a t t' : Tree} (h : gblTmRel R a t t') : gblTmRel R a t' t := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := h x' x (R.symm hx)
  exact ⟨S, y', y, h2, h1, e2, e1, S.symm hy⟩

theorem gblTmRel_trans {R : PER} {a t t' t'' : Tree} (h1 : gblTmRel R a t t')
    (h2 : gblTmRel R a t' t'') : gblTmRel R a t t'' := by
  intro x x' hx
  obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h1 x x' hx
  obtain ⟨S', z, z', b1, b2, f1, f2, hz⟩ := h2 x' x' (grRel_right hx)
  obtain rfl := gblAt_det a2 b1
  obtain rfl := e2.det f1
  exact ⟨_, _, _, a1, a2, e1, f2, PER.trans _ hy hz⟩

/-- A term may be replaced, on the right, by a program with the same results
on the environments. -/
theorem gblTmRel_ext {R : PER} {a t t' t'' : Tree} (h : gblTmRel R a t t')
    (he : ∀ x, R.rel x x → ∃ r, Eval t' x r ∧ Eval t'' x r) : gblTmRel R a t t'' := by
  intro x x' hx
  obtain ⟨S, y, y', h1, h2, e1, e2, hy⟩ := h x x' hx
  obtain ⟨r, f1, f2⟩ := he x' (grRel_right hx)
  obtain rfl := e2.det f1
  exact ⟨S, y, _, h1, h2, e1, f2, hy⟩

/-- Terms of equal types are the same. -/
theorem gblTmRel_congr {R : PER} {a a' t t' : Tree} (ha : gblTyRel R a a') :
    gblTmRel R a t t' ↔ gblTmRel R a' t t' := by
  constructor
  · intro h x x' hx
    obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
    obtain ⟨T, k1, -, k3, k4⟩ := gblTyU_pt ha hx
    obtain rfl := gblAt_det a1 k1
    exact ⟨_, y, y', k3, k4, e1, e2, hy⟩
  · intro h x x' hx
    obtain ⟨S, y, y', a1, a2, e1, e2, hy⟩ := h x x' hx
    obtain ⟨T, k1, k2, k3, -⟩ := gblTyU_pt ha hx
    obtain rfl := gblAt_det a1 k3
    exact ⟨_, y, y', k1, k2, e1, e2, hy⟩

/-- Extensions by equal types are the same. -/
theorem gblExt_congr {R : PER} {a a' : Tree} (ha : gblTyRel R a a') (p q : Tree) :
    (gblExt R a).rel p q ↔ (gblExt R a').rel p q := by
  constructor
  · intro h
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    obtain ⟨T, k1, -, k3, k4⟩ := gblTyU_pt ha hx
    obtain rfl := gblAt_det h1 k1
    exact ⟨x, y, x', y', _, rfl, rfl, hx, k3, k4, hy⟩
  · intro h
    obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
    obtain ⟨T, k1, k2, k3, -⟩ := gblTyU_pt ha hx
    obtain rfl := gblAt_det h1 k3
    exact ⟨x, y, x', y', _, rfl, rfl, hx, k1, k2, hy⟩

theorem gblExt_eq {R : PER} {a a' : Tree} (ha : gblTyRel R a a') : gblExt R a = gblExt R a' :=
  grPER_eq (gblExt_congr ha)

theorem gblConRel_ext {g g' a a' : Tree} (hg : gblConRel g g') (ha : gblTyRel (gblCtxEl g) a a') :
    gblConRel (.fork g a) (.fork g' a') := by
  intro p q
  show (gblExt (gblCtxEl g) a).rel p q ↔ (gblExt (gblCtxEl g') a').rel p q
  rw [← gblCtxEl_congr hg]
  exact gblExt_congr ha p q

/-! ## The CwF structure -/

theorem gblTyU_comp {u : Option PER} {R S : PER} {s s' a a' : Tree} (hs : (R.arrow S).rel s s')
    (ha : gblTyU u S a a') : gblTyU u R (compT a s) (compT a' s') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, h1, h2⟩ := ha y y' hy
  exact ⟨T, gblAt_comp e1 h1, gblAt_comp e2 h2⟩

theorem gblTyU_comp_id {u : Option PER} {R : PER} {a : Tree} (ha : gblTyU u R a a) :
    gblTyU u R (compT a idT) a := by
  intro x x' hx
  obtain ⟨T, h1, h2⟩ := ha x x' hx
  exact ⟨T, gblAt_comp (idT_eval x) h1, h2⟩

theorem gblTyU_assoc {u : Option PER} {R S Q : PER} {s t a : Tree} (hs : (R.arrow S).rel s s)
    (ht : (S.arrow Q).rel t t) (ha : gblTyU u Q a a) :
    gblTyU u R (compT a (compT t s)) (compT (compT a t) s) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨z, z', f1, f2, hz⟩ := ht y y' hy
  obtain ⟨P, g1, g2⟩ := ha z z' hz
  exact ⟨P, gblAt_comp (compT_eval e1 f1) g1, gblAt_comp e2 (gblAt_comp f2 g2)⟩

theorem gblTmRel_sub {R S : PER} {s s' a t t' : Tree} (hs : (R.arrow S).rel s s')
    (ht : gblTmRel S a t t') : gblTmRel R (compT a s) (compT t s) (compT t' s') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, u, u', k1, k2, f1, f2, hu⟩ := ht y y' hy
  obtain ⟨w, w', g1, g2, hw⟩ := hs x' x' (grRel_right hx)
  obtain rfl := e2.det g2
  obtain ⟨T2, -, -, l1, l2, -, -, -⟩ := ht _ _ hw
  obtain rfl := gblAt_det k2 l2
  exact ⟨_, u, u', gblAt_comp e1 k1, gblAt_comp g1 l1, compT_eval e1 f1, compT_eval e2 f2, hu⟩

theorem gblTmRel_comp_id {R : PER} {a t t' : Tree} (ht : gblTmRel R a t t') :
    gblTmRel R a (compT t idT) t' := by
  intro x x' hx
  obtain ⟨S, u, u', k1, k2, f1, f2, hu⟩ := ht x x' hx
  exact ⟨S, u, u', k1, k2, compT_eval (idT_eval x) f1, f2, hu⟩

theorem gblTmRel_assoc {R S Q : PER} {s t a u : Tree} (hs : (R.arrow S).rel s s)
    (ht : (S.arrow Q).rel t t) (hu : gblTmRel Q a u u) :
    gblTmRel R (compT a (compT t s)) (compT u (compT t s)) (compT (compT u t) s) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨z, z', f1, f2, hz⟩ := ht y y' hy
  obtain ⟨P, w, w', g1, g2, g3, g4, hw⟩ := hu z z' hz
  exact ⟨P, w, w', gblAt_comp (compT_eval e1 f1) g1, gblAt_comp (compT_eval e2 f2) g2,
    compT_eval (compT_eval e1 f1) g3, compT_eval e2 (compT_eval f2 g4), hw⟩

theorem gblExt_fst (R : PER) (a : Tree) : ((gblExt R a).arrow R).rel fstT fstT := by
  intro p q h
  obtain ⟨x, y, x', y', S, rfl, rfl, hx, -⟩ := h
  exact ⟨x, x', fstT_eval _ _, fstT_eval _ _, hx⟩

theorem gblExt_snd (R : PER) (a : Tree) : gblTmRel (gblExt R a) (compT a fstT) sndT sndT := by
  intro p q h
  obtain ⟨x, y, x', y', S, rfl, rfl, hx, h1, h2, hy⟩ := h
  exact ⟨S, y, y', gblAt_comp (fstT_eval _ _) h1, gblAt_comp (fstT_eval _ _) h2,
    sndT_eval _ _, sndT_eval _ _, hy⟩

theorem gblExt_pair {R S : PER} {a s s' t t' : Tree} (hs : (R.arrow S).rel s s')
    (ha : gblTyRel S a a) (ht : gblTmRel R (compT a s) t t') :
    (R.arrow (gblExt S a)).rel (pairT s t) (pairT s' t') := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, u, u', k1, -, f1, f2, hu⟩ := ht x x' hx
  obtain ⟨T', l1, l2, -, -⟩ := gblTyU_pt ha hy
  obtain rfl := gblAt_det (gblAt_comp_inv k1 e1) l1
  exact ⟨_, _, pairT_eval e1 f1, pairT_eval e2 f2, gblExt_mk hy l1 l2 hu⟩

theorem gblArrow_fst_pairT {R S : PER} {a s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : gblTmRel R (compT a s) t t) : (R.arrow S).rel (compT fstT (pairT s t)) s := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨_, u, _, _, _, f3, _, _⟩ := ht x x (grRel_left hx)
  exact ⟨y, y', compT_eval (pairT_eval e1 f3) (fstT_eval _ _), e2, hy⟩

theorem gblTm_snd_pairT {R S : PER} {a s t : Tree} (hs : (R.arrow S).rel s s)
    (ht : gblTmRel R (compT a s) t t) : gblTmRel R (compT a s) (compT sndT (pairT s t)) t := by
  intro x x' hx
  obtain ⟨S', u, u', k1, k2, f3, f4, hu⟩ := ht x x' hx
  obtain ⟨y, _, e1, _, _⟩ := hs x x (grRel_left hx)
  exact ⟨S', u, u', k1, k2, compT_eval (pairT_eval e1 f3) (sndT_eval _ _), f4, hu⟩

/-- `ε = K △` is a substitution into `◇`. -/
theorem gblEps_arrow (R : PER) : (R.arrow grUnit).rel (.fork .leaf .leaf) (.fork .leaf .leaf) :=
  fun _ _ _ => ⟨.leaf, .leaf, Eval.k _ _, Eval.k _ _, rfl, rfl⟩

/-- Every substitution into `◇` is `ε`. -/
theorem gblEps_unique {R : PER} {s : Tree} (hs : (R.arrow grUnit).rel s s) :
    (R.arrow grUnit).rel s (.fork .leaf .leaf) := by
  intro x x' hx
  obtain ⟨c, d, e1, -, hc, -⟩ := hs x x' hx
  exact ⟨c, .leaf, e1, Eval.k _ _, hc, rfl⟩

/-- `⟨σ, t⟩ ∘ τ = ⟨σ ∘ τ, t[τ]⟩`. -/
theorem gblPairComp {R S Q : PER} {a s t τ : Tree} (hτ : (R.arrow S).rel τ τ)
    (hs : (S.arrow Q).rel s s) (ha : gblTyRel Q a a) (ht : gblTmRel S (compT a s) t t) :
    (R.arrow (gblExt Q a)).rel (compT (pairT s t) τ) (pairT (compT s τ) (compT t τ)) := by
  have hp := gblExt_pair hs ha ht
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hτ x x' hx
  obtain ⟨p, p', f1, f2, hpp⟩ := hp y y' hy
  obtain ⟨b, _, g1, _, _⟩ := hs y' y' (grRel_right hy)
  obtain ⟨_, u, _, _, _, g3, _, _⟩ := ht y' y' (grRel_right hy)
  obtain rfl := f2.det (pairT_eval g1 g3)
  exact ⟨p, _, compT_eval e1 f1, pairT_eval (compT_eval e2 g1) (compT_eval e2 g3), hpp⟩

/-- `⟨p, q⟩ = id`. -/
theorem gblPairEta (R : PER) (a : Tree) :
    ((gblExt R a).arrow (gblExt R a)).rel (pairT fstT sndT) idT := by
  intro p q hpq
  obtain ⟨x, y, x', y', _, rfl, rfl, -⟩ := id hpq
  exact ⟨_, _, pairT_eval (fstT_eval x y) (sndT_eval x y), idT_eval _, hpq⟩

/-- The single substitution `⟨u⟩ = ⟨id, u⟩ = pairT idT u`. -/
theorem gblSgl_rel {R : PER} {a u u' : Tree} (ha : gblTyRel R a a) (hu : gblTmRel R a u u') :
    (R.arrow (gblExt R a)).rel (pairT idT u) (pairT idT u') :=
  gblExt_pair (id_typed R) ha ((gblTmRel_congr (gblTyU_symm (gblTyU_comp_id ha))).1 hu)

/-! ## Π and Σ: formation -/

/-- The lifting `σ↑ : Sub (Γ.A[σ]) (Δ.A)`. -/
theorem gblLift_rel {R S : PER} {a s s' : Tree} (ha : gblTyRel S a a)
    (hs : (R.arrow S).rel s s') :
    ((gblExt R (compT a s)).arrow (gblExt S a)).rel (gpLiftP s) (gpLiftP s') := by
  intro p p' hp
  obtain ⟨x, z, x', z', A, rfl, rfl, hx, h1, h2, hz⟩ := hp
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨T, k1, k2, -, -⟩ := gblTyU_pt ha hy
  obtain rfl := gblAt_det (gblAt_comp_inv h1 e1) k1
  exact ⟨_, _, gpLift_eval e1, gpLift_eval e2, gblExt_mk hy k1 k2 hz⟩

theorem gblDec_piB {u : Option PER} {c f : Tree} {A : PER} {B : Tree → PER} (hc : GblDec u c A)
    (hB : ∀ z, A.rel z z → gblAt u f z (B z)) (hr : ∀ z z', A.rel z z' → B z = B z') :
    GblDec u (.fork .leaf (.fork c f)) (gpPi A B) := by
  refine .pi hc (fun z hz => ?_) (fun z d hz e => ?_) hr
  · obtain ⟨d, e, -⟩ := hB z hz
    exact ⟨d, e⟩
  · obtain ⟨d', e', hd⟩ := hB z hz
    obtain rfl := e.det e'
    exact hd

theorem gblDec_sgB {u : Option PER} {c f : Tree} {A : PER} {B : Tree → PER} (hc : GblDec u c A)
    (hB : ∀ z, A.rel z z → gblAt u f z (B z)) (hr : ∀ z z', A.rel z z' → B z = B z') :
    GblDec u (.fork (.stem .leaf) (.fork c f)) (gpSg A B) := by
  refine .sg hc (fun z hz => ?_) (fun z d hz e => ?_) hr
  · obtain ⟨d, e, -⟩ := hB z hz
    exact ⟨d, e⟩
  · obtain ⟨d', e', hd⟩ := hB z hz
    obtain rfl := e.det e'
    exact hd

/-- The fibres of a family over two related environments. -/
theorem gblFib_spec {u : Option PER} {R A : PER} {a b b' x x' z z' : Tree} (hl : gblUp u)
    (hb : gblTyU u (gblExt R a) b b') (hx : R.rel x x') (h1 : gblAt u a x A) (h2 : gblAt u a x' A)
    (hz : A.rel z z') :
    gblAt u b (.fork x z) (gblFib u b x z) ∧ gblAt u b' (.fork x' z') (gblFib u b x z) := by
  obtain ⟨T, k1, k2⟩ := hb _ _ (gblExt_mk hx (gblAt_up hl h1) (gblAt_up hl h2) hz)
  have e : gblFib u b x z = T := gblDen_spec k1
  rw [e]
  exact ⟨k1, k2⟩

theorem gblFib_resp {u : Option PER} {R A : PER} {a b x : Tree} (hl : gblUp u)
    (hb : gblTyU u (gblExt R a) b b) (hx : R.rel x x) (h1 : gblAt u a x A) :
    ∀ z z', A.rel z z' → gblFib u b x z = gblFib u b x z' := by
  intro z z' hz
  obtain ⟨T, k1, k2⟩ := hb _ _ (gblExt_mk hx (gblAt_up hl h1) (gblAt_up hl h1) hz)
  exact (gblDen_spec k1).trans (gblDen_spec k2).symm

theorem gblFib_eq {u : Option PER} {R A : PER} {a b b' x x' : Tree} (hl : gblUp u)
    (hb : gblTyU u (gblExt R a) b b') (hx : R.rel x x') (h1 : gblAt u a x A) (h2 : gblAt u a x' A) :
    ∀ z, A.rel z z → gblFib u b x z = gblFib u b' x' z := by
  intro z hz
  obtain ⟨T, k1, k2⟩ := hb _ _ (gblExt_mk hx (gblAt_up hl h1) (gblAt_up hl h2) hz)
  exact (gblDen_spec k1).trans (gblDen_spec k2).symm

/-- What `Π A B` denotes at an environment `x`. -/
theorem gblPiP_at {u : Option PER} {R A : PER} {a b x : Tree} (hl : gblUp u) (hx : R.rel x x)
    (ha : gblAt u a x A) (hb : gblTyU u (gblExt R a) b b) :
    gblAt u (gpPiP a b) x (gpPi A (gblFib u b x)) := by
  obtain ⟨c, e, d⟩ := ha
  refine ⟨_, gpPiP_eval e, gblDec_piB d (fun z hz => ?_) (gblFib_resp hl hb hx ⟨c, e, d⟩)⟩
  exact (gblAt_curry _ _ _ _ _).2 (gblFib_spec hl hb hx ⟨c, e, d⟩ ⟨c, e, d⟩ hz).1

/-- What `Σ A B` denotes at an environment `x`. -/
theorem gblSgP_at {u : Option PER} {R A : PER} {a b x : Tree} (hl : gblUp u) (hx : R.rel x x)
    (ha : gblAt u a x A) (hb : gblTyU u (gblExt R a) b b) :
    gblAt u (gpSgP a b) x (gpSg A (gblFib u b x)) := by
  obtain ⟨c, e, d⟩ := ha
  refine ⟨_, gpSgP_eval e, gblDec_sgB d (fun z hz => ?_) (gblFib_resp hl hb hx ⟨c, e, d⟩)⟩
  exact (gblAt_curry _ _ _ _ _).2 (gblFib_spec hl hb hx ⟨c, e, d⟩ ⟨c, e, d⟩ hz).1

/-- **Π-formation respects equality**, at either level. -/
theorem gblPiP_rel {u : Option PER} {R : PER} {a a' b b' : Tree} (hl : gblUp u)
    (ha : gblTyU u R a a') (hb : gblTyU u (gblExt R a) b b') :
    gblTyU u R (gpPiP a b) (gpPiP a' b') := by
  intro x x' hx
  obtain ⟨A, h1, h2, -, h4⟩ := gblTyU_pt ha hx
  have hb' : gblTyU u (gblExt R a') b' b' := by
    rw [← gblExt_eq (gblTyU_up hl ha)]
    exact gblTyU_right hb
  refine ⟨_, gblPiP_at hl (grRel_left hx) h1 (gblTyU_left hb), ?_⟩
  rw [gpPi_congr (gblFib_eq hl hb hx h1 h2)]
  exact gblPiP_at hl (grRel_right hx) h4 hb'

/-- **Σ-formation respects equality**, at either level. -/
theorem gblSgP_rel {u : Option PER} {R : PER} {a a' b b' : Tree} (hl : gblUp u)
    (ha : gblTyU u R a a') (hb : gblTyU u (gblExt R a) b b') :
    gblTyU u R (gpSgP a b) (gpSgP a' b') := by
  intro x x' hx
  obtain ⟨A, h1, h2, -, h4⟩ := gblTyU_pt ha hx
  have hb' : gblTyU u (gblExt R a') b' b' := by
    rw [← gblExt_eq (gblTyU_up hl ha)]
    exact gblTyU_right hb
  refine ⟨_, gblSgP_at hl (grRel_left hx) h1 (gblTyU_left hb), ?_⟩
  rw [gpSg_congr (gblFib_eq hl hb hx h1 h2)]
  exact gblSgP_at hl (grRel_right hx) h4 hb'

/-- `(Π A B)[σ] = Π A[σ] B[σ↑]`, at either level. -/
theorem gblPiP_sub {u : Option PER} {R S : PER} {a b s : Tree} (hl : gblUp u)
    (hs : (R.arrow S).rel s s) (ha : gblTyU u S a a) (hb : gblTyU u (gblExt S a) b b) :
    gblTyU u R (compT (gpPiP a b) s) (gpPiP (compT a s) (compT b (gpLiftP s))) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨A, h1, h2, -, -⟩ := gblTyU_pt ha hy
  refine ⟨_, gblAt_comp e1 (gblPiP_at hl (grRel_left hy) h1 hb), ?_⟩
  obtain ⟨c, ec, dc⟩ := h2
  refine ⟨_, gpPiP_eval (compT_eval e2 ec),
    gblDec_piB dc (fun z hz => ?_) (gblFib_resp hl hb (grRel_left hy) h1)⟩
  have k := gblFib_spec hl hb hy h1 ⟨c, ec, dc⟩ hz
  exact (gblAt_curry _ _ _ _ _).2 (gblAt_comp (gpLift_eval e2) k.2)

/-- `(Σ A B)[σ] = Σ A[σ] B[σ↑]`, at either level. -/
theorem gblSgP_sub {u : Option PER} {R S : PER} {a b s : Tree} (hl : gblUp u)
    (hs : (R.arrow S).rel s s) (ha : gblTyU u S a a) (hb : gblTyU u (gblExt S a) b b) :
    gblTyU u R (compT (gpSgP a b) s) (gpSgP (compT a s) (compT b (gpLiftP s))) := by
  intro x x' hx
  obtain ⟨y, y', e1, e2, hy⟩ := hs x x' hx
  obtain ⟨A, h1, h2, -, -⟩ := gblTyU_pt ha hy
  refine ⟨_, gblAt_comp e1 (gblSgP_at hl (grRel_left hy) h1 hb), ?_⟩
  obtain ⟨c, ec, dc⟩ := h2
  refine ⟨_, gpSgP_eval (compT_eval e2 ec),
    gblDec_sgB dc (fun z hz => ?_) (gblFib_resp hl hb (grRel_left hy) h1)⟩
  have k := gblFib_spec hl hb hy h1 ⟨c, ec, dc⟩ hz
  exact (gblAt_curry _ _ _ _ _).2 (gblAt_comp (gpLift_eval e2) k.2)

/-! ## Π: abstraction and application -/

/-- **`λ = curryT`** sends terms of `B` over `Γ.A` to terms of `Π A B`. -/
theorem gblLam_rel {R : PER} {a b t t' : Tree} (ha : gblTyRel R a a)
    (hb : gblTyRel (gblExt R a) b b) (ht : gblTmRel (gblExt R a) b t t') :
    gblTmRel R (gpPiP a b) (curryT t) (curryT t') := by
  intro x x' hx
  obtain ⟨A, h1, h2, -, -⟩ := gblTyU_pt ha hx
  have P1 := gblPiP_at gblUp_L (grRel_left hx) h1 hb
  have P2 := gblPiP_at gblUp_L (grRel_right hx) h2 hb
  rw [← gpPi_congr (gblFib_eq gblUp_L hb hx h1 h2)] at P2
  refine ⟨_, _, _, P1, P2, curry_eval t x, curry_eval t' x',
    gblFib_resp gblUp_L hb (grRel_left hx) h1, fun z z' hz => ?_⟩
  obtain ⟨T, w, w', k1, k2, f1, f2, hw⟩ := ht _ _ (gblExt_mk hx h1 h2 hz)
  refine ⟨w, w', (curry_beta _ _ _ _).2 f1, (curry_beta _ _ _ _).2 f2, ?_⟩
  have e : gblFib gblL b x z = T := gblDen_spec k1
  rw [e]
  exact hw

/-- **`app = uncurryT`** sends terms of `Π A B` to terms of `B` over `Γ.A`. -/
theorem gblApp_rel {R : PER} {a b t t' : Tree}
    (hb : gblTyRel (gblExt R a) b b) (ht : gblTmRel R (gpPiP a b) t t') :
    gblTmRel (gblExt R a) b (uncurryT t) (uncurryT t') := by
  intro p p' hp
  obtain ⟨x, z, x', z', A, rfl, rfl, hx, h1, h2, hz⟩ := hp
  obtain ⟨P, g, g', k1, -, f1, f2, hg⟩ := ht x x' hx
  obtain rfl := gblAt_det k1 (gblPiP_at gblUp_L (grRel_left hx) h1 hb)
  obtain ⟨-, hm⟩ := hg
  obtain ⟨w, w', m1, m2, hw⟩ := hm z z' hz
  obtain ⟨T, l1, l2⟩ := hb _ _ (gblExt_mk hx h1 h2 hz)
  refine ⟨T, w, w', l1, l2, gpUncurry_eval f1 m1, gpUncurry_eval f2 m2, ?_⟩
  have e : gblFib gblL b x z = T := gblDen_spec l1
  rw [← e]
  exact hw

/-- β: `app (λ t) = t`. -/
theorem gblBeta {R : PER} {a b t : Tree} (ht : gblTmRel (gblExt R a) b t t) :
    gblTmRel (gblExt R a) b (uncurryT (curryT t)) t := by
  refine gblTmRel_symm (gblTmRel_ext ht ?_)
  intro p hp
  obtain ⟨S, w, w', -, -, e1, -, -⟩ := ht p p hp
  obtain ⟨x, z, _, _, _, rfl, _⟩ := hp
  exact ⟨w, e1, gpUncurry_eval (curry_eval t x) ((curry_beta _ _ _ _).2 e1)⟩

/-- η: `λ (app t) = t`. -/
theorem gblEta {R : PER} {a b t : Tree} (ha : gblTyRel R a a) (hb : gblTyRel (gblExt R a) b b)
    (ht : gblTmRel R (gpPiP a b) t t) : gblTmRel R (gpPiP a b) (curryT (uncurryT t)) t := by
  intro x x' hx
  obtain ⟨P, g, g', k1, k2, f1, f2, hg⟩ := ht x x' hx
  obtain ⟨A, h1, -, -, -⟩ := gblTyU_pt ha hx
  obtain rfl := gblAt_det k1 (gblPiP_at gblUp_L (grRel_left hx) h1 hb)
  obtain ⟨hr, hm⟩ := hg
  refine ⟨_, _, _, k1, k2, curry_eval _ x, f2, hr, fun z z' hz => ?_⟩
  obtain ⟨w, w', m1, m2, hw⟩ := hm z z' hz
  exact ⟨w, w', (curry_beta _ _ _ _).2 (gpUncurry_eval f1 m1), m2, hw⟩

/-- `(λ t)[σ] = λ (t[σ↑])`. -/
theorem gblLamSub {R S : PER} {a b t s : Tree} (hs : (R.arrow S).rel s s) (ha : gblTyRel S a a)
    (hb : gblTyRel (gblExt S a) b b) (ht : gblTmRel (gblExt S a) b t t) :
    gblTmRel R (compT (gpPiP a b) s) (compT (curryT t) s) (curryT (compT t (gpLiftP s))) := by
  intro x x' hx
  obtain ⟨P, g, g', k1, k2, f1, f2, hg⟩ := gblTmRel_sub hs (gblLam_rel ha hb ht) x x' hx
  obtain ⟨v, e1, e2⟩ := grCompT_inv f2
  obtain rfl := e2.det (curry_eval t v)
  obtain ⟨v1, v2, d1, -, hv⟩ := hs x' x' (grRel_right hx)
  obtain rfl := e1.det d1
  obtain ⟨A, h1, -, -, -⟩ := gblTyU_pt ha (grRel_left hv)
  obtain rfl := gblAt_det (gblAt_comp_inv k2 e1) (gblPiP_at gblUp_L (grRel_left hv) h1 hb)
  refine ⟨_, g, _, k1, k2, f1, curry_eval _ x', gpPi_beh hg ?_⟩
  intro z r hr
  exact (curry_beta _ _ _ _).2 (compT_eval (gpLift_eval e1) ((curry_beta _ _ _ _).1 hr))

/-! ## Σ: pairs and projections -/

theorem gblPair_rel {R : PER} {a b x x' y y' : Tree} (ha : gblTyRel R a a)
    (hb : gblTyRel (gblExt R a) b b) (hx : gblTmRel R a x x')
    (hy : gblTmRel R (compT b (pairT idT x)) y y') :
    gblTmRel R (gpSgP a b) (pairT x y) (pairT x' y') := by
  intro r r' hr
  obtain ⟨A, h1, h2, -, -⟩ := gblTyU_pt ha hr
  have P1 := gblSgP_at gblUp_L (grRel_left hr) h1 hb
  have P2 := gblSgP_at gblUp_L (grRel_right hr) h2 hb
  rw [← gpSg_congr (gblFib_eq gblUp_L hb hr h1 h2)] at P2
  obtain ⟨A2, u, u', k1, -, f1, f2, hu⟩ := hx r r' hr
  obtain rfl := gblAt_det k1 h1
  obtain ⟨T, w, w', l1, -, g1, g2, hw⟩ := hy r r' hr
  have l1' := gblAt_comp_inv l1 (pairT_eval (idT_eval r) f1)
  refine ⟨_, _, _, P1, P2, pairT_eval f1 g1, pairT_eval f2 g2,
    gblFib_resp gblUp_L hb (grRel_left hr) h1, u, w, u', w', rfl, rfl, hu, ?_⟩
  have e : gblFib gblL b r u = T := gblDen_spec l1'
  rw [e]
  exact hw

theorem gblFst_rel {R : PER} {a b t t' : Tree} (ha : gblTyRel R a a)
    (hb : gblTyRel (gblExt R a) b b) (ht : gblTmRel R (gpSgP a b) t t') :
    gblTmRel R a (compT fstT t) (compT fstT t') := by
  intro r r' hr
  obtain ⟨A, h1, h2, -, -⟩ := gblTyU_pt ha hr
  obtain ⟨P, p, p', k1, -, f1, f2, hp⟩ := ht r r' hr
  obtain rfl := gblAt_det k1 (gblSgP_at gblUp_L (grRel_left hr) h1 hb)
  obtain ⟨-, u, w, u', w', rfl, rfl, hu, -⟩ := hp
  exact ⟨A, u, u', h1, h2, compT_eval f1 (fstT_eval _ _), compT_eval f2 (fstT_eval _ _), hu⟩

theorem gblSnd_rel {R : PER} {a b t t' : Tree} (ha : gblTyRel R a a)
    (hb : gblTyRel (gblExt R a) b b) (ht : gblTmRel R (gpSgP a b) t t') :
    gblTmRel R (compT b (pairT idT (compT fstT t))) (compT sndT t) (compT sndT t') := by
  intro r r' hr
  obtain ⟨A, h1, h2, -, -⟩ := gblTyU_pt ha hr
  obtain ⟨P, p, p', k1, k2, f1, f2, hp⟩ := ht r r' hr
  obtain rfl := gblAt_det k1 (gblSgP_at gblUp_L (grRel_left hr) h1 hb)
  obtain ⟨P2, q, q', m1, -, g1, g2, hq⟩ := ht r' r' (grRel_right hr)
  obtain rfl := gblAt_det m1 k2
  obtain rfl := g2.det f2
  obtain ⟨-, u, w, u', w', rfl, rfl, hu, hw⟩ := hp
  obtain ⟨-, v, z, v', z', rfl, he, hv, -⟩ := hq
  injection he with e1 e2
  have hv' : A.rel v u' := by rw [e1]; exact hv
  have huv : A.rel u v := A.trans hu (A.symm hv')
  obtain ⟨T, l1, l2⟩ := hb _ _ (gblExt_mk hr h1 h2 huv)
  refine ⟨T, w, w', gblAt_comp (pairT_eval (idT_eval r) (compT_eval f1 (fstT_eval u w))) l1,
    gblAt_comp (pairT_eval (idT_eval r') (compT_eval g1 (fstT_eval v z))) l2,
    compT_eval f1 (sndT_eval _ _), compT_eval f2 (sndT_eval _ _), ?_⟩
  have e : gblFib gblL b r u = T := gblDen_spec l1
  rw [← e]
  exact hw

/-- `fst (x, y) = x`. -/
theorem gblFstPair {R : PER} {a b x y : Tree} (hx : gblTmRel R a x x)
    (hy : gblTmRel R (compT b (pairT idT x)) y y) :
    gblTmRel R a (compT fstT (pairT x y)) x := by
  refine gblTmRel_symm (gblTmRel_ext hx ?_)
  intro r hr
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hx r r hr
  obtain ⟨_, w, _, _, _, g1, _, _⟩ := hy r r hr
  exact ⟨u, f1, compT_eval (pairT_eval f1 g1) (fstT_eval _ _)⟩

/-- `snd (x, y) = y`. -/
theorem gblSndPair {R : PER} {a b x y : Tree} (hx : gblTmRel R a x x)
    (hy : gblTmRel R (compT b (pairT idT x)) y y) :
    gblTmRel R (compT b (pairT idT x)) (compT sndT (pairT x y)) y := by
  refine gblTmRel_symm (gblTmRel_ext hy ?_)
  intro r hr
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hx r r hr
  obtain ⟨_, w, _, _, _, g1, _, _⟩ := hy r r hr
  exact ⟨w, g1, compT_eval (pairT_eval f1 g1) (sndT_eval _ _)⟩

/-- `(fst t, snd t) = t`. -/
theorem gblSgEta {R : PER} {a b t : Tree} (ha : gblTyRel R a a) (hb : gblTyRel (gblExt R a) b b)
    (ht : gblTmRel R (gpSgP a b) t t) :
    gblTmRel R (gpSgP a b) (pairT (compT fstT t) (compT sndT t)) t := by
  refine gblTmRel_symm (gblTmRel_ext ht ?_)
  intro r hr
  obtain ⟨A, h1, -, -, -⟩ := gblTyU_pt ha hr
  obtain ⟨P, p, p', k1, -, f1, -, hp⟩ := ht r r hr
  obtain rfl := gblAt_det k1 (gblSgP_at gblUp_L hr h1 hb)
  obtain ⟨-, u, w, u', w', rfl, -⟩ := hp
  exact ⟨_, f1, pairT_eval (compT_eval f1 (fstT_eval _ _)) (compT_eval f1 (sndT_eval _ _))⟩

/-- `(a, b)[σ] = (a[σ], b[σ])`. -/
theorem gblPairSub {R S : PER} {a b x y s : Tree} (hs : (R.arrow S).rel s s)
    (ha : gblTyRel S a a) (hb : gblTyRel (gblExt S a) b b) (hx : gblTmRel S a x x)
    (hy : gblTmRel S (compT b (pairT idT x)) y y) :
    gblTmRel R (compT (gpSgP a b) s) (compT (pairT x y) s) (pairT (compT x s) (compT y s)) := by
  refine gblTmRel_ext (gblTmRel_sub hs (gblPair_rel ha hb hx hy)) ?_
  intro r hr
  obtain ⟨v, _, e, _, hv⟩ := hs r r hr
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hx v v (grRel_left hv)
  obtain ⟨_, w, _, _, _, g1, _, _⟩ := hy v v (grRel_left hv)
  exact ⟨_, compT_eval e (pairT_eval f1 g1), pairT_eval (compT_eval e f1) (compT_eval e g1)⟩

/-! ## Constants: the booleans, the universe -/

theorem gblKTy {u : Option PER} {c : Tree} {S : PER} (d : GblDec u c S) (R : PER) :
    gblTyU u R (.fork .leaf c) (.fork .leaf c) :=
  fun _ _ _ => ⟨S, gblK_at d, gblK_at d⟩

theorem gblKTy_sub {u : Option PER} {c s : Tree} {S R Q : PER} (d : GblDec u c S)
    (hs : (R.arrow Q).rel s s) : gblTyU u R (compT (.fork .leaf c) s) (.fork .leaf c) := by
  intro x x' hx
  obtain ⟨y, _, e, _, _⟩ := hs x x (grRel_left hx)
  exact ⟨S, ⟨c, compT_eval e (Eval.k _ _), d⟩, gblK_at d⟩

theorem gblKTm {c v : Tree} {S : PER} (d : GblDec gblL c S) (hv : S.rel v v) (R : PER) :
    gblTmRel R (.fork .leaf c) (.fork .leaf v) (.fork .leaf v) :=
  fun _ _ _ => ⟨S, v, v, gblK_at d, gblK_at d, Eval.k _ _, Eval.k _ _, hv⟩

theorem gblKTm_sub {c v s : Tree} {S R Q : PER} (d : GblDec gblL c S) (hv : S.rel v v)
    (hs : (R.arrow Q).rel s s) :
    gblTmRel R (.fork .leaf c) (compT (.fork .leaf v) s) (.fork .leaf v) := by
  intro x x' hx
  obtain ⟨y, _, e, _, _⟩ := hs x x (grRel_left hx)
  exact ⟨S, v, v, gblK_at d, gblK_at d, compT_eval e (Eval.k _ _), Eval.k _ _, hv⟩

/-- A boolean term takes one value, `tt` or `ff`, at two related environments. -/
theorem gblBoolTm {R : PER} {b b' x x' : Tree} (hb : gblTmRel R (.fork .leaf .leaf) b b')
    (hx : R.rel x x') : ∃ v, Eval b x v ∧ Eval b' x' v ∧ Eval b x' v ∧ (v = tt ∨ v = ff) := by
  obtain ⟨S, v, v', k1, -, e1, e2, hv⟩ := hb x x' hx
  obtain ⟨S2, w, w', k3, -, g1, g2, hw⟩ := hb x' x' (grRel_right hx)
  obtain rfl := gblAt_det k1 (gblK_at .bool)
  obtain rfl := gblAt_det k3 (gblK_at .bool)
  obtain rfl := e2.det g2
  have hvv : v = v' ∧ (v = tt ∨ v = ff) := by
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.trans h2.symm, .inl h1⟩
    · exact ⟨h1.trans h2.symm, .inr h1⟩
  have hww : w = v' := by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.trans h2.symm
    · exact h1.trans h2.symm
  refine ⟨v, e1, ?_, ?_, hvv.2⟩
  · rw [hvv.1]; exact e2
  · rw [hvv.1, ← hww]; exact g1

/-- **`if` respects equality** and has the dependent type `C[⟨b⟩]`. -/
theorem gblIf_rel {R : PER} {c ct ct' cf cf' b b' : Tree}
    (hct : gblTmRel R (compT c (pairT idT (.fork .leaf tt))) ct ct')
    (hcf : gblTmRel R (compT c (pairT idT (.fork .leaf ff))) cf cf')
    (hb : gblTmRel R (.fork .leaf .leaf) b b') :
    gblTmRel R (compT c (pairT idT b)) (gpIfP ct cf b) (gpIfP ct' cf' b') := by
  intro x x' hx
  obtain ⟨v, e1, e2, e3, hv⟩ := gblBoolTm hb hx
  rcases hv with rfl | rfl
  · obtain ⟨T, u, u', l1, l2, f1, f2, hu⟩ := hct x x' hx
    exact ⟨T, u, u',
      gblAt_comp (pairT_eval (idT_eval x) e1)
        (gblAt_comp_inv l1 (pairT_eval (idT_eval x) (Eval.k _ _))),
      gblAt_comp (pairT_eval (idT_eval x') e3)
        (gblAt_comp_inv l2 (pairT_eval (idT_eval x') (Eval.k _ _))),
      gpIf_tt e1 f1, gpIf_tt e2 f2, hu⟩
  · obtain ⟨T, u, u', l1, l2, f1, f2, hu⟩ := hcf x x' hx
    exact ⟨T, u, u',
      gblAt_comp (pairT_eval (idT_eval x) e1)
        (gblAt_comp_inv l1 (pairT_eval (idT_eval x) (Eval.k _ _))),
      gblAt_comp (pairT_eval (idT_eval x') e3)
        (gblAt_comp_inv l2 (pairT_eval (idT_eval x') (Eval.k _ _))),
      gpIf_ff e1 f1, gpIf_ff e2 f2, hu⟩

/-- `if C ct cf true = ct`. -/
theorem gblIfTrue {R : PER} {c ct cf : Tree}
    (hct : gblTmRel R (compT c (pairT idT (.fork .leaf tt))) ct ct) :
    gblTmRel R (compT c (pairT idT (.fork .leaf tt))) (gpIfP ct cf (.fork .leaf tt)) ct := by
  refine gblTmRel_symm (gblTmRel_ext hct ?_)
  intro x hx
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hct x x hx
  exact ⟨u, f1, gpIf_tt (Eval.k _ _) f1⟩

/-- `if C ct cf false = cf`. -/
theorem gblIfFalse {R : PER} {c ct cf : Tree}
    (hcf : gblTmRel R (compT c (pairT idT (.fork .leaf ff))) cf cf) :
    gblTmRel R (compT c (pairT idT (.fork .leaf ff))) (gpIfP ct cf (.fork .leaf ff)) cf := by
  refine gblTmRel_symm (gblTmRel_ext hcf ?_)
  intro x hx
  obtain ⟨_, u, _, _, _, f1, _, _⟩ := hcf x x hx
  exact ⟨u, f1, gpIf_ff (Eval.k _ _) f1⟩

/-- `(if C ct cf b)[σ] = if C[σ↑] ct[σ] cf[σ] b[σ]`. -/
theorem gblIfSub {R S : PER} {c ct cf b s : Tree} (hs : (R.arrow S).rel s s)
    (hct : gblTmRel S (compT c (pairT idT (.fork .leaf tt))) ct ct)
    (hcf : gblTmRel S (compT c (pairT idT (.fork .leaf ff))) cf cf)
    (hb : gblTmRel S (.fork .leaf .leaf) b b) :
    gblTmRel R (compT (compT c (pairT idT b)) s) (compT (gpIfP ct cf b) s)
      (gpIfP (compT ct s) (compT cf s) (compT b s)) := by
  refine gblTmRel_ext (gblTmRel_sub hs (gblIf_rel hct hcf hb)) ?_
  intro x hx
  obtain ⟨y, _, e, _, hy⟩ := hs x x hx
  obtain ⟨v, e1, -, -, hv⟩ := gblBoolTm hb (grRel_left hy)
  rcases hv with rfl | rfl
  · obtain ⟨_, u, _, _, _, f1, _, _⟩ := hct y y (grRel_left hy)
    exact ⟨u, compT_eval e (gpIf_tt e1 f1), gpIf_tt (compT_eval e e1) (compT_eval e f1)⟩
  · obtain ⟨_, u, _, _, _, f1, _, _⟩ := hcf y y (grRel_left hy)
    exact ⟨u, compT_eval e (gpIf_ff e1 f1), gpIf_ff (compT_eval e e1) (compT_eval e f1)⟩

/-- **Terms of the universe are programs computing small codes**, compared by
what the codes denote. -/
theorem gblTmU_iff {R : PER} {t t' : Tree} :
    gblTmRel R (.fork .leaf (.stem .leaf)) t t' ↔ gblTyU none R t t' := by
  constructor
  · intro h x x' hx
    obtain ⟨S, y, y', k1, -, e1, e2, hy⟩ := h x x' hx
    obtain rfl := gblAt_det k1 (gblK_at (.univ rfl))
    obtain ⟨P, d1, d2⟩ := hy
    exact ⟨P, ⟨y, e1, d1⟩, ⟨y', e2, d2⟩⟩
  · intro h x x' hx
    obtain ⟨P, ⟨y, e1, d1⟩, ⟨y', e2, d2⟩⟩ := h x x' hx
    exact ⟨gblU, y, y', gblK_at (.univ rfl), gblK_at (.univ rfl), e1, e2, P, d1, d2⟩

/-- `El` is the identity on programs: a term of the universe is a type. -/
theorem gblEl_rel {R : PER} {a a' : Tree} (ha : gblTmRel R (.fork .leaf (.stem .leaf)) a a') :
    gblTyRel R a a' :=
  gblTyU_up gblUp_none (gblTmU_iff.1 ha)

/-- The code `π a b` respects equality. -/
theorem gblPiC_rel {R : PER} {a a' b b' : Tree} (ha : gblTmRel R (.fork .leaf (.stem .leaf)) a a')
    (hb : gblTmRel (gblExt R a) (.fork .leaf (.stem .leaf)) b b') :
    gblTmRel R (.fork .leaf (.stem .leaf)) (gpPiP a b) (gpPiP a' b') :=
  gblTmU_iff.2 (gblPiP_rel gblUp_none (gblTmU_iff.1 ha) (gblTmU_iff.1 hb))

/-- The code `σ a b` respects equality. -/
theorem gblSgC_rel {R : PER} {a a' b b' : Tree} (ha : gblTmRel R (.fork .leaf (.stem .leaf)) a a')
    (hb : gblTmRel (gblExt R a) (.fork .leaf (.stem .leaf)) b b') :
    gblTmRel R (.fork .leaf (.stem .leaf)) (gpSgP a b) (gpSgP a' b') :=
  gblTmU_iff.2 (gblSgP_rel gblUp_none (gblTmU_iff.1 ha) (gblTmU_iff.1 hb))

end Gat
end TreeCalculus

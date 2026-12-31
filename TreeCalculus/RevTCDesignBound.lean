/-
# Marker calculi given by pattern rules: branching needs three forward rules

`RevTCBounds` shows which rules of the nine-rule calculus cannot be deleted. This module
proves a lower bound for a whole class of calculi of the same kind.

**The class.** A *marker pattern calculus* is given by a list `R` of forward rules
(`RtdRule`). Programs are read as in `RevTCCore`: `△` is `eval`, `(△, q)` runs the body
`q` forwards, `(△△, q)` runs it backwards, reversal is `rtcRev`, and `sym` gives the
backward runs. A forward rule has

* a body pattern `B`, an input pattern `I` and an output pattern `O` (`At2Pat`, with
  numbered variables; one substitution `σ` instantiates all of them), and
* a list of premises `(k, J, K)`: the sub-program `σ k` maps `J σ` to `K σ`.

The rule derives `(△, B σ) (I σ) ⇒ (△△, B σ) (O σ)` from its premises (`RtdGApply`).
Patterns need not be linear (`push u` mentions `u` in `B` and in `O`), and premises may
inspect outputs (`tri`'s exit assertions are premise patterns). Two conditions:

* **Disjointness** (`RtdGDisj`): distinct rules have no common instance of
  `((△, B), I)`, and none of `((△, B), O)`: domains and ranges are disjoint, which is what
  makes such a calculus deterministic and injective. `rtdClash` is a syntactic test for
  it.
* **Moding** (`RtdRule.scoped`): read forwards, the premise programs are variables of
  `B`, each premise input uses only variables of `B`, `I` and earlier premise outputs, and
  `O` uses only those; read backwards, the same with `O` for `I` and the premises in
  reverse order.

The nine-rule calculus and the six-rule calculus of `RevTCDesign` are both of this kind
(`rtdXiRules`, `rtdXi_apply_iff`, `rtdXi_disj`, `rtdXi_scoped` for the six-rule one,
with its four forward rules `stem`, `rot`, `seq`, `push`).

**The bound** (`rtdG_compile_needs_three`, `rtdG_compile_rules_ge_three`). If such a
calculus compiles every eval-free RevCore program exactly, it has at least three
distinct forward rules besides `eval` and `sym`. The proof is about branching. Consider
the three trees `△`, `△△` and `(△, △)`, one of each shape, and call three trees
*related* (`RtdRel3`) when they are one context with every hole filled by the first, the
second and the third of these respectively. Run one program on three related inputs.
At each step the three runs use the same mode (a hole at the marker leaves one of the
three programs without runs). If they use the same rule, the substitutions are related,
so by induction the outputs are related. If two of them use the same rule, that rule's
pattern has a variable above every hole, so it also matches the third input, which
contradicts disjointness unless all three use it. So either the outputs are related or
**three distinct rules** fire at one point (`rtdG_rel`). RevCore's
`tri id (on id swap) id` maps three related inputs to unrelated outputs
(`rtdW_runs`, `rtdW_out_not_rel`), so an exact compiler forces three rules.

The six-rule calculus has four forward rules, so the least number of forward rules
besides `eval` of a member of the class that compiles RevCore exactly is **three or
four** (`rtdG_min_three_or_four`); counting `sym` and `eval`, five or six.

* `RtdRule`, `RtdGApply`, `RtdGRun`, `rtdGApply_rev`, `rtdG_form`   the class
* `RtdGDisj`, `rtdClash`, `rtdClash_ne`, `RtdRule.scoped`   its conditions
* `RtdCtx`, `RtdRel3`, `rtdCtx_eq_of_two`, `rtdPat_third`, `rtdPat_rel`   contexts with
                                  holes, and matching related trees
* `RtdThree`, `rtdThree_length`   three distinct rules
* `rtdG_rel`                      **related inputs give related outputs, or three rules fire**
* `rtdG_branch_three`, `rtdG_compile_needs_three`, `rtdG_compile_rules_ge_three`
                                  **branching, hence exact compilation, needs three forward
                                  rules**
* `rtdXiRules`, `rtdXi_apply_iff`, `rtdXi_disj`, `rtdXi_scoped`, `rtdG_min_three_or_four`
                                  the six-rule calculus is in the class

**Scope.** The class fixes `eval` at `△`, the reversal `rtcRev` and the reading of
programs by their marker; rules are first-order patterns with sub-program premises.
Calculi that put `eval` among the body rules, use other polarity schemes, or let rules
run data as code other than through `eval` are outside it. The bound uses only
branching; whether three forward rules can also provide `stem`, `push`, composition and
the right-spine moves is open.

Core library only; no `sorry`, no new axioms, no `native_decide`.
-/
import TreeCalculus.RevTCDesignCore
import TreeCalculus.RevAtom2

namespace TreeCalculus
namespace RevTC
open Tree
open RevCore (At2Pat)

/-! ## The class -/

/-- A forward rule: body, input and output patterns, and premises `(k, J, K)` meaning
"the sub-program `σ k` maps `J σ` to `K σ`". -/
structure RtdRule where
  body : At2Pat
  inp : At2Pat
  out : At2Pat
  prems : List (Nat × At2Pat × At2Pat)
  deriving DecidableEq, Repr

/-- The calculus given by a list of forward rules, with `sym` and `eval`. -/
inductive RtdGApply (R : List RtdRule) : Tree → Tree → Tree → Tree → Prop where
  | sym {p x p' y : Tree} : RtdGApply R p x p' y → RtdGApply R p' y p x
  | eval {c x c' y : Tree} : RtdGApply R c x c' y → RtdGApply R leaf (fork c x) leaf (fork c' y)
  | rule (r : RtdRule) (hr : r ∈ R) (σ : Nat → Tree)
      (hp : ∀ pr ∈ r.prems,
        RtdGApply R (σ pr.1) (pr.2.1.inst σ) (rtcRev (σ pr.1)) (pr.2.2.inst σ)) :
      RtdGApply R (fork leaf (r.body.inst σ)) (r.inp.inst σ)
        (fork (stem leaf) (r.body.inst σ)) (r.out.inst σ)

theorem rtdGApply_rev {R : List RtdRule} {p x p' y : Tree} (h : RtdGApply R p x p' y) :
    p' = rtcRev p := by
  induction h with
  | sym _ ih => rw [ih, rtcRev_rtcRev]
  | eval _ ih => rfl
  | rule => rfl

/-- Runs. -/
def RtdGRun (R : List RtdRule) (p x y : Tree) : Prop := RtdGApply R p x (rtcRev p) y

theorem RtdGApply.run {R : List RtdRule} {p x p' y : Tree} (h : RtdGApply R p x p' y) :
    RtdGRun R p x y := by
  have := rtdGApply_rev h
  subst this
  exact h

theorem RtdGRun.rev {R : List RtdRule} {p x y : Tree} (h : RtdGRun R p x y) :
    RtdGRun R (rtcRev p) y x := by
  have h' := RtdGApply.sym h
  unfold RtdGRun
  rw [rtcRev_rtcRev]
  exact h'

/-- A forward step of a body `q` by some rule of `R`. -/
def RtdGFwd (R : List RtdRule) (q x y : Tree) : Prop :=
  ∃ r ∈ R, ∃ σ : Nat → Tree, q = r.body.inst σ ∧ x = r.inp.inst σ ∧ y = r.out.inst σ ∧
    ∀ pr ∈ r.prems, RtdGRun R (σ pr.1) (pr.2.1.inst σ) (pr.2.2.inst σ)

/-- **Inversion**: the last rule, up to `sym`. -/
theorem rtdG_form {R : List RtdRule} {p x p' y : Tree} (h : RtdGApply R p x p' y) :
    (p = leaf ∧ p' = leaf ∧ ∃ c x₀ y₀, x = fork c x₀ ∧ y = fork (rtcRev c) y₀ ∧ RtdGRun R c x₀ y₀) ∨
    (∃ q, p = fork leaf q ∧ p' = fork (stem leaf) q ∧ RtdGFwd R q x y) ∨
    (∃ q, p = fork (stem leaf) q ∧ p' = fork leaf q ∧ RtdGFwd R q y x) := by
  induction h with
  | sym _ ih =>
    rcases ih with ⟨h0, h0', c, x₀, y₀, h1, h2, h3⟩ | ⟨q, h0, h0', h1⟩ | ⟨q, h0, h0', h1⟩
    · refine .inl ⟨h0', h0, rtcRev c, y₀, x₀, h2, ?_, h3.rev⟩
      rw [h1, rtcRev_rtcRev]
    · exact .inr (.inr ⟨q, h0', h0, h1⟩)
    · exact .inr (.inl ⟨q, h0', h0, h1⟩)
  | eval h _ =>
    exact .inl ⟨rfl, rfl, _, _, _, rfl, by rw [rtdGApply_rev h], h.run⟩
  | rule r hr σ hp _ =>
    exact .inr (.inl ⟨_, rfl, rfl, r, hr, σ, rfl, rfl, rfl, fun pr hpr => hp pr hpr⟩)

/-- A tree with a run is `△`, `(△, q)` or `(△△, q)`. -/
def RtdMarked (p : Tree) : Prop := p = leaf ∨ (∃ q, p = fork leaf q) ∨ ∃ q, p = fork (stem leaf) q

theorem rtdG_marked {R : List RtdRule} {p x y : Tree} (h : RtdGRun R p x y) : RtdMarked p := by
  rcases rtdG_form h with ⟨h0, -⟩ | ⟨q, h0, -⟩ | ⟨q, h0, -⟩
  · exact .inl h0
  · exact .inr (.inl ⟨q, h0⟩)
  · exact .inr (.inr ⟨q, h0⟩)

theorem rtdMarked_rev {p : Tree} (h : RtdMarked p) : RtdMarked (rtcRev p) := by
  rcases h with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact .inl rfl
  · exact .inr (.inr ⟨q, rfl⟩)
  · exact .inr (.inl ⟨q, rfl⟩)

/-! ## The conditions -/

/-- The pattern of a conclusion read forwards, `((△, B), I)`. -/
def RtdRule.fwdPat (r : RtdRule) : At2Pat := .fork (.fork .leaf r.body) r.inp

/-- The pattern of a conclusion read backwards, `((△, B), O)`. -/
def RtdRule.bwdPat (r : RtdRule) : At2Pat := .fork (.fork .leaf r.body) r.out

/-- **Disjointness**: distinct rules have disjoint domains and disjoint ranges. -/
def RtdGDisj (R : List RtdRule) : Prop :=
  ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' →
    (∀ σ σ' : Nat → Tree, r.fwdPat.inst σ ≠ r'.fwdPat.inst σ') ∧
    (∀ σ σ' : Nat → Tree, r.bwdPat.inst σ ≠ r'.bwdPat.inst σ')

/-- Two patterns clash if at some position both have constructors, and they differ. -/
def rtdClash : At2Pat → At2Pat → Bool
  | .var _, _ => false
  | _, .var _ => false
  | .leaf, .leaf => false
  | .stem p, .stem q => rtdClash p q
  | .fork p q, .fork p' q' => rtdClash p p' || rtdClash q q'
  | _, _ => true

/-- Clashing patterns have no common instance. -/
theorem rtdClash_ne : ∀ {P Q : At2Pat}, rtdClash P Q = true →
    ∀ σ τ : Nat → Tree, P.inst σ ≠ Q.inst τ
  | .var _, _, h, _, _ => by simp [rtdClash] at h
  | .leaf, .var _, h, _, _ => by simp [rtdClash] at h
  | .stem _, .var _, h, _, _ => by simp [rtdClash] at h
  | .fork _ _, .var _, h, _, _ => by simp [rtdClash] at h
  | .leaf, .leaf, h, _, _ => by simp [rtdClash] at h
  | .leaf, .stem _, _, _, _ => by simp [At2Pat.inst]
  | .leaf, .fork _ _, _, _, _ => by simp [At2Pat.inst]
  | .stem _, .leaf, _, _, _ => by simp [At2Pat.inst]
  | .stem _, .fork _ _, _, _, _ => by simp [At2Pat.inst]
  | .fork _ _, .leaf, _, _, _ => by simp [At2Pat.inst]
  | .fork _ _, .stem _, _, _, _ => by simp [At2Pat.inst]
  | .stem p, .stem q, h, σ, τ => by
    simp only [rtdClash] at h
    simp only [At2Pat.inst, ne_eq, Tree.stem.injEq]
    exact rtdClash_ne h σ τ
  | .fork p q, .fork p' q', h, σ, τ => by
    simp only [rtdClash, Bool.or_eq_true] at h
    simp only [At2Pat.inst, ne_eq, Tree.fork.injEq, not_and]
    rcases h with h | h
    · exact fun e => absurd e (rtdClash_ne h σ τ)
    · exact fun _ => rtdClash_ne h σ τ

/-- Moding along a list of premises: premise programs are variables of `B`, premise
inputs use known variables, outputs become known, and finally `O` uses known variables. -/
def rtdFwdOK (B : At2Pat) : List Nat → List (Nat × At2Pat × At2Pat) → At2Pat → Bool
  | known, [], O => O.vars.all (· ∈ known)
  | known, (k, J, K) :: ps, O =>
      B.vars.contains k && J.vars.all (· ∈ known) && rtdFwdOK B (known ++ K.vars) ps O

/-- A premise read backwards. -/
def rtdSwapJK (pr : Nat × At2Pat × At2Pat) : Nat × At2Pat × At2Pat := (pr.1, pr.2.2, pr.2.1)

/-- **Moding**, forwards and backwards. -/
def RtdRule.scoped (r : RtdRule) : Bool :=
  rtdFwdOK r.body (r.body.vars ++ r.inp.vars) r.prems r.out &&
  rtdFwdOK r.body (r.body.vars ++ r.out.vars) (r.prems.reverse.map rtdSwapJK) r.inp

/-- Three distinct rules. -/
def RtdThree (R : List RtdRule) : Prop :=
  ∃ r₁ ∈ R, ∃ r₂ ∈ R, ∃ r₃ ∈ R, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃

theorem rtdThree_length {R : List RtdRule} (h : RtdThree R) : 3 ≤ R.length := by
  obtain ⟨r₁, h₁, r₂, h₂, r₃, h₃, d12, d13, d23⟩ := h
  match R, h₁, h₂, h₃ with
  | [], h₁, _, _ => simp at h₁
  | [a], h₁, h₂, _ =>
    simp only [List.mem_singleton] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) d12
  | [a, b], h₁, h₂, h₃ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂ h₃
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
      simp_all
  | _ :: _ :: _ :: _, _, _, _ => simp

/-! ## Contexts with holes -/

/-- Contexts: trees with holes. -/
inductive RtdCtx where
  | hole
  | leaf
  | stem (c : RtdCtx)
  | fork (c d : RtdCtx)
  deriving DecidableEq

namespace RtdCtx

/-- Fill every hole with `t`. -/
def fill (t : Tree) : RtdCtx → Tree
  | hole => t
  | leaf => Tree.leaf
  | stem c => Tree.stem (fill t c)
  | fork c d => Tree.fork (fill t c) (fill t d)

/-- A tree as a context without holes. -/
def ofTree : Tree → RtdCtx
  | .leaf => leaf
  | .stem t => stem (ofTree t)
  | .fork a b => fork (ofTree a) (ofTree b)

theorem fill_ofTree (s : Tree) : ∀ t : Tree, (ofTree t).fill s = t
  | .leaf => rfl
  | .stem t => by simp [ofTree, fill, fill_ofTree s t]
  | .fork a b => by simp [ofTree, fill, fill_ofTree s a, fill_ofTree s b]

end RtdCtx

/-- The shape class of a tree. -/
def rtdRoot : Tree → Nat
  | leaf => 0
  | stem _ => 1
  | fork _ _ => 2

/-- **Two fillings at trees of different shapes determine the context.** -/
theorem rtdCtx_eq_of_two {a b : Tree} (hab : rtdRoot a ≠ rtdRoot b) :
    ∀ {C D : RtdCtx}, C.fill a = D.fill a → C.fill b = D.fill b → C = D
  | .hole, .hole, _, _ => rfl
  | .hole, .leaf, h1, h2 => by
    simp only [RtdCtx.fill] at h1 h2; rw [h1, h2] at hab; exact absurd rfl hab
  | .hole, .stem _, h1, h2 => by
    simp only [RtdCtx.fill] at h1 h2; rw [h1, h2] at hab; exact absurd rfl hab
  | .hole, .fork _ _, h1, h2 => by
    simp only [RtdCtx.fill] at h1 h2; rw [h1, h2] at hab; exact absurd rfl hab
  | .leaf, .hole, h1, h2 => by
    simp only [RtdCtx.fill] at h1 h2; rw [← h1, ← h2] at hab; exact absurd rfl hab
  | .stem _, .hole, h1, h2 => by
    simp only [RtdCtx.fill] at h1 h2; rw [← h1, ← h2] at hab; exact absurd rfl hab
  | .fork _ _, .hole, h1, h2 => by
    simp only [RtdCtx.fill] at h1 h2; rw [← h1, ← h2] at hab; exact absurd rfl hab
  | .leaf, .leaf, _, _ => rfl
  | .leaf, .stem _, h1, _ => by simp [RtdCtx.fill] at h1
  | .leaf, .fork _ _, h1, _ => by simp [RtdCtx.fill] at h1
  | .stem _, .leaf, h1, _ => by simp [RtdCtx.fill] at h1
  | .stem _, .fork _ _, h1, _ => by simp [RtdCtx.fill] at h1
  | .fork _ _, .leaf, h1, _ => by simp [RtdCtx.fill] at h1
  | .fork _ _, .stem _, h1, _ => by simp [RtdCtx.fill] at h1
  | .stem c, .stem d, h1, h2 => by
    simp only [RtdCtx.fill, Tree.stem.injEq] at h1 h2
    rw [rtdCtx_eq_of_two hab h1 h2]
  | .fork c c', .fork d d', h1, h2 => by
    simp only [RtdCtx.fill, Tree.fork.injEq] at h1 h2
    rw [rtdCtx_eq_of_two hab h1.1 h2.1, rtdCtx_eq_of_two hab h1.2 h2.2]

/-- **A pattern matching two fillings matches the third.** If a pattern has instances
`C[a]` and `C[b]`, with `a` and `b` of different shapes, it has an instance `C[c]`. -/
theorem rtdPat_third {a b c : Tree} (hab : rtdRoot a ≠ rtdRoot b) {σ τ : Nat → Tree} :
    ∀ (P : At2Pat) (C : RtdCtx), P.inst σ = C.fill a → P.inst τ = C.fill b →
      ∃ ρ : Nat → Tree, P.inst ρ = C.fill c := by
  classical
  let ρ : Nat → Tree := fun n =>
    if h : ∃ D : RtdCtx, σ n = D.fill a ∧ τ n = D.fill b then (Classical.choose h).fill c
    else leaf
  have key : ∀ (P : At2Pat) (C : RtdCtx), P.inst σ = C.fill a → P.inst τ = C.fill b →
      P.inst ρ = C.fill c := by
    intro P
    induction P with
    | var n =>
      intro C h1 h2
      have hex : ∃ D : RtdCtx, σ n = D.fill a ∧ τ n = D.fill b := ⟨C, h1, h2⟩
      simp only [At2Pat.inst, ρ, dite_eq_left hex]
      have hD := Classical.choose_spec hex
      rw [rtdCtx_eq_of_two hab (hD.1.symm.trans h1) (hD.2.symm.trans h2)]
    | leaf =>
      intro C h1 h2
      cases C with
      | hole => simp only [At2Pat.inst, RtdCtx.fill] at h1 h2; subst h1 h2; exact absurd rfl hab
      | leaf => rfl
      | stem _ => simp [At2Pat.inst, RtdCtx.fill] at h1
      | fork _ _ => simp [At2Pat.inst, RtdCtx.fill] at h1
    | stem p ih =>
      intro C h1 h2
      cases C with
      | hole => simp only [At2Pat.inst, RtdCtx.fill] at h1 h2; subst h1 h2; exact absurd rfl hab
      | leaf => simp [At2Pat.inst, RtdCtx.fill] at h1
      | stem C =>
        simp only [At2Pat.inst, RtdCtx.fill, Tree.stem.injEq] at h1 h2 ⊢
        exact ih C h1 h2
      | fork _ _ => simp [At2Pat.inst, RtdCtx.fill] at h1
    | fork p q ihp ihq =>
      intro C h1 h2
      cases C with
      | hole => simp only [At2Pat.inst, RtdCtx.fill] at h1 h2; subst h1 h2; exact absurd rfl hab
      | leaf => simp [At2Pat.inst, RtdCtx.fill] at h1
      | stem _ => simp [At2Pat.inst, RtdCtx.fill] at h1
      | fork C D =>
        simp only [At2Pat.inst, RtdCtx.fill, Tree.fork.injEq] at h1 h2 ⊢
        exact ⟨ihp C h1.1 h2.1, ihq D h1.2 h2.2⟩
  intro P C h1 h2
  exact ⟨ρ, key P C h1 h2⟩

/-! ## Related triples -/

/-- The three trees, one of each shape. -/
def rtdTL : Tree := leaf
def rtdTS : Tree := stem leaf
def rtdTF : Tree := fork leaf leaf

/-- **Related triples**: one context, its holes filled with `△`, `△△` and `(△, △)`. -/
def RtdRel3 (a b c : Tree) : Prop :=
  ∃ C : RtdCtx, a = C.fill rtdTL ∧ b = C.fill rtdTS ∧ c = C.fill rtdTF

theorem rtdRel3_refl (t : Tree) : RtdRel3 t t t :=
  ⟨RtdCtx.ofTree t, (RtdCtx.fill_ofTree _ t).symm, (RtdCtx.fill_ofTree _ t).symm,
    (RtdCtx.fill_ofTree _ t).symm⟩

theorem rtdRel3_fork {a b c a' b' c' : Tree} :
    RtdRel3 (fork a a') (fork b b') (fork c c') ↔ RtdRel3 a b c ∧ RtdRel3 a' b' c' := by
  constructor
  · rintro ⟨C, h1, h2, h3⟩
    cases C with
    | hole => simp [RtdCtx.fill, rtdTL] at h1
    | leaf => simp [RtdCtx.fill] at h1
    | stem _ => simp [RtdCtx.fill] at h1
    | fork C D =>
      simp only [RtdCtx.fill, Tree.fork.injEq] at h1 h2 h3
      exact ⟨⟨C, h1.1, h2.1, h3.1⟩, ⟨D, h1.2, h2.2, h3.2⟩⟩
  · rintro ⟨⟨C, h1, h2, h3⟩, ⟨D, g1, g2, g3⟩⟩
    exact ⟨.fork C D, by simp [RtdCtx.fill, h1, g1], by simp [RtdCtx.fill, h2, g2],
      by simp [RtdCtx.fill, h3, g3]⟩

theorem rtdRel3_stem {a b c : Tree} (h : RtdRel3 a b c) : RtdRel3 (stem a) (stem b) (stem c) := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨.stem C, by simp [RtdCtx.fill, h1], by simp [RtdCtx.fill, h2], by simp [RtdCtx.fill, h3]⟩

/-- Related variables give related instances. -/
theorem rtdInst_rel {σL σS σF : Nat → Tree} :
    ∀ P : At2Pat, (∀ n ∈ P.vars, RtdRel3 (σL n) (σS n) (σF n)) →
      RtdRel3 (P.inst σL) (P.inst σS) (P.inst σF)
  | .var n, h => h n (by simp [At2Pat.vars])
  | .leaf, _ => rtdRel3_refl leaf
  | .stem p, h => rtdRel3_stem (rtdInst_rel p h)
  | .fork p q, h => rtdRel3_fork.mpr ⟨rtdInst_rel p fun n hn => h n (by simp [At2Pat.vars, hn]),
      rtdInst_rel q fun n hn => h n (by simp [At2Pat.vars, hn])⟩

/-- Related instances of one pattern have related variables. -/
theorem rtdPat_rel {σL σS σF : Nat → Tree} :
    ∀ (P : At2Pat), RtdRel3 (P.inst σL) (P.inst σS) (P.inst σF) →
      ∀ n ∈ P.vars, RtdRel3 (σL n) (σS n) (σF n)
  | .var n, h, m, hm => by simp only [At2Pat.vars, List.mem_singleton] at hm; subst hm; exact h
  | .leaf, _, _, hm => by simp [At2Pat.vars] at hm
  | .stem p, ⟨C, h1, h2, h3⟩, m, hm => by
    cases C with
    | hole => simp [At2Pat.inst, RtdCtx.fill, rtdTL] at h1
    | leaf => simp [At2Pat.inst, RtdCtx.fill] at h1
    | stem C =>
      simp only [At2Pat.inst, RtdCtx.fill, Tree.stem.injEq] at h1 h2 h3
      exact rtdPat_rel p ⟨C, h1, h2, h3⟩ m hm
    | fork _ _ => simp [At2Pat.inst, RtdCtx.fill] at h1
  | .fork p q, h, m, hm => by
    simp only [At2Pat.inst] at h
    obtain ⟨hp, hq⟩ := rtdRel3_fork.mp h
    simp only [At2Pat.vars, List.mem_append] at hm
    rcases hm with hm | hm
    · exact rtdPat_rel p hp m hm
    · exact rtdPat_rel q hq m hm

/-- Reversal preserves related programs that have runs. -/
theorem rtdRel3_rev {a b c : Tree} (h : RtdRel3 a b c) (ha : RtdMarked a) (hb : RtdMarked b)
    (hc : RtdMarked c) : RtdRel3 (rtcRev a) (rtcRev b) (rtcRev c) := by
  obtain ⟨C, rfl, rfl, rfl⟩ := h
  cases C with
  | hole => rcases hb with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  | leaf => exact rtdRel3_refl leaf
  | stem _ => rcases ha with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  | fork C D =>
    cases C with
    | hole => rcases hc with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | leaf => exact ⟨.fork (.stem .leaf) D, rfl, rfl, rfl⟩
    | stem E =>
      cases E with
      | hole => rcases hb with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      | leaf => exact ⟨.fork .leaf D, rfl, rfl, rfl⟩
      | stem _ => rcases ha with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      | fork _ _ => rcases ha with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | fork _ _ => rcases ha with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- Related programs, the first forward-marked and all with runs, are all forward-marked
with related bodies. -/
theorem rtdRel3_fwd {q b c : Tree} (h : RtdRel3 (fork leaf q) b c) (hb : RtdMarked b)
    (hc : RtdMarked c) : ∃ qS qF, b = fork leaf qS ∧ c = fork leaf qF ∧ RtdRel3 q qS qF := by
  obtain ⟨C, h1, rfl, rfl⟩ := h
  cases C with
  | hole => simp [RtdCtx.fill, rtdTL] at h1
  | leaf => simp [RtdCtx.fill] at h1
  | stem _ => simp [RtdCtx.fill] at h1
  | fork C D =>
    simp only [RtdCtx.fill, Tree.fork.injEq] at h1
    cases C with
    | hole => rcases hc with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | leaf => exact ⟨_, _, rfl, rfl, D, h1.2, rfl, rfl⟩
    | stem _ => simp [RtdCtx.fill] at h1
    | fork _ _ => simp [RtdCtx.fill] at h1

/-! ## Related inputs give related outputs, or three rules fire -/

/-- Moding, used: along the premises, known variables stay related. -/
theorem rtdProcess {σL σS σF : Nat → Tree} {Three : Prop} (B : At2Pat) :
    ∀ (ps : List (Nat × At2Pat × At2Pat)),
      (∀ pr ∈ ps, pr.1 ∈ B.vars →
        RtdRel3 (pr.2.1.inst σL) (pr.2.1.inst σS) (pr.2.1.inst σF) →
        RtdRel3 (pr.2.2.inst σL) (pr.2.2.inst σS) (pr.2.2.inst σF) ∨ Three) →
      ∀ (known : List Nat) (O : At2Pat), (∀ n ∈ known, RtdRel3 (σL n) (σS n) (σF n)) →
        rtdFwdOK B known ps O = true → RtdRel3 (O.inst σL) (O.inst σS) (O.inst σF) ∨ Three
  | [], _, known, O, hk, hok => by
    simp only [rtdFwdOK, List.all_eq_true, decide_eq_true_eq] at hok
    exact .inl (rtdInst_rel O fun n hn => hk n (hok n hn))
  | (k, J, K) :: ps, step, known, O, hk, hok => by
    simp only [rtdFwdOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.contains_iff_mem] at hok
    obtain ⟨⟨hkB, hJ⟩, hrest⟩ := hok
    rcases step (k, J, K) (by simp) hkB (rtdInst_rel J fun n hn => hk n (hJ n hn)) with hK | h3
    · refine rtdProcess B ps (fun pr hpr => step pr (by simp [hpr])) _ O ?_ hrest
      intro n hn
      rcases List.mem_append.mp hn with hn | hn
      · exact hk n hn
      · exact rtdPat_rel K hK n hn
    · exact .inr h3

/-- The three shapes differ pairwise. -/
theorem rtdRoot_LS : rtdRoot rtdTL ≠ rtdRoot rtdTS := by decide
theorem rtdRoot_LF : rtdRoot rtdTL ≠ rtdRoot rtdTF := by decide
theorem rtdRoot_SF : rtdRoot rtdTS ≠ rtdRoot rtdTF := by decide

/-- **Splitting.** If three rules match the three fillings of one context, they are
equal or pairwise distinct. -/
theorem rtdG_split {R : List RtdRule} (pat : RtdRule → At2Pat)
    (hD : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∀ σ σ' : Nat → Tree, (pat r).inst σ ≠ (pat r').inst σ')
    {rL rS rF : RtdRule} (hL : rL ∈ R) (hS : rS ∈ R) (hF : rF ∈ R) {σL σS σF : Nat → Tree}
    {C : RtdCtx} (h1 : (pat rL).inst σL = C.fill rtdTL) (h2 : (pat rS).inst σS = C.fill rtdTS)
    (h3 : (pat rF).inst σF = C.fill rtdTF) : (rL = rS ∧ rL = rF) ∨ RtdThree R := by
  by_cases e1 : rL = rS
  · subst e1
    by_cases e2 : rL = rF
    · exact .inl ⟨rfl, e2⟩
    · obtain ⟨ρ, hρ⟩ := rtdPat_third (c := rtdTF) rtdRoot_LS (pat rL) C h1 h2
      exact absurd (hρ.trans h3.symm) (hD _ hL _ hF e2 ρ σF)
  · by_cases e2 : rL = rF
    · subst e2
      obtain ⟨ρ, hρ⟩ := rtdPat_third (c := rtdTS) rtdRoot_LF (pat rL) C h1 h3
      exact absurd (hρ.trans h2.symm) (hD _ hL _ hS e1 ρ σS)
    · by_cases e3 : rS = rF
      · subst e3
        obtain ⟨ρ, hρ⟩ := rtdPat_third (c := rtdTL) rtdRoot_SF (pat rS) C h2 h3
        exact absurd (hρ.trans h1.symm) (hD _ hS _ hL (Ne.symm e1) ρ σL)
      · exact .inr ⟨rL, hL, rS, hS, rF, hF, e1, e2, e3⟩

theorem rtdFwdPat_inst (r : RtdRule) (σ : Nat → Tree) :
    r.fwdPat.inst σ = fork (fork leaf (r.body.inst σ)) (r.inp.inst σ) := rfl

theorem rtdBwdPat_inst (r : RtdRule) (σ : Nat → Tree) :
    r.bwdPat.inst σ = fork (fork leaf (r.body.inst σ)) (r.out.inst σ) := rfl

theorem rtdFwdPat_vars (r : RtdRule) : r.fwdPat.vars = r.body.vars ++ r.inp.vars := by
  simp [RtdRule.fwdPat, At2Pat.vars]

theorem rtdBwdPat_vars (r : RtdRule) : r.bwdPat.vars = r.body.vars ++ r.out.vars := by
  simp [RtdRule.bwdPat, At2Pat.vars]

/-- **Related inputs give related outputs, or three distinct rules fire.** For a calculus
of the class, run related programs on three inputs (or backwards from three outputs).
If the inputs (outputs) are related, so are the outputs (inputs), unless `R` has three
distinct rules. -/
theorem rtdG_rel {R : List RtdRule} (hD : RtdGDisj R) (hsc : ∀ r ∈ R, r.scoped = true)
    {p x p' y : Tree} (h : RtdGApply R p x p' y) :
    ∀ pS xS yS pF xF yF, RtdRel3 p pS pF → RtdGRun R pS xS yS → RtdGRun R pF xF yF →
      (RtdRel3 x xS xF → RtdRel3 y yS yF ∨ RtdThree R) ∧
      (RtdRel3 y yS yF → RtdRel3 x xS xF ∨ RtdThree R) := by
  induction h with
  | @sym p x p' y h ih =>
    intro pS xS yS pF xF yF hrel hS hF
    have hp' := rtdGApply_rev h
    subst hp'
    have hm : RtdMarked (rtcRev p) := rtdG_marked (h.sym.run)
    have hrel' : RtdRel3 p (rtcRev pS) (rtcRev pF) := by
      have := rtdRel3_rev hrel hm (rtdG_marked hS) (rtdG_marked hF)
      rwa [rtcRev_rtcRev] at this
    obtain ⟨g1, g2⟩ := ih _ _ _ _ _ _ hrel' hS.rev hF.rev
    exact ⟨g2, g1⟩
  | @eval c x c' y h ih =>
    intro pS xS yS pF xF yF hrel hS hF
    have hc := rtdGApply_rev h
    subst hc
    -- the other two programs are `△` too
    have hpS : pS = leaf ∧ pF = leaf := by
      obtain ⟨C, h1, rfl, rfl⟩ := hrel
      cases C with
      | hole => rcases rtdG_marked hS with e | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      | leaf => exact ⟨rfl, rfl⟩
      | stem _ => simp [RtdCtx.fill] at h1
      | fork _ _ => simp [RtdCtx.fill] at h1
    obtain ⟨rfl, rfl⟩ := hpS
    rcases rtdG_form hS with ⟨-, -, cS, x₀S, y₀S, rfl, rfl, gS⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩
    · rcases rtdG_form hF with ⟨-, -, cF, x₀F, y₀F, rfl, rfl, gF⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩
      · have hmc := rtdG_marked h.run
        have hmS := rtdG_marked gS
        have hmF := rtdG_marked gF
        constructor
        · intro hx
          obtain ⟨hcr, hx₀⟩ := rtdRel3_fork.mp hx
          rcases (ih _ _ _ _ _ _ hcr gS gF).1 hx₀ with hy | h3
          · exact .inl (rtdRel3_fork.mpr ⟨rtdRel3_rev hcr hmc hmS hmF, hy⟩)
          · exact .inr h3
        · intro hy
          obtain ⟨hcr, hy₀⟩ := rtdRel3_fork.mp hy
          have hcr' := rtdRel3_rev hcr (rtdMarked_rev hmc) (rtdMarked_rev hmS) (rtdMarked_rev hmF)
          rw [rtcRev_rtcRev, rtcRev_rtcRev, rtcRev_rtcRev] at hcr'
          rcases (ih _ _ _ _ _ _ hcr' gS gF).2 hy₀ with hx | h3
          · exact .inl (rtdRel3_fork.mpr ⟨hcr', hx⟩)
          · exact .inr h3
      · cases e
      · cases e
    · cases e
    · cases e
  | rule r hr σ hp ih =>
    intro pS xS yS pF xF yF hrel hS hF
    obtain ⟨qS, qF, rfl, rfl, hq⟩ := rtdRel3_fwd hrel (rtdG_marked hS) (rtdG_marked hF)
    rcases rtdG_form hS with ⟨e, -⟩ | ⟨_, e, -, gS⟩ | ⟨_, e, -⟩
    · cases e
    · cases e
      rcases rtdG_form hF with ⟨e, -⟩ | ⟨_, e, -, gF⟩ | ⟨_, e, -⟩
      · cases e
      · cases e
        obtain ⟨rS, hrS, σS, rfl, rfl, rfl, pS'⟩ := gS
        obtain ⟨rF, hrF, σF, rfl, rfl, rfl, pF'⟩ := gF
        have hsr := hsc r hr
        simp only [RtdRule.scoped, Bool.and_eq_true] at hsr
        constructor
        · -- forwards
          intro hx
          have hpat : RtdRel3 (r.fwdPat.inst σ) (rS.fwdPat.inst σS) (rF.fwdPat.inst σF) := by
            rw [rtdFwdPat_inst, rtdFwdPat_inst, rtdFwdPat_inst]
            exact rtdRel3_fork.mpr ⟨rtdRel3_fork.mpr ⟨rtdRel3_refl leaf, hq⟩, hx⟩
          obtain ⟨C, h1, h2, h3⟩ := hpat
          rcases rtdG_split RtdRule.fwdPat (fun r hr r' hr' ne => (hD r hr r' hr' ne).1)
            hr hrS hrF h1 h2 h3 with ⟨rfl, rfl⟩ | h3'
          · have hvars := rtdPat_rel (σL := σ) (σS := σS) (σF := σF) r.fwdPat ⟨C, h1, h2, h3⟩
            rw [rtdFwdPat_vars] at hvars
            refine rtdProcess r.body r.prems ?_ _ r.out hvars hsr.1
            intro pr hpr hk hJ
            have hk' : RtdRel3 (σ pr.1) (σS pr.1) (σF pr.1) :=
              hvars pr.1 (List.mem_append_left _ hk)
            exact (ih pr hpr _ _ _ _ _ _ hk' (pS' pr hpr) (pF' pr hpr)).1 hJ
          · exact .inr h3'
        · -- backwards
          intro hy
          have hpat : RtdRel3 (r.bwdPat.inst σ) (rS.bwdPat.inst σS) (rF.bwdPat.inst σF) := by
            rw [rtdBwdPat_inst, rtdBwdPat_inst, rtdBwdPat_inst]
            exact rtdRel3_fork.mpr ⟨rtdRel3_fork.mpr ⟨rtdRel3_refl leaf, hq⟩, hy⟩
          obtain ⟨C, h1, h2, h3⟩ := hpat
          rcases rtdG_split RtdRule.bwdPat (fun r hr r' hr' ne => (hD r hr r' hr' ne).2)
            hr hrS hrF h1 h2 h3 with ⟨rfl, rfl⟩ | h3'
          · have hvars := rtdPat_rel (σL := σ) (σS := σS) (σF := σF) r.bwdPat ⟨C, h1, h2, h3⟩
            rw [rtdBwdPat_vars] at hvars
            refine rtdProcess r.body (r.prems.reverse.map rtdSwapJK) ?_ _ r.inp hvars hsr.2
            intro pr' hpr' hk hK
            obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hpr'
            rw [List.mem_reverse] at hpr
            have hk' : RtdRel3 (σ pr.1) (σS pr.1) (σF pr.1) :=
              hvars pr.1 (List.mem_append_left _ hk)
            exact (ih pr hpr _ _ _ _ _ _ hk' (pS' pr hpr) (pF' pr hpr)).2 hK
          · exact .inr h3'
      · cases e
    · cases e

/-! ## Branching needs three rules -/

/-- **Branching needs three forward rules.** If one tree, run on `(t, ρ)` for `t` each of
`△`, `△△`, `(△, △)`, gives outputs that are not related, the calculus has three distinct
forward rules. -/
theorem rtdG_branch_three {R : List RtdRule} (hD : RtdGDisj R) (hsc : ∀ r ∈ R, r.scoped = true)
    {P ρ yL yS yF : Tree} (hL : RtdGRun R P (fork rtdTL ρ) yL) (hS : RtdGRun R P (fork rtdTS ρ) yS)
    (hF : RtdGRun R P (fork rtdTF ρ) yF) (hy : ¬ RtdRel3 yL yS yF) : RtdThree R := by
  have hx : RtdRel3 (fork rtdTL ρ) (fork rtdTS ρ) (fork rtdTF ρ) :=
    ⟨.fork .hole (RtdCtx.ofTree ρ), by simp [RtdCtx.fill, RtdCtx.fill_ofTree],
      by simp [RtdCtx.fill, RtdCtx.fill_ofTree], by simp [RtdCtx.fill, RtdCtx.fill_ofTree]⟩
  rcases (rtdG_rel hD hsc hL _ _ _ _ _ _ (rtdRel3_refl P) hS hF).1 hx with h | h
  · exact absurd h hy
  · exact h

/-- RevCore's `tri id (on id swap) id`: swap the two parts of the right part when the left
part is a stem. -/
def rtdW : RevCore.Prog :=
  .tri (.seq (.atom .stem) (.atom .stemInv))
    (.on (.seq (.atom .stem) (.atom .stemInv)) (.atom .swap))
    (.seq (.atom .stem) (.atom .stemInv))

theorem rtdW_allowed : rtdW.allowed RevCore.okNoEval = true := rfl

/-- The right part used. -/
def rtdWρ : Tree := fork leaf (stem leaf)

theorem rtdW_runs :
    RevCore.Run RevCore.okNoEval rtdW (fork rtdTL rtdWρ) (fork rtdTL rtdWρ) ∧
    RevCore.Run RevCore.okNoEval rtdW (fork rtdTS rtdWρ) (fork rtdTS (fork (stem leaf) leaf)) ∧
    RevCore.Run RevCore.okNoEval rtdW (fork rtdTF rtdWρ) (fork rtdTF rtdWρ) := by
  have hid : ∀ x, RevCore.Run RevCore.okNoEval (.seq (.atom .stem) (.atom .stemInv)) x x :=
    fun x => .seq (.stem x rfl) (.stemInv x rfl)
  refine ⟨.triL (hid _), .triS (.onF (hid _) (.swap _ _ rfl)), .triF (hid _)⟩

theorem rtdW_out_not_rel :
    ¬ RtdRel3 (fork rtdTL rtdWρ) (fork rtdTS (fork (stem leaf) leaf)) (fork rtdTF rtdWρ) := by
  intro h
  obtain ⟨-, h⟩ := rtdRel3_fork.mp h
  obtain ⟨h, -⟩ := rtdRel3_fork.mp h
  obtain ⟨C, h1, h2, h3⟩ := h
  cases C with
  | hole => simp [RtdCtx.fill, rtdTF] at h3
  | leaf => simp [RtdCtx.fill] at h2
  | stem _ => simp [RtdCtx.fill] at h1
  | fork _ _ => simp [RtdCtx.fill] at h1

/-- **Exact compilation needs three forward rules.** If every eval-free RevCore program
has a tree with exactly its runs, the calculus has three distinct forward rules. -/
theorem rtdG_compile_needs_three {R : List RtdRule} (hD : RtdGDisj R)
    (hsc : ∀ r ∈ R, r.scoped = true)
    (hc : ∀ P : RevCore.Prog, P.allowed RevCore.okNoEval = true →
      ∃ T, ∀ x y, RtdGRun R T x y ↔ RevCore.Run RevCore.okNoEval P x y) : RtdThree R := by
  obtain ⟨T, hT⟩ := hc rtdW rtdW_allowed
  obtain ⟨h1, h2, h3⟩ := rtdW_runs
  exact rtdG_branch_three hD hsc ((hT _ _).mpr h1) ((hT _ _).mpr h2) ((hT _ _).mpr h3)
    rtdW_out_not_rel

theorem rtdG_compile_rules_ge_three {R : List RtdRule} (hD : RtdGDisj R)
    (hsc : ∀ r ∈ R, r.scoped = true)
    (hc : ∀ P : RevCore.Prog, P.allowed RevCore.okNoEval = true →
      ∃ T, ∀ x y, RtdGRun R T x y ↔ RevCore.Run RevCore.okNoEval P x y) : 3 ≤ R.length :=
  rtdThree_length (rtdG_compile_needs_three hD hsc hc)

/-! ## The six-rule calculus is in the class -/

/-- Disjointness from clashing patterns. -/
theorem rtdGDisj_of_clash {R : List RtdRule}
    (h : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' →
      rtdClash r.fwdPat r'.fwdPat = true ∧ rtdClash r.bwdPat r'.bwdPat = true) : RtdGDisj R :=
  fun r hr r' hr' ne => ⟨rtdClash_ne (h r hr r' hr' ne).1, rtdClash_ne (h r hr r' hr' ne).2⟩

/-- `stem`: body `△`, `x ↦ △x`. -/
def rtdXiStem : RtdRule := ⟨.leaf, .var 0, .stem (.var 0), []⟩

/-- `rot`: body `(△, a)`, `(u, (v, w)) ↦ (w, y)` where `a (u, v) ⇒ y`. -/
def rtdXiRot : RtdRule :=
  ⟨.fork .leaf (.var 0), .fork (.var 1) (.fork (.var 2) (.var 3)), .fork (.var 3) (.var 4),
    [(0, .fork (.var 1) (.var 2), .var 4)]⟩

/-- `seq`: body `(△k, (a, b))`, `x ↦ z` where `a x ⇒ y` and `b y ⇒ z`. -/
def rtdXiSeq : RtdRule :=
  ⟨.fork (.stem (.var 0)) (.fork (.var 1) (.var 2)), .var 3, .var 5,
    [(1, .var 3, .var 4), (2, .var 4, .var 5)]⟩

/-- `push`: body `((k₁, k₂), u)`, `x ↦ (u, x)`. -/
def rtdXiPush : RtdRule := ⟨.fork (.fork (.var 0) (.var 1)) (.var 2), .var 3, .fork (.var 2) (.var 3), []⟩

/-- **The four forward rules of the six-rule calculus.** -/
def rtdXiRules : List RtdRule := [rtdXiStem, rtdXiRot, rtdXiSeq, rtdXiPush]

theorem rtdXiRules_length : rtdXiRules.length = 4 := rfl

theorem rtdXi_scoped : ∀ r ∈ rtdXiRules, r.scoped = true := by decide

theorem rtdXi_clash : ∀ r ∈ rtdXiRules, ∀ r' ∈ rtdXiRules, r ≠ r' →
    rtdClash r.fwdPat r'.fwdPat = true ∧ rtdClash r.bwdPat r'.bwdPat = true := by decide

theorem rtdXi_disj : RtdGDisj rtdXiRules := rtdGDisj_of_clash rtdXi_clash

/-- **The six-rule calculus is the member of the class given by its four forward rules.** -/
theorem rtdXi_apply_iff {p x p' y : Tree} : RtdGApply rtdXiRules p x p' y ↔ RtdApply p x p' y := by
  constructor
  · intro h
    induction h with
    | sym _ ih => exact .sym ih
    | eval _ ih => exact .eval ih
    | rule r hr σ hp ih =>
      simp only [rtdXiRules, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact .stem _
      · exact .rot (ih (0, .fork (.var 1) (.var 2), .var 4) (by simp [rtdXiRot]))
      · exact .seq (ih (1, .var 3, .var 4) (by simp [rtdXiSeq]))
          (ih (2, .var 4, .var 5) (by simp [rtdXiSeq]))
      · exact .push _ _ _ _
  · intro h
    induction h with
    | sym _ ih => exact .sym ih
    | eval _ ih => exact .eval ih
    | stem x =>
      exact RtdGApply.rule rtdXiStem (by simp [rtdXiRules]) (fun n => [x].getD n leaf)
        (by simp [rtdXiStem])
    | @rot a a' u v w y h ih =>
      have e := rtdApply_rev h
      subst e
      exact RtdGApply.rule rtdXiRot (by simp [rtdXiRules]) (fun n => [a, u, v, w, y].getD n leaf)
        (by simp only [rtdXiRot, List.mem_singleton, forall_eq]; exact ih)
    | @seq k a a' b b' x y z h1 h2 ih1 ih2 =>
      have e1 := rtdApply_rev h1
      have e2 := rtdApply_rev h2
      subst e1 e2
      exact RtdGApply.rule rtdXiSeq (by simp [rtdXiRules])
        (fun n => [k, a, b, x, y, z].getD n leaf)
        (by
          simp only [rtdXiSeq, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq]
          exact ⟨ih1, ih2⟩)
    | push k₁ k₂ u x =>
      exact RtdGApply.rule rtdXiPush (by simp [rtdXiRules]) (fun n => [k₁, k₂, u, x].getD n leaf)
        (by simp [rtdXiPush])

/-! ## The nine-rule calculus is in the class -/

/-- The seven forward rules of `RevTCCore`: `stem`, `push`, `rot`, `seq`, `triL`, `triS`,
`triF`. -/
def rtcRules : List RtdRule :=
  [⟨.leaf, .var 0, .stem (.var 0), []⟩,
   ⟨.stem (.var 0), .var 1, .fork (.var 0) (.var 1), []⟩,
   ⟨.fork .leaf (.var 0), .fork (.var 1) (.fork (.var 2) (.var 3)), .fork (.var 3) (.var 4),
     [(0, .fork (.var 1) (.var 2), .var 4)]⟩,
   ⟨.fork (.stem (.var 0)) (.var 1), .var 2, .var 4, [(0, .var 2, .var 3), (1, .var 3, .var 4)]⟩,
   ⟨.fork (.fork (.var 0) (.var 1)) (.var 2), .fork .leaf (.var 3), .fork .leaf (.var 4),
     [(0, .fork .leaf (.var 3), .fork .leaf (.var 4))]⟩,
   ⟨.fork (.fork (.var 0) (.var 1)) (.var 2), .fork (.stem (.var 3)) (.var 4),
     .fork (.stem (.var 5)) (.var 6), [(1, .fork (.stem (.var 3)) (.var 4), .fork (.stem (.var 5)) (.var 6))]⟩,
   ⟨.fork (.fork (.var 0) (.var 1)) (.var 2), .fork (.fork (.var 3) (.var 4)) (.var 5),
     .fork (.fork (.var 6) (.var 7)) (.var 8),
     [(2, .fork (.fork (.var 3) (.var 4)) (.var 5), .fork (.fork (.var 6) (.var 7)) (.var 8))]⟩]

theorem rtcRules_length : rtcRules.length = 7 := rfl

theorem rtcRules_scoped : ∀ r ∈ rtcRules, r.scoped = true := by decide

theorem rtcRules_disj : RtdGDisj rtcRules := rtdGDisj_of_clash (by decide)

/-- **The nine-rule calculus is the member of the class given by its seven forward
rules.** -/
theorem rtcRules_apply_iff {p x p' y : Tree} : RtdGApply rtcRules p x p' y ↔ RtcApply p x p' y := by
  constructor
  · intro h
    induction h with
    | sym _ ih => exact .sym ih
    | eval _ ih => exact .eval ih
    | rule r hr σ hp ih =>
      simp only [rtcRules, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .stem _
      · exact .push _ _
      · exact .rot (ih (0, .fork (.var 1) (.var 2), .var 4) (by simp))
      · exact .seq (ih (0, .var 2, .var 3) (by simp)) (ih (1, .var 3, .var 4) (by simp))
      · exact .triL (ih (0, .fork .leaf (.var 3), .fork .leaf (.var 4)) (by simp))
      · exact .triS (ih (1, .fork (.stem (.var 3)) (.var 4), .fork (.stem (.var 5)) (.var 6))
          (by simp))
      · exact .triF (ih (2, .fork (.fork (.var 3) (.var 4)) (.var 5),
          .fork (.fork (.var 6) (.var 7)) (.var 8)) (by simp))
  · intro h
    induction h with
    | sym _ ih => exact .sym ih
    | eval _ ih => exact .eval ih
    | stem x =>
      exact RtdGApply.rule (⟨.leaf, .var 0, .stem (.var 0), []⟩ : RtdRule) (by simp [rtcRules])
        (fun n => [x].getD n leaf) (by simp)
    | push u x =>
      exact RtdGApply.rule (⟨.stem (.var 0), .var 1, .fork (.var 0) (.var 1), []⟩ : RtdRule)
        (by simp [rtcRules]) (fun n => [u, x].getD n leaf) (by simp)
    | @rot a a' u v w y h ih =>
      have e := rtcApply_rev h
      subst e
      exact RtdGApply.rule (⟨.fork .leaf (.var 0), .fork (.var 1) (.fork (.var 2) (.var 3)),
        .fork (.var 3) (.var 4), [(0, .fork (.var 1) (.var 2), .var 4)]⟩ : RtdRule)
        (by simp [rtcRules]) (fun n => [a, u, v, w, y].getD n leaf)
        (by simp only [List.mem_singleton, forall_eq]; exact ih)
    | @seq a a' b b' x y z h1 h2 ih1 ih2 =>
      have e1 := rtcApply_rev h1
      have e2 := rtcApply_rev h2
      subst e1 e2
      exact RtdGApply.rule (⟨.fork (.stem (.var 0)) (.var 1), .var 2, .var 4,
        [(0, .var 2, .var 3), (1, .var 3, .var 4)]⟩ : RtdRule)
        (by simp [rtcRules]) (fun n => [a, b, x, y, z].getD n leaf)
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨ih1, ih2⟩)
    | @triL a a' b c r r' h ih =>
      have e := rtcApply_rev h
      subst e
      exact RtdGApply.rule (⟨.fork (.fork (.var 0) (.var 1)) (.var 2), .fork .leaf (.var 3),
        .fork .leaf (.var 4), [(0, .fork .leaf (.var 3), .fork .leaf (.var 4))]⟩ : RtdRule)
        (by simp [rtcRules]) (fun n => [a, b, c, r, r'].getD n leaf)
        (by simp only [List.mem_singleton, forall_eq]; exact ih)
    | @triS a b b' c t r t' r' h ih =>
      have e := rtcApply_rev h
      subst e
      exact RtdGApply.rule (⟨.fork (.fork (.var 0) (.var 1)) (.var 2), .fork (.stem (.var 3)) (.var 4),
        .fork (.stem (.var 5)) (.var 6),
        [(1, .fork (.stem (.var 3)) (.var 4), .fork (.stem (.var 5)) (.var 6))]⟩ : RtdRule)
        (by simp [rtcRules]) (fun n => [a, b, c, t, r, t', r'].getD n leaf)
        (by simp only [List.mem_singleton, forall_eq]; exact ih)
    | @triF a b c c' t₁ t₂ r s₁ s₂ r' h ih =>
      have e := rtcApply_rev h
      subst e
      exact RtdGApply.rule (⟨.fork (.fork (.var 0) (.var 1)) (.var 2),
        .fork (.fork (.var 3) (.var 4)) (.var 5), .fork (.fork (.var 6) (.var 7)) (.var 8),
        [(2, .fork (.fork (.var 3) (.var 4)) (.var 5), .fork (.fork (.var 6) (.var 7)) (.var 8))]⟩ :
          RtdRule)
        (by simp [rtcRules]) (fun n => [a, b, c, t₁, t₂, r, s₁, s₂, r'].getD n leaf)
        (by simp only [List.mem_singleton, forall_eq]; exact ih)

end RevTC
end TreeCalculus

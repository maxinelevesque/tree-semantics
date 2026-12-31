/-
# disp's Dialectica theory over trees

disp's `lib/theories/dialectica.test.disp` (commit `fe53c8a`) builds claims
from claims with no terms, in Gödel's Dialectica form (line 1): a proof is a
witness and a rule is a lens. Its connectives (lines 13-18):

* `d_atom := {holds} => {_w, _c} => holds`
* `d_and := {a, b} => {w, c} => (a(w.fst, c.fst)) && (b(w.snd, c.snd))`
  (`&&` short-circuits through `if`, `SYNTAX.typ:425-428`)
* `d_or := {a, b} => {w, c} => if (w.fst) { a(w.snd, c.fst) } else { b(w.snd, c.snd) }`
* `d_forall := {a} => {f, c} => a(c.arg, f(c.arg), c.on_result)`
* `d_exists := {a} => {w, c} => a(w.fst, w.snd, c)`

and its tests state, among others: a rule is a lens, `post_succ` (from a
program on numbers to the program followed by a successor) satisfies the law
at the witness `id` (line 35, by search: "Open"), so does
`lens_then(post_succ, post_succ)` (line 39); contraction
`contract_lens(a) = lens({w} => pair(w, w), {w, c} => if (a(w, c.fst)) { c.snd } else { c.fst })`
satisfies the law from `a` to `d_and(a, a)` (lines 41-47, "which needs a test
that decides"), while `first_only`, which always asks the first challenge, is
refuted (lines 48-50). Lines 52-81 treat excluded middle for halting.

We transcribe each connective as an answer relation (`GatDispLensHolds`'s
`GldClaim`, with disp's `pair_fst`/`pair_snd` as `gldFst`/`gldSnd`) and prove,
in the strict model (`Tree.Eval`; disp's K-discarding evaluator differs for
partial lenses, see `GatDispLensLazy`):

* **the connectives mean what they should**: `d_and` holds iff both do
  (`gldAnd_holds`), `d_or` iff one does (`gldOr_holds`), `d_exists a` iff some
  `a x` does (`gldExists_holds`), and `d_forall a` iff a single tree `f`
  answers on every `x` with a witness of `a x` (`gldForall_holds`), which
  implies that every `a x` holds (`gldForall_pointwise`);
* **contraction**: for any claim given by a tree that answers everywhere, the
  contraction lens, built as a tree, satisfies the law from `A` to
  `d_and(A, A)` at every point (`gldContract_law`); `first_only` does not:
  for the decided claim "the challenge is `△`" its law fails at a concrete
  point while contraction's holds everywhere (`gldFirstOnly_fails`);
* **post_succ** (with `nat_fn` and disp's `NatR` on the numerals
  `zero = △`, `succ n = △ △ n`, `lib/prelude.disp:177-178`,
  `lib/tests/fixtures.disp:8`): its law holds at a witness `g` and a
  challenge `x` iff `g` answers on `x` whenever `x` is a numeral
  (`gldPostSucc_lawAt_iff`). So, in this model, the test of line 35 is true at every
  challenge (`gldPostSucc_law_id`), as is line 39's composite
  (`gldPostSucc_then_id`, through `gldThen_lawAt`); at a witness that never
  answers the law fails at `0` (`gldPostSucc_div_fails`), although round 10's
  validity holds for `post_succ` outright (`gldPostSucc_valid`), a concrete
  case of the difference proved in `GatDispLensHolds`;
* **excluded middle** (lines 52-81), for any test `S p n` ("`p` has stopped
  by `n`", disp's `stopped`) decided by a tree `St`: a witness passes every
  challenge of the direct form `halts_or_not` iff on every program it
  answers, and either names an `n` with `S p n` or says "never" and `S p n`
  fails for every `n` (`gldHON_all_iff`), i.e. it decides `∃ n, S p n`.
  In the no-counterexample form, `ask_first`, built as a tree from `St`,
  passes **every** challenge `(p, f)` whose strategy `f` answers on
  `pair(false, t)` (`gldAsk_passes`), for every program and every such
  strategy, not only disp's grid of five programs and three strategies
  (line 78); `never_asks` fails at every `(p, f)` where `f`'s answer is a
  stopping time of `p` (`gldNeverAsks_fails`, line 81).

* `gldAtom`, `gldAnd`, `gldOr`, `gldExists`, `gldForall`, **`gldAtom_holds`**, **`gldAnd_holds`**,
  **`gldOr_holds`**, **`gldExists_holds`**, **`gldForall_holds`**, `gldForall_pointwise`
* `gldContract`, `gldCtrRes`, **`gldContract_bk`**, **`gldContract_law`**  `(ofTree A).Answers →
  (gldContract A).Law (ofTree A) (gldAnd (ofTree A) (ofTree A))`
* `gldFirstOnly`, `gldLeafChalC`, **`gldFirstOnly_fails`**
* `gldNatB`, `gldNatFn`, `gldNatFn_det`, `gldPostSucc`, **`gldPostSucc_lawAt_iff`**,
  **`gldPostSucc_law_id`**, **`gldPostSucc_then_id`**, **`gldPostSucc_div_fails`**,
  **`gldPostSucc_valid`**
* `gldHON`, **`gldHON_all_iff`**, `gldNC`, `gldAsk`, **`gldAsk_passes`**, `gldNeverAsks`,
  **`gldNeverAsks_fails`**

Not proved here. The connectives are transcribed at the level of answer
relations, not built as trees (the lenses are trees); claim families
`a : Tree → GldClaim` are Lean functions, where disp's are trees. The converse
of `gldForall_pointwise` would need a computable choice of witnesses and is
not studied. `has_double` (line 21) needs `add` and is not modelled;
`pre_pair` (line 36) is not modelled. For excluded middle, `S` is an
arbitrary test, not disp's machine (`m_finished(m_advance(m_start(p, t), n))`,
line 53); that no tree passes every challenge of the direct form for disp's
`stopped` is the undecidability of halting for tree calculus, which is not
proved here. A strategy that does not answer on `pair(false, t)` makes
`ask_first` itself not answer, so "every challenge" means every challenge
whose strategy answers there (disp's grid has only such strategies).
disp's `NatR` is read as the numeral test, not built as a tree.
-/
import TreeCalculus.GatDispLensHolds

namespace TreeCalculus
namespace Gat

/-! ## The connectives -/

/-- `d_atom(h)`: answers `h` everywhere. -/
def gldAtom (h : Tree) : GldClaim := ⟨fun _ _ r => r = h⟩

theorem gldAtom_holds (h : Tree) : (gldAtom h).Holds ↔ h = .leaf :=
  ⟨fun ⟨_, hw⟩ => (hw .leaf).symm, fun e => ⟨.leaf, fun _ => e.symm⟩⟩

/-- `d_and(A, B)`, with `&&` short-circuiting. -/
def gldAnd (A B : GldClaim) : GldClaim :=
  ⟨fun w c r => ∃ a, A.ans (gldFst w) (gldFst c) a ∧
    ((a = .leaf ∧ B.ans (gldSnd w) (gldSnd c) r) ∨ (a ≠ .leaf ∧ r = gldFalse))⟩

theorem gldAnd_acc {A B : GldClaim} {w c : Tree} :
    (gldAnd A B).Acc w c ↔ A.Acc (gldFst w) (gldFst c) ∧ B.Acc (gldSnd w) (gldSnd c) := by
  constructor
  · intro h
    obtain ⟨a, ha, h'⟩ := h
    rcases h' with ⟨rfl, hb⟩ | ⟨-, e⟩
    · exact ⟨ha, hb⟩
    · exact absurd e.symm gldFalse_ne
  · rintro ⟨ha, hb⟩
    exact ⟨.leaf, ha, Or.inl ⟨rfl, hb⟩⟩

/-- **`d_and` holds iff both claims hold.** -/
theorem gldAnd_holds {A B : GldClaim} : (gldAnd A B).Holds ↔ A.Holds ∧ B.Holds := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨⟨gldFst w, fun y => (gldAnd_acc.1 (hw (.fork y .leaf))).1⟩,
      ⟨gldSnd w, fun y => (gldAnd_acc.1 (hw (.fork .leaf y))).2⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨.fork u v, fun c => gldAnd_acc.2 ⟨hu _, hv _⟩⟩

/-- `d_or(A, B)`: the witness's first component chooses the side. -/
def gldOr (A B : GldClaim) : GldClaim :=
  ⟨fun w c r => (gldFst w = .leaf ∧ A.ans (gldSnd w) (gldFst c) r) ∨
    (gldFst w ≠ .leaf ∧ B.ans (gldSnd w) (gldSnd c) r)⟩

theorem gldOr_acc {A B : GldClaim} {w c : Tree} :
    (gldOr A B).Acc w c ↔ (gldFst w = .leaf ∧ A.Acc (gldSnd w) (gldFst c)) ∨
      (gldFst w ≠ .leaf ∧ B.Acc (gldSnd w) (gldSnd c)) := Iff.rfl

/-- **`d_or` holds iff one of the claims holds.** -/
theorem gldOr_holds {A B : GldClaim} : (gldOr A B).Holds ↔ A.Holds ∨ B.Holds := by
  constructor
  · rintro ⟨w, hw⟩
    by_cases ht : gldFst w = .leaf
    · refine Or.inl ⟨gldSnd w, fun y => ?_⟩
      rcases gldOr_acc.1 (hw (.fork y .leaf)) with ⟨-, h⟩ | ⟨hne, -⟩
      · exact h
      · exact absurd ht hne
    · refine Or.inr ⟨gldSnd w, fun y => ?_⟩
      rcases gldOr_acc.1 (hw (.fork .leaf y)) with ⟨he, -⟩ | ⟨-, h⟩
      · exact absurd he ht
      · exact h
  · rintro (⟨u, hu⟩ | ⟨v, hv⟩)
    · exact ⟨.fork .leaf u, fun c => gldOr_acc.2 (Or.inl ⟨rfl, hu _⟩)⟩
    · exact ⟨.fork gldFalse v, fun c => gldOr_acc.2 (Or.inr ⟨gldFalse_ne, hv _⟩)⟩

/-- `d_exists(a)`: the witness carries the point and a witness there. -/
def gldExists (a : Tree → GldClaim) : GldClaim :=
  ⟨fun w c r => (a (gldFst w)).ans (gldSnd w) c r⟩

/-- **`d_exists a` holds iff some `a x` holds.** -/
theorem gldExists_holds {a : Tree → GldClaim} : (gldExists a).Holds ↔ ∃ x, (a x).Holds := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨gldFst w, gldSnd w, hw⟩
  · rintro ⟨x, u, hu⟩
    exact ⟨.fork x u, hu⟩

/-- `d_forall(a)`: the witness is a tree `f`, the challenge a point `x` with a
challenge for `a x`, met by `f x`. -/
def gldForall (a : Tree → GldClaim) : GldClaim :=
  ⟨fun f c r => ∃ v, Tree.Eval f (gldFst c) v ∧ (a (gldFst c)).ans v (gldSnd c) r⟩

/-- **`d_forall a` holds iff one tree gives a witness of every `a x`.** -/
theorem gldForall_holds {a : Tree → GldClaim} :
    (gldForall a).Holds ↔ ∃ f, ∀ x, ∃ v, Tree.Eval f x v ∧ ∀ y, (a x).Acc v y := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun x => ?_⟩
    obtain ⟨v, hv, -⟩ := hf (.fork x .leaf)
    have hv' : Tree.Eval f x v := hv
    refine ⟨v, hv', fun y => ?_⟩
    obtain ⟨v', hv2, h⟩ := hf (.fork x y)
    have hv2' : Tree.Eval f x v' := hv2
    rw [Tree.Eval.det hv2' hv'] at h
    exact h
  · rintro ⟨f, hf⟩
    refine ⟨f, fun c => ?_⟩
    obtain ⟨v, hv, h⟩ := hf (gldFst c)
    exact ⟨v, hv, h (gldSnd c)⟩

theorem gldForall_pointwise {a : Tree → GldClaim} (h : (gldForall a).Holds) (x : Tree) :
    (a x).Holds := by
  obtain ⟨f, hf⟩ := gldForall_holds.1 h
  obtain ⟨v, -, hv⟩ := hf x
  exact ⟨v, hv⟩

/-! ## Contraction -/

/-- On `△ w d`: `d.fst`. -/
def gldCtrD1 : Tree := gnsB gldFstT gnsSndT
/-- On `△ w d`: `d.snd`. -/
def gldCtrD2 : Tree := gnsB gldSndT gnsSndT
/-- On `△ w d`: the condition `A w (d.fst)`. -/
def gldCtrCond (A : Tree) : Tree := gnsS (gnsB A gnsFstT) gldCtrD1
/-- On `△ w d`: the case table `triage(d.snd, K d.fst, K (K d.fst))`. -/
def gldCtrTri : Tree :=
  gnsPairT (gnsPairT gldCtrD2 (gnsB (.stem .leaf) gldCtrD1))
    (gnsB (.stem .leaf) (gnsB (.stem .leaf) gldCtrD1))
/-- The backward map on pairs: `(w, d) ↦ if A(w, d.fst) then d.snd else d.fst`. -/
def gldCtrP (A : Tree) : Tree := gnsS gldCtrTri (gldCtrCond A)

/-- **disp's `contract_lens(A)`** (`dialectica.test.disp:42`): forward
`w ↦ pair(w, w)`, backward curried from `gldCtrP`. -/
def gldContract (A : Tree) : GldLens := ⟨gnsPairT gnsI gnsI, gldCurry (gldCtrP A)⟩

/-- The pulled-back challenge, given the answer `a` of `A(w, d.fst)`. -/
def gldCtrRes : Tree → Tree → Tree
  | .leaf, d => gldSnd d
  | .stem _, d => gldFst d
  | .fork _ _, d => gldFst d

theorem gldContract_fw {A : Tree} (w : Tree) : Tree.Eval (gldContract A).fw w (.fork w w) :=
  gldPair_ev (gnsI_run w).eval (gnsI_run w).eval

/-- **The contraction lens's backward run.** -/
theorem gldContract_bk {A w d a1 : Tree} (h : GldApp2 A w (gldFst d) a1) :
    GldApp2 (gldContract A).bk w d (gldCtrRes a1 d) := by
  obtain ⟨g, h1, h2⟩ := h
  have hD1 : Tree.Eval gldCtrD1 (.fork w d) (gldFst d) :=
    gldB_ev (gnsSndT_run w d).eval (gldFstT_eval d)
  have hD2 : Tree.Eval gldCtrD2 (.fork w d) (gldSnd d) :=
    gldB_ev (gnsSndT_run w d).eval (gldSndT_eval d)
  have hc : Tree.Eval (gldCtrCond A) (.fork w d) a1 :=
    gldS_ev (gldB_ev (gnsFstT_run w d).eval h1) hD1 h2
  have ht : Tree.Eval gldCtrTri (.fork w d)
      (.fork (.fork (gldSnd d) (gnsK (gldFst d))) (gnsK (gnsK (gldFst d)))) :=
    gldPair_ev (gldPair_ev hD2 (gldB_ev hD1 (Tree.Eval.stem .leaf _)))
      (gldB_ev (gldB_ev hD1 (Tree.Eval.stem .leaf _)) (Tree.Eval.stem .leaf _))
  have hs : Tree.Eval (.fork (.fork (gldSnd d) (gnsK (gldFst d))) (gnsK (gnsK (gldFst d)))) a1
      (gldCtrRes a1 d) := by
    cases a1 with
    | leaf => exact Tree.Eval.tleaf _ _ _
    | stem u => exact Tree.Eval.tstem (Tree.Eval.k _ u)
    | fork u v => exact Tree.Eval.tfork (Tree.Eval.k _ u) (Tree.Eval.k _ v)
  exact gldCurry_iff.2 (gldS_ev ht hc hs)

/-- **Contraction satisfies the law at every point** from a claim that
answers everywhere to its `d_and` with itself. -/
theorem gldContract_law (A : Tree) (hA : (GldClaim.ofTree A).Answers) :
    (gldContract A).Law (GldClaim.ofTree A) (gldAnd (GldClaim.ofTree A) (GldClaim.ofTree A)) := by
  intro w d
  obtain ⟨a1, h1⟩ := hA w (gldFst d)
  obtain ⟨a, ha⟩ := hA w (gldCtrRes a1 d)
  refine gldLawAt_iff.2 ⟨_, a, gldContract_bk h1, ha, fun hal => ⟨.fork w w, gldContract_fw w, ?_⟩⟩
  subst hal
  refine gldAnd_acc.2 ?_
  cases a1 with
  | leaf => exact ⟨h1, ha⟩
  | stem u => exact absurd (gldApp2_det h1 ha) (fun e => Tree.noConfusion e)
  | fork u v => exact absurd (gldApp2_det h1 ha) (fun e => Tree.noConfusion e)

/-- disp's `first_only` (`dialectica.test.disp:49`): forward `pair(w, w)`,
backward `{_w, c} => c.fst`, the tree `K pair_fst`. -/
def gldFirstOnly : GldLens := ⟨gnsPairT gnsI gnsI, gnsK gldFstT⟩

/-- The decided claim "the challenge is `△`": `{_w, c} => is_leaf(c)`. -/
def gldLeafChalC : Tree := gnsK gldIsLeafT

theorem gldLeafChalC_ans (w c : Tree) : GldApp2 gldLeafChalC w c (gldIsLeafV c) :=
  ⟨_, Tree.Eval.k _ w, gldIsLeafT_eval c⟩

/-- **`first_only` fails where contraction holds.** For the decided claim
"the challenge is `△`", contraction satisfies the law everywhere, and
`first_only` fails it at the witness `△` and the challenge `(△, false)`. -/
theorem gldFirstOnly_fails :
    (GldClaim.ofTree gldLeafChalC).Answers ∧
      (gldContract gldLeafChalC).Law (GldClaim.ofTree gldLeafChalC)
        (gldAnd (GldClaim.ofTree gldLeafChalC) (GldClaim.ofTree gldLeafChalC)) ∧
      ¬ gldFirstOnly.LawAt (GldClaim.ofTree gldLeafChalC)
        (gldAnd (GldClaim.ofTree gldLeafChalC) (GldClaim.ofTree gldLeafChalC))
        .leaf (.fork .leaf gldFalse) := by
  have hans : (GldClaim.ofTree gldLeafChalC).Answers := fun w c => ⟨_, gldLeafChalC_ans w c⟩
  refine ⟨hans, gldContract_law _ hans, fun h => ?_⟩
  obtain ⟨x, a, hx, ha, hthen⟩ := gldLawAt_iff.1 h
  have e1 : x = .leaf :=
    gldApp2_det hx ⟨gldFstT, Tree.Eval.k gldFstT .leaf, gldFstT_eval (.fork .leaf gldFalse)⟩
  subst e1
  have e2 : a = .leaf := gldApp2_det ha (gldLeafChalC_ans .leaf .leaf)
  obtain ⟨v, -, hacc⟩ := hthen e2
  have h2 := (gldAnd_acc.1 hacc).2
  have e3 : Tree.leaf = gldIsLeafV gldFalse :=
    gldApp2_det h2 (gldLeafChalC_ans (gldSnd v) gldFalse)
  exact gldFalse_ne e3.symm

/-! ## `post_succ` on numbers -/

/-- disp's `NatR` (`lib/tests/fixtures.disp:8`) on its numerals. -/
def gldNatB : Tree → Bool
  | .leaf => true
  | .fork .leaf n => gldNatB n
  | _ => false

/-- disp's `nat_fn := {g, x} => if (NatR(x)) { NatR(g(x)) } else { true }`
(`dialectica.test.disp:33`). -/
def gldNatFn : GldClaim :=
  ⟨fun g x r => (gldNatB x = true ∧ ∃ v, Tree.Eval g x v ∧ r = gldBool (gldNatB v)) ∨
    (gldNatB x = false ∧ r = .leaf)⟩

theorem gldNatFn_det : gldNatFn.Det := by
  intro g x r r' h h'
  rcases h with ⟨hx, v, hv, rfl⟩ | ⟨hx, rfl⟩ <;> rcases h' with ⟨hx', v', hv', rfl⟩ | ⟨hx', rfl⟩
  · rw [Tree.Eval.det hv hv']
  · rw [hx] at hx'; cases hx'
  · rw [hx] at hx'; cases hx'
  · rfl

/-- disp's `post_succ := lens({g} => {x} => succ(g(x)), {_g, x} => x)`
(`dialectica.test.disp:34`): forward `g ↦ B succ g` with `succ = K`, the tree
`stem (stem (K K))`; backward `K I`. -/
def gldPostSucc : GldLens := ⟨.stem (.stem (gnsK (.stem .leaf))), gnsK gnsI⟩

theorem gldPostSucc_fw (g : Tree) : Tree.Eval gldPostSucc.fw g (gnsB (.stem .leaf) g) :=
  Tree.Eval.stem _ _

theorem gldSucc_after {g x v : Tree} (h : Tree.Eval g x v) :
    Tree.Eval (gnsB (.stem .leaf) g) x (.fork .leaf v) :=
  gldB_ev h (Tree.Eval.stem .leaf v)

/-- **`post_succ`'s law at `(g, x)` holds iff `g` answers on `x` when `x` is a
numeral.** -/
theorem gldPostSucc_lawAt_iff {g x : Tree} :
    gldPostSucc.LawAt gldNatFn gldNatFn g x ↔ (gldNatB x = true → ∃ v, Tree.Eval g x v) := by
  constructor
  · intro h hx
    obtain ⟨x', a, hx', ha, -⟩ := gldLawAt_iff.1 h
    have e : x' = x := gldId_bk_iff.1 hx'
    subst e
    rcases ha with ⟨-, v, hv, -⟩ | ⟨hx2, -⟩
    · exact ⟨v, hv⟩
    · rw [hx] at hx2; cases hx2
  · intro h
    refine gldLawAt_iff.2 ?_
    cases hb : gldNatB x with
    | true =>
      obtain ⟨v, hv⟩ := h hb
      exact ⟨x, gldBool (gldNatB v), gldId_bk_iff.2 rfl, Or.inl ⟨hb, v, hv, rfl⟩,
        fun hal => ⟨_, gldPostSucc_fw g, Or.inl ⟨hb, .fork .leaf v, gldSucc_after hv, hal.symm⟩⟩⟩
    | false =>
      exact ⟨x, .leaf, gldId_bk_iff.2 rfl, Or.inr ⟨hb, rfl⟩,
        fun _ => ⟨_, gldPostSucc_fw g, Or.inr ⟨hb, rfl⟩⟩⟩

/-- **The test of `dialectica.test.disp:35` is true in the strict model**: at
the witness `id`,
`post_succ`'s law holds at every challenge. -/
theorem gldPostSucc_law_id (x : Tree) : gldPostSucc.LawAt gldNatFn gldNatFn gnsI x :=
  gldPostSucc_lawAt_iff.2 fun _ => ⟨x, (gnsI_run x).eval⟩

/-- **So is line 39's** (strict model): `lens_then(post_succ, post_succ)` at
`id`. -/
theorem gldPostSucc_then_id (e : Tree) :
    (gldThen gldPostSucc gldPostSucc).LawAt gldNatFn gldNatFn gnsI e :=
  gldThen_lawAt gldNatFn_det gldPostSucc_law_id (gldPostSucc_fw gnsI)
    (fun e' => gldPostSucc_lawAt_iff.2 fun _ => ⟨_, gldSucc_after (gnsI_run e').eval⟩) e

/-- **At a witness that never answers, the law fails at `0`.** -/
theorem gldPostSucc_div_fails : ¬ gldPostSucc.LawAt gldNatFn gldNatFn gldDiv .leaf := by
  intro h
  obtain ⟨v, hv⟩ := gldPostSucc_lawAt_iff.1 h rfl
  exact gldDiv_div _ _ hv

/-- **Round 10's validity holds for `post_succ` outright**, including at
witnesses that never answer. -/
theorem gldPostSucc_valid : (gldToGns gldPostSucc).Valid gldNatFn.toGns gldNatFn.toGns := by
  intro g x
  refine ⟨gnsB (.stem .leaf) g, x, gldPostSucc_fw g, gldUncurry_iff.2 (gldId_bk_iff.2 rfl), ?_⟩
  intro h
  rcases h with ⟨hb, v, hv, hr⟩ | ⟨hb, -⟩
  · exact Or.inl ⟨hb, .fork .leaf v, gldSucc_after hv, hr⟩
  · exact Or.inr ⟨hb, rfl⟩


/-! ## Excluded middle for halting -/

theorem gldBool_leaf {b : Bool} : gldBool b = .leaf ↔ b = true := by
  cases b with
  | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | false => exact ⟨fun h => absurd h gldFalse_ne, fun h => Bool.noConfusion h⟩

/-- disp's `halts_or_not` (`dialectica.test.disp:54-57`), for a test `S`:
the witness answers `pair(true, n)` ("stopped by `n`") or `pair(false, _)`
("never") on the program `c.fst`; the challenge's `c.snd` is a step count. -/
def gldHON (S : Tree → Tree → Bool) : GldClaim :=
  ⟨fun w c r => ∃ a, Tree.Eval w (gldFst c) a ∧
    ((gldFst a = .leaf ∧ r = gldBool (S (gldFst c) (gldSnd a))) ∨
      (gldFst a ≠ .leaf ∧ r = gldBool (!S (gldFst c) (gldSnd c))))⟩

/-- **A witness of the direct form decides `∃ n, S p n`.** -/
theorem gldHON_all_iff {S : Tree → Tree → Bool} {w : Tree} :
    (∀ c, (gldHON S).Acc w c) ↔ ∀ p, ∃ a, Tree.Eval w p a ∧
      (gldFst a = .leaf → S p (gldSnd a) = true) ∧ (gldFst a ≠ .leaf → ∀ n, S p n = false) := by
  constructor
  · intro h p
    obtain ⟨a, ha, -⟩ := h (.fork p .leaf)
    have ha' : Tree.Eval w p a := ha
    refine ⟨a, ha', fun hl => ?_, fun hl n => ?_⟩
    · obtain ⟨a', ha2, hc⟩ := h (.fork p .leaf)
      have ha2' : Tree.Eval w p a' := ha2
      rw [Tree.Eval.det ha2' ha'] at hc
      rcases hc with ⟨-, e⟩ | ⟨hne, -⟩
      · exact gldBool_leaf.1 e.symm
      · exact absurd hl hne
    · obtain ⟨a', ha2, hc⟩ := h (.fork p n)
      have ha2' : Tree.Eval w p a' := ha2
      rw [Tree.Eval.det ha2' ha'] at hc
      rcases hc with ⟨he, -⟩ | ⟨-, e⟩
      · exact absurd he hl
      · have hn : (!S p n) = true := gldBool_leaf.1 e.symm
        cases hS : S p n
        · rfl
        · rw [hS] at hn
          exact absurd hn (by decide)
  · intro h c
    obtain ⟨a, ha, h1, h2⟩ := h (gldFst c)
    refine ⟨a, ha, ?_⟩
    by_cases hl : gldFst a = .leaf
    · exact Or.inl ⟨hl, by simp [h1 hl, gldBool]⟩
    · exact Or.inr ⟨hl, by simp [h2 hl (gldSnd c), gldBool]⟩

/-- disp's `pair(false, t)`. -/
def gldC0 : Tree := .fork gldFalse .leaf

/-- disp's `no_counterexample` (`dialectica.test.disp:65-70`), for a test
`S`: the challenge is a program `p = c.fst` and a strategy `f = c.snd`; the
witness answers `a = w(p, f)`; if `a.fst`, `p` must have stopped by `a.snd`,
otherwise `p` must not have stopped by `f(a)`. -/
def gldNC (S : Tree → Tree → Bool) : GldClaim :=
  ⟨fun w c r => ∃ a, GldApp2 w (gldFst c) (gldSnd c) a ∧
    ((gldFst a = .leaf ∧ r = gldBool (S (gldFst c) (gldSnd a))) ∨
      (gldFst a ≠ .leaf ∧ ∃ m, Tree.Eval (gldSnd c) a m ∧ r = gldBool (!S (gldFst c) m)))⟩

/-- On `△ p f`: `m = f(pair(false, t))`. -/
def gldAskM : Tree := gnsS gnsSndT (gnsK gldC0)

/-- On `△ p f`: `stopped(p, m)`, with `St` deciding `S`. -/
def gldAskCond (St : Tree) : Tree := gnsS (gnsB St gnsFstT) gldAskM

/-- On `△ p f`: the case table `triage(pair(true, m), K c0, K (K c0))`. -/
def gldAskTri : Tree :=
  gnsPairT (gnsPairT (gnsB (.stem .leaf) gldAskM) (gnsK (gnsK gldC0)))
    (gnsK (gnsK (gnsK gldC0)))

/-- **disp's `ask_first`** (`dialectica.test.disp:71-74`) as a tree: ask the
strategy what it would answer to "never", and check it. -/
def gldAsk (St : Tree) : Tree := gldCurry (gnsS gldAskTri (gldAskCond St))

/-- `ask_first`'s answer, given `stopped(p, m)`. -/
def gldAskRes : Bool → Tree → Tree
  | true, m => .fork .leaf m
  | false, _ => gldC0

theorem gldAsk_run {S : Tree → Tree → Bool} {St p f m : Tree}
    (hSt : ∀ p n, GldApp2 St p n (gldBool (S p n))) (hm : Tree.Eval f gldC0 m) :
    GldApp2 (gldAsk St) p f (gldAskRes (S p m) m) := by
  have hM : Tree.Eval gldAskM (.fork p f) m :=
    gldS_ev (gnsSndT_run p f).eval (Tree.Eval.k gldC0 _) hm
  obtain ⟨g, h1, h2⟩ := hSt p m
  have hc : Tree.Eval (gldAskCond St) (.fork p f) (gldBool (S p m)) :=
    gldS_ev (gldB_ev (gnsFstT_run p f).eval h1) hM h2
  have ht : Tree.Eval gldAskTri (.fork p f)
      (.fork (.fork (.fork .leaf m) (gnsK gldC0)) (gnsK (gnsK gldC0))) :=
    gldPair_ev (gldPair_ev (gldB_ev hM (Tree.Eval.stem .leaf m)) (Tree.Eval.k _ _))
      (Tree.Eval.k _ _)
  have hs : Tree.Eval (.fork (.fork (.fork .leaf m) (gnsK gldC0)) (gnsK (gnsK gldC0)))
      (gldBool (S p m)) (gldAskRes (S p m) m) := by
    cases S p m with
    | true => exact Tree.Eval.tleaf _ _ _
    | false => exact Tree.Eval.tstem (Tree.Eval.k _ _)
  exact gldCurry_iff.2 (gldS_ev ht hc hs)

/-- **`ask_first` passes every challenge** whose strategy answers on
`pair(false, t)`, for every test `S` decided by a tree. -/
theorem gldAsk_passes {S : Tree → Tree → Bool} {St : Tree}
    (hSt : ∀ p n, GldApp2 St p n (gldBool (S p n))) (c : Tree)
    (hf : ∃ m, Tree.Eval (gldSnd c) gldC0 m) : (gldNC S).Acc (gldAsk St) c := by
  obtain ⟨m, hm⟩ := hf
  have run := gldAsk_run (p := gldFst c) hSt hm
  cases hb : S (gldFst c) m with
  | true =>
    rw [hb] at run
    exact ⟨_, run, Or.inl ⟨rfl, by simp [gldAskRes, gldSnd, hb, gldBool]⟩⟩
  | false =>
    rw [hb] at run
    exact ⟨_, run, Or.inr ⟨gldFalse_ne, m, hm, by simp [hb, gldBool]⟩⟩

/-- disp's `never_asks := {_p, _f} => pair(false, t)` (line 80): `K (K c0)`. -/
def gldNeverAsks : Tree := gnsK (gnsK gldC0)

/-- **`never_asks` fails** at every program and strategy whose answer to
`pair(false, t)` is a step count by which the program has stopped. -/
theorem gldNeverAsks_fails {S : Tree → Tree → Bool} {p f m : Tree} (hm : Tree.Eval f gldC0 m)
    (hS : S p m = true) : ¬ (gldNC S).Acc gldNeverAsks (.fork p f) := by
  rintro ⟨a, ha, h⟩
  have e : a = gldC0 := gldApp2_det ha ⟨_, Tree.Eval.k _ _, Tree.Eval.k _ _⟩
  subst e
  rcases h with ⟨hl, -⟩ | ⟨-, m', hm', hr⟩
  · exact gldFalse_ne hl
  · have hm2 : Tree.Eval f gldC0 m' := hm'
    rw [Tree.Eval.det hm2 hm] at hr
    have hr' : Tree.leaf = gldBool (!S p m) := hr
    rw [hS] at hr'
    exact gldFalse_ne hr'.symm

end Gat
end TreeCalculus

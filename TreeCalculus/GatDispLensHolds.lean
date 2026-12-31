/-
# disp's `lens_holds` over trees, against round 10's validity

disp (commit `fe53c8a`), `lib/claim.disp`:

* A **claim** is a program `{witness, challenge} => Bool`, and it holds when
  some witness passes every challenge (`lib/claim.disp:1-8`;
  `research/CLAIMS_OVER_TREES.md:398-399`). disp's truth values are trees:
  `true = △`, `false = △ △` (`lib/prelude.disp:57-58`).
* `lib/claim.disp:21`:
  `lens_holds :: {from : Claim, to : Claim, l : Lens} -> Claim :=> {w, d} => if (from(w, l.back(w, d))) { to(l.fwd(w), d) } else { true }`,
  commented "the lens law at one point" (line 20). `if` is `cond`, a triage
  on the condition's answer (`lib/prelude.disp:97`): `△` takes the then-branch,
  anything else the else-branch, and only the taken branch is run
  (`SYNTAX.typ:267`). So `l.fwd(w)` is computed only when `from` accepts.
* `lib/claim.disp:27`:
  `implies :: {A : Claim, B : Claim} -> Claim :=> {fF, c} => if (A(c.arg, fF.back(c.arg, c.on_result))) { B(fF.fwd(c.arg), c.on_result) } else { true }`,
  which is `lens_holds(A, B, fF)(c.arg, c.on_result)`: a witness of `A => B` is
  a lens, a challenge is a point `(arg, on_result)` (`call_with`, line 25).

We model a claim by its **answer relation** `ans w c r` (`GldClaim`); a claim
given by a tree `A` answers `r` when `A w c` does (`GldClaim.ofTree`). It is
accepted when the answer is `△` (`GldClaim.Acc`) and holds when some witness
is accepted on every challenge. disp's `lens_holds` is modelled twice: as the
answer relation its source describes (`gldLawAns`), and as a **tree**
(`gldHoldsT`, built from `cond`'s case table with the then-branch delayed),
whose two-argument runs are exactly those answers (`gldHoldsT_iff`). The law
at a point (`GldLens.LawAt`) is that `lens_holds` answers `△` there.

**Scope: everything here is in the strict model** (`Tree.Eval`). disp's
evaluator discards the second branch of an S step when the first gives a
K-closure (`src/core/tree.ts:582`; `Tree.EvalD`), and for partial lenses it
differs from this model: e.g. with a constant `false` source our
`lens_holds` tree answers `true` under `EvalD` without running the backward
map. `GatDispLensLazy` proves the `EvalD` picture: the characterisation below
holds under `EvalD` for total lenses and claims that answer everywhere
(`gldLawD_iff_valid`), and fails for a partial lens (`gldLawD_not_valid`).

**The law against round 10's validity (strict model).** Round 10's `GnsLens.Valid` is de
Paiva's condition at every point, with both maps required to answer
everywhere; it ignores whether the source claim answers. disp's law at every
point (`GldLens.Law`) needs the source claim to answer on every pulled-back
challenge, but runs the forward map only where the source accepts. So:

* `gldLaw_valid`: the law everywhere, a forward tree that answers everywhere
  and a deterministic source give validity;
* `gldValid_law`: validity and a source that answers everywhere give the law
  everywhere;
* `gldLaw_iff_valid`: for a source that is a tree answering everywhere and a
  total forward tree, the two coincide in the strict model (not under
  `EvalD`, see `gldLawD_not_valid`);
* each condition is needed: `gldLaw_not_valid` (a forward tree that never
  answers, between claims that always answer `false`: the law holds
  everywhere, validity fails) and `gldValid_not_law` (a source claim that
  never answers: validity holds, the law fails everywhere).

**What the law gives.** The law at a single witness `u` that meets every
challenge of the source carries `u` to a witness of the target
(`gldLaw_carry`): the per-point reading in disp's comment ("the lens law at
one point", line 20) is exactly what is needed. A quantifier distinction,
consistent with that comment and not a defect: `lens_holds(A, B, l)` read
*as a claim* holds when the law holds at **some** witness, and that alone
does not carry truth (`gldLensHolds_weak`: the identity lens, a source
accepted only at `△`, a target never accepted, and the law holds at the
witness `△ △`). The for-all reading is `implies`: it holds exactly when some
lens satisfies the law at every point (`gldImplies_holds`).

**Composition of laws (strict model).** If `l`'s law holds at `w` for every challenge,
`l.fwd w` answers `v`, and `m`'s law holds at `v`, then `lens_then(l, m)`'s
law holds at `w` (`gldThen_lawAt`, needing only a deterministic middle
claim); so laws everywhere compose when the first forward tree answers
everywhere (`gldThen_law`). Without that, composition fails
(`gldThen_law_fails`): a lens whose forward tree never answers satisfies the
law everywhere between `false` claims, so does a lens whose backward map
inspects the witness it is given, and their composite's law fails at every
point, because the composite (line 23) passes `l.fwd(w)` to `m.back` even
though `lens_holds` would never have run `l.fwd(w)`. This is a fact of the
strict model. Under `EvalD` the composite's backward map still answers
nowhere, but our `lens_holds` tree with the `false` source discards it and
answers `true` everywhere (`gldThen_law_failsD`); what disp's compiled
`lens_holds` does there is not determined here.

* `gldFalse`, `gldBool`, `GldClaim`, `GldClaim.ofTree`, `GldClaim.Acc`, `GldClaim.Holds`,
  `GldClaim.Det`, `GldClaim.Answers`, `GldClaim.toGns`, `gldFst`, `gldSnd`, `gldFstT`, `gldSndT`
* `gldLawAns`, `gldLensHolds`, `GldLens.LawAt`, `GldLens.Law`, `gldLawAt_iff`
* `gldHoldsT`, **`gldHoldsT_iff`**  `GldApp2 (gldHoldsT A B D) w d r ↔
  gldLawAns (ofTree A) (ofTree B) D w d r`
* **`gldLaw_carry`**, `gldLaw_holds`
* **`gldLaw_valid`**, **`gldValid_law`**, **`gldLaw_iff_valid`**, **`gldLaw_not_valid`**,
  **`gldValid_not_law`**
* **`gldLensHolds_weak`**, **`gldImplies_holds`**
* **`gldThen_lawAt`**, **`gldThen_law`**, **`gldThen_law_fails`**
* `gldOmega`, `gldDiv`, `gldDiv_div` (a tree that answers on no input), `gldFalseC`, `gldWLeafC`

Not proved here. Claims are modelled by answer relations and by trees we
build; disp's compiled trees for `lens_holds`, `implies`, `pair_fst` and
`pair_snd` are not reproduced, only their source-level behaviour, under this
repository's strict evaluation `Tree.Eval`. disp's evaluator discards
K-closure arguments (`EvalD`, `TreeCalculus/Eager.lean`); runs built here are
`EvalD` runs too (`Eval.evalD`), but answers of `lens_holds` that rest on
non-termination differ under `EvalD` (see `GatDispLensLazy`): the strict
results about partial lenses (`gldLaw_iff_valid`, `gldLaw_not_valid`,
`gldThen_law_fails`) are not claims about disp's evaluator. disp's search procedures
(`honest`, `over`, `cegis`) are not modelled.
-/
import TreeCalculus.GatDispLens

namespace TreeCalculus
namespace Gat

/-! ## Small helpers -/

theorem gldB_ev {f g x y r : Tree} (hf : Tree.Eval f x y) (hg : Tree.Eval g y r) :
    Tree.Eval (gnsB g f) x r :=
  Tree.Eval.s (Tree.Eval.k g x) hf hg

theorem gldS_ev {f g z fz gz r : Tree} (h1 : Tree.Eval f z fz) (h2 : Tree.Eval g z gz)
    (h3 : Tree.Eval fz gz r) : Tree.Eval (gnsS f g) z r :=
  Tree.Eval.s h1 h2 h3

theorem gldPair_ev {a b x ra rb : Tree} (ha : Tree.Eval a x ra) (hb : Tree.Eval b x rb) :
    Tree.Eval (gnsPairT a b) x (.fork ra rb) :=
  Tree.Eval.s (gldB_ev ha (Tree.Eval.leaf ra)) hb (Tree.Eval.stem ra rb)

/-! ## disp's truth values and pairs -/

/-- disp's `false = t(t)` (`lib/prelude.disp:58`); `true = t` is `leaf`. -/
def gldFalse : Tree := .stem .leaf

theorem gldFalse_ne : gldFalse ≠ .leaf := by simp [gldFalse]

/-- disp's booleans as trees. -/
def gldBool : Bool → Tree
  | true => .leaf
  | false => gldFalse

/-- disp's `pair_fst` (`lib/prelude.disp:104`). -/
def gldFst : Tree → Tree
  | .leaf => .leaf
  | .stem x => x
  | .fork l _ => l

/-- disp's `pair_snd` (`lib/prelude.disp:105`). -/
def gldSnd : Tree → Tree
  | .leaf => .leaf
  | .stem x => x
  | .fork _ r => r

/-- `pair_fst` as a tree: `triage(△, I, K)`. -/
def gldFstT : Tree := .fork (.fork .leaf gnsI) (.stem .leaf)

/-- `pair_snd` as a tree: `triage(△, I, K I)`. -/
def gldSndT : Tree := .fork (.fork .leaf gnsI) (gnsK gnsI)

theorem gldFstT_eval (c : Tree) : Tree.Eval gldFstT c (gldFst c) := by
  cases c with
  | leaf => exact Tree.Eval.tleaf _ _ _
  | stem u => exact Tree.Eval.tstem (gnsI_run u).eval
  | fork u v => exact Tree.Eval.tfork (Tree.Eval.stem .leaf u) (Tree.Eval.k u v)

theorem gldSndT_eval (c : Tree) : Tree.Eval gldSndT c (gldSnd c) := by
  cases c with
  | leaf => exact Tree.Eval.tleaf _ _ _
  | stem u => exact Tree.Eval.tstem (gnsI_run u).eval
  | fork u v => exact Tree.Eval.tfork (Tree.Eval.k gnsI u) (gnsI_run v).eval

/-! ## Claims -/

/-- **A claim**, by its answers: `ans w c r` says the claim answers `r` on
witness `w` and challenge `c`. -/
structure GldClaim where
  ans : Tree → Tree → Tree → Prop

/-- The claim given by a tree `A`: its answer on `(w, c)` is `A w c`. -/
def GldClaim.ofTree (A : Tree) : GldClaim := ⟨fun w c a => GldApp2 A w c a⟩

/-- Accepted: the answer is disp's `true`, `△`. -/
def GldClaim.Acc (A : GldClaim) (w c : Tree) : Prop := A.ans w c .leaf

/-- The claim holds: some witness is accepted on every challenge. -/
def GldClaim.Holds (A : GldClaim) : Prop := ∃ w, ∀ c, A.Acc w c

/-- At most one answer per point. -/
def GldClaim.Det (A : GldClaim) : Prop := ∀ w c a a', A.ans w c a → A.ans w c a' → a = a'

/-- An answer at every point (the claim is decided). -/
def GldClaim.Answers (A : GldClaim) : Prop := ∀ w c, ∃ a, A.ans w c a

/-- The round-10 claim: the relation "accepted". -/
def GldClaim.toGns (A : GldClaim) : GnsClaim := ⟨A.Acc⟩

theorem gldOfTree_det (A : Tree) : (GldClaim.ofTree A).Det :=
  fun _ _ _ _ h h' => gldApp2_det h h'

theorem gldHolds_toGns (A : GldClaim) : A.Holds ↔ A.toGns.Holds := Iff.rfl

/-! ## disp's `lens_holds` -/

/-- **disp's `lens_holds(A, B, D)` answers `r` at `(w, d)`**, as its source
reads under strict evaluation
(`lib/claim.disp:21`): the pulled-back challenge `x = D.bk w d` is computed,
`A` answers `a` on `(w, x)`; if `a = △` the answer is `B`'s on
`(D.fw w, d)`, otherwise `△`. -/
def gldLawAns (A B : GldClaim) (D : GldLens) (w d r : Tree) : Prop :=
  ∃ x a, GldApp2 D.bk w d x ∧ A.ans w x a ∧
    ((a = .leaf ∧ ∃ v, Tree.Eval D.fw w v ∧ B.ans v d r) ∨ (a ≠ .leaf ∧ r = .leaf))

/-- `lens_holds(A, B, D)` as a claim (witness `w`, challenge `d`). -/
def gldLensHolds (A B : GldClaim) (D : GldLens) : GldClaim := ⟨gldLawAns A B D⟩

/-- **The law at a point**: `lens_holds` answers `true` at `(w, d)`. -/
def GldLens.LawAt (D : GldLens) (A B : GldClaim) (w d : Tree) : Prop :=
  gldLawAns A B D w d .leaf

/-- **The law at every point.** -/
def GldLens.Law (D : GldLens) (A B : GldClaim) : Prop := ∀ w d, D.LawAt A B w d

theorem gldLawAt_iff {A B : GldClaim} {D : GldLens} {w d : Tree} :
    D.LawAt A B w d ↔ ∃ x a, GldApp2 D.bk w d x ∧ A.ans w x a ∧
      (a = .leaf → ∃ v, Tree.Eval D.fw w v ∧ B.Acc v d) := by
  constructor
  · rintro ⟨x, a, hx, ha, h⟩
    refine ⟨x, a, hx, ha, fun hal => ?_⟩
    rcases h with ⟨-, hv⟩ | ⟨hne, -⟩
    · exact hv
    · exact absurd hal hne
  · rintro ⟨x, a, hx, ha, h⟩
    refine ⟨x, a, hx, ha, ?_⟩
    by_cases hal : a = .leaf
    · exact Or.inl ⟨hal, h hal⟩
    · exact Or.inr ⟨hal, rfl⟩

/-! ## `lens_holds` as a tree

On the pair `p = △ w d`: the condition `A w (D.bk w d)`, the then-branch
`B (D.fw w) d`, the else-branch `K △`, and `cond`'s case table
`triage(then, K else, K (K else))` applied to the condition's answer and then
to `p`, so that only the chosen branch runs. Curried, it is a two-argument
tree. -/

/-- The else-branch `{_} => true`. -/
def gldTrueK : Tree := gnsK .leaf

/-- The then-branch on `△ w d`: `B (D.fw w) d`. -/
def gldHoldsThen (B : Tree) (D : GldLens) : Tree :=
  gnsS (gnsB B (gnsB D.fw gnsFstT)) gnsSndT

/-- The condition on `△ w d`: `A w (D.bk w d)`. -/
def gldHoldsCond (A : Tree) (D : GldLens) : Tree :=
  gnsS (gnsB A gnsFstT) (gldUncurry D.bk)

/-- `cond`'s case table (`lib/prelude.disp:97`). -/
def gldHoldsTri (B : Tree) (D : GldLens) : Tree :=
  .fork (.fork (gldHoldsThen B D) (gnsK gldTrueK)) (gnsK (gnsK gldTrueK))

/-- `lens_holds` on pairs: `p ↦ (table (cond p)) p`. -/
def gldHoldsP (A B : Tree) (D : GldLens) : Tree :=
  gnsS (gnsB (gldHoldsTri B D) (gldHoldsCond A D)) gnsI

/-- **`lens_holds(A, B, D)` as a tree.** -/
def gldHoldsT (A B : Tree) (D : GldLens) : Tree := gldCurry (gldHoldsP A B D)

theorem gldHoldsCond_iff {A : Tree} {D : GldLens} {w d a : Tree} :
    Tree.Eval (gldHoldsCond A D) (.fork w d) a ↔ ∃ x, GldApp2 D.bk w d x ∧ GldApp2 A w x a := by
  constructor
  · intro h
    have h' : Tree.Eval (.fork (.stem (gnsB A gnsFstT)) (gldUncurry D.bk)) (.fork w d) a := h
    cases h' with
    | s h1 h2 h3 =>
      obtain ⟨y, hy, hg⟩ := gnsB_inv h1
      rw [Tree.Eval.det hy (gnsFstT_run w d).eval] at hg
      exact ⟨_, gldUncurry_iff.1 h2, _, hg, h3⟩
  · rintro ⟨x, hx, g, h1, h2⟩
    exact gldS_ev (gldB_ev (gnsFstT_run w d).eval h1) (gldUncurry_iff.2 hx) h2

theorem gldHoldsThen_iff {B : Tree} {D : GldLens} {w d r : Tree} :
    Tree.Eval (gldHoldsThen B D) (.fork w d) r ↔ ∃ v, Tree.Eval D.fw w v ∧ GldApp2 B v d r := by
  constructor
  · intro h
    have h' : Tree.Eval (.fork (.stem (gnsB B (gnsB D.fw gnsFstT))) gnsSndT) (.fork w d) r := h
    cases h' with
    | s h1 h2 h3 =>
      obtain ⟨v, hv, hg⟩ := gnsB_inv h1
      obtain ⟨w', hw', hv'⟩ := gnsB_inv hv
      rw [Tree.Eval.det hw' (gnsFstT_run w d).eval] at hv'
      rw [Tree.Eval.det h2 (gnsSndT_run w d).eval] at h3
      exact ⟨v, hv', _, hg, h3⟩
  · rintro ⟨v, hv, g, h1, h2⟩
    exact gldS_ev (gldB_ev (gldB_ev (gnsFstT_run w d).eval hv) h1) (gnsSndT_run w d).eval h2

theorem gldHoldsP_iff {A B : Tree} {D : GldLens} {w d r : Tree} :
    Tree.Eval (gldHoldsP A B D) (.fork w d) r ↔
      gldLawAns (GldClaim.ofTree A) (GldClaim.ofTree B) D w d r := by
  constructor
  · intro h
    have h' : Tree.Eval (.fork (.stem (gnsB (gldHoldsTri B D) (gldHoldsCond A D))) gnsI)
        (.fork w d) r := h
    cases h' with
    | s h1 h2 h3 =>
      rw [Tree.Eval.det h2 (gnsI_run _).eval] at h3
      obtain ⟨a, ha, htri⟩ := gnsB_inv h1
      obtain ⟨x, hx, hax⟩ := gldHoldsCond_iff.1 ha
      have htri' : Tree.Eval (.fork (.fork (gldHoldsThen B D) (gnsK gldTrueK))
          (gnsK (gnsK gldTrueK))) a _ := htri
      cases htri' with
      | tleaf =>
        exact ⟨x, .leaf, hx, hax, Or.inl ⟨rfl, gldHoldsThen_iff.1 h3⟩⟩
      | tstem hk =>
        rw [Tree.Eval.det hk (Tree.Eval.k _ _)] at h3
        exact ⟨x, _, hx, hax, Or.inr ⟨fun e => Tree.noConfusion e,
          Tree.Eval.det h3 (Tree.Eval.k _ _)⟩⟩
      | tfork hk1 hk2 =>
        rw [Tree.Eval.det hk1 (Tree.Eval.k _ _)] at hk2
        rw [Tree.Eval.det hk2 (Tree.Eval.k _ _)] at h3
        exact ⟨x, _, hx, hax, Or.inr ⟨fun e => Tree.noConfusion e,
          Tree.Eval.det h3 (Tree.Eval.k _ _)⟩⟩
  · rintro ⟨x, a, hx, ha, ⟨rfl, v, hv, hB⟩ | ⟨hne, rfl⟩⟩
    · have hc : Tree.Eval (gldHoldsCond A D) (.fork w d) .leaf := gldHoldsCond_iff.2 ⟨x, hx, ha⟩
      exact Tree.Eval.s (gldB_ev hc (Tree.Eval.tleaf _ _ _)) (gnsI_run _).eval
        (gldHoldsThen_iff.2 ⟨v, hv, hB⟩)
    · have hc : Tree.Eval (gldHoldsCond A D) (.fork w d) a := gldHoldsCond_iff.2 ⟨x, hx, ha⟩
      have htri : Tree.Eval (gldHoldsTri B D) a gldTrueK := by
        cases a with
        | leaf => exact absurd rfl hne
        | stem u => exact Tree.Eval.tstem (Tree.Eval.k _ _)
        | fork u v => exact Tree.Eval.tfork (Tree.Eval.k _ _) (Tree.Eval.k _ _)
      exact Tree.Eval.s (gldB_ev hc htri) (gnsI_run _).eval (Tree.Eval.k _ _)

/-- **The tree `gldHoldsT A B D` answers, under strict evaluation, exactly as
the source of disp's `lens_holds` describes.** -/
theorem gldHoldsT_iff {A B : Tree} {D : GldLens} {w d r : Tree} :
    GldApp2 (gldHoldsT A B D) w d r ↔
      gldLawAns (GldClaim.ofTree A) (GldClaim.ofTree B) D w d r :=
  gldCurry_iff.trans gldHoldsP_iff

/-! ## What the law gives -/

/-- **The law at one witness carries it**: if `u` is accepted on every
challenge of `A` and the law holds at `u` for every `d`, then `D.fw u` answers
and is accepted on every challenge of `B`. -/
theorem gldLaw_carry {A B : GldClaim} {D : GldLens} {u : Tree} (hA : A.Det)
    (hu : ∀ c, A.Acc u c) (hL : ∀ d, D.LawAt A B u d) :
    ∃ v, Tree.Eval D.fw u v ∧ ∀ d, B.Acc v d := by
  have key : ∀ d, ∃ v, Tree.Eval D.fw u v ∧ B.Acc v d := by
    intro d
    obtain ⟨x, a, -, ha, h⟩ := gldLawAt_iff.1 (hL d)
    exact h (hA u x a .leaf ha (hu x))
  obtain ⟨v, hv, -⟩ := key .leaf
  refine ⟨v, hv, fun d => ?_⟩
  obtain ⟨v', hv', hB⟩ := key d
  rw [Tree.Eval.det hv hv']
  exact hB

theorem gldLaw_holds {A B : GldClaim} {D : GldLens} (hA : A.Det) (hL : D.Law A B)
    (h : A.Holds) : B.Holds := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, -, hv⟩ := gldLaw_carry hA hu (hL u)
  exact ⟨v, hv⟩

/-! ## The law against round 10's validity -/

/-- **The law everywhere gives validity**, when the forward tree answers
everywhere and the source is deterministic. -/
theorem gldLaw_valid {A B : GldClaim} {D : GldLens} (hA : A.Det) (hL : D.Law A B)
    (hf : ∀ w, ∃ v, Tree.Eval D.fw w v) : (gldToGns D).Valid A.toGns B.toGns := by
  intro u y
  obtain ⟨x, a, hx, ha, h⟩ := gldLawAt_iff.1 (hL u y)
  obtain ⟨v, hv⟩ := hf u
  refine ⟨v, x, hv, gldUncurry_iff.2 hx, fun hacc => ?_⟩
  obtain ⟨v', hv', hB⟩ := h (hA u x a .leaf ha hacc)
  rw [Tree.Eval.det hv hv']
  exact hB

/-- **Validity gives the law everywhere**, when the source answers
everywhere. -/
theorem gldValid_law {A B : GldClaim} {D : GldLens} (hA : A.Answers)
    (hV : (gldToGns D).Valid A.toGns B.toGns) : D.Law A B := by
  intro w d
  obtain ⟨v, x, hv, hx, himp⟩ := hV w d
  obtain ⟨a, ha⟩ := hA w x
  refine gldLawAt_iff.2 ⟨x, a, gldUncurry_iff.1 hx, ha, fun hal => ⟨v, hv, himp ?_⟩⟩
  subst hal
  exact ha

/-- **The two coincide in the strict model** for a source given by a tree that
answers everywhere and a forward tree that answers everywhere. Not under
disp's K-discarding evaluator: see `gldLawD_not_valid`; under it the
correspondence holds for total lenses and targets (`gldLawD_iff_valid`). -/
theorem gldLaw_iff_valid {A : Tree} {B : GldClaim} {D : GldLens}
    (hA : (GldClaim.ofTree A).Answers) (hf : ∀ w, ∃ v, Tree.Eval D.fw w v) :
    D.Law (GldClaim.ofTree A) B ↔ (gldToGns D).Valid (GldClaim.ofTree A).toGns B.toGns :=
  ⟨fun h => gldLaw_valid (gldOfTree_det A) h hf, gldValid_law hA⟩

/-! ## Trees that never answer, and the counterexamples -/

/-- `ω = S I I`: on `x`, `x x`. -/
def gldOmega : Tree := gnsS gnsI gnsI

theorem gldOmega_div (r : Tree) : ¬ Tree.Eval gldOmega gldOmega r := by
  intro h
  obtain ⟨m, hm⟩ := h.cost
  suffices H : ∀ N m, m < N → ∀ r, ¬ Tree.EvalC gldOmega gldOmega r m from
    H (m + 1) m (by omega) r hm
  intro N
  induction N with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
  | succ N ih =>
    intro m hm r h
    have h' : Tree.EvalC (.fork (.stem gnsI) gnsI) gldOmega r m := h
    cases h' with
    | s h1 h2 h3 =>
      rw [(Tree.EvalC.det h1 (gnsI_run gldOmega)).1,
        (Tree.EvalC.det h2 (gnsI_run gldOmega)).1] at h3
      exact ih _ (by omega) r h3

/-- **A tree that answers on no input**: `S (K ω) (K ω)`, on `x`, `ω ω`. -/
def gldDiv : Tree := gnsS (gnsK gldOmega) (gnsK gldOmega)

theorem gldDiv_div (x r : Tree) : ¬ Tree.Eval gldDiv x r := by
  intro h
  have h' : Tree.Eval (.fork (.stem (gnsK gldOmega)) (gnsK gldOmega)) x r := h
  cases h' with
  | s h1 h2 h3 =>
    rw [Tree.Eval.det h1 (Tree.Eval.k gldOmega x), Tree.Eval.det h2 (Tree.Eval.k gldOmega x)] at h3
    exact gldOmega_div r h3

/-- The claim `{_w, _c} => false`: `K (K false)`. -/
def gldFalseC : Tree := gnsK (gnsK gldFalse)

theorem gldFalseC_ans (w c a : Tree) : GldApp2 gldFalseC w c a ↔ a = gldFalse := by
  constructor
  · rintro ⟨g, h1, h2⟩
    rw [Tree.Eval.det h1 (Tree.Eval.k _ w)] at h2
    exact Tree.Eval.det h2 (Tree.Eval.k _ c)
  · intro h
    subst h
    exact ⟨_, Tree.Eval.k _ w, Tree.Eval.k _ c⟩

theorem gldFalseC_answers : (GldClaim.ofTree gldFalseC).Answers :=
  fun w c => ⟨gldFalse, (gldFalseC_ans w c _).2 rfl⟩

/-- Every lens whose backward tree answers satisfies the law between
`false` claims. -/
theorem gldFalseC_law {D : GldLens} {B : GldClaim}
    (hb : ∀ w d, ∃ x, GldApp2 D.bk w d x) : D.Law (GldClaim.ofTree gldFalseC) B := by
  intro w d
  obtain ⟨x, hx⟩ := hb w d
  exact gldLawAt_iff.2 ⟨x, gldFalse, hx, (gldFalseC_ans w x _).2 rfl,
    fun h => absurd h gldFalse_ne⟩

/-- **The law everywhere without validity**: a forward tree that never
answers, between claims that always answer `false`. -/
theorem gldLaw_not_valid :
    (GldLens.mk gldDiv (gnsK gnsI)).Law (GldClaim.ofTree gldFalseC) (GldClaim.ofTree gldFalseC) ∧
      ¬ (gldToGns (GldLens.mk gldDiv (gnsK gnsI))).Valid
        (GldClaim.ofTree gldFalseC).toGns (GldClaim.ofTree gldFalseC).toGns := by
  refine ⟨gldFalseC_law fun w d => ⟨d, gldId_bk_iff.2 rfl⟩, fun hV => ?_⟩
  obtain ⟨v, x, hv, -⟩ := hV .leaf .leaf
  exact gldDiv_div _ _ hv

/-- **Validity without the law**: a source claim that never answers. The
identity lens is valid from it to anything, and the law fails at every
point. -/
theorem gldValid_not_law :
    (gldToGns gldId).Valid (GldClaim.ofTree gldDiv).toGns (GldClaim.ofTree gldFalseC).toGns ∧
      ∀ w d, ¬ gldId.LawAt (GldClaim.ofTree gldDiv) (GldClaim.ofTree gldFalseC) w d := by
  refine ⟨fun u y => ⟨u, y, (gnsI_run u).eval, gldUncurry_iff.2 (gldId_bk_iff.2 rfl), ?_⟩,
    fun w d h => ?_⟩
  · rintro ⟨g, hg, -⟩
    exact absurd hg (gldDiv_div _ _)
  · obtain ⟨x, a, -, ⟨g, hg, -⟩, -⟩ := gldLawAt_iff.1 h
    exact gldDiv_div _ _ hg

/-! ## The claim `lens_holds` against `implies` -/

/-- The leaf test `triage(true, K false, K (K false))`. -/
def gldIsLeafT : Tree := .fork (.fork .leaf (gnsK gldFalse)) (gnsK (gnsK gldFalse))

/-- Its answers. -/
def gldIsLeafV : Tree → Tree
  | .leaf => .leaf
  | .stem _ => gldFalse
  | .fork _ _ => gldFalse

theorem gldIsLeafT_eval (w : Tree) : Tree.Eval gldIsLeafT w (gldIsLeafV w) := by
  cases w with
  | leaf => exact Tree.Eval.tleaf _ _ _
  | stem u => exact Tree.Eval.tstem (Tree.Eval.k _ u)
  | fork u v => exact Tree.Eval.tfork (Tree.Eval.k _ u) (Tree.Eval.k _ v)

/-- The claim "the witness is `△`": `{w, _c} => is_leaf(w)`, the tree
`B K isLeaf`. -/
def gldWLeafC : Tree := gnsB (.stem .leaf) gldIsLeafT

theorem gldWLeafC_ans (w c : Tree) : GldApp2 gldWLeafC w c (gldIsLeafV w) :=
  ⟨_, gldB_ev (gldIsLeafT_eval w) (Tree.Eval.stem .leaf _), Tree.Eval.k _ c⟩

/-- **`lens_holds` as a claim does not carry truth.** All claims involved
answer everywhere; the identity lens satisfies the law at the witness `△ △`
(where the source rejects), the source holds (at `△`), and the target does
not hold. -/
theorem gldLensHolds_weak :
    (GldClaim.ofTree gldWLeafC).Answers ∧ (GldClaim.ofTree gldFalseC).Answers ∧
      (gldLensHolds (GldClaim.ofTree gldWLeafC) (GldClaim.ofTree gldFalseC) gldId).Holds ∧
      (GldClaim.ofTree gldWLeafC).Holds ∧ ¬ (GldClaim.ofTree gldFalseC).Holds := by
  refine ⟨fun w c => ⟨_, gldWLeafC_ans w c⟩, gldFalseC_answers,
    ⟨.stem .leaf, fun d => ?_⟩, ⟨.leaf, fun c => gldWLeafC_ans .leaf c⟩, ?_⟩
  · exact gldLawAt_iff.2 ⟨d, gldFalse, gldId_bk_iff.2 rfl, gldWLeafC_ans _ d,
      fun h => absurd h gldFalse_ne⟩
  · rintro ⟨w, hw⟩
    exact gldFalse_ne ((gldFalseC_ans w .leaf .leaf).1 (hw .leaf)).symm

/-- disp's `implies(A, B)` (`lib/claim.disp:27`): a witness `fF` is read as the
lens `(fF.fst, fF.snd)`, a challenge `c` as the point `(c.fst, c.snd)`. -/
def gldImplies (A B : GldClaim) : GldClaim :=
  ⟨fun fF c r => gldLawAns A B ⟨gldFst fF, gldSnd fF⟩ (gldFst c) (gldSnd c) r⟩

/-- **`implies` holds exactly when some lens satisfies the law at every
point.** -/
theorem gldImplies_holds {A B : GldClaim} : (gldImplies A B).Holds ↔ ∃ D : GldLens, D.Law A B := by
  constructor
  · rintro ⟨fF, h⟩
    exact ⟨⟨gldFst fF, gldSnd fF⟩, fun w d => h (.fork w d)⟩
  · rintro ⟨D, h⟩
    exact ⟨.fork D.fw D.bk, fun c => h (gldFst c) (gldSnd c)⟩

/-! ## Composition of laws -/

/-- **Laws compose at a point**: the law of `D` at `w` for every challenge,
an answer `v` of `D.fw w`, and the law of `E` at `v` give the law of
`lens_then(D, E)` at `w`. -/
theorem gldThen_lawAt {A B C : GldClaim} {D E : GldLens} {w v : Tree} (hB : B.Det)
    (hD : ∀ x2, D.LawAt A B w x2) (hv : Tree.Eval D.fw w v) (hE : ∀ e, E.LawAt B C v e) :
    ∀ e, (gldThen D E).LawAt A C w e := by
  intro e
  obtain ⟨x2, b, hx2, hb, hEi⟩ := gldLawAt_iff.1 (hE e)
  obtain ⟨x, a, hx, ha, hDi⟩ := gldLawAt_iff.1 (hD x2)
  refine gldLawAt_iff.2 ⟨x, a, gldThen_bk_iff.2 ⟨v, x2, hv, hx2, hx⟩, ha, fun hal => ?_⟩
  obtain ⟨v', hv', hBacc⟩ := hDi hal
  rw [Tree.Eval.det hv' hv] at hBacc
  obtain ⟨w', hw', hC⟩ := hEi (hB v x2 b .leaf hb hBacc)
  exact ⟨w', gldThen_fw_iff.2 ⟨v, hv, hw'⟩, hC⟩

/-- **Laws everywhere compose** when the first forward tree answers
everywhere. -/
theorem gldThen_law {A B C : GldClaim} {D E : GldLens} (hB : B.Det) (hD : D.Law A B)
    (hE : E.Law B C) (hf : ∀ w, ∃ v, Tree.Eval D.fw w v) : (gldThen D E).Law A C := by
  intro w e
  obtain ⟨v, hv⟩ := hf w
  exact gldThen_lawAt hB (hD w) hv (hE v) e

/-- A backward tree that inspects its witness and returns the challenge:
`triage(I, K I, K (K I))`, so `v ↦ e ↦ e` for every `v`. -/
def gldStrictKI : Tree := .fork (.fork gnsI (gnsK gnsI)) (gnsK (gnsK gnsI))

theorem gldStrictKI_ans (v e : Tree) : GldApp2 gldStrictKI v e e := by
  refine ⟨gnsI, ?_, (gnsI_run e).eval⟩
  cases v with
  | leaf => exact Tree.Eval.tleaf _ _ _
  | stem u => exact Tree.Eval.tstem (Tree.Eval.k _ u)
  | fork u w => exact Tree.Eval.tfork (Tree.Eval.k _ u) (Tree.Eval.k _ w)

/-- **Without a total first forward tree, laws do not compose (strict
model).** Under `EvalD`, see `gldThen_law_failsD`. Between
`false` claims (which answer everywhere), `⟨gldDiv, K I⟩` and
`⟨I, gldStrictKI⟩` satisfy the law everywhere, and their composite satisfies
it nowhere. -/
theorem gldThen_law_fails :
    (GldLens.mk gldDiv (gnsK gnsI)).Law (GldClaim.ofTree gldFalseC) (GldClaim.ofTree gldFalseC) ∧
      (GldLens.mk gnsI gldStrictKI).Law (GldClaim.ofTree gldFalseC)
        (GldClaim.ofTree gldFalseC) ∧
      ∀ w e, ¬ (gldThen (GldLens.mk gldDiv (gnsK gnsI)) (GldLens.mk gnsI gldStrictKI)).LawAt
        (GldClaim.ofTree gldFalseC) (GldClaim.ofTree gldFalseC) w e := by
  refine ⟨gldFalseC_law fun w d => ⟨d, gldId_bk_iff.2 rfl⟩,
    gldFalseC_law fun v e => ⟨e, gldStrictKI_ans v e⟩, fun w e h => ?_⟩
  obtain ⟨x, a, hx, -⟩ := gldLawAt_iff.1 h
  obtain ⟨v, x2, hv, -⟩ := gldThen_bk_iff.1 hx
  exact gldDiv_div _ _ hv

end Gat
end TreeCalculus

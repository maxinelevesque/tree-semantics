/-
# Claims and lenses over trees: a Dialectica layer with costs

Preparation for a model of disp's `lens_then`, following de Paiva's
Dialectica category. A claim is a relation `A.rel u y` between witnesses and
challenges, read as `∃ u ∀ y. A.rel u y` (`GnsClaim.Holds`). A lens `A → B` is
a pair of trees: a forward tree `fw` on witnesses and a backward tree `bw`
that, given a witness `u` of `A` and a challenge `y` for `B` (as the pair
`△ u y`), returns a challenge for `A`. It is valid (`GnsLens.Valid`) when both
trees answer on every input and

  `A.rel u (bw (u, y)) → B.rel (fw u) y`,

de Paiva's condition. A valid lens carries truth: `A.Holds → B.Holds`
(`gnsLens_holds`).

**Identity and composition are trees.** The identity is `(I, snd)`, with `I`
a three-way triage that returns its argument in 1 to 3 steps (`gnsI_run`).
For `L : A → B` then `M : B → C`, the composite (`gnsLensComp M L`) has
forward tree `B M.fw L.fw` (composition, 2 steps of overhead) and backward
tree

  `(u, z) ↦ L.bw (u, M.bw (L.fw u, z))`,

assembled from composition `gnsB`, pairing `gnsPairT` (pairing is cheap in
tree calculus: `leaf a b = △ a b` in two steps) and the projections. Its runs
are characterised exactly (`gnsComp_fw_iff`, `gnsComp_bw_iff`); composites of
valid lenses are valid (`gnsComp_valid`).

**The category laws hold up to behavioural equality.** Two lenses are
behaviourally equal (`GnsLens.Beh`) when their forward trees and their
backward trees (on pairs) have the same results. Composition respects it
(`gnsComp_congr`) and is associative (`gnsComp_assoc`), the identity is a
right unit (`gnsComp_idR`), and a left unit for lenses whose forward tree
answers on every input (`gnsComp_idL`; the composite's backward tree
recomputes `L.fw u`, so it is undefined where that is). Associativity and
congruence need no totality at all.

**Costs.** The composite's runs cost exactly (`gnsComp_fw_run`,
`gnsComp_bw_run`):

  forward: `a₁ + a₂ + 2`;  backward on `(u, z)`: `a₁ + b₁ + b₂ + 24 + I(z)`,

where `a₁` is the cost of `L.fw u`, `a₂` of `M.fw` on its result, `b₂` of
`M.bw`, `b₁` of `L.bw`, and `I(z) ∈ {1, 2, 3}` is the identity's cost on `z`.
So a lens within `(a₁, b₁)` (`GnsLens.Within`: every forward run within
`a₁`, every backward run within `b₁`) composed with one within `(a₂, b₂)` is
within `(a₁ + a₂ + 2, a₁ + b₁ + b₂ + 27)` (`gnsComp_within`): the sum plus a
constant, where the backward bound also pays for the forward run it repeats.
The identity is within `(3, 5)`.

* `gnsI`, `gnsIdC`, `gnsI_run`, `gnsFstT`, `gnsSndT`, `gnsB`, `gnsPairT` and their runs and inversions
* `GnsClaim`, `GnsClaim.Holds`, `GnsLens`, **`GnsLens.Valid`**, **`gnsLens_holds`**
* `gnsLensId`, `gnsLensId_valid`, **`gnsLensComp`**, **`gnsComp_fw_iff`**, **`gnsComp_bw_iff`**,
  **`gnsComp_valid`**
* `GnsLens.Beh`, `gnsBeh_refl`, `gnsBeh_symm`, `gnsBeh_trans`, **`gnsComp_congr`**,
  **`gnsComp_assoc`**, **`gnsComp_idR`**, **`gnsComp_idL`**
* **`gnsComp_bw_run`**            **`EvalC L.fw u v a₁ → EvalC M.bw (△ v z) x₂ b₂ → EvalC L.bw (△ u x₂) x b₁ →
                                  EvalC (gnsLensComp M L).bw (△ u z) x (a₁ + b₁ + b₂ + gnsIdC z + 24)`**
* `GnsLens.Within`, `gnsLensId_within`, **`gnsComp_within`**

Not proved here. This is a candidate model for `lens_then`, not disp's
definition, and no comparison with disp's code is made here (`GatDispLens*`
makes it). Claims are relations
in Lean (`Tree → Tree → Prop`), not decided or checked by trees; a claim whose
relation is the acceptance of a tree test (tying this to the budget
neighbourhoods of `GatGradedNbhdTree`) is not set up. Behavioural equality
compares results only, not costs, and the laws are not proved at the level of
costs (the two sides of associativity cost differently: one recomputes the
first forward run). The rest of the Dialectica structure (tensor, internal
hom, the weak coproducts) is not built, and the constants 2 and 24 belong to
these particular trees.
-/
import TreeCalculus.GatGradedNbhdTree

namespace TreeCalculus
namespace Gat

/-! ## Small trees: identity, projections, composition, pairing -/

/-- **Identity**: a triage answering `leaf` on `leaf`, `leaf u = stem u` on
`stem u`, and `leaf u v = △ u v` on `△ u v`. -/
def gnsI : Tree := .fork (.fork .leaf .leaf) .leaf

/-- The identity's cost on each shape. -/
def gnsIdC : Tree → Nat
  | .leaf => 1
  | .stem _ => 2
  | .fork _ _ => 3

theorem gnsI_run (t : Tree) : Tree.EvalC gnsI t t (gnsIdC t) := by
  cases t with
  | leaf => exact Tree.EvalC.tleaf _ _ _
  | stem u => exact Tree.EvalC.tstem (Tree.EvalC.leaf u)
  | fork u v => exact Tree.EvalC.tfork (Tree.EvalC.leaf u) (Tree.EvalC.stem u v)

theorem gnsIdC_le : ∀ t : Tree, gnsIdC t ≤ 3
  | .leaf => by show 1 ≤ 3; omega
  | .stem _ => by show 2 ≤ 3; omega
  | .fork _ _ => by show 3 ≤ 3; omega

/-- First projection: on `△ u z`, `(stem leaf) u z = K u z = u`. -/
def gnsFstT : Tree := .fork (.fork .leaf .leaf) (.stem .leaf)

theorem gnsFstT_run (u z : Tree) : Tree.EvalC gnsFstT (.fork u z) u 3 :=
  Tree.EvalC.tfork (Tree.EvalC.stem .leaf u) (Tree.EvalC.k u z)

/-- Second projection: on `△ u z`, `K I u z = I z = z`. -/
def gnsSndT : Tree := .fork (.fork .leaf .leaf) (gnsK gnsI)

theorem gnsSndT_run (u z : Tree) : Tree.EvalC gnsSndT (.fork u z) z (gnsIdC z + 2) :=
  (Tree.EvalC.tfork (Tree.EvalC.k gnsI u) (gnsI_run z)).cast (by omega)

/-- **Composition** `B g f = S (K g) f`: on `x`, `g (f x)`. -/
def gnsB (g f : Tree) : Tree := gnsS (gnsK g) f

theorem gnsB_run {f g x y r : Tree} {m1 m2 : Nat} (hf : Tree.EvalC f x y m1)
    (hg : Tree.EvalC g y r m2) : Tree.EvalC (gnsB g f) x r (m1 + m2 + 2) :=
  (Tree.EvalC.s (Tree.EvalC.k g x) hf hg).cast (by omega)

theorem gnsB_inv {f g x r : Tree} (h : Tree.Eval (gnsB g f) x r) :
    ∃ y, Tree.Eval f x y ∧ Tree.Eval g y r := by
  unfold gnsB gnsS gnsK at h
  cases h with
  | s h1 h2 h3 =>
    cases h1
    exact ⟨_, h2, h3⟩

/-- **Pairing** `S (B leaf a) b`: on `x`, `leaf (a x) (b x) = △ (a x) (b x)`. -/
def gnsPairT (a b : Tree) : Tree := gnsS (gnsB .leaf a) b

theorem gnsPairT_run {a b x ra rb : Tree} {m1 m2 : Nat} (ha : Tree.EvalC a x ra m1)
    (hb : Tree.EvalC b x rb m2) : Tree.EvalC (gnsPairT a b) x (.fork ra rb) (m1 + m2 + 5) :=
  (Tree.EvalC.s (gnsB_run ha (Tree.EvalC.leaf ra)) hb (Tree.EvalC.stem ra rb)).cast (by omega)

theorem gnsPairT_inv {a b x r : Tree} (h : Tree.Eval (gnsPairT a b) x r) :
    ∃ ra rb, Tree.Eval a x ra ∧ Tree.Eval b x rb ∧ r = .fork ra rb := by
  unfold gnsPairT gnsS at h
  cases h with
  | s h1 h2 h3 =>
    obtain ⟨ra, ha, hl⟩ := gnsB_inv h1
    cases hl
    cases h3
    exact ⟨_, _, ha, h2, rfl⟩

/-! ## Claims and lenses -/

/-- **A claim** `∃ u ∀ y. rel u y` over trees: witnesses `u`, challenges `y`. -/
structure GnsClaim where
  rel : Tree → Tree → Prop

/-- The claim holds: some witness meets every challenge. -/
def GnsClaim.Holds (A : GnsClaim) : Prop := ∃ u, ∀ y, A.rel u y

/-- **A lens**: a forward tree on witnesses, a backward tree on pairs
`△ witness challenge`. -/
structure GnsLens where
  fw : Tree
  bw : Tree

/-- **A valid lens `A → B`**: both trees answer, and a witness `u` meeting the
pulled-back challenge `bw (u, y)` makes `fw u` meet `y`. -/
def GnsLens.Valid (A B : GnsClaim) (L : GnsLens) : Prop :=
  ∀ u y, ∃ v x, Tree.Eval L.fw u v ∧ Tree.Eval L.bw (.fork u y) x ∧ (A.rel u x → B.rel v y)

/-- **A valid lens carries truth.** -/
theorem gnsLens_holds {A B : GnsClaim} {L : GnsLens} (hL : L.Valid A B) (hA : A.Holds) :
    B.Holds := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, -, hv, -, -⟩ := hL u .leaf
  refine ⟨v, fun y => ?_⟩
  obtain ⟨v', x, hv', -, himp⟩ := hL u y
  rw [← Tree.Eval.det hv' hv]
  exact himp (hu x)

/-- **The identity lens** `(I, snd)`. -/
def gnsLensId : GnsLens := ⟨gnsI, gnsSndT⟩

theorem gnsLensId_valid (A : GnsClaim) : gnsLensId.Valid A A :=
  fun u y => ⟨u, y, (gnsI_run u).eval, (gnsSndT_run u y).eval, fun h => h⟩

/-- **Composition, `L` then `M`**: forward `M.fw ∘ L.fw`, backward
`(u, z) ↦ L.bw (u, M.bw (L.fw u, z))`. -/
def gnsLensComp (M L : GnsLens) : GnsLens :=
  ⟨gnsB M.fw L.fw, gnsB L.bw (gnsPairT gnsFstT (gnsB M.bw (gnsPairT (gnsB L.fw gnsFstT) gnsSndT)))⟩

theorem gnsComp_fw_run {L M : GnsLens} {u v w : Tree} {a1 a2 : Nat}
    (h1 : Tree.EvalC L.fw u v a1) (h2 : Tree.EvalC M.fw v w a2) :
    Tree.EvalC (gnsLensComp M L).fw u w (a1 + a2 + 2) :=
  gnsB_run h1 h2

/-- **The composite's backward run, with its exact cost.** -/
theorem gnsComp_bw_run {L M : GnsLens} {u v z x2 x : Tree} {a1 b1 b2 : Nat}
    (h1 : Tree.EvalC L.fw u v a1) (h2 : Tree.EvalC M.bw (.fork v z) x2 b2)
    (h3 : Tree.EvalC L.bw (.fork u x2) x b1) :
    Tree.EvalC (gnsLensComp M L).bw (.fork u z) x (a1 + b1 + b2 + gnsIdC z + 24) :=
  (gnsB_run (gnsPairT_run (gnsFstT_run u z)
    (gnsB_run (gnsPairT_run (gnsB_run (gnsFstT_run u z) h1) (gnsSndT_run u z)) h2)) h3).cast
    (by omega)

theorem gnsComp_fw_iff {L M : GnsLens} {u w : Tree} :
    Tree.Eval (gnsLensComp M L).fw u w ↔ ∃ v, Tree.Eval L.fw u v ∧ Tree.Eval M.fw v w := by
  constructor
  · intro h
    exact gnsB_inv h
  · rintro ⟨v, h1, h2⟩
    obtain ⟨a1, e1⟩ := h1.cost
    obtain ⟨a2, e2⟩ := h2.cost
    exact (gnsComp_fw_run e1 e2).eval

/-- **The composite's backward tree computes `L.bw (u, M.bw (L.fw u, z))`,
and nothing else.** -/
theorem gnsComp_bw_iff {L M : GnsLens} {u z x : Tree} :
    Tree.Eval (gnsLensComp M L).bw (.fork u z) x ↔
      ∃ v x2, Tree.Eval L.fw u v ∧ Tree.Eval M.bw (.fork v z) x2 ∧
        Tree.Eval L.bw (.fork u x2) x := by
  constructor
  · intro h
    obtain ⟨p1, hH1, hg1⟩ := gnsB_inv h
    obtain ⟨ra, rb, hfst, hH2, rfl⟩ := gnsPairT_inv hH1
    rw [Tree.Eval.det hfst (gnsFstT_run u z).eval] at hg1
    obtain ⟨q, hH3, hg2⟩ := gnsB_inv hH2
    obtain ⟨qa, qb, hqa, hsnd, rfl⟩ := gnsPairT_inv hH3
    rw [Tree.Eval.det hsnd (gnsSndT_run u z).eval] at hg2
    obtain ⟨fu, hfst2, hf1⟩ := gnsB_inv hqa
    rw [Tree.Eval.det hfst2 (gnsFstT_run u z).eval] at hf1
    exact ⟨qa, rb, hf1, hg2, hg1⟩
  · rintro ⟨v, x2, h1, h2, h3⟩
    obtain ⟨a1, e1⟩ := h1.cost
    obtain ⟨b2, e2⟩ := h2.cost
    obtain ⟨b1, e3⟩ := h3.cost
    exact (gnsComp_bw_run e1 e2 e3).eval

/-- **Composites of valid lenses are valid.** -/
theorem gnsComp_valid {A B C : GnsClaim} {L M : GnsLens} (hL : L.Valid A B)
    (hM : M.Valid B C) : (gnsLensComp M L).Valid A C := by
  intro u z
  obtain ⟨v, -, hv, -, -⟩ := hL u .leaf
  obtain ⟨w, x2, hw, hx2, hMimp⟩ := hM v z
  obtain ⟨v', x, hv', hx, hLimp⟩ := hL u x2
  rw [Tree.Eval.det hv' hv] at hLimp
  exact ⟨w, x, gnsComp_fw_iff.2 ⟨v, hv, hw⟩, gnsComp_bw_iff.2 ⟨v, x2, hv, hx2, hx⟩,
    fun hA => hMimp (hLimp hA)⟩

/-! ## The category laws, up to behavioural equality -/

/-- **Behavioural equality**: same results forward, and backward on pairs. -/
def GnsLens.Beh (L M : GnsLens) : Prop :=
  (∀ u v, Tree.Eval L.fw u v ↔ Tree.Eval M.fw u v) ∧
    (∀ u y x, Tree.Eval L.bw (.fork u y) x ↔ Tree.Eval M.bw (.fork u y) x)

theorem gnsBeh_refl (L : GnsLens) : L.Beh L :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem gnsBeh_symm {L M : GnsLens} (h : L.Beh M) : M.Beh L :=
  ⟨fun u v => (h.1 u v).symm, fun u y x => (h.2 u y x).symm⟩

theorem gnsBeh_trans {L M N : GnsLens} (h1 : L.Beh M) (h2 : M.Beh N) : L.Beh N :=
  ⟨fun u v => (h1.1 u v).trans (h2.1 u v), fun u y x => (h1.2 u y x).trans (h2.2 u y x)⟩

/-- **Composition respects behavioural equality.** -/
theorem gnsComp_congr {L L' M M' : GnsLens} (hL : L.Beh L') (hM : M.Beh M') :
    (gnsLensComp M L).Beh (gnsLensComp M' L') := by
  constructor
  · intro u w
    constructor
    · intro h
      obtain ⟨v, h1, h2⟩ := gnsComp_fw_iff.1 h
      exact gnsComp_fw_iff.2 ⟨v, (hL.1 u v).1 h1, (hM.1 v w).1 h2⟩
    · intro h
      obtain ⟨v, h1, h2⟩ := gnsComp_fw_iff.1 h
      exact gnsComp_fw_iff.2 ⟨v, (hL.1 u v).2 h1, (hM.1 v w).2 h2⟩
  · intro u z x
    constructor
    · intro h
      obtain ⟨v, x2, h1, h2, h3⟩ := gnsComp_bw_iff.1 h
      exact gnsComp_bw_iff.2 ⟨v, x2, (hL.1 u v).1 h1, (hM.2 v z x2).1 h2, (hL.2 u x2 x).1 h3⟩
    · intro h
      obtain ⟨v, x2, h1, h2, h3⟩ := gnsComp_bw_iff.1 h
      exact gnsComp_bw_iff.2 ⟨v, x2, (hL.1 u v).2 h1, (hM.2 v z x2).2 h2, (hL.2 u x2 x).2 h3⟩

/-- **Associativity.** -/
theorem gnsComp_assoc (L M N : GnsLens) :
    (gnsLensComp N (gnsLensComp M L)).Beh (gnsLensComp (gnsLensComp N M) L) := by
  constructor
  · intro u w
    constructor
    · intro h
      obtain ⟨v, hv, h3⟩ := gnsComp_fw_iff.1 h
      obtain ⟨v1, h1, h2⟩ := gnsComp_fw_iff.1 hv
      exact gnsComp_fw_iff.2 ⟨v1, h1, gnsComp_fw_iff.2 ⟨v, h2, h3⟩⟩
    · intro h
      obtain ⟨v1, h1, hv⟩ := gnsComp_fw_iff.1 h
      obtain ⟨v, h2, h3⟩ := gnsComp_fw_iff.1 hv
      exact gnsComp_fw_iff.2 ⟨v, gnsComp_fw_iff.2 ⟨v1, h1, h2⟩, h3⟩
  · intro u z x
    constructor
    · intro h
      obtain ⟨v, z3, hv, hN, hb⟩ := gnsComp_bw_iff.1 h
      obtain ⟨v1, h1, h2⟩ := gnsComp_fw_iff.1 hv
      obtain ⟨v1', x2, h1', hM, hL⟩ := gnsComp_bw_iff.1 hb
      rw [Tree.Eval.det h1' h1] at hM
      exact gnsComp_bw_iff.2 ⟨v1, x2, h1, gnsComp_bw_iff.2 ⟨v, z3, h2, hN, hM⟩, hL⟩
    · intro h
      obtain ⟨v1, x2, h1, hb, hL⟩ := gnsComp_bw_iff.1 h
      obtain ⟨v, z3, h2, hN, hM⟩ := gnsComp_bw_iff.1 hb
      exact gnsComp_bw_iff.2 ⟨v, z3, gnsComp_fw_iff.2 ⟨v1, h1, h2⟩, hN,
        gnsComp_bw_iff.2 ⟨v1, x2, h1, hM, hL⟩⟩

/-- **The identity is a right unit**: `id` then `L` is `L`. -/
theorem gnsComp_idR (L : GnsLens) : (gnsLensComp L gnsLensId).Beh L := by
  constructor
  · intro u w
    constructor
    · intro h
      obtain ⟨v, h1, h2⟩ := gnsComp_fw_iff.1 h
      rw [Tree.Eval.det h1 (gnsI_run u).eval] at h2
      exact h2
    · intro h
      exact gnsComp_fw_iff.2 ⟨u, (gnsI_run u).eval, h⟩
  · intro u z x
    constructor
    · intro h
      obtain ⟨v, x2, h1, h2, h3⟩ := gnsComp_bw_iff.1 h
      rw [Tree.Eval.det h1 (gnsI_run u).eval] at h2
      rw [Tree.Eval.det h3 (gnsSndT_run u x2).eval]
      exact h2
    · intro h
      exact gnsComp_bw_iff.2 ⟨u, x, (gnsI_run u).eval, h, (gnsSndT_run u x).eval⟩

/-- **The identity is a left unit** (`L` then `id` is `L`) for lenses whose
forward tree answers on every input. -/
theorem gnsComp_idL {L : GnsLens} (hL : ∀ u, ∃ v, Tree.Eval L.fw u v) :
    (gnsLensComp gnsLensId L).Beh L := by
  constructor
  · intro u w
    constructor
    · intro h
      obtain ⟨v, h1, h2⟩ := gnsComp_fw_iff.1 h
      rw [Tree.Eval.det h2 (gnsI_run v).eval]
      exact h1
    · intro h
      exact gnsComp_fw_iff.2 ⟨w, h, (gnsI_run w).eval⟩
  · intro u z x
    constructor
    · intro h
      obtain ⟨v, x2, -, h2, h3⟩ := gnsComp_bw_iff.1 h
      rw [Tree.Eval.det h2 (gnsSndT_run v z).eval] at h3
      exact h3
    · intro h
      obtain ⟨v, hv⟩ := hL u
      exact gnsComp_bw_iff.2 ⟨v, z, hv, (gnsSndT_run v z).eval, h⟩

/-! ## Costs -/

/-- **A lens within `(a, b)`**: the forward tree answers within `a` steps on
every witness, the backward tree within `b` steps on every pair. -/
def GnsLens.Within (L : GnsLens) (a b : Nat) : Prop :=
  (∀ u, ∃ v m, m ≤ a ∧ Tree.EvalC L.fw u v m) ∧
    (∀ u y, ∃ x m, m ≤ b ∧ Tree.EvalC L.bw (.fork u y) x m)

theorem gnsLensId_within : gnsLensId.Within 3 5 :=
  ⟨fun u => ⟨u, gnsIdC u, gnsIdC_le u, gnsI_run u⟩,
    fun u y => ⟨y, gnsIdC y + 2, by have := gnsIdC_le y; omega, gnsSndT_run u y⟩⟩

/-- **Costs of a composite: the sum and a constant.** The backward bound pays
for the forward run of `L` again, as the composite recomputes it. -/
theorem gnsComp_within {L M : GnsLens} {a1 b1 a2 b2 : Nat} (hL : L.Within a1 b1)
    (hM : M.Within a2 b2) : (gnsLensComp M L).Within (a1 + a2 + 2) (a1 + b1 + b2 + 27) := by
  constructor
  · intro u
    obtain ⟨v, m1, hm1, h1⟩ := hL.1 u
    obtain ⟨w, m2, hm2, h2⟩ := hM.1 v
    exact ⟨w, m1 + m2 + 2, by omega, gnsComp_fw_run h1 h2⟩
  · intro u z
    obtain ⟨v, m1, hm1, h1⟩ := hL.1 u
    obtain ⟨x2, n2, hn2, h2⟩ := hM.2 v z
    obtain ⟨x, n1, hn1, h3⟩ := hL.2 u x2
    have := gnsIdC_le z
    exact ⟨x, m1 + n1 + n2 + gnsIdC z + 24, by omega, gnsComp_bw_run h1 h2 h3⟩

end Gat
end TreeCalculus

/-
# The textbook enumeration: removing the last assumption

Checked against Mathlib v4.34.1, with no proof placeholders. The accompanying
`AxiomAudit.lean` prints the axioms of the bridge and final theorem.

The report assumes that the textbook enumeration of the partial recursive
functions has a partial recursive universal function and the s-m-n property.
Mathlib proves both, for `Nat.Partrec.Code`. This file connects that
enumeration to the core development, so that

  `effective_tripos : EntK kleeneFirst φ ψ ↔ Ent (φ ∘ code) (ψ ∘ code)`

holds with no assumption. The core theorem `Tree.entK_iff_trees` applies to
any `Tree.KleeneAlg`; here `kleeneFirst` is constructed from Mathlib's codes.

Parametrization holds exactly (Mathlib's `Nat.Partrec.Code.eval_curry` is an
equality of partial functions), so the construction is first an exact algebra
`kleeneFirstExact : Tree.KleeneAlgExact`, and `kleeneFirst` forgets exactness.
With the core's `Tree.trees_iso_kleene`:

  `trees_iso_kleeneFirst`: coding `Tree → ℕ` and decoding `ℕ → Tree` are
  mutually inverse bijections, each an exact applicative morphism
  (`Tree.ExactMor`) between tree application and application of Mathlib codes;
  `kleeneFirst_knat_translate`: exact translations both ways between Mathlib
  indices and tree codes.

Not formalized: the category of partial combinatory algebras with Longley's
applicative morphisms and their preorder; `Tree.ExactMor` is a single-valued,
exact strengthening of such morphisms.

## What a `KleeneAlg` needs (see `TreeCalculus/Effective.lean`)

  structure KleeneAlg where
    app  : Nat → Nat → Nat → Prop
    univ : PRec
    univ_spec : ∀ n m r, app n m r ↔ univ.Ev [n, m] r
    smn  : ∀ c : PRec, ∃ n, ∀ i, ∃ k, app n i k ∧ ∀ m r, c.Ev [i, m] r → app k m r

and `KleeneAlgExact` has the same fields with `↔` in place of `→` in `smn`.

`PRec` is the core development's own syntax for partial recursive functions
(`TreeCalculus/Kleene.lean`): zero, successor, projection, composition,
primitive recursion and minimization, with graph relation `PRec.Ev` on lists
of arguments. The bridge is therefore an equivalence between `PRec` and
Mathlib's `Nat.Partrec`.
-/
import TreeCalculusMathlib.VectorPRec

set_option backward.isDefEq.respectTransparency false

open TreeCalculus TreeCalculus.Tree

namespace TreeCalculus.Bridge

/-! ## Step 1. `PRec` codes denote partial recursive functions

`PRecSemantics.lean` constructs a partial evaluator on lists, proves its
graph is exactly `PRec.Ev`, and proves it partially recursive. Restricting
that evaluator to one or two arguments keeps `PRec`'s permissive list
semantics exactly: a missing head or an out-of-range projection diverges,
while other argument lists follow `PRec.Ev` (successor and zero, for instance,
ignore extra arguments). -/

theorem prec_partrec_unary (c : PRec) :
    ∃ f : ℕ →. ℕ, Nat.Partrec f ∧ ∀ m r, c.Ev [m] r ↔ r ∈ f m := by
  refine ⟨fun m => denote c [m], Partrec.nat_iff.mp ?_, fun m r => denote_spec c [m] r⟩
  exact (denote_partrec c).comp
    (Computable.list_cons.comp Computable.id (Computable.const []))

theorem prec_partrec_binary (c : PRec) :
    ∃ f : ℕ →. ℕ, Nat.Partrec f ∧ ∀ a b r, c.Ev [a, b] r ↔ r ∈ f (Nat.pair a b) := by
  refine ⟨fun p => denote c [p.unpair.1, p.unpair.2], Partrec.nat_iff.mp ?_, ?_⟩
  · exact (denote_partrec c).comp
      (Computable.list_cons.comp (Computable.fst.comp Computable.unpair)
        (Computable.list_cons.comp (Computable.snd.comp Computable.unpair)
          (Computable.const [])))
  · intro a b r
    simpa only [Nat.unpair_pair] using denote_spec c [a, b] r

/-! ## Step 2. Partial recursive functions have `PRec` codes

`VectorPRec.lean` compiles `Nat.Primrec'` and then `Nat.Partrec'`, using
`Nat.Partrec'.part_iff₁` and `part_iff₂` from
`Mathlib.Computability.PartrecBasis`. The primitive-recursion argument
order matches the core exactly. Mathlib's vector basis internalizes the
pairing arithmetic, so no separate pairing or square-root programs are
needed here. -/

theorem prec_of_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ c : PRec, ∀ m r, c.Ev [m] r ↔ r ∈ f m := by
  obtain ⟨c, hc⟩ := prec_of_partrec_vector
    (Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr hf))
  exact ⟨c, fun m r => hc (m ::ᵥ List.Vector.nil) r⟩

theorem prec_of_partrec₂ {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ c : PRec, ∀ a b r, c.Ev [a, b] r ↔ r ∈ f (Nat.pair a b) := by
  have hp : Partrec₂ (fun a b => f (Nat.pair a b)) :=
    (Partrec.nat_iff.mpr hf).comp Primrec₂.natPair.to_comp
  obtain ⟨c, hc⟩ := prec_of_partrec_vector (Nat.Partrec'.part_iff₂.mpr hp)
  exact ⟨c, fun a b r => hc (a ::ᵥ b ::ᵥ List.Vector.nil) r⟩

/-! ## Step 3. Kleene's first algebra, from Mathlib's codes -/

/-- Application: run the `n`-th code on `m`. -/
def kleeneApp (n m r : ℕ) : Prop :=
  r ∈ (Denumerable.ofNat Nat.Partrec.Code n).eval m

/-- The universal function `(n, m) ↦ eval (ofNat n) m` is partial recursive.
In Mathlib this is `Nat.Partrec.Code.eval_part : Partrec₂ eval`, composed
with the computable `Denumerable.ofNat`. -/
theorem universal_partrec :
    Nat.Partrec fun p => (Denumerable.ofNat Nat.Partrec.Code p.unpair.1).eval p.unpair.2 := by
  exact Partrec.nat_iff.mp (Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair))

/-- **Kleene's first algebra, with exact parametrization**, for the textbook
enumeration. Mathlib's `Nat.Partrec.Code.eval_curry` is an equality of partial
functions, so the curried code computes exactly `m ↦ c [i, m]`. -/
noncomputable def kleeneFirstExact : KleeneAlgExact where
  app := kleeneApp
  univ := Classical.choose (prec_of_partrec₂ universal_partrec)
  univ_spec := by
    intro n m r
    simpa only [kleeneApp, Nat.unpair_pair] using
      (Classical.choose_spec (prec_of_partrec₂ universal_partrec) n m r).symm
  smn := by
    intro c
    obtain ⟨f, hf, hspec⟩ := prec_partrec_binary c
    obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp hf
    let s i := Encodable.encode (Nat.Partrec.Code.curry cf i)
    have hs : Primrec s := Primrec.encode.comp
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cf) Primrec.id)
    obtain ⟨cs, hcs⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hs.to_comp)
    refine ⟨Encodable.encode cs, fun i => ⟨s i, ?_, ?_⟩⟩
    · change s i ∈ (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode cs)).eval i
      rw [Denumerable.ofNat_encode, hcs]
      exact Part.mem_some _
    · intro m r
      change _ ↔ r ∈ (Denumerable.ofNat Nat.Partrec.Code (s i)).eval m
      simpa only [s, Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hcf]
        using hspec i m r

/-- **Kleene's first algebra**, for the textbook enumeration: the exact
algebra `kleeneFirstExact` with exactness forgotten. -/
noncomputable def kleeneFirst : KleeneAlg := kleeneFirstExact.toKleeneAlg

/-- Application in `kleeneFirst` is running the `n`-th Mathlib code. -/
theorem kleeneFirst_app (n m r : ℕ) :
    kleeneFirst.app n m r ↔ r ∈ (Denumerable.ofNat Nat.Partrec.Code n).eval m :=
  Iff.rfl

/-- **The tree calculus and Kleene's first algebra are isomorphic by exact
applicative morphisms.** Coding trees as numbers is an exact applicative
morphism from tree application to application of Mathlib's codes, decoding is
an exact applicative morphism back, and the two maps are mutually inverse
bijections. -/
theorem trees_iso_kleeneFirst :
    ExactMor Eval kleeneFirstExact.app code ∧ ExactMor kleeneFirstExact.app Eval uncode
    ∧ (∀ T, uncode (code T) = T) ∧ (∀ n, code (uncode n) = n) :=
  trees_iso_kleene kleeneFirstExact

/-- **Exact translation between Kleene's first algebra and the algebra of tree
codes.** One Mathlib index turns every tree code into a Mathlib index with the
same partial function, and one tree code does the converse. -/
theorem kleeneFirst_knat_translate :
    (∃ t, ∀ a, ∃ m, kleeneFirstExact.app t a m ∧ ∀ b c, KNat a b c ↔ kleeneFirstExact.app m b c)
    ∧ (∃ t, ∀ a, ∃ m, KNat t a m ∧ ∀ b c, kleeneFirstExact.app a b c ↔ KNat m b c) :=
  ⟨kleene_translate_exact knatAlgExact kleeneFirstExact,
    kleene_translate_exact kleeneFirstExact knatAlgExact⟩

/-! ## Step 4. The theorem -/

/-- **The tripos of the tree calculus is the effective tripos.** No
assumption remains. -/
theorem effective_tripos {X : Type} (φ ψ : X → ℕ → Prop) :
    EntK kleeneFirst φ ψ ↔ Ent (fun x t => φ x (code t)) (fun x t => ψ x (code t)) :=
  entK_iff_trees kleeneFirst φ ψ

end TreeCalculus.Bridge

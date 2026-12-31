/-
# The diagonal needs exactly one essential copy

`Tree.GradedLob` prices `fixD`'s unfolding in every use of the S rule, for a step
not written as a constant function: `dCopy G`, 19, or 18 when the step's result `G`
is one, most of which route the argument or compile the identity. Here the same fixed
point is compiled with the affine abstraction `Expr.lamA` of `Tree.CopyIter`,
whose closures copy their argument only where the body uses it on both sides,
and the identity is the triage identity, which copies nothing. Counted in
`Tree.EvalU`, where an S step with a uniform branch is free, one unfolding of
this fixed point `fixA f` costs exactly one copy, of volume `|ω|`: the
duplication of `ω` that the self-application `ω ω` needs.

Exactly, in both directions. Every run of `fixA f` on `x` contains a run of
`f` on the fixed point, giving `G`, and a run of `G x`, and counts at least one
copy more than they do (`fixA_copies_ge`): the step at which the body of `ω`
uses `w` on both sides has no uniform branch, since each branch returns
different trees on different arguments. And from any two such runs there is a
run of `fixA f` on `x` with exactly one copy more (`fixA_run`).

So Löb's rule holds in essential copies with shift one: if `F` preserves the
box at copy grades `k` with `k + 1 ≤ K`, the box of `fixA F` holds at `K`
(`ulob`); at grade `0` the box of a fixed point is empty (`ubox_zero`), and
runs with no counted copy are linear in their input
(`Tree.EvalU.linear_of_no_copies`): the affine fragment, where the diagonal
does not close.

* `omegaA`, `fixA`                 `ω` compiled by `lamA`, and the affine fixed point
* `omegaA_self`                    **`ω ω` builds the fixed point with one counted copy, of
                                   volume `|ω|`**
* `fixA_run`                       **an unfolding with exactly one copy more than its parts**
* `EvalU.s_inv`, `not_uniform_ap`, `xL_not_uniform`, `yL_not_uniform`   inverting an S step,
                                   and the two branches that are not uniform
* `omegaA_copies_pos`, `fixA_copies_ge`   **every run of `ω`, and every unfolding, counts at
                                   least one copy**
* `WithinU`, `UBox`, `ulob`        **Löb's rule in essential copies, with shift one**
* `ubox_zero`                      at grade zero the box of a fixed point is empty

Not proved here. `EvalU` is strict evaluation, not disp's evaluator, and it is
nondeterministic: the exactness is a lower bound for every run and an upper
bound for some run. That one copy per unfolding is necessary for every fixed
point, not only this one, is not proved: the lower bound is about this `ω`.
The box is semantic, about runs, as in `Tree.GradedLob`.
-/
import TreeCalculus.GradedLob

namespace TreeCalculus
namespace Tree
namespace GradedLob
open Expr SymM

/-! ## An affine fixed point -/

/-- The body of `ω`, compiled by the affine abstraction: it builds the fixed
point `S (S (K f) (S (K w) (K w))) I` from `w`, with the triage identity in
place of `I`. -/
def omegaBodyA (f : Tree) : Expr (Option Empty) :=
  bF (bS (bF (bS (.const (.fork .leaf f)))
    (bF (bS (bF (.const .leaf) (.var none))) (bF (.const .leaf) (.var none)))))
    (.const CopyTyped.idTr)

/-- `ω`, compiled by `Expr.lamA`. -/
def omegaA (f : Tree) : Tree := lamA ρ0 (omegaBodyA f)

/-- The fixed point around a self-application `w w`. -/
def fixWA (f w : Tree) : Tree := .fork (.stem (.fork (.stem (.fork .leaf f)) (pairW w))) CopyTyped.idTr

/-- **The affine fixed point** of `f`. -/
def fixA (f : Tree) : Tree := fixWA f (omegaA f)

theorem ecopies_omegaBodyA (f : Tree) : ecopies (omegaBodyA f) = 1 := rfl

theorem evU_bF {V : Type} {ρ : V → Tree} {a b : Expr V} {A B : Tree} {n1 c1 v1 n2 c2 v2 : Nat}
    (ha : EvU ρ a A n1 c1 v1) (hb : EvU ρ b B n2 c2 v2) :
    ∃ n, EvU ρ (bF a b) (.fork A B) n (c1 + c2) (v1 + v2) :=
  ⟨_, (EvU.app (.app (.const _) ha (EvalU.leaf _)) hb (EvalU.stem _ _)).cast rfl (by omega)
    (by omega)⟩

theorem evU_bS {V : Type} {ρ : V → Tree} {a : Expr V} {A : Tree} {n1 c1 v1 : Nat}
    (ha : EvU ρ a A n1 c1 v1) : ∃ n, EvU ρ (bS a) (.stem A) n c1 v1 :=
  ⟨_, (EvU.app (.const _) ha (EvalU.leaf _)).cast rfl (by omega) (by omega)⟩

/-- **`ω ω` builds the fixed point with exactly one counted copy, a copy of
`ω`.** -/
theorem omegaA_self (f : Tree) :
    ∃ n, EvalU (omegaA f) (omegaA f) (fixA f) n 1 (size (omegaA f)) := by
  have hw : EvU (ext ρ0 (omegaA f)) (.var none) (omegaA f) 0 0 0 := .var none
  have hc : ∀ t : Tree, EvU (ext ρ0 (omegaA f)) (.const t : Expr (Option Empty)) t 0 0 0 := fun t => .const t
  obtain ⟨_, h1⟩ := evU_bF (hc .leaf) hw
  obtain ⟨_, h2⟩ := evU_bS h1
  obtain ⟨_, h3⟩ := evU_bF h2 h1
  obtain ⟨_, h4⟩ := evU_bS (hc (.fork .leaf f))
  obtain ⟨_, h5⟩ := evU_bF h4 h3
  obtain ⟨_, h6⟩ := evU_bS h5
  obtain ⟨_, h7⟩ := evU_bF h6 (hc CopyTyped.idTr)
  have := lamA_evalU (ρ := ρ0) (e := omegaBodyA f) (v := omegaA f) h7
  rw [ecopies_omegaBodyA] at this
  exact ⟨_, this.cast rfl (by omega) (by omega)⟩

/-- **One unfolding with one counted copy.** If `f` on the fixed point gives
`G`, and `G x` gives `r`, the fixed point on `x` gives `r` with exactly one
copy more than the two runs, and volume `size (omegaA f)` more: the
duplication of `ω` that the self-application needs. Every other S step of the
unfolding has a uniform branch and is not counted. -/
theorem fixA_run {f G x r : Tree} {n1 c1 v1 n2 c2 v2 : Nat}
    (h1 : EvalU f (fixA f) G n1 c1 v1) (h2 : EvalU G x r n2 c2 v2) :
    ∃ n, EvalU (fixA f) x r n (c1 + c2 + 1) (v1 + v2 + size (omegaA f)) := by
  obtain ⟨n0, h0⟩ := omegaA_self f
  have hP : ∀ z, EvalU (pairW (omegaA f)) z (fixA f) (1 + 1 + n0 + 1) (0 + 0 + 1)
      (0 + 0 + size (omegaA f)) :=
    fun z => .sl (fun z' => .k _ z') (.k _ z) h0
  have hA : ∀ z, EvalU (.fork (.stem (.fork .leaf f)) (pairW (omegaA f))) z G
      (1 + (1 + 1 + n0 + 1) + n1 + 1) (0 + (0 + 0 + 1) + c1)
      (0 + (0 + 0 + size (omegaA f)) + v1) :=
    fun z => .sl (fun z' => .k _ z') (hP z) h1
  exact ⟨_, (EvalU.sl hA (Expr.idTr_evalU x) h2).cast rfl (by omega) (by omega)⟩

/-! ## Every unfolding counts at least one copy -/

/-- What every run of an S step contains: runs of both branches and of their
results, whose copies add up to at most the step's; and either the step is
counted, or one branch is uniform. -/
theorem EvalU.s_inv {x y z r : Tree} {n c v : Nat} (h : EvalU (.fork (.stem x) y) z r n c v) :
    ∃ xz yz n1 c1 v1 n2 c2 v2 n3 c3 v3, EvalU x z xz n1 c1 v1 ∧ EvalU y z yz n2 c2 v2 ∧
      EvalU xz yz r n3 c3 v3 ∧ c1 + c2 + c3 ≤ c ∧
      (c1 + c2 + c3 + 1 ≤ c ∨ (∀ z', EvalU x z' xz n1 c1 v1) ∨ (∀ z', EvalU y z' yz n2 c2 v2)) := by
  cases h with
  | s h1 h2 h3 => exact ⟨_, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, by omega, .inl (by omega)⟩
  | sl h1 h2 h3 => exact ⟨_, _, _, _, _, _, _, _, _, _, _, h1 z, h2, h3, by omega, .inr (.inl h1)⟩
  | sr h1 h2 h3 => exact ⟨_, _, _, _, _, _, _, _, _, _, _, h1, h2 z, h3, by omega, .inr (.inr h2)⟩

/-- A tree that gives different results on two arguments is not uniform. -/
theorem not_uniform {x a b ra rb xz : Tree} {n c v : Nat} (ha : Eval x a ra) (hb : Eval x b rb)
    (hne : ra ≠ rb) : ¬ ∀ z', EvalU x z' xz n c v := fun h =>
  hne ((ha.det (h a).eval).trans ((h b).eval.det hb))

/-- The two branches of the step at which the body of `ω` uses `w` on both
sides. -/
def xL : Tree := lamA ρ0 (.app (.const .leaf) (bS (bF (.const .leaf) (.var none))))
def yL : Tree := lamA ρ0 (bF (.const .leaf) (.var none))

/-- The same, checked by running the fuel evaluator on the two arguments. -/
theorem not_uniform_ap {x a b xz : Tree} {n c v k : Nat} (ha : (ap k x a).isSome)
    (hb : (ap k x b).isSome) (hne : ap k x a ≠ ap k x b) : ¬ ∀ z', EvalU x z' xz n c v := by
  intro h
  obtain ⟨ra, hra⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨rb, hrb⟩ := Option.isSome_iff_exists.1 hb
  apply hne
  rw [hra, hrb]
  exact congrArg some (((ap_sound _ _ _ _ hra).det (h a).eval).trans
    ((h b).eval.det (ap_sound _ _ _ _ hrb)))

theorem xL_not_uniform {xz : Tree} {n c v : Nat} : ¬ ∀ z', EvalU xL z' xz n c v :=
  not_uniform_ap (k := 20) (a := .leaf) (b := .stem .leaf) (by decide) (by decide) (by decide)

theorem yL_not_uniform {yz : Tree} {n c v : Nat} : ¬ ∀ z', EvalU yL z' yz n c v :=
  not_uniform_ap (k := 20) (a := .leaf) (b := .stem .leaf) (by decide) (by decide) (by decide)

/-- **`ω` copies its argument at least once, on any argument and in every
run**: the step at which its body uses `w` on both sides has no uniform
branch. -/
theorem omegaA_copies_pos {f z r : Tree} {n c v : Nat} (h : EvalU (omegaA f) z r n c v) :
    1 ≤ c := by
  obtain ⟨_, _, _, c1, _, _, _, _, _, _, _, h1, -, -, l1, -⟩ := EvalU.s_inv h
  obtain ⟨_, _, _, _, _, _, c2, _, _, _, _, -, h2, -, l2, -⟩ := EvalU.s_inv h1
  obtain ⟨_, _, _, _, _, _, c3, _, _, _, _, -, h3, -, l3, -⟩ := EvalU.s_inv h2
  obtain ⟨_, _, _, _, _, _, c4, _, _, _, _, -, h4, -, l4, -⟩ := EvalU.s_inv h3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hx, hy, -, l5, hc⟩ :=
    EvalU.s_inv (x := xL) (y := yL) h4
  rcases hc with hc | hc | hc
  · omega
  · exact absurd hc xL_not_uniform
  · exact absurd hc yL_not_uniform

theorem k_inv {w z r : Tree} {n c v : Nat} (h : EvalU (.fork .leaf w) z r n c v) : r = w := by
  cases h; rfl

/-- **Every run of the affine fixed point counts at least one copy per
unfolding**: it contains a run of `f` on the fixed point, giving `G`, and a
run of `G x`, and its copies exceed theirs by at least one. With `fixA_run`,
the price of an unfolding in counted copies is exactly one. -/
theorem fixA_copies_ge {f x r : Tree} {n c v : Nat} (h : EvalU (fixA f) x r n c v) :
    ∃ G n1 c1 v1 n2 c2 v2, EvalU f (fixA f) G n1 c1 v1 ∧ EvalU G x r n2 c2 v2 ∧
      c1 + c2 + 1 ≤ c := by
  obtain ⟨G, yz, _, cA, _, _, cI, _, _, c3, _, hA, hI, h3, l1, -⟩ := EvalU.s_inv h
  have eI : yz = x := (hI.eval).det (Expr.idTr_evalU x).eval
  subst eI
  obtain ⟨xz, t, _, cK, _, _, cP, _, _, c1, _, hK, hP, hf, l2, -⟩ := EvalU.s_inv hA
  have eK := k_inv hK
  subst xz
  obtain ⟨w1, w2, _, _, _, _, _, _, _, cω, _, hw1, hw2, hω, l3, -⟩ := EvalU.s_inv hP
  have e1 := k_inv hw1
  have e2 := k_inv hw2
  subst w1 w2
  obtain ⟨n0, h0⟩ := omegaA_self f
  have et : t = fixA f := hω.eval.det h0.eval
  subst et
  have := omegaA_copies_pos hω
  exact ⟨G, _, _, _, _, _, _, hf, h3, by omega⟩

/-! ## Löb's rule paid in essential copies -/

/-- `f a` gives `r` with at most `k` counted copies, routing free. -/
def WithinU (k : Nat) (f a r : Tree) : Prop := ∃ n c v, EvalU f a r n c v ∧ c ≤ k

/-- The box graded by counted copies alone. -/
def UBox (A : Tree → Prop) (B : Tree → Tree → Prop) (k : Nat) (f : Tree) : Prop :=
  ∀ a r, A a → WithinU k f a r → B a r

/-- **Graded Löb in essential copies, with shift one.** If `F` turns a tree
whose box holds at copy grade `k` into one whose box holds at grade `k`, for
`k + 1 ≤ K`, the box of `fixA F` holds at `K`. The later is one copy: the
duplication of `ω`. -/
theorem ulob {A : Tree → Prop} {B : Tree → Tree → Prop} {F : Tree} {K : Nat}
    (hF : ∀ k X, k + 1 ≤ K → UBox A B k X → ∃ G, Eval F X G ∧ UBox A B k G) :
    UBox A B K (fixA F) := by
  have key : ∀ k, k ≤ K → UBox A B k (fixA F) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk a r ha ⟨n, c, v, h, hc⟩
      obtain ⟨G, _, c1, _, _, c2, _, hG, hx, l⟩ := fixA_copies_ge h
      obtain ⟨G', hG', hbox⟩ := hF (k - 1) _ (by omega) (ih (k - 1) (by omega) (by omega))
      have e : G' = G := hG'.det hG.eval
      subst e
      exact hbox a r ha ⟨_, _, _, hx, by omega⟩
  exact key K (Nat.le_refl K)

/-- **At grade zero the box of a fixed point is empty**: no run of it counts
no copy. Runs with no counted copy are linear in their input
(`Tree.EvalU.linear_of_no_copies`); that is the affine fragment, and the
diagonal does not close in it. -/
theorem ubox_zero {A : Tree → Prop} {B : Tree → Tree → Prop} {F : Tree} :
    UBox A B 0 (fixA F) := by
  rintro a r _ ⟨n, c, v, h, hc⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, l⟩ := fixA_copies_ge h
  omega

end GradedLob
end Tree
end TreeCalculus

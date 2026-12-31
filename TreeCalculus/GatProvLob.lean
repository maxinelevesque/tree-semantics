/-
# Bounded Löb's theorem for a provability predicate with counted costs (abstract)

This is Löb's theorem for *provability*, in the resource-bounded form of
Critch ("A parametric, resource-bounded generalization of Löb's theorem, and
a robust cooperation criterion for open-source game theory", J. Symbolic
Logic 2019): a theory that proves, cheaply enough, "if `ψ` has a proof of cost
at most `k` then `ψ`" proves `ψ`, with an explicit bound on the cost. It is not
the guarded Löb rule for the later modality (`Guard`, `GuardedTripos`) nor the
graded Löb rule for the semantic box of runs (`GradedLob.glob`); those are
about a modality read by step-indexing, while here the box is a provability
predicate and the theorem is about derivations.

**The setting.** A graded provability system `GpvSys` has sentences with an
implication `imp` and a box `box k φ` that is itself a sentence (read: `φ` has
a proof of cost at most `k`), and a derivability relation `Pf n φ` (`φ` has a
proof of cost at most `n`, so `Pf` is monotone in `n`). The costs are counted:
modus ponens adds `cMP` to the costs of its premises, and every axiom instance
used below has a fixed cost. The conditions, with their costs, are:

* propositional: the axioms K and S (costs `cK`, `cS`) and modus ponens;
* bounded necessitation: `Pf n φ → n ≤ k → Pf (n + cNec) (box k φ)`;
* internal monotonicity: `a ≤ b → Pf cMono (box a φ ⇒ box b φ)`;
* internal distribution: `Pf cDist (box a (φ ⇒ ψ) ⇒ box b φ ⇒ box (a + b + gD) ψ)`;
* internal necessitation ("provability of provability"):
  `Pf cInt (box k φ ⇒ box (k + gE) (box k φ))`;
* a diagonal with a counted cost: for every grade `a` and sentence `ψ` a
  sentence `diag a ψ` with `Pf cDiag (diag a ψ ⇒ (box a (diag a ψ) ⇒ ψ))` and
  `Pf cDiag ((box a (diag a ψ) ⇒ ψ) ⇒ diag a ψ)`.

The costs of the axioms are constants and the grade functions are affine
(`a + b + gD`, `k + gE`), which is what the concrete system over trees
(`GatProvLobTree`) has, where a proof's cost counts its inferences and the
fuel of the evaluations it asks for.

**The theorem.** Write `C = 2 cDist + cDiag + cNec + 3 cK + 4 cS + cInt + cMono + 12 cMP`
(`gpvLobC`). If `Pf m (box k ψ ⇒ ψ)`, and the diagonal grade `a` satisfies
`m + C + cDiag + cMP ≤ a` (the cost of the proof of the diagonal sentence) and
`2a + cDiag + 2 gD + gE ≤ k` (the grade reached inside the box), then
`Pf (2m + 2C + cDiag + cNec + 2 cMP) ψ` (`gpvLob`). Choosing the least `a`:
if `2m + gpvLobSlack S ≤ k` then `ψ` is provable at cost `gpvLobCost S m`
(`gpvLob_simple`). The proof is the usual one (Löb's, via the diagonal
sentence `λ ↔ (□ₐ λ → ψ)`), with every cost tracked: the hypothesis is needed at
a box grade about twice the diagonal grade, because the internal argument
passes through the two distribution steps, and the diagonal grade must pay
for the whole proof of `λ`, which contains the proof of the hypothesis. This
is Critch's shape: the box grade must exceed a linear function of the cost of
the hypothesis (`gpvLob_param`, `gpvLob_eventually`: if `2 m(k) + slack ≤ k`
for all large `k`, then `ψ(k)` is provable for all large `k`).

* `GpvSys`                         **a graded provability system with counted costs**
* `gpvSyl`, `gpvSMP`               derived rules (hypothetical syllogism, S with modus ponens)
                                   with their costs
* `gpvLobC`, `gpvLobLam`, `gpvLobGrade`, `gpvLobCost`, `gpvLobSlack`   the explicit constants
* **`gpvLob`**                     **bounded Löb: `Pf m (□ₖψ ⇒ ψ) → gpvLobLam S m ≤ a →
                                   gpvLobGrade S a ≤ k → Pf (gpvLobCost S m) ψ`**
* **`gpvLob_simple`**              **`Pf m (□ₖψ ⇒ ψ) → 2m + gpvLobSlack S ≤ k →
                                   Pf (gpvLobCost S m) ψ`**
* `gpvLob_param`, `gpvLob_eventually`   the parametric form for a family `ψ k`

Not proved here. The structure is abstract: nothing in this module says that
an instance exists other than trivial ones (`GatProvLobTree` gives a sound,
consistent instance over trees). The costs are constants and the grade
functions affine; Critch's theorem allows costs that grow with the size of
the formulas and the numerals written in them (logarithmically in `k`), which
this structure does not express, and his resource is proof length in
characters, not a count of inferences. The parametric form here is only the
non-parametric theorem applied at each `k`; Critch's parametric theorem,
whose hypothesis is a single proof of `∀ k, □_{f(k)} p(k) → p(k)` in a theory
with quantifiers, is not stated, since the structure has no quantifiers.
-/

namespace TreeCalculus
namespace Gat

/-- **A graded provability system with counted costs.** `Pf n φ`: `φ` has a
proof of cost at most `n`. `box k φ` is the sentence "`φ` has a proof of cost
at most `k`". The fields are the derivability conditions of bounded Löb, each
with its cost. -/
structure GpvSys where
  /-- Sentences. -/
  Sen : Type
  /-- Implication. -/
  imp : Sen → Sen → Sen
  /-- The graded box: `box k φ` reads "`φ` has a proof of cost at most `k`". -/
  box : Nat → Sen → Sen
  /-- Derivability within a cost: `Pf n φ`. -/
  Pf : Nat → Sen → Prop
  mono : ∀ {n m : Nat} {φ : Sen}, n ≤ m → Pf n φ → Pf m φ
  /-- The cost modus ponens adds. -/
  cMP : Nat
  mp : ∀ {a b : Nat} {φ ψ : Sen}, Pf a (imp φ ψ) → Pf b φ → Pf (a + b + cMP) ψ
  cK : Nat
  axK : ∀ φ ψ : Sen, Pf cK (imp φ (imp ψ φ))
  cS : Nat
  axS : ∀ φ ψ χ : Sen, Pf cS (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  /-- Bounded necessitation: a proof of cost `n ≤ k` gives a proof of `□ₖ φ`
  of cost `n + cNec`. -/
  cNec : Nat
  nec : ∀ {n k : Nat} {φ : Sen}, Pf n φ → n ≤ k → Pf (n + cNec) (box k φ)
  /-- Internal monotonicity of the box in the grade. -/
  cMono : Nat
  boxMono : ∀ {a b : Nat} (φ : Sen), a ≤ b → Pf cMono (imp (box a φ) (box b φ))
  /-- Internal distribution: the grade of the conclusion is `a + b + gD`. -/
  gD : Nat
  cDist : Nat
  dist : ∀ (a b : Nat) (φ ψ : Sen),
    Pf cDist (imp (box a (imp φ ψ)) (imp (box b φ) (box (a + b + gD) ψ)))
  /-- Internal necessitation (provability of provability), at grade `k + gE`. -/
  gE : Nat
  cInt : Nat
  intNec : ∀ (k : Nat) (φ : Sen), Pf cInt (imp (box k φ) (box (k + gE) (box k φ)))
  /-- The diagonal sentence `diag a ψ ↔ (□ₐ (diag a ψ) → ψ)`, both directions
  provable at cost `cDiag`. -/
  diag : Nat → Sen → Sen
  cDiag : Nat
  diagFwd : ∀ (a : Nat) (ψ : Sen), Pf cDiag (imp (diag a ψ) (imp (box a (diag a ψ)) ψ))
  diagBwd : ∀ (a : Nat) (ψ : Sen), Pf cDiag (imp (imp (box a (diag a ψ)) ψ) (diag a ψ))

/-- Hypothetical syllogism, derived from K, S and modus ponens, with its cost. -/
theorem gpvSyl (S : GpvSys) {a b : Nat} {φ ψ χ : S.Sen} (h1 : S.Pf a (S.imp φ ψ))
    (h2 : S.Pf b (S.imp ψ χ)) :
    S.Pf (a + b + S.cK + S.cS + 3 * S.cMP) (S.imp φ χ) :=
  S.mono (by omega) (S.mp (S.mp (S.axS φ ψ χ) (S.mp (S.axK (S.imp ψ χ) φ) h2)) h1)

/-- From `φ ⇒ (ψ ⇒ χ)` and `φ ⇒ ψ`, `φ ⇒ χ`, with its cost. -/
theorem gpvSMP (S : GpvSys) {a b : Nat} {φ ψ χ : S.Sen} (h1 : S.Pf a (S.imp φ (S.imp ψ χ)))
    (h2 : S.Pf b (S.imp φ ψ)) :
    S.Pf (a + b + S.cS + 2 * S.cMP) (S.imp φ χ) :=
  S.mono (by omega) (S.mp (S.mp (S.axS φ ψ χ) h1) h2)

/-- The constant part of the cost of `⊢ □ₐ λ ⇒ ψ` (the rest is the cost `m` of
the hypothesis). -/
def gpvLobC (S : GpvSys) : Nat :=
  2 * S.cDist + S.cDiag + S.cNec + 3 * S.cK + 4 * S.cS + S.cInt + S.cMono + 12 * S.cMP

/-- The cost of the proof of the diagonal sentence `λ`, which the diagonal grade
must pay for. -/
def gpvLobLam (S : GpvSys) (m : Nat) : Nat := m + gpvLobC S + S.cDiag + S.cMP

/-- The box grade reached inside the argument from diagonal grade `a`; the
hypothesis must be available at a grade at least this. -/
def gpvLobGrade (S : GpvSys) (a : Nat) : Nat := 2 * a + S.cDiag + 2 * S.gD + S.gE

/-- The cost of the proof of `ψ` that bounded Löb produces. -/
def gpvLobCost (S : GpvSys) (m : Nat) : Nat :=
  2 * m + 2 * gpvLobC S + S.cDiag + S.cNec + 2 * S.cMP

/-- The slack: the hypothesis at cost `m` suffices when `2m + gpvLobSlack S ≤ k`. -/
def gpvLobSlack (S : GpvSys) : Nat := gpvLobGrade S (gpvLobLam S 0)

/-- **Bounded Löb's theorem (provability, Critch's form), with explicit costs.**
If `□ₖ ψ ⇒ ψ` has a proof of cost `m`, the diagonal grade `a` pays for the proof
of the diagonal sentence (`gpvLobLam S m ≤ a`) and the hypothesis grade `k` is
at least the grade reached inside the box (`gpvLobGrade S a ≤ k`), then `ψ` has
a proof of cost `gpvLobCost S m`. -/
theorem gpvLob (S : GpvSys) {ψ : S.Sen} {k m a : Nat}
    (hH : S.Pf m (S.imp (S.box k ψ) ψ)) (ha : gpvLobLam S m ≤ a) (hk : gpvLobGrade S a ≤ k) :
    S.Pf (gpvLobCost S m) ψ := by
  -- λ = diag a ψ; λ ⇒ (□ₐλ ⇒ ψ)
  have p1 := S.diagFwd a ψ
  -- □_{cDiag} (λ ⇒ (□ₐλ ⇒ ψ))
  have p2 := S.nec p1 (Nat.le_refl _)
  -- □ₐλ ⇒ □ⱼ (□ₐλ ⇒ ψ), j = cDiag + a + gD
  have p4 := S.mp (S.dist S.cDiag a (S.diag a ψ) (S.imp (S.box a (S.diag a ψ)) ψ)) p2
  -- □ⱼ(□ₐλ ⇒ ψ) ⇒ (□_{a+gE} □ₐλ ⇒ □_g ψ)
  have p5 := S.dist (S.cDiag + a + S.gD) (a + S.gE) (S.box a (S.diag a ψ)) ψ
  have p6 := gpvSyl S p4 p5
  -- provability of provability
  have p7 := S.intNec a (S.diag a ψ)
  -- □ₐλ ⇒ □_g ψ
  have p8 := gpvSMP S p6 p7
  have p9 := S.boxMono (a := S.cDiag + a + S.gD + (a + S.gE) + S.gD) (b := k) ψ
    (by unfold gpvLobGrade at hk; omega)
  have p11 := gpvSyl S p8 p9
  -- □ₐλ ⇒ ψ
  have p12 := gpvSyl S p11 hH
  -- λ
  have p13 := S.mp (S.diagBwd a ψ) p12
  -- □ₐλ, since the proof of λ fits in grade a
  have p14 := S.nec (k := a) p13 (by unfold gpvLobLam gpvLobC at ha; omega)
  have p15 := S.mp p12 p14
  exact S.mono (by unfold gpvLobCost gpvLobC; omega) p15

/-- **Bounded Löb with the least diagonal grade.** If `□ₖ ψ ⇒ ψ` has a proof of
cost `m` and `2m + gpvLobSlack S ≤ k`, then `ψ` has a proof of cost
`gpvLobCost S m`. -/
theorem gpvLob_simple (S : GpvSys) {ψ : S.Sen} {k m : Nat}
    (hH : S.Pf m (S.imp (S.box k ψ) ψ)) (hk : 2 * m + gpvLobSlack S ≤ k) :
    S.Pf (gpvLobCost S m) ψ :=
  gpvLob S (a := gpvLobLam S m) hH (Nat.le_refl _)
    (by simp only [gpvLobSlack, gpvLobGrade, gpvLobLam] at hk ⊢; omega)

/-- **Bounded Löb for a family** `ψ k` whose hypotheses `□ₖ ψ k ⇒ ψ k` cost
`m k`: at every `k` with `2 m(k) + gpvLobSlack S ≤ k`, `ψ k` is provable. This is
the non-parametric theorem at each `k`. -/
theorem gpvLob_param (S : GpvSys) (ψ : Nat → S.Sen) (m : Nat → Nat)
    (hH : ∀ k, S.Pf (m k) (S.imp (S.box k (ψ k)) (ψ k))) {k : Nat}
    (hk : 2 * m k + gpvLobSlack S ≤ k) : S.Pf (gpvLobCost S (m k)) (ψ k) :=
  gpvLob_simple S (hH k) hk

/-- If the cost of the hypotheses grows slowly enough (`2 m(k) + slack ≤ k` from
some `K` on), then `ψ k` is provable from `K` on (Critch's "for all sufficiently
large `k`", in this cost model). -/
theorem gpvLob_eventually (S : GpvSys) (ψ : Nat → S.Sen) (m : Nat → Nat)
    (hH : ∀ k, S.Pf (m k) (S.imp (S.box k (ψ k)) (ψ k)))
    (hm : ∃ K, ∀ k, K ≤ k → 2 * m k + gpvLobSlack S ≤ k) :
    ∃ K, ∀ k, K ≤ k → ∃ n, S.Pf n (ψ k) := by
  obtain ⟨K, hK⟩ := hm
  exact ⟨K, fun k hk => ⟨_, gpvLob_param S ψ m hH (hK k hk)⟩⟩

end Gat
end TreeCalculus

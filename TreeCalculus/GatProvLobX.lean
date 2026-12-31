/-
# Bounded Löb for provability with costs that grow with formula size and log k (abstract)

Löb's theorem for *provability* in Critch's resource-bounded form (J. Symbolic
Logic 2019), as in `GatProvLob`, but with the costs of Critch's setting: an
axiom instance costs the size of its formulas, and a box `□ₖ φ` mentions a
numeral for `k` whose size `B k` grows like `log k`. It is not the guarded
Löb rule for the later modality (`Guard`) nor the graded rule for the
semantic box of runs (`GradedLob.glob`).

**The setting.** A sized graded provability system `GpwSys` has sentences
with an implication and a box `box k φ` ("`φ` has a proof of cost at most
`k`"), derivability within a cost `Pf n φ` (monotone in `n`), a size `sz` of
sentences and a bound `B k` on the size of the numeral of `k`, monotone in
`k`. The conditions bound every cost linearly in the sizes of the formulas
involved and the numerals written in them; the `κ`s are constants:

* sizes: `sz (φ ⇒ ψ) ≤ sz φ + sz ψ + κI`, `sz (□ₖ φ) ≤ sz φ + B k + κB`;
* K and S cost the sizes of their formulas plus `κK`, `κS`; modus ponens adds `cMP`;
* necessitation: `Pf n φ → n ≤ k → Pf (n + B k + κN) (□ₖ φ)`;
* monotonicity: `⊢ □ₐ φ ⇒ □_b φ` (`a ≤ b`) at cost `sz φ + B a + B b + κM`;
* distribution: `⊢ □ₐ(φ⇒ψ) ⇒ □_b φ ⇒ □_{a+b+gD} ψ` at cost
  `2 sz φ + sz ψ + B a + B b + B (a+b+gD) + κDi`;
* provability of provability: `⊢ □ₖ φ ⇒ □_{k + gE k} □ₖ φ` at cost
  `sz φ + 2 B k + B (k + gE k) + κIn`, with a grade shift `gE k ≤ B k + κE`
  that may grow with the numeral (it does in `GatProvLobXSys`, where checking a
  proof of a box costs the size of its numeral);
* a diagonal `λ = diag a ψ` with `⊢ λ ⇒ (□ₐ λ ⇒ ψ)` and `⊢ (□ₐ λ ⇒ ψ) ⇒ λ`, both at
  cost `300 sz ψ + 300 B a + κDg`, and `sz λ ≤ 4 sz ψ + 4 B a + κL`.

The coefficients 2, 4 and 300 are fixed in the structure (they are what the
system over trees, `GatProvLobXSys`, needs, with room to spare); the constants
are free. `gpwK S` is the sum of all the constants.

**The theorem** (`gpwLob`). If `□ₖ ψ ⇒ ψ` has a proof of cost `m` and

  `2m + 1700 sz ψ + 1800 B k + 500 gpwK S ≤ k`,

then `ψ` has a proof of cost `2m + 1100 sz ψ + 1200 B k + 300 gpwK S`. The
proof is Löb's, through the diagonal sentence `λ ↔ (□ₐ λ → ψ)` at the grade
`a = m + 700 sz ψ + 730 B k + 200 gpwK S`, with every cost bounded: the grades
reached inside the box are at most `k`, so every numeral costs at most `B k`.
This is Critch's shape: the condition is that `k` exceed a linear function of
the cost of the hypothesis, of the size of `ψ` and of `log k`.

**An explicit threshold** (`gpwLob_thr`). If `B k · B k ≤ 16 k + 16` (true of
binary numerals, `GatProvLobXSys.gpwB_sq`), the condition holds as soon as

  `k ≥ 2 (2m + 1700 sz ψ + 500 gpwK S) + 64 · 1800²`,

by the arithmetic lemma `gpwLogThr` (`b² ≤ 16k + 16` and `64 Q² ≤ k` give
`2 Q b ≤ k`). **For a family** `ψ k` whose hypotheses cost `m k ≤ M + c B k`
and whose sizes are `sz (ψ k) ≤ s₀ + c' B k` (both may grow like `log k`, as
FairBot's do), `ψ k` is provable for every `k ≥ gpwThr` with an explicit
`gpwThr` (`gpwLob_eventually`).

* `GpwProp`, `gpwSyl`, `gpwSMP`, **`gpwSuf`**   the propositional part and derived rules
                                   (hypothetical syllogism, S with modus ponens, suffixing),
                                   with costs in the sizes of their formulas
* `GpwSys`, `gpwK`                **a sized graded provability system**
* **`gpwLob`**                     **`Pf m (□ₖψ ⇒ ψ) → 2m + 1700 sz ψ + 1800 B k + 500 K ≤ k →
                                   Pf (2m + 1100 sz ψ + 1200 B k + 300 K) ψ`**
* `gpwLogThr`, **`gpwLob_thr`**    the threshold `2 (2m + 1700 sz ψ + 500 K) + 64·1800²`
* **`gpwLob_eventually`**          Critch's "for all large enough `k`", for a family whose
                                   hypothesis costs and sizes grow like `B k`

Not proved here. The structure is abstract; `GatProvLobXSys` gives an instance
over trees whose costs are sizes of proofs. The coefficients are not optimal
and the threshold `64·1800²` is crude (it comes from the bound `B k² ≤ 16k+16`).
The parametric form is the non-parametric theorem applied at each `k`, as in
`GatProvLob`; Critch's theorem with a single hypothesis `⊢ ∀k, □_{f(k)} p(k) →
p(k)` needs quantifiers, which the structure does not have.
-/

namespace TreeCalculus
namespace Gat

/-- The propositional part of a sized provability system: implication, K, S
and modus ponens, with costs in the sizes of the formulas. -/
structure GpwProp where
  Sen : Type
  imp : Sen → Sen → Sen
  Pf : Nat → Sen → Prop
  mono : ∀ {n m : Nat} {φ : Sen}, n ≤ m → Pf n φ → Pf m φ
  sz : Sen → Nat
  κI : Nat
  szImp : ∀ φ ψ : Sen, sz (imp φ ψ) ≤ sz φ + sz ψ + κI
  cMP : Nat
  mp : ∀ {a b : Nat} {φ ψ : Sen}, Pf a (imp φ ψ) → Pf b φ → Pf (a + b + cMP) ψ
  κK : Nat
  axK : ∀ φ ψ : Sen, Pf (sz φ + sz ψ + κK) (imp φ (imp ψ φ))
  κS : Nat
  axS : ∀ φ ψ χ : Sen,
    Pf (sz φ + sz ψ + sz χ + κS) (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))

/-- Hypothetical syllogism, with its cost. -/
theorem gpwSyl (S : GpwProp) {a b : Nat} {φ ψ χ : S.Sen} (h1 : S.Pf a (S.imp φ ψ))
    (h2 : S.Pf b (S.imp ψ χ)) :
    S.Pf (a + b + 2 * S.sz φ + 2 * S.sz ψ + 2 * S.sz χ + S.κI + S.κK + S.κS + 3 * S.cMP)
      (S.imp φ χ) := by
  have e := S.szImp ψ χ
  exact S.mono (by omega)
    (S.mp (S.mp (S.axS φ ψ χ) (S.mp (S.axK (S.imp ψ χ) φ) h2)) h1)

/-- From `φ ⇒ (ψ ⇒ χ)` and `φ ⇒ ψ`, `φ ⇒ χ`, with its cost. -/
theorem gpwSMP (S : GpwProp) {a b : Nat} {φ ψ χ : S.Sen} (h1 : S.Pf a (S.imp φ (S.imp ψ χ)))
    (h2 : S.Pf b (S.imp φ ψ)) :
    S.Pf (a + b + S.sz φ + S.sz ψ + S.sz χ + S.κS + 2 * S.cMP) (S.imp φ χ) :=
  S.mono (by omega) (S.mp (S.mp (S.axS φ ψ χ) h1) h2)

/-- **Suffixing**, derived from K, S and modus ponens: from `X ⇒ Y`,
`(Y ⇒ Z) ⇒ (X ⇒ Z)`, with its cost. -/
theorem gpwSuf (S : GpwProp) {a : Nat} {X Y : S.Sen} (Z : S.Sen) (h : S.Pf a (S.imp X Y)) :
    S.Pf (a + 13 * S.sz X + 13 * S.sz Y + 13 * S.sz Z
        + 30 * (S.κI + S.κK + S.κS + S.cMP))
      (S.imp (S.imp Y Z) (S.imp X Z)) := by
  have eW := S.szImp Y Z
  have eXW := S.szImp X (S.imp Y Z)
  have eXY := S.szImp X Y
  have eXZ := S.szImp X Z
  have eC := S.szImp (S.imp X Y) (S.imp X Z)
  -- W ⇒ (X ⇒ W)
  have a1 := S.axK (S.imp Y Z) X
  -- (X ⇒ (Y ⇒ Z)) ⇒ ((X ⇒ Y) ⇒ (X ⇒ Z))
  have b1 := S.axS X Y Z
  have c1 := gpwSyl S a1 b1
  -- W ⇒ (X ⇒ Y)
  have d1 := S.mp (S.axK (S.imp X Y) (S.imp Y Z)) h
  have e1 := gpwSMP S c1 d1
  exact S.mono (by omega) e1

/-- **A sized graded provability system**: the conditions of bounded Löb with
costs linear in the sizes of the formulas and the sizes `B k` of numerals. -/
structure GpwSys extends GpwProp where
  /-- The graded box: `box k φ` reads "`φ` has a proof of cost at most `k`". -/
  box : Nat → Sen → Sen
  /-- A bound on the size of the numeral of `k`. -/
  B : Nat → Nat
  B_mono : ∀ {a b : Nat}, a ≤ b → B a ≤ B b
  κB : Nat
  szBox : ∀ (k : Nat) (φ : Sen), sz (box k φ) ≤ sz φ + B k + κB
  κN : Nat
  nec : ∀ {n k : Nat} {φ : Sen}, Pf n φ → n ≤ k → Pf (n + B k + κN) (box k φ)
  κM : Nat
  boxMono : ∀ {a b : Nat} (φ : Sen), a ≤ b →
    Pf (sz φ + B a + B b + κM) (imp (box a φ) (box b φ))
  gD : Nat
  κDi : Nat
  dist : ∀ (a b : Nat) (φ ψ : Sen),
    Pf (2 * sz φ + sz ψ + B a + B b + B (a + b + gD) + κDi)
      (imp (box a (imp φ ψ)) (imp (box b φ) (box (a + b + gD) ψ)))
  gE : Nat → Nat
  κE : Nat
  gE_le : ∀ k : Nat, gE k ≤ B k + κE
  κIn : Nat
  intNec : ∀ (k : Nat) (φ : Sen),
    Pf (sz φ + 2 * B k + B (k + gE k) + κIn) (imp (box k φ) (box (k + gE k) (box k φ)))
  diag : Nat → Sen → Sen
  κL : Nat
  szDiag : ∀ (a : Nat) (ψ : Sen), sz (diag a ψ) ≤ 4 * sz ψ + 4 * B a + κL
  κDg : Nat
  diagFwd : ∀ (a : Nat) (ψ : Sen),
    Pf (300 * sz ψ + 300 * B a + κDg) (imp (diag a ψ) (imp (box a (diag a ψ)) ψ))
  diagBwd : ∀ (a : Nat) (ψ : Sen),
    Pf (300 * sz ψ + 300 * B a + κDg) (imp (imp (box a (diag a ψ)) ψ) (diag a ψ))

/-- The sum of all the constants of the system. -/
def gpwK (S : GpwSys) : Nat :=
  S.κI + S.κB + S.κL + S.κK + S.κS + S.κN + S.κM + S.κDi + S.κIn + S.κE + S.κDg + S.cMP + S.gD

/-- **Bounded Löb's theorem for provability, with costs in formula size and
numeral size (Critch's setting).** If `□ₖ ψ ⇒ ψ` has a proof of cost `m` and
`2m + 1700 sz ψ + 1800 B k + 500 K ≤ k`, then `ψ` has a proof of cost
`2m + 1100 sz ψ + 1200 B k + 300 K`, where `K = gpwK S`. -/
theorem gpwLob (S : GpwSys) {ψ : S.Sen} {k m : Nat}
    (hH : S.Pf m (S.imp (S.box k ψ) ψ))
    (hk : 2 * m + 1700 * S.sz ψ + 1800 * S.B k + 500 * gpwK S ≤ k) :
    S.Pf (2 * m + 1100 * S.sz ψ + 1200 * S.B k + 300 * gpwK S) ψ := by
  obtain ⟨s, hs⟩ : ∃ s, s = S.sz ψ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = S.B k := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = gpwK S := ⟨_, rfl⟩
  have hK' : K = S.κI + S.κB + S.κL + S.κK + S.κS + S.κN + S.κM + S.κDi + S.κIn + S.κE
      + S.κDg + S.cMP + S.gD := hK
  rw [← hs, ← hb, ← hK] at hk ⊢
  have cI : S.κI ≤ K := by omega
  have cB : S.κB ≤ K := by omega
  have cL : S.κL ≤ K := by omega
  have cK : S.κK ≤ K := by omega
  have cS : S.κS ≤ K := by omega
  have cN : S.κN ≤ K := by omega
  have cM : S.κM ≤ K := by omega
  have cDi : S.κDi ≤ K := by omega
  have cIn : S.κIn ≤ K := by omega
  have cE : S.κE ≤ K := by omega
  have cDg : S.κDg ≤ K := by omega
  have cMP : S.cMP ≤ K := by omega
  have cgD : S.gD ≤ K := by omega
  clear hK'
  -- the diagonal grade
  obtain ⟨a, ha⟩ : ∃ a, a = m + 700 * s + 730 * b + 200 * K := ⟨_, rfl⟩
  have hak : a ≤ k := by omega
  have hBa : S.B a ≤ b := by rw [hb]; exact S.B_mono hak
  -- sizes
  have sl : S.sz (S.diag a ψ) ≤ 4 * s + 4 * b + K := by have := S.szDiag a ψ; omega
  have sB : S.sz (S.box a (S.diag a ψ)) ≤ 4 * s + 5 * b + 2 * K := by
    have := S.szBox a (S.diag a ψ); omega
  have s1 : S.sz (S.imp (S.box a (S.diag a ψ)) ψ) ≤ 5 * s + 5 * b + 3 * K := by
    have := S.szImp (S.box a (S.diag a ψ)) ψ; omega
  -- λ ⇒ (□ₐλ ⇒ ψ), at cost d
  have p1 := S.diagFwd a ψ
  obtain ⟨d, hd⟩ : ∃ d, d = 300 * S.sz ψ + 300 * S.B a + S.κDg := ⟨_, rfl⟩
  rw [← hd] at p1
  have hdk : d ≤ k := by omega
  have hBd : S.B d ≤ b := by rw [hb]; exact S.B_mono hdk
  have hjk : d + a + S.gD ≤ k := by omega
  have hBj : S.B (d + a + S.gD) ≤ b := by rw [hb]; exact S.B_mono hjk
  have hgE := S.gE_le a
  have hek : a + S.gE a ≤ k := by omega
  have hBe : S.B (a + S.gE a) ≤ b := by rw [hb]; exact S.B_mono hek
  have hgk : d + a + S.gD + (a + S.gE a) + S.gD ≤ k := by omega
  have hBg : S.B (d + a + S.gD + (a + S.gE a) + S.gD) ≤ b := by rw [hb]; exact S.B_mono hgk
  have s2 : S.sz (S.box (d + a + S.gD) (S.imp (S.box a (S.diag a ψ)) ψ)) ≤ 5 * s + 6 * b + 4 * K := by
    have := S.szBox (d + a + S.gD) (S.imp (S.box a (S.diag a ψ)) ψ); omega
  have s3 : S.sz (S.box (a + S.gE a) (S.box a (S.diag a ψ))) ≤ 4 * s + 6 * b + 3 * K := by
    have := S.szBox (a + S.gE a) (S.box a (S.diag a ψ)); omega
  have s4 : S.sz (S.box (d + a + S.gD + (a + S.gE a) + S.gD) ψ) ≤ s + b + K := by
    have := S.szBox (d + a + S.gD + (a + S.gE a) + S.gD) ψ; omega
  have s5 : S.sz (S.imp (S.box (a + S.gE a) (S.box a (S.diag a ψ)))
      (S.box (d + a + S.gD + (a + S.gE a) + S.gD) ψ)) ≤ 5 * s + 7 * b + 5 * K := by
    have := S.szImp (S.box (a + S.gE a) (S.box a (S.diag a ψ)))
      (S.box (d + a + S.gD + (a + S.gE a) + S.gD) ψ); omega
  have s6 : S.sz (S.box k ψ) ≤ s + b + K := by have := S.szBox k ψ; omega
  -- □_d (λ ⇒ (□ₐλ ⇒ ψ))
  have p2 := S.mono (m := 300 * s + 301 * b + 2 * K) (by omega) (S.nec p1 (Nat.le_refl d))
  -- □ₐλ ⇒ □_j (□ₐλ ⇒ ψ), j = d + a + gD
  have p3 := S.mono (m := 13 * s + 16 * b + 6 * K) (by omega)
    (S.dist d a (S.diag a ψ) (S.imp (S.box a (S.diag a ψ)) ψ))
  have p4 := S.mono (m := 313 * s + 317 * b + 9 * K) (by omega) (S.mp p3 p2)
  -- □_j (□ₐλ ⇒ ψ) ⇒ (□_e □ₐλ ⇒ □_g ψ)
  have p5 := S.mono (m := 9 * s + 13 * b + 5 * K) (by omega)
    (S.dist (d + a + S.gD) (a + S.gE a) (S.box a (S.diag a ψ)) ψ)
  have p6 := S.mono (m := 350 * s + 366 * b + 42 * K) (by omega) (gpwSyl S.toGpwProp p4 p5)
  -- provability of provability
  have p7 := S.mono (m := 4 * s + 7 * b + 2 * K) (by omega) (S.intNec a (S.diag a ψ))
  have p8 := S.mono (m := 363 * s + 385 * b + 53 * K) (by omega) (gpwSMP S.toGpwProp p6 p7)
  have p9 := S.mono (m := s + 2 * b + K) (by omega)
    (S.boxMono (a := d + a + S.gD + (a + S.gE a) + S.gD) (b := k) ψ hgk)
  have p11 := S.mono (m := 376 * s + 401 * b + 68 * K) (by omega) (gpwSyl S.toGpwProp p8 p9)
  -- □ₐλ ⇒ ψ
  have p12 := S.mono (m := m + 388 * s + 413 * b + 80 * K) (by omega) (gpwSyl S.toGpwProp p11 hH)
  -- λ
  have p13 := S.mono (m := m + 688 * s + 713 * b + 82 * K) (by omega)
    (S.mp (S.diagBwd a ψ) p12)
  -- □ₐλ, since the proof of λ fits in grade a
  have p14 := S.nec (k := a) p13 (by omega)
  have p15 := S.mp p12 p14
  exact S.mono (by omega) p15

/-- `b² ≤ 16k + 16` and `64 Q² ≤ k` give `2 Q b ≤ k`: a numeral bound growing
like `log k` is eventually below any linear fraction of `k`. -/
theorem gpwLogThr {b k Q : Nat} (hb : b * b ≤ 16 * k + 16) (hk : 64 * Q * Q ≤ k) :
    2 * Q * b ≤ k := by
  apply Nat.le_of_not_lt
  intro h1
  have h2 : b ≤ 32 * Q := by
    apply Nat.le_of_not_lt
    intro h3
    have h4 : 32 * Q + 1 ≤ b := h3
    have h5 : (32 * Q + 1) * b ≤ b * b := Nat.mul_le_mul_right b h4
    have h6 : (32 * Q + 1) * b = 16 * (2 * Q * b) + b := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] <;> omega
    omega
  have h7 : 2 * Q * b ≤ 2 * Q * (32 * Q) := Nat.mul_le_mul_left _ h2
  have h8 : 2 * Q * (32 * Q) = 64 * Q * Q := by
    rw [Nat.mul_assoc 2 Q, Nat.mul_left_comm Q 32 Q, Nat.mul_assoc 64 Q Q]; omega
  omega

/-- **Bounded Löb with an explicit threshold.** If numerals satisfy
`B k² ≤ 16k + 16`, then from a proof of `□ₖ ψ ⇒ ψ` of cost `m`, `ψ` is provable
(at cost `2m + 1100 sz ψ + 1200 B k + 300 K`) for every
`k ≥ 2 (2m + 1700 sz ψ + 500 K) + 64 · 1800 · 1800`. -/
theorem gpwLob_thr (S : GpwSys) (hB : ∀ k, S.B k * S.B k ≤ 16 * k + 16) {ψ : S.Sen} {k m : Nat}
    (hH : S.Pf m (S.imp (S.box k ψ) ψ))
    (hk : 2 * (2 * m + 1700 * S.sz ψ + 500 * gpwK S) + 64 * 1800 * 1800 ≤ k) :
    S.Pf (2 * m + 1100 * S.sz ψ + 1200 * S.B k + 300 * gpwK S) ψ := by
  have h := gpwLogThr (Q := 1800) (hB k) (by omega)
  exact gpwLob S hH (by omega)

/-- The coefficient of `B k` in the condition of `gpwLob`, for a family whose
hypothesis costs grow like `c B k` and whose sizes grow like `c' B k`. -/
def gpwQc (c c' : Nat) : Nat := 2 * c + 1700 * c' + 1800

/-- The threshold for a family whose hypothesis costs are at most `M + c B k`
and whose sizes are at most `s₀ + c' B k`. -/
def gpwThr (S : GpwSys) (M c s₀ c' : Nat) : Nat :=
  2 * (2 * M + 1700 * s₀ + 500 * gpwK S) + 64 * gpwQc c c' * gpwQc c c'

/-- **Bounded Löb for a family, for all large enough `k` (Critch's form, with
the non-parametric theorem at each `k`).** If `□ₖ ψ k ⇒ ψ k` has a proof of
cost `m k ≤ M + c B k` and `sz (ψ k) ≤ s₀ + c' B k`, then `ψ k` is provable
for every `k ≥ gpwThr S M c s₀ c'`. -/
theorem gpwLob_eventually (S : GpwSys) (hB : ∀ k, S.B k * S.B k ≤ 16 * k + 16)
    (ψ : Nat → S.Sen) (m : Nat → Nat) (M c s₀ c' : Nat)
    (hH : ∀ k, S.Pf (m k) (S.imp (S.box k (ψ k)) (ψ k)))
    (hm : ∀ k, m k ≤ M + c * S.B k) (hs : ∀ k, S.sz (ψ k) ≤ s₀ + c' * S.B k) :
    ∀ k, gpwThr S M c s₀ c' ≤ k → ∃ n, S.Pf n (ψ k) := by
  intro k hk
  have h := gpwLogThr (Q := gpwQc c c') (hB k) (by unfold gpwThr at hk; omega)
  have e : 2 * gpwQc c c' * S.B k
      = 4 * (c * S.B k) + 3400 * (c' * S.B k) + 3600 * S.B k := by
    unfold gpwQc
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] <;> omega
  have h1 := hm k
  have h2 := hs k
  exact ⟨_, gpwLob S (hH k) (by unfold gpwThr at hk; omega)⟩

end Gat
end TreeCalculus

/-
# Which partial combinatory algebras are Kleene's first algebra

A criterion for a PCA (`Pk1Pca`, `PcaK1`) to be applicatively equivalent to
Kleene's first algebra `K1` (`pk1K1`, numbers with `Tree.KNat`), in Longley's
sense (`Pk1Equiv`).

**An internal Gödel numbering** of `P` (`Pk1Godel P`) consists of
* a numeral system: an applicative morphism `ν : K1 → P` (each number `n` has
  a nonempty set of numerals `ν n` in `P`, and `P` computes every partial
  recursive function on numerals);
* a coding `code : P.A → ℕ` along which application is partial recursive: one
  `PRec` program `appP` with `appP [code a, code a'] = code (a a')` whenever
  `a a'` is defined;
* `quote ∈ P` with `quote a ∈ ν (code a)`: `P` computes, from any element, a
  numeral of its code;
* `unquote ∈ P` with `unquote x = a` for every `x ∈ ν (code a)`.

**The criterion** (`pk1_equiv_iff`). A PCA with two distinct elements is
applicatively equivalent to `K1` if and only if it has an internal Gödel
numbering. From an equivalence one gets a single-valued coding by normalizing
codes through the equivalence (`pk1_godel_of_equiv`). Conversely
(`pk1_equiv_of_godel`), `code` and `ν` are the two morphisms; quote and
unquote are the two comparisons on the side of `P`; the two comparisons on
the side of `K1` come for free: numerals of different numbers are disjoint
(two distinct elements and one partial recursive function separate them), so
the codes of chosen numerals `f n` form an injective total recursive function,
and the number of a numeral `x` is recovered from `code x` by computing, with
`appP`, the code of `unquote (ν-application of f to x)`, which is `f n`, and
inverting `f` by search.

**Consequences.** Every PCA equivalent to `K1` is nontrivial and decidable
(`pk1_nontrivial_of_equiv`, `pk1_decidable_of_godel`, `pk1_decidable_of_equiv`).
Since no total nontrivial PCA is decidable (`pk1_total_not_decidable`), **no
total PCA is equivalent to `K1`** (`pk1_total_not_equiv`); in particular
closed tree-calculus terms modulo convertibility are not
(`pk1Conv_not_equiv`), for the same reason as λ-terms modulo β (Longley): the
hypothesis that fails is quote/unquote, that is, internal access to codes.

**Instances.** Trees have an internal Gödel numbering, with tree numerals,
`Tree.code`, `Tree.evalP`, and the quote and unquote trees of `Effective`
(`pk1TreeGodel`), hence `pk1Tree_equiv : Pk1Equiv pk1Tree pk1K1` and trees are
decidable; `K1` has one (`pk1K1_godel`). The one-point PCA has one but is not
equivalent to `K1` (`pk1One_godel`, `pk1One_not_equiv`), so the nontriviality
hypothesis cannot be dropped.

* `Pk1Godel`                         internal Gödel numbering
* **`pk1_equiv_iff`**: `(∃ a b : P.A, a ≠ b) → (Pk1Equiv P pk1K1 ↔ Nonempty (Pk1Godel P))`
* `pk1_godel_of_equiv`, `pk1_equiv_of_godel`, `pk1_nontrivial_of_equiv`
* **`pk1_decidable_of_godel`**: `Pk1Godel P → Pk1Decidable P`; `pk1_decidable_of_equiv`
* **`pk1_total_not_equiv`**: `(∀ a b, ∃ r, P.app a b r) → ¬ Pk1Equiv P pk1K1`
* **`pk1Conv_not_equiv`**: `¬ Pk1Equiv pk1Conv pk1K1`
* `pk1TreeNu`, **`pk1TreeGodel`**, **`pk1Tree_equiv`**, `pk1Tree_decidable`, `pk1K1_godel`
* `pk1One_godel`, `pk1One_not_equiv`

Not proved here. Whether the conditions are independent is argued only in
prose: `K1` relativized to a noncomputable oracle has numerals, quote and
unquote but no partial recursive `appP`, and is not equivalent to `K1`
(Longley, Prop 3.1.6; not formalized); total PCAs such as
`pk1Conv` have a coding with computable application if codes may be
multi-valued (Gödel numbers of terms) but no quote. The numeral system `ν` is
part of the data in this module. The later `PcaCanonical*` development
formalizes Longley's Curry numerals and decidable-morphism initiality;
`pcn14Godel_canonical` and `pcn14_equiv_iff` give the corresponding canonical
numeral criterion. Composition of morphisms and transitivity are now formalized in
`PcaK1More`; its Mathlib bridge also makes every `KleeneAlg` a PCA equivalent
to `K1`. λ-terms modulo β are not in the library; `pk1Conv` stands for
them.

Prior work. The ingredients are Longley's (thesis, Edinburgh 1994): `K1` is
initial among PCAs with decidable applicative morphisms (Prop 2.4.18), both
halves of an equivalence are decidable and discrete (Thm 2.5.3), decidable
equality is invariant under equivalence and nontrivial total algebras never
have it
(Thm 3.1.8, Cor 3.1.9), and `K1^A ≃ K1^B` exactly when `A` and `B` have the
same Turing degree (Prop 3.1.6). A criterion of the form stated here is not
stated there (as far as a literature check found; Longley–Normann 2015 was not
read) but follows from those results in a few lines; the criterion is best
read as a corollary of Longley's theory, phrased intrinsically ("a PCA is
`K1` when its application is computable on codes and it quotes and unquotes
its own codes") and checked here without appeal to them.
-/
import TreeCalculus.PcaK1

namespace TreeCalculus

/-- **An internal Gödel numbering** of a PCA: numerals (an applicative
morphism from `K1`), a coding along which application is partial recursive,
and elements that quote an element to a numeral of its code and unquote such
numerals. -/
structure Pk1Godel (P : Pk1Pca) where
  nu : Pk1Mor pk1K1 P
  code : P.A → Nat
  appP : PRec
  appP_spec : ∀ a a' b, P.app a a' b → appP.Ev [code a, code a'] (code b)
  quote : P.A
  quote_spec : ∀ a, ∃ x, P.app quote a x ∧ nu.rel (code a) x
  unquote : P.A
  unquote_spec : ∀ a x, nu.rel (code a) x → P.app unquote x a

/-! ## From an equivalence to a Gödel numbering -/

/-- **A PCA equivalent to `K1` has two distinct elements.** -/
theorem pk1_nontrivial_of_equiv {P : Pk1Pca} (h : Pk1Equiv P pk1K1) :
    ∃ a b : P.A, a ≠ b := by
  obtain ⟨γ, δ, -, -, -, ⟨h', hh'⟩⟩ := h
  obtain ⟨x0, h0⟩ := δ.total (0 : Nat)
  obtain ⟨x1, h1⟩ := δ.total (1 : Nat)
  refine ⟨x0, x1, fun e => ?_⟩
  rw [← e] at h1
  obtain ⟨m, hm⟩ := γ.total x0
  obtain ⟨n0, e0, f0⟩ := hh' (0 : Nat) m ⟨x0, h0, hm⟩
  obtain ⟨n1, e1, f1⟩ := hh' (1 : Nat) m ⟨x0, h1, hm⟩
  have e01 : n0 = n1 := Tree.KNat.det e0 e1
  exact Nat.zero_ne_one (f0.trans (e01.trans f1.symm))

/-- **Necessity.** A PCA equivalent to `K1` has an internal Gödel numbering:
the numerals are the morphism from `K1`; the code of `a` is the number whose
numeral the comparison `id ≤ δγ` computes from `a`, and it is unique because
the comparison `γδ ≤ id` recovers it. -/
theorem pk1_godel_of_equiv {P : Pk1Pca} (h : Pk1Equiv P pk1K1) : Nonempty (Pk1Godel P) := by
  obtain ⟨γ, δ, ⟨t, ht⟩, ⟨t', ht'⟩, -, ⟨h', hh'⟩⟩ := h
  have hq : ∀ a, ∃ p : P.A × Nat, P.app t a p.1 ∧ γ.rel a p.2 ∧ δ.rel p.2 p.1 := by
    intro a
    obtain ⟨x, hx, n, h1, h2⟩ := ht a a rfl
    exact ⟨(x, n), hx, h1, h2⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice hq
  let qx : P.A → P.A := fun a => (F a).1
  let qn : P.A → Nat := fun a => (F a).2
  have hqx : ∀ a, P.app t a (qx a) := fun a => (hF a).1
  have hγ : ∀ a, γ.rel a (qn a) := fun a => (hF a).2.1
  have hδ : ∀ a, δ.rel (qn a) (qx a) := fun a => (hF a).2.2
  obtain ⟨r, hr⟩ := γ.realized
  obtain ⟨ct, hct⟩ := γ.total t
  have norm : ∀ b m, γ.rel b m →
      ∃ w1 w2, Tree.KNat r ct w1 ∧ Tree.KNat w1 m w2 ∧ Tree.KNat h' w2 (qn b) := by
    intro b m hm
    obtain ⟨w1, w2, h1, h2, h3⟩ := hr t b (qx b) ct m (hqx b) hct hm
    obtain ⟨n', hn', e⟩ := hh' (qn b) w2 ⟨qx b, hδ b, h3⟩
    refine ⟨w1, w2, h1, h2, ?_⟩
    rw [e]
    exact hn'
  let eP : PRec := PRec.c2 Tree.evalP (Tree.constP h')
    (PRec.c2 Tree.evalP (PRec.c2 Tree.evalP (Tree.constP r) (Tree.constP ct))
      (PRec.c2 Tree.evalP (PRec.c2 Tree.evalP (Tree.constP r) (.proj 0)) (.proj 1)))
  have heP : ∀ a a' b, P.app a a' b → eP.Ev [qn a, qn a'] (qn b) := by
    intro a a' b hab
    obtain ⟨rb, m, h1, h2, hm⟩ := hr a a' b (qn a) (qn a') hab (hγ a) (hγ a')
    obtain ⟨w1, w2, k1, k2, k3⟩ := norm b m hm
    exact PRec.c2_ev (Tree.constP_ev _ _)
      (PRec.c2_ev (PRec.c2_ev (Tree.constP_ev _ _) (Tree.constP_ev _ _) k1)
        (PRec.c2_ev (PRec.c2_ev (Tree.constP_ev _ _) (PRec.proj0 _ _) h1) (PRec.proj1 _ _ _) h2)
        k2) k3
  refine ⟨{
    nu := δ
    code := qn
    appP := eP
    appP_spec := heP
    quote := t
    quote_spec := fun a => ⟨qx a, hqx a, hδ a⟩
    unquote := t'
    unquote_spec := fun a x hx => ?_ }⟩
  obtain ⟨b', hb', e⟩ := ht' a x ⟨qn a, hγ a, hx⟩
  rw [e]
  exact hb'

/-! ## From a Gödel numbering to an equivalence -/

/-- The coding of a Gödel numbering is injective. -/
theorem Pk1Godel.code_inj {P : Pk1Pca} (G : Pk1Godel P) (a a' : P.A)
    (e : G.code a = G.code a') : a = a' := by
  obtain ⟨x, -, hx⟩ := G.quote_spec a
  have h1 := G.unquote_spec a x hx
  rw [e] at hx
  exact P.det h1 (G.unquote_spec a' x hx)

/-- **Sufficiency.** A PCA with two distinct elements and an internal Gödel
numbering is applicatively equivalent to `K1`. -/
theorem pk1_equiv_of_godel {P : Pk1Pca} (G : Pk1Godel P) (hnt : ∃ a b : P.A, a ≠ b) :
    Pk1Equiv P pk1K1 := by
  obtain ⟨ρ, hρ⟩ := G.nu.realized
  -- numerals of different numbers are disjoint
  have hdisj : ∀ (n n' : Nat) x, G.nu.rel n x → G.nu.rel n' x → n = n' := by
    intro n n' x h1 h2
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨a0, a1, h01⟩ := hnt
    let W : PRec := PRec.c3 PRec.ifzP (PRec.c2 PRec.distP (.proj 0) (Tree.constP n))
      (Tree.constP (G.code a0)) (Tree.constP (G.code a1))
    have hW : ∀ m, W.Ev [m] (if (m - n) + (n - m) = 0 then G.code a0 else G.code a1) :=
      fun m => PRec.c3_ev (PRec.c2_ev (PRec.proj0 _ _) (Tree.constP_ev _ _) (PRec.distP_ev _ _))
        (Tree.constP_ev _ _) (Tree.constP_ev _ _) (PRec.ifzP_ev _ _ _)
    obtain ⟨w, hw⟩ := Tree.knat_universal W
    have hw0 : Tree.KNat w n (G.code a0) := hw _ _ (by simpa using hW n)
    have hw1 : Tree.KNat w n' (G.code a1) := by
      have h := hW n'
      have hc : ¬ ((n' - n) + (n - n') = 0) := by omega
      simp only [hc, ↓reduceIte] at h
      exact hw _ _ h
    obtain ⟨xw, hxw⟩ := G.nu.total w
    obtain ⟨y, y', hy, hy', hν⟩ := hρ w n (G.code a0) xw x hw0 hxw h1
    obtain ⟨z, z', hz, hz', hν'⟩ := hρ w n' (G.code a1) xw x hw1 hxw h2
    rw [P.det hy hz] at hy'
    rw [P.det hy' hz'] at hν
    exact h01 (P.det (G.unquote_spec a0 z' hν) (G.unquote_spec a1 z' hν'))
  -- the coding is a morphism
  obtain ⟨n0, hn0⟩ := Tree.knat_smn G.appP
  let γ : Pk1Mor P pk1K1 :=
    { rel := fun a (n : Nat) => n = G.code a
      total := fun a => ⟨G.code a, rfl⟩
      realized := ⟨n0, by
        rintro a a' c _ _ hc rfl rfl
        obtain ⟨k, hk, hk'⟩ := hn0 (G.code a)
        exact ⟨k, G.code c, hk, hk' _ _ (G.appP_spec a a' c hc), rfl⟩⟩ }
  have c1 : Pk1Le P (fun a a' => a = a') (pk1Comp γ.rel G.nu.rel) := by
    refine ⟨G.quote, fun a b hab => ?_⟩
    obtain ⟨x, hx, hν⟩ := G.quote_spec b
    refine ⟨x, hx, G.code b, ?_, hν⟩
    show G.code b = G.code a
    rw [hab]
  have c2 : Pk1Le P (pk1Comp γ.rel G.nu.rel) (fun a a' => a = a') := by
    refine ⟨G.unquote, fun a x hax => ?_⟩
    obtain ⟨n, hn, hν⟩ := hax
    have hn' : n = G.code a := hn
    rw [hn'] at hν
    exact ⟨a, G.unquote_spec a x hν, rfl⟩
  -- the codes of chosen numerals: a total recursive function
  obtain ⟨sI, hsI⟩ := Tree.knat_universal PRec.succ
  have hsucc : ∀ n : Nat, Tree.KNat sI n (n + 1) := fun n => hsI _ _ (PRec.Ev.succ n [])
  obtain ⟨x0, hx0⟩ := G.nu.total (0 : Nat)
  obtain ⟨xs, hxs⟩ := G.nu.total sI
  obtain ⟨y1, -, hy1, -, -⟩ := hρ sI (0 : Nat) (1 : Nat) xs x0 (hsucc 0) hxs hx0
  let f : PRec := PRec.prec (Tree.constP (G.code x0))
    (PRec.c2 G.appP (Tree.constP (G.code y1)) (.proj 1))
  have hf : ∀ n : Nat, ∃ x, G.nu.rel n x ∧ f.Ev [n] (G.code x) := by
    intro n
    induction n with
    | zero => exact ⟨x0, hx0, PRec.Ev.precZero (Tree.constP_ev _ _)⟩
    | succ n ih =>
      obtain ⟨x, hx, hfx⟩ := ih
      obtain ⟨y, y', hy, hy', hν⟩ := hρ sI n (n + 1) xs x (hsucc n) hxs hx
      rw [P.det hy hy1] at hy'
      exact ⟨y', hν, PRec.Ev.precSucc hfx
        (PRec.c2_ev (Tree.constP_ev _ _) (PRec.proj1 _ _ _) (G.appP_spec _ _ _ hy'))⟩
  obtain ⟨z, hz⟩ := Tree.knat_universal f
  have c3 : Pk1Le pk1K1 (fun b b' => b = b') (pk1Comp G.nu.rel γ.rel) := by
    refine ⟨z, fun n b hnb => ?_⟩
    obtain ⟨x, hx, hfx⟩ := hf b
    refine ⟨G.code x, hz _ _ hfx, x, ?_, rfl⟩
    rw [hnb]
    exact hx
  -- recovering the number of a numeral from its code
  obtain ⟨xf, hxf⟩ := Classical.axiomOfChoice hf
  have hxfν : ∀ n : Nat, G.nu.rel n (xf n) := fun n => (hxf n).1
  have hxff : ∀ n : Nat, f.Ev [n] (G.code (xf n)) := fun n => (hxf n).2
  have hfinj : ∀ n n' : Nat, G.code (xf n) = G.code (xf n') → n = n' := by
    intro n n' e
    have h2 := hxfν n'
    rw [← G.code_inj _ _ e] at h2
    exact hdisj n n' (xf n) (hxfν n) h2
  obtain ⟨xz, hxz⟩ := G.nu.total z
  obtain ⟨y2, -, hy2, -, -⟩ :=
    hρ z (0 : Nat) (G.code (xf 0)) xz (xf 0) (hz _ _ (hxff 0)) hxz (hxfν 0)
  let H : PRec := PRec.c2 G.appP (Tree.constP (G.code G.unquote))
    (PRec.c2 G.appP (Tree.constP (G.code y2)) (.proj 0))
  let Fm : PRec := PRec.c2 PRec.distP (PRec.c1 f (.proj 0)) (PRec.c1 H (.proj 1))
  have hH : ∀ (n : Nat) x, G.nu.rel n x → H.Ev [G.code x] (G.code (xf n)) := by
    intro n x hx
    obtain ⟨y, y', hy, hy', hν⟩ := hρ z n (G.code (xf n)) xz x (hz _ _ (hxff n)) hxz hx
    rw [P.det hy hy2] at hy'
    have hu := G.unquote_spec (xf n) y' hν
    exact PRec.c2_ev (Tree.constP_ev _ _)
      (PRec.c2_ev (Tree.constP_ev _ _) (PRec.proj0 _ _) (G.appP_spec _ _ _ hy'))
      (G.appP_spec _ _ _ hu)
  have hFm : ∀ (j n : Nat) x, G.nu.rel n x → Fm.Ev [j, G.code x]
      ((G.code (xf j) - G.code (xf n)) + (G.code (xf n) - G.code (xf j))) := by
    intro j n x hx
    exact PRec.c2_ev (PRec.c1_ev (PRec.proj0 _ _) (hxff j))
      (PRec.c1_ev (PRec.proj1 _ _ _) (hH n x hx)) (PRec.distP_ev _ _)
  obtain ⟨τ, hτ⟩ := Tree.knat_universal (PRec.mu Fm)
  have c4 : Pk1Le pk1K1 (pk1Comp G.nu.rel γ.rel) (fun b b' => b = b') := by
    refine ⟨τ, fun n m hnm => ?_⟩
    obtain ⟨x, hx, hm⟩ := hnm
    have hm' : m = G.code x := hm
    refine ⟨n, ?_, rfl⟩
    rw [hm']
    apply hτ
    refine PRec.Ev.mu
      (fun k => (G.code (xf k) - G.code (xf n)) + (G.code (xf n) - G.code (xf k)) - 1) ?_ ?_
    · have h0 := hFm n n x hx
      simpa using h0
    · intro k hk
      have hne : G.code (xf k) ≠ G.code (xf n) := fun e => by
        have := hfinj k n e
        omega
      have h1 := hFm k n x hx
      have e : (G.code (xf k) - G.code (xf n)) + (G.code (xf n) - G.code (xf k))
          = ((G.code (xf k) - G.code (xf n)) + (G.code (xf n) - G.code (xf k)) - 1) + 1 := by
        omega
      rw [e] at h1
      exact h1
  exact ⟨γ, G.nu, c1, c2, c3, c4⟩

/-- **The criterion.** A PCA with two distinct elements is applicatively
equivalent to Kleene's first algebra exactly when it has an internal Gödel
numbering. -/
theorem pk1_equiv_iff (P : Pk1Pca) (hnt : ∃ a b : P.A, a ≠ b) :
    Pk1Equiv P pk1K1 ↔ Nonempty (Pk1Godel P) :=
  ⟨pk1_godel_of_equiv, fun ⟨G⟩ => pk1_equiv_of_godel G hnt⟩

/-! ## Decidability -/

/-- **A PCA with an internal Gödel numbering is decidable**: `E a a'` quotes
both, compares the numerals with a partial recursive function whose values
are the codes of the two booleans, and unquotes. -/
theorem pk1_decidable_of_godel {P : Pk1Pca} (G : Pk1Godel P) : Pk1Decidable P := by
  obtain ⟨ρ, hρ⟩ := G.nu.realized
  let Q : PRec := PRec.c3 PRec.ifzP (PRec.c2 PRec.distP (.proj 0) (.proj 1))
    (Tree.constP (G.code P.k)) (Tree.constP (G.code P.ffE))
  have hQ : ∀ n m, Q.Ev [n, m] (if (n - m) + (m - n) = 0 then G.code P.k else G.code P.ffE) :=
    fun n m => PRec.c3_ev (PRec.c2_ev (PRec.proj0 _ _) (PRec.proj1 _ _ _) (PRec.distP_ev _ _))
      (Tree.constP_ev _ _) (Tree.constP_ev _ _) (PRec.ifzP_ev _ _ _)
  obtain ⟨w, hw⟩ := Tree.knat_smn Q
  obtain ⟨xw, hxw⟩ := G.nu.total w
  let body : Pk1Tm P.A (Option (Option Empty)) :=
    .app (.const G.unquote) (.app (.app (.const ρ)
      (.app (.app (.const ρ) (.const xw)) (.app (.const G.quote) (.var (some none)))))
      (.app (.const G.quote) (.var none)))
  obtain ⟨E, -, hE⟩ := pk1Lam_spec P (fun e : Empty => e.elim) (pk1Lam P.k P.s body)
  refine ⟨E, fun a a' => ?_⟩
  obtain ⟨Ea, hEa, hEa'⟩ := pk1Lam_spec P (pk1Ext (fun e : Empty => e.elim) a) body
  obtain ⟨qa, hqa, hνa⟩ := G.quote_spec a
  obtain ⟨qa', hqa', hνa'⟩ := G.quote_spec a'
  obtain ⟨ka, hka, hka'⟩ := hw (G.code a)
  obtain ⟨y, y', hy, hy', hνy⟩ := hρ w (G.code a) ka xw qa hka hxw hνa
  obtain ⟨z, z', hz, hz', hνz⟩ :=
    hρ ka (G.code a') _ y' qa' (hka' _ _ (hQ (G.code a) (G.code a'))) hνy hνa'
  have hev : ∀ out, P.app G.unquote z' out → P.app Ea a' out := fun out hout =>
    hEa' a' out (.app (.const _) (.app (.app (.const _)
      (.app (.app (.const _) (.const _) hy) (.app (.const _) (.var (some none)) hqa) hy') hz)
      (.app (.const _) (.var none) hqa') hz') hout)
  refine ⟨Ea, hE a Ea hEa, fun h => ?_, fun h => ?_⟩
  · subst h
    have hc : (G.code a - G.code a) + (G.code a - G.code a) = 0 := by omega
    simp only [hc, ↓reduceIte] at hνz
    exact hev _ (G.unquote_spec _ _ hνz)
  · have hne : G.code a ≠ G.code a' := fun e => h (G.code_inj _ _ e)
    have hc : ¬ ((G.code a - G.code a') + (G.code a' - G.code a) = 0) := by omega
    simp only [hc, ↓reduceIte] at hνz
    exact hev _ (G.unquote_spec _ _ hνz)

/-- **A PCA equivalent to `K1` is decidable.** -/
theorem pk1_decidable_of_equiv {P : Pk1Pca} (h : Pk1Equiv P pk1K1) : Pk1Decidable P := by
  obtain ⟨G⟩ := pk1_godel_of_equiv h
  exact pk1_decidable_of_godel G

/-- **No total PCA is applicatively equivalent to `K1`.** -/
theorem pk1_total_not_equiv (P : Pk1Pca) (htot : ∀ a b : P.A, ∃ r, P.app a b r) :
    ¬ Pk1Equiv P pk1K1 := fun h =>
  pk1_total_not_decidable P htot (pk1_nontrivial_of_equiv h) (pk1_decidable_of_equiv h)

/-- **Closed tree-calculus terms modulo convertibility are not equivalent to
`K1`**, while the trees, its values under partial application, are
(`pk1Tree_equiv`). -/
theorem pk1Conv_not_equiv : ¬ Pk1Equiv pk1Conv pk1K1 :=
  pk1_total_not_equiv _ (pk1OfTreeAlgebra_total (Tm.TermModel Empty))

/-! ## Instances -/

/-- Tree numerals form an applicative morphism from `K1` to trees. -/
noncomputable def pk1TreeNu : Pk1Mor pk1K1 pk1Tree where
  rel := fun (n : Nat) (T : Tree) => T = Tree.num n
  total := fun n => ⟨Tree.num n, rfl⟩
  realized := by
    obtain ⟨t, ht⟩ := Tree.binary_tree Tree.evalP
    refine ⟨t, ?_⟩
    rintro n n' p _ _ hp rfl rfl
    obtain ⟨ta, h1, h2⟩ := ht n
    exact ⟨ta, Tree.num p, h1, h2 _ _ hp, rfl⟩

/-- **Trees have an internal Gödel numbering**: tree numerals, the coding
`Tree.code`, the universal function `evalP`, and the quote and unquote trees. -/
noncomputable def pk1TreeGodel : Pk1Godel pk1Tree where
  nu := pk1TreeNu
  code := Tree.code
  appP := Tree.evalP
  appP_spec := fun _ _ _ h => Tree.app_partrec h
  quote := Classical.choose Tree.exists_quote
  quote_spec := fun a => ⟨_, Classical.choose_spec Tree.exists_quote a, rfl⟩
  unquote := Classical.choose Tree.exists_unquote
  unquote_spec := by
    intro a x hx
    have hx' : x = Tree.num (Tree.code a) := hx
    rw [hx']
    exact Classical.choose_spec Tree.exists_unquote a

theorem pk1Tree_nontrivial : ∃ a b : pk1Tree.A, a ≠ b :=
  ⟨Tree.leaf, Tree.stem Tree.leaf, fun h => Tree.noConfusion h⟩

/-- **Trees are applicatively equivalent to `K1`**, by the criterion. -/
theorem pk1Tree_equiv : Pk1Equiv pk1Tree pk1K1 :=
  pk1_equiv_of_godel pk1TreeGodel pk1Tree_nontrivial

/-- **Trees decide their own equality.** -/
theorem pk1Tree_decidable : Pk1Decidable pk1Tree :=
  pk1_decidable_of_godel pk1TreeGodel

/-- `K1` has an internal Gödel numbering. -/
theorem pk1K1_godel : Nonempty (Pk1Godel pk1K1) :=
  pk1_godel_of_equiv (pk1Equiv_refl _)

/-- The one-point PCA has an internal Gödel numbering. -/
theorem pk1One_godel : Nonempty (Pk1Godel pk1One) :=
  ⟨{ nu := {
       rel := fun _ _ => True
       total := fun _ => ⟨(), trivial⟩
       realized := ⟨(), fun _ _ _ _ _ _ _ _ => ⟨(), (), trivial, trivial, trivial⟩⟩ }
     code := fun _ => 0
     appP := .zero
     appP_spec := fun _ _ _ _ => PRec.Ev.zero _
     quote := ()
     quote_spec := fun _ => ⟨(), trivial, trivial⟩
     unquote := ()
     unquote_spec := fun _ _ _ => trivial }⟩

/-- **The one-point PCA is not equivalent to `K1`**: the nontriviality
hypothesis of `pk1_equiv_iff` cannot be dropped. -/
theorem pk1One_not_equiv : ¬ Pk1Equiv pk1One pk1K1 := by
  intro h
  obtain ⟨a, b, hab⟩ := pk1_nontrivial_of_equiv h
  cases a
  cases b
  exact hab rfl

end TreeCalculus

/-
# Every Kleene algebra has exact parametrization

`Tree.KleeneAlg` (`TreeCalculus/Effective.lean`) asks for parametrization
only up to inclusion of graphs: for every partial recursive `c` of two
arguments, an index `n` such that `n i` is an index `k` whose graph contains
the graph of `m ↦ c [i, m]`. `Tree.KleeneAlgExact` asks for equality of graphs.
`Effective` leaves open whether every `KleeneAlg` is exact. It is.

**The proof.** Write `θ_k` for the partial function with graph `K.app k`, a
partial recursive function of `(k, m)` since `K.app` is the graph of the
`PRec` code `K.univ`.
1. *Recursion theorem with parameters, inclusion form* (`pk1_fix`): for every
   partial recursive `C i h m` there is an index `n` such that for every `i`,
   `n i` is an index `h` with `θ_h ⊇ C i h`. This is Kleene's proof, run with
   `K`'s inclusion parametrization only: with `g` the parametrization of
   `(p, m) ↦ C p₁ (θ_{p₂} p) m` and `x₀` an index of the total function `g`,
   take `h i = g ⟨i, x₀⟩`.
2. *A race* (`pk1_smn_exact`). Given `c`, apply 1 to
   `R i h m` = run `c [i, m]` and `θ_h m` in parallel (Mathlib's step-bounded
   evaluator `Nat.Partrec.Code.evaln`); if `c` halts first, return its value;
   if `θ_h` halts first with value `w`, return `w + 1`. For the fixed point
   `θ_h ⊇ R i h`: where `c [i, m] = v`, `R` is defined, and its value is `v`
   (the other branch would give `θ_h m = w = w + 1`); where `c [i, m]` is
   undefined, a value `w` of `θ_h m` would make `R` return `w + 1`, so
   `θ_h m = w + 1`, which is impossible. So `θ_h` is exactly `c [i, ·]`.
   No least-stage argument is needed, only soundness and completeness of
   `evaln` and single-valuedness of `θ`.

* `pk1_app_iff`, `pk1_app_det`            `K.app` is `denote K.univ`, single-valued
* **`pk1_fix`**: parametrized recursion theorem for any `KleeneAlg`, inclusion form
* **`pk1_smn_exact`**: `∀ K : KleeneAlg, ∀ c : PRec, ∃ n, ∀ i, ∃ k, K.app n i k ∧
                     ∀ m r, c.Ev [i, m] r ↔ K.app k m r`
* `pk1ToExact`                          every `KleeneAlg` as a `KleeneAlgExact`, same application
* **`pk1_trees_iso_kleeneAlg`**          `trees_iso_kleene` for every `KleeneAlg`

Not proved here. The argument uses Mathlib's step-bounded evaluator; the core
library has none for `PRec`, so the result lives in the bridge. Nothing is
said about numberings whose application is not partial recursive, or about
parametrization without a universal `PRec` code.
-/
import TreeCalculusMathlib.Partrec

set_option backward.isDefEq.respectTransparency false

open TreeCalculus TreeCalculus.Tree

namespace TreeCalculus.Bridge

/-- Application in a Kleene algebra is the evaluation of its universal code. -/
theorem pk1_app_iff (K : KleeneAlg) (k m r : ℕ) : K.app k m r ↔ r ∈ denote K.univ [k, m] :=
  (K.univ_spec k m r).trans (denote_spec _ _ _)

/-- Application in a Kleene algebra is single-valued. -/
theorem pk1_app_det (K : KleeneAlg) {k m r r' : ℕ} (h : K.app k m r) (h' : K.app k m r') :
    r = r' :=
  PRec.Ev.det ((K.univ_spec k m r).mp h) ((K.univ_spec k m r').mp h')

/-- A `PRec` code of two arguments denotes a partial recursive function. -/
theorem pk1_denote₂ (c : PRec) : Partrec₂ (fun a b : ℕ => denote c [a, b]) :=
  (denote_partrec c).comp (Computable.list_cons.comp Computable.fst
    (Computable.list_cons.comp Computable.snd (Computable.const [])))

/-- A partial recursive function of two arguments has a `PRec` code. -/
theorem pk1_prec_of_partrec₂ {g : ℕ → ℕ →. ℕ} (hg : Partrec₂ g) :
    ∃ c : PRec, ∀ a b r, c.Ev [a, b] r ↔ r ∈ g a b := by
  obtain ⟨c, hc⟩ := prec_of_partrec_vector (Nat.Partrec'.part_iff₂.mpr hg)
  exact ⟨c, fun a b r => hc (a ::ᵥ b ::ᵥ List.Vector.nil) r⟩

/-- **The recursion theorem with parameters, inclusion form**, for any Kleene
algebra. -/
theorem pk1_fix (K : KleeneAlg) {C : ℕ → ℕ → ℕ →. ℕ}
    (hC : Partrec fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) :
    ∃ n, ∀ i, ∃ h, K.app n i h ∧ ∀ m r, r ∈ C i h m → K.app h m r := by
  have h1 : Partrec fun q : ℕ × ℕ => denote K.univ [q.1.unpair.2, q.1] :=
    (pk1_denote₂ K.univ).comp (Computable.snd.comp (Computable.unpair.comp Computable.fst))
      Computable.fst
  let kmap : (ℕ × ℕ) × ℕ → ℕ × ℕ × ℕ := fun x => (x.1.1.unpair.1, x.2, x.1.2)
  have hk : Computable kmap :=
    Computable.pair
      (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst)))
      (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))
  have h2 : Partrec₂ fun (q : ℕ × ℕ) (y : ℕ) => C q.1.unpair.1 y q.2 :=
    (hC.comp hk).of_eq fun _ => rfl
  have hD : Partrec₂ fun (p m : ℕ) =>
      (denote K.univ [p.unpair.2, p]).bind (fun y => C p.unpair.1 y m) :=
    (Partrec.bind h1 h2).of_eq fun _ => rfl
  obtain ⟨d, hd⟩ := pk1_prec_of_partrec₂ hD
  obtain ⟨nD, hnD⟩ := K.smn d
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hnD
  -- an index `x₀` of the total function `g`
  have hG : Partrec₂ fun (_ p : ℕ) => denote K.univ [nD, p] :=
    (pk1_denote₂ K.univ).comp (Computable.const nD) Computable.snd
  obtain ⟨Gc, hGc⟩ := pk1_prec_of_partrec₂ hG
  obtain ⟨nG, hnG⟩ := K.smn Gc
  obtain ⟨x0, -, hx0⟩ := hnG 0
  have hx0' : ∀ p, K.app x0 p (g p) := fun p =>
    hx0 p (g p) ((hGc 0 p (g p)).mpr ((pk1_app_iff K nD p (g p)).mp (hg p).1))
  -- an index `n` of `i ↦ g ⟨i, x₀⟩`
  have hH : Partrec₂ fun (_ i : ℕ) => denote K.univ [x0, Nat.pair i x0] :=
    (pk1_denote₂ K.univ).comp (Computable.const x0)
      (Primrec₂.natPair.to_comp.comp Computable.snd (Computable.const x0))
  obtain ⟨Hc, hHc⟩ := pk1_prec_of_partrec₂ hH
  obtain ⟨nH, hnH⟩ := K.smn Hc
  obtain ⟨n, -, hn⟩ := hnH 0
  refine ⟨n, fun i => ⟨g (Nat.pair i x0), ?_, fun m r hr => ?_⟩⟩
  · exact hn i _ ((hHc 0 i _).mpr ((pk1_app_iff K _ _ _).mp (hx0' _)))
  · refine (hg (Nat.pair i x0)).2 m r ((hd _ m r).mpr ?_)
    simp only [Nat.unpair_pair]
    exact Part.mem_bind ((pk1_app_iff K _ _ _).mp (hx0' _)) hr

/-- **Every Kleene algebra has exact parametrization.** -/
theorem pk1_smn_exact (K : KleeneAlg) (c : PRec) :
    ∃ n, ∀ i, ∃ k, K.app n i k ∧ ∀ m r, c.Ev [i, m] r ↔ K.app k m r := by
  have hc : Nat.Partrec fun p => denote c [p.unpair.1, p.unpair.2] :=
    Partrec.nat_iff.mp ((pk1_denote₂ c).comp (Computable.fst.comp Computable.unpair)
      (Computable.snd.comp Computable.unpair))
  have hu : Nat.Partrec fun p => denote K.univ [p.unpair.1, p.unpair.2] :=
    Partrec.nat_iff.mp ((pk1_denote₂ K.univ).comp (Computable.fst.comp Computable.unpair)
      (Computable.snd.comp Computable.unpair))
  obtain ⟨cψ, hcψ⟩ := Nat.Partrec.Code.exists_code.mp hc
  obtain ⟨cu, hcu⟩ := Nat.Partrec.Code.exists_code.mp hu
  have hψ : ∀ i m r, c.Ev [i, m] r ↔ ∃ s, r ∈ Nat.Partrec.Code.evaln s cψ (Nat.pair i m) := by
    intro i m r
    have e : Nat.Partrec.Code.eval cψ (Nat.pair i m) = denote c [i, m] := by
      rw [hcψ]
      simp [Nat.unpair_pair]
    rw [denote_spec, ← e, Nat.Partrec.Code.evaln_complete]
  have hθ : ∀ h m r, K.app h m r ↔ ∃ s, r ∈ Nat.Partrec.Code.evaln s cu (Nat.pair h m) := by
    intro h m r
    have e : Nat.Partrec.Code.eval cu (Nat.pair h m) = denote K.univ [h, m] := by
      rw [hcu]
      simp [Nat.unpair_pair]
    rw [pk1_app_iff, ← e, Nat.Partrec.Code.evaln_complete]
  -- the race
  let F : ℕ × ℕ × ℕ → ℕ → Option ℕ := fun p s =>
    (Nat.Partrec.Code.evaln s cψ (Nat.pair p.1 p.2.2) <|>
      (Nat.Partrec.Code.evaln s cu (Nat.pair p.2.1 p.2.2)).map (fun w => w + 1))
  have hF : Computable₂ F := by
    have e1 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ =>
        Nat.Partrec.Code.evaln q.2 cψ (Nat.pair q.1.1 q.1.2.2) :=
      Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd
        (Primrec.const cψ)) (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    have e2 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ =>
        Nat.Partrec.Code.evaln q.2 cu (Nat.pair q.1.2.1 q.1.2.2) :=
      Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd
        (Primrec.const cu)) (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    have e3 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ =>
        (Nat.Partrec.Code.evaln q.2 cu (Nat.pair q.1.2.1 q.1.2.2)).map (fun w => w + 1) :=
      Primrec.option_map (g := fun _ w => w + 1) e2
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
    exact (Primrec.option_orElse.comp e1 e3).to_comp
  obtain ⟨n, hn⟩ := pk1_fix K (C := fun i h m => Nat.rfindOpt (F (i, h, m)))
    (Partrec.rfindOpt hF)
  refine ⟨n, fun i => ?_⟩
  obtain ⟨h, hnh, hfix⟩ := hn i
  refine ⟨h, hnh, ?_⟩
  have hFdef : ∀ m s, F (i, h, m) s = (Nat.Partrec.Code.evaln s cψ (Nat.pair i m) <|>
      (Nat.Partrec.Code.evaln s cu (Nat.pair h m)).map (fun w => w + 1)) := fun _ _ => rfl
  -- what a value of the race can be
  have sound : ∀ m r, r ∈ Nat.rfindOpt (F (i, h, m)) →
      c.Ev [i, m] r ∨ ∃ w, K.app h m w ∧ r = w + 1 := by
    intro m r hr
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hr
    rw [hFdef] at hs
    cases hx : Nat.Partrec.Code.evaln s cψ (Nat.pair i m) with
    | some v =>
      rw [hx] at hs
      have hs' : some v = some r := hs
      refine Or.inl ((hψ i m r).mpr ⟨s, ?_⟩)
      rw [Option.mem_def, hx, hs']
    | none =>
      rw [hx] at hs
      cases hy : Nat.Partrec.Code.evaln s cu (Nat.pair h m) with
      | none =>
        rw [hy] at hs
        have hs' : (none : Option ℕ) = some r := hs
        cases hs'
      | some w =>
        rw [hy] at hs
        have hs' : some (w + 1) = some r := hs
        refine Or.inr ⟨w, (hθ h m w).mpr ⟨s, hy⟩, ?_⟩
        exact (Option.some.inj hs').symm
  -- the race has a value as soon as one side halts
  have dom : ∀ m s, (∃ v, v ∈ F (i, h, m) s) → ∃ r, r ∈ Nat.rfindOpt (F (i, h, m)) := by
    intro m s hs
    obtain ⟨v, hv⟩ := hs
    have hd : (Nat.rfindOpt (F (i, h, m))).Dom := Nat.rfindOpt_dom.mpr ⟨s, v, hv⟩
    exact ⟨_, Part.get_mem hd⟩
  intro m r
  constructor
  · intro hcr
    obtain ⟨s, hs⟩ := (hψ i m r).mp hcr
    rw [Option.mem_def] at hs
    obtain ⟨r', hr'⟩ := dom m s ⟨r, by rw [hFdef, hs]; exact rfl⟩
    have hk := hfix m r' hr'
    rcases sound m r' hr' with h1 | ⟨w, hw, hw'⟩
    · have e : r' = r := PRec.Ev.det h1 hcr
      exact e ▸ hk
    · have := pk1_app_det K hw hk
      omega
  · intro hkr
    obtain ⟨s, hs⟩ := (hθ h m r).mp hkr
    rw [Option.mem_def] at hs
    have hex : ∃ v, v ∈ F (i, h, m) s := by
      cases hx : Nat.Partrec.Code.evaln s cψ (Nat.pair i m) with
      | some v => exact ⟨v, by rw [hFdef, hx]; exact rfl⟩
      | none => exact ⟨r + 1, by rw [hFdef, hx, hs]; exact rfl⟩
    obtain ⟨r', hr'⟩ := dom m s hex
    have hk := hfix m r' hr'
    have e : r' = r := pk1_app_det K hk hkr
    rcases sound m r' hr' with h1 | ⟨w, hw, hw'⟩
    · exact e ▸ h1
    · have := pk1_app_det K hw hk
      omega

/-- **Every Kleene algebra is exact**: the same application, with exact
parametrization. -/
noncomputable def pk1ToExact (K : KleeneAlg) : KleeneAlgExact :=
  ⟨K.app, K.univ, K.univ_spec, pk1_smn_exact K⟩

theorem pk1ToExact_app (K : KleeneAlg) : (pk1ToExact K).app = K.app := rfl

/-- **The tree calculus is isomorphic to every Kleene algebra by exact
applicative morphisms** (`trees_iso_kleene`, now without the exactness
assumption). -/
theorem pk1_trees_iso_kleeneAlg (K : KleeneAlg) :
    ExactMor Eval K.app code ∧ ExactMor K.app Eval uncode
    ∧ (∀ T, uncode (code T) = T) ∧ (∀ n, code (uncode n) = n) :=
  trees_iso_kleene (pk1ToExact K)

end TreeCalculus.Bridge

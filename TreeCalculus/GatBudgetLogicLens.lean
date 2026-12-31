/-
# The budget logic along theory morphisms: the price of a lens

A theory morphism `F : P → Q` (`GatMorph`) translates judgements (`gmJ F`)
and, for checked regular morphisms, derivation trees (`gmD`, `gmD_ok`). In the
budget logic of `GatBudgetLogic` the question is the "lens" row: if `J` is
provable within `k` in `P`, within which budget is `gmJ F J` provable in `Q`?

**An explicit bound, in the translated certificate.** The checker tree
answers on `(P, J, d)` within `gnbUB P J d = 437 (gcChkB P J d + 100) + 18`
steps (`gcCheckT_upper`, `GatCostFO`), where `gcChkB` adds up a local cost
`500 + 40 (|goal| + |largest declaration| + |node data|)` over the nodes of
`d`. So if `d` is accepted for `J` in `P` at any budget, the translated
judgement is provable within the bound of the translated derivation
(`gnbLens_upper`):

  `glAcc k (gtEnc P J d) → glProv Q (gnbUB Q (gmJ F J) (gmD P Q F ds J d)) (gmJ F J)`,

and for linear target presentations, within the cubic `gnbPolyB N` of the size
`N` of the translated code (`gnbLens_poly`, from `gzCheckT_poly`). The bound
is explicit and computable, but it is a function of the translated
certificate, not of `k`.

**The price is not the identity, and has no bound uniform in the morphism.**
Let `gnbPc` be the theory of a sort with a point (the first two declarations
of monoids) and `gnbF t` the morphism into monoids sending the sort to `M` and
the point to the term `t`; it is well formed whenever `t : M` is derivable
(`gnbF_wf`). Take `t = gnbPow n = e · (e · (… · e))`, of depth `n + 1`. The
point judgement `⊢ c : A` is provable in `gnbPc` within the fixed budget
`gnbK0 ≤ 10⁷` (`gnbK0_prov`, `gnbK0_le`), while its translation `⊢ gnbPow n : M`
is provable within `k` only if `n + 3 ≤ 2k` (`gnbLens_price`). The reason is
height: a derivation of `Γ ⊢ t : A` is at least as tall as `t` is deep
(`gnbJDepth_le`), and an accepting run of cost `k` sees only derivations of
height below `2k` (`gcCheck_height`). So for `n = 2 · gnbK0` the source is
provable within `gnbK0` and the translation is not (`gnbLens_not_id`), and for
every function `f` there is a well-formed morphism of the family for which
`glProv P k J → glProv Q (f k) (gmJ F J)` fails at `k = gnbK0`
(`gnbLens_no_uniform`): the price of the lens depends on the lens, at least
linearly in the depth of the images it substitutes. From above, the
translation is provable within `gnbPolyB (1200 + 120 n)`, cubic in `n`
(`gnbLens_price_upper`, through the natural derivation, whose code grows
linearly), so for this family the least budget of the translated claim lies
between `(n + 3) / 2` and a cubic in `n`, while the source claim stays within
`gnbK0`.

* `gnbUB`, `gnbUB_prov`, **`gnbLens_upper`**, `gnbPolyB`, `gnbUB_poly_prov`, **`gnbLens_poly`**
* `gnbDepth`, `gnbDepthL`, `gnbJDepth`, **`gnbJDepth_le`**
                                  **`check P J d = true → gnbJDepth J ≤ gcHeight d`**
* **`gnbTm_cost`**                **`glProv P k (.tm Γ t A) → gnbDepth t + 2 ≤ 2 * k`**
* `gnbPc`, `gnbJc`, `gnbDc`, `gnbF`, `gnbPc_wf`, `gnbF_shape`, **`gnbF_wf`**
* `gnbPow`, `gnbPow_der`, `gnbPow_depth`, `gnbPow_inst`, `gnbF_J`
* `gnbK0`, `gnbK0_prov`, `gnbK0_le`
* **`gnbLens_price`**             `gmWF gnbPc Mon.pres (gnbF (gnbPow n))`, source within `gnbK0`, translation
                                  derivable, and within `k` only if `n + 3 ≤ 2k`
* `gnbPowD`, `gnbPowD_step`, `gnbPowD_check`, `gnbPow_sz`, `gnbPowD_sz`, `gnbPowN_le`, `gnbPolyB_mono`
* **`gnbLens_price_upper`**       **`glProv Mon.pres (gnbPolyB (1200 + 120 n)) (gmJ (gnbF (gnbPow n)) gnbJc)`**
* **`gnbLens_not_id`**, **`gnbLens_no_uniform`**

Not proved here. A bound `f k` in the source budget alone, for a fixed
morphism. The obstacle is that a cheap run does not read all of its input
(only to depth `2k`, `gcLocal`), so the size of the judgement and of the
data recorded in the derivation is not bounded by the budget, while the
translated certificate's cost is bounded here only through its size or the
sizes of its goals; whether every run within `k` reads all the data that the
translation enlarges is not analysed. The upper bound is through `gmD`, so it
needs `gmD_ok`'s hypotheses (scoped presentations, a checked morphism with
regular obligations, `gmArgsOK`). Without regularity an accepted
certificate of the translation still exists (`gm_derivable_WF`, then the
checker's completeness), but there is no correctness result for the explicit
translation `gmD` to bound it by. For the family `gnbF (gnbPow n)` the
gap between the bounds is wide: linear below, cubic above, with the cubic's
constants generous (`GatCostSizePoly`); the exact price is not computed. The
lower bound uses the height of derivations; the node bound of `GatCostSize`
(2,500 steps per node) would multiply it by about 5,000, not done here. The
upper bound for the family uses the natural derivation, not the one `gmD`
produces.
-/
import TreeCalculus.GatCostSizePoly

namespace TreeCalculus
namespace Gat
open Examples

/-! ## An explicit lens bound, in the translated certificate -/

/-- The upper bound of `GatCostFO` on the checker's run on `(P, J, d)`. -/
def gnbUB (P : Pres) (J : Judgement) (d : Deriv) : Nat := 437 * (gcChkB P J d + 100) + 18

/-- An accepted derivation is accepted within `gnbUB`. -/
theorem gnbUB_prov {P : Pres} {J : Judgement} {d : Deriv} (h : check P J d = true) :
    glProv P (gnbUB P J d) J := by
  obtain ⟨m, hm, hle⟩ := gcCheckT_upper P J d
  rw [h] at hm
  exact ⟨d, m, hle, hm⟩

/-- **The lens bound**: a derivation accepted in the source at any budget is
translated by `gmD` into one accepted in the target within the bound of the
translated derivation. -/
theorem gnbLens_upper {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement} {d : Deriv}
    {k : Nat} (hP : P.scoped = true) (hQ : Q.scoped = true) (hc : gmCheck P Q F ds = true)
    (hr : gmRegular P ds = true) (hJ : gmArgsOK J) (h : glAcc k (gtEnc P J d)) :
    glProv Q (gnbUB Q (gmJ F J) (gmD P Q F ds J d)) (gmJ F J) := by
  obtain ⟨m, -, e⟩ := h
  exact gnbUB_prov (gmD_ok hP hQ hc hr d (gxCheckT_tt.1 e.eval) hJ)

/-- The cubic bound of `gzCheckT_poly` as a function of the input size. -/
def gnbPolyB (N : Nat) : Nat := 437 * (N * (980 + 280 * N + 160 * (N * N)) + 100) + 18

theorem gnbUB_poly_prov {Q : Pres} {J : Judgement} {d : Deriv} (hQ : gzLinP Q = true)
    (hJ : gzLinC (gzDl J) = true) (h : check Q J d = true) :
    glProv Q (gnbPolyB (Tree.gcSz (gtEnc Q J d))) J := by
  obtain ⟨m, hm, hle⟩ := gzCheckT_poly Q J d hQ hJ
  rw [h] at hm
  exact ⟨d, m, hle, hm⟩

/-- **The lens bound for linear targets** (`gzLinP Q`, and the translated
judgement's telescope linear, `gzLinC (gzDl (gmJ F J))`): cubic in the size
of the translated code. -/
theorem gnbLens_poly {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement} {d : Deriv}
    {k : Nat} (hP : P.scoped = true) (hQ : Q.scoped = true) (hc : gmCheck P Q F ds = true)
    (hr : gmRegular P ds = true) (hJ : gmArgsOK J) (hQl : gzLinP Q = true)
    (hJl : gzLinC (gzDl (gmJ F J)) = true) (h : glAcc k (gtEnc P J d)) :
    glProv Q (gnbPolyB (Tree.gcSz (gtEnc Q (gmJ F J) (gmD P Q F ds J d)))) (gmJ F J) := by
  obtain ⟨m, -, e⟩ := h
  exact gnbUB_poly_prov hQl hJl (gmD_ok hP hQ hc hr d (gxCheckT_tt.1 e.eval) hJ)

/-! ## Deep terms need tall derivations -/

mutual
/-- The depth of a term. -/
def gnbDepth : Tm → Nat
  | .var _ => 1
  | .op _ ts => gnbDepthL ts + 1
/-- The largest depth in a list of terms (0 for the empty list). -/
def gnbDepthL : List Tm → Nat
  | [] => 0
  | t :: ts => max (gnbDepth t) (gnbDepthL ts)
end

/-- The depth of the term of a typing judgement, the largest depth of the
terms of an `args` judgement, 0 for the other forms. -/
def gnbJDepth : Judgement → Nat
  | .tm _ t _ => gnbDepth t
  | .args _ _ ts _ => gnbDepthL ts
  | _ => 0

/-- **An accepted derivation is at least as tall as its terms are deep.** -/
theorem gnbJDepth_le (P : Pres) : ∀ (d : Deriv) (J : Judgement), check P J d = true →
    gnbJDepth J ≤ gcHeight d := by
  intro d
  induction d
  case var dΓ ih =>
    intro J h
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, ts⟩, A⟩ | _ | _ | _ | _
    all_goals try (simp only [gnbJDepth] <;> exact Nat.zero_le _)
    all_goals try (simp [check] at h; done)
    all_goals (simp only [gnbJDepth, gnbDepth, gcHeight] <;> omega)
  case op dσ ih =>
    intro J h
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, σ⟩, A⟩ | _ | _ | _ | _
    all_goals try (simp only [gnbJDepth] <;> exact Nat.zero_le _)
    all_goals try (simp [check] at h; done)
    simp only [check] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      have h2 := ih _ h.2
      simp only [gnbJDepth] at h2
      simp only [gnbJDepth, gnbDepth, gcHeight]
      omega
    · simp at h
  case conv A dt dAB iht ihe =>
    intro J h
    rcases J with _ | _ | ⟨Γ, t, B⟩ | _ | _ | _ | _
    all_goals try (simp only [gnbJDepth] <;> exact Nat.zero_le _)
    all_goals try (simp [check] at h; done)
    simp only [check, Bool.and_eq_true] at h
    have h1 := iht _ h.1
    simp only [gnbJDepth] at h1
    simp only [gnbJDepth, gcHeight]
    have := Nat.le_max_left (gcHeight dt) (gcHeight dAB)
    omega
  case argsNil dΓ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, Δ⟩ | _
    all_goals try (simp only [gnbJDepth] <;> exact Nat.zero_le _)
    all_goals try (simp [check] at h; done)
    all_goals try (simp only [gnbJDepth, gnbDepthL] <;> exact Nat.zero_le _)
  case argsCons d1 ds ih1 ihs =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _
    all_goals try (simp only [gnbJDepth] <;> exact Nat.zero_le _)
    all_goals try (simp [check] at h; done)
    simp only [check, Bool.and_eq_true] at h
    have h1 := ih1 _ h.1
    have h2 := ihs _ h.2
    simp only [gnbJDepth] at h1 h2
    simp only [gnbJDepth, gnbDepthL, gcHeight]
    have := Nat.max_le.2 ⟨Nat.le_trans h1 (Nat.le_max_left (gcHeight d1) (gcHeight ds)),
      Nat.le_trans h2 (Nat.le_max_right (gcHeight d1) (gcHeight ds))⟩
    omega
  all_goals
    intro J h
    cases J
    all_goals try (simp only [gnbJDepth] <;> exact Nat.zero_le _)
    all_goals (simp [check] at h; done)

/-- **Typing a deep term costs**: within budget `k` only terms of depth at
most `2k - 2` are typed. -/
theorem gnbTm_cost {P : Pres} {Γ : Ctx} {t : Tm} {A : Srt} {k : Nat}
    (h : glProv P k (.tm Γ t A)) : gnbDepth t + 2 ≤ 2 * k := by
  obtain ⟨d, hd, hk⟩ := gcProv_height h
  have := gnbJDepth_le P d _ hd
  simp only [gnbJDepth] at this
  omega

/-! ## A family of morphisms whose price grows -/

/-- A sort with a point: the first two declarations of monoids. -/
def gnbPc : Pres := [.sort [], .op [] ⟨0, []⟩]

/-- `⊢ c : A`, the point. -/
def gnbJc : Judgement := .tm [] (.op 1 []) ⟨0, []⟩

def gnbDc : Deriv := .op (.argsNil .teleNil)

theorem gnbPc_wf : gnbPc.WF := checkPres_sound (dss := autoPres gnbPc) (by decide +kernel)

theorem gnbDc_check : check gnbPc gnbJc gnbDc = true := by decide +kernel

/-- **The morphism `gnbF t`**: the sort goes to `M`, the point to `t`. -/
def gnbF (t : Tm) : GmMorph := [.sort Mon.M, .op t]

theorem gnbF_shape (t : Tm) : gmShape gnbPc (gnbF t) = true := by
  first
  | rfl
  | simp [gmShape, gnbPc, gnbF, gmImgKind, List.range]

/-- `gnbF t` is a well-formed morphism whenever `t : M` is derivable. -/
theorem gnbF_wf (t : Tm) (ht : Derivable Mon.pres (.tm [] t Mon.M)) :
    gmWF gnbPc Mon.pres (gnbF t) := by
  refine ⟨gnbF_shape t, ?_⟩
  intro k D hk
  rcases k with _ | _ | k
  · simp [gnbPc] at hk
    subst hk
    show Derivable Mon.pres (.sort [] Mon.M)
    exact Derivable.sortSym (S := 0) (Δ := []) (σ := []) rfl (Derivable.argsNil Derivable.teleNil)
  · simp [gnbPc] at hk
    subst hk
    show Derivable Mon.pres (.tm [] t Mon.M)
    exact ht
  · simp [gnbPc] at hk

/-- `e · (e · (… · e))`, with `n` multiplications. -/
def gnbPow : Nat → Tm
  | 0 => Mon.e
  | n + 1 => Mon.mul Mon.e (gnbPow n)

theorem gnbPow_der : ∀ n : Nat, Derivable Mon.pres (.tm [] (gnbPow n) Mon.M)
  | 0 => Derivable.op (f := 1) (Δ := []) (B := Mon.M) (σ := []) rfl
      (Derivable.argsNil Derivable.teleNil)
  | n + 1 => Derivable.op (f := 2) (Δ := [Mon.M, Mon.M]) (B := Mon.M) (σ := [Mon.e, gnbPow n]) rfl
      (Derivable.argsCons (gnbPow_der 0)
        (Derivable.argsCons (gnbPow_der n) (Derivable.argsNil Derivable.teleNil)))

theorem gnbPow_depth : ∀ n : Nat, n + 1 ≤ gnbDepth (gnbPow n)
  | 0 => by simp [gnbPow, Mon.e, gnbDepth, gnbDepthL]
  | n + 1 => by
    have ih := gnbPow_depth n
    have h1 : gnbDepth (gnbPow n) ≤ gnbDepthL [gnbPow n] := by
      simp only [gnbDepthL]
      exact Nat.le_max_left _ _
    have h2 : gnbDepthL [gnbPow n] ≤ gnbDepthL [Mon.e, gnbPow n] := by
      simp only [gnbDepthL]
      exact Nat.le_max_right _ _
    have e : gnbDepth (gnbPow (n + 1)) = gnbDepthL [Mon.e, gnbPow n] + 1 := by
      simp only [gnbPow, Mon.mul, gnbDepth]
    omega

theorem gnbPow_inst : ∀ n : Nat, gmInst [] (gnbPow n) = gnbPow n
  | 0 => by simp [gnbPow, Mon.e]
  | n + 1 => by
    simp only [gnbPow, Mon.mul, Mon.e, gmInst_op, List.map_cons, List.map_nil, gnbPow_inst n]

theorem gnbF_J (n : Nat) : gmJ (gnbF (gnbPow n)) gnbJc = .tm [] (gnbPow n) Mon.M := by
  show Judgement.tm [] (gmInst [] (gnbPow n)) Mon.M = _
  rw [gnbPow_inst]

/-- The source budget: the cost bound of `GatCostFO` for `gnbDc`. -/
def gnbK0 : Nat := gnbUB gnbPc gnbJc gnbDc

theorem gnbK0_prov : glProv gnbPc gnbK0 gnbJc := gnbUB_prov gnbDc_check

theorem gnbK0_le : gnbK0 ≤ 10000000 := by decide +kernel

/-- **The price of `gnbF (gnbPow n)`**: the morphism is well formed, the point
is provable in the source within the fixed budget `gnbK0`, its translation is
derivable, and the translation is provable within `k` only if `n + 3 ≤ 2k`. -/
theorem gnbLens_price (n : Nat) :
    gmWF gnbPc Mon.pres (gnbF (gnbPow n)) ∧ glProv gnbPc gnbK0 gnbJc ∧
      Derivable Mon.pres (gmJ (gnbF (gnbPow n)) gnbJc) ∧
      ∀ k, glProv Mon.pres k (gmJ (gnbF (gnbPow n)) gnbJc) → n + 3 ≤ 2 * k := by
  refine ⟨gnbF_wf _ (gnbPow_der n), gnbK0_prov, ?_, fun k h => ?_⟩
  · rw [gnbF_J]
    exact gnbPow_der n
  · rw [gnbF_J] at h
    have h1 := gnbTm_cost h
    have h2 := gnbPow_depth n
    omega

/-! ## The price of the family from above -/

/-- The natural derivation of `⊢ gnbPow n : M`. -/
def gnbPowD : Nat → Deriv
  | 0 => gnbDc
  | n + 1 => .op (.argsCons gnbDc (.argsCons (gnbPowD n) (.argsNil .teleNil)))

theorem gnbPowD_step (n : Nat) :
    check Mon.pres (.tm [] (gnbPow (n + 1)) Mon.M) (gnbPowD (n + 1)) =
      (check Mon.pres (.tm [] (gnbPow n) Mon.M) (gnbPowD n) && true) := rfl

theorem gnbPowD_check : ∀ n : Nat, check Mon.pres (.tm [] (gnbPow n) Mon.M) (gnbPowD n) = true
  | 0 => by decide +kernel
  | n + 1 => by rw [gnbPowD_step, gnbPowD_check n]; rfl

theorem gnbPow_sz : ∀ n : Nat, Tree.gcSz (gtTm (gnbPow n)) ≤ 20 * n + 4
  | 0 => by decide +kernel
  | n + 1 => by
    have := gnbPow_sz n
    simp only [gnbPow, Mon.mul, Mon.e, gtTm, gtTms, Tree.gcSz, Tree.gcSz_num]
    omega

theorem gnbPowD_sz : ∀ n : Nat, Tree.gcSz (gtDeriv (gnbPowD n)) ≤ 100 * n + 28
  | 0 => by decide +kernel
  | n + 1 => by
    have := gnbPowD_sz n
    simp only [gnbPowD, gnbDc, gtDeriv, Tree.gcSz, Tree.gcSz_num]
    omega

/-- The input of the checker for the natural derivation grows linearly. -/
theorem gnbPowN_le (n : Nat) :
    Tree.gcSz (gtEnc Mon.pres (.tm [] (gnbPow n) Mon.M) (gnbPowD n)) ≤ 1200 + 120 * n := by
  have h1 := gnbPow_sz n
  have h2 := gnbPowD_sz n
  have h3 : Tree.gcSz (gtPres Mon.pres) ≤ 1000 := by decide +kernel
  simp only [gtEnc, gtJ, gtCtx, gtSrt, Mon.M, Tree.gcSz, Tree.gcSz_num, Tree.encEnv,
    List.map_nil, gtTms]
  omega

theorem gnbPolyB_mono {N N' : Nat} (h : N ≤ N') : gnbPolyB N ≤ gnbPolyB N' := by
  unfold gnbPolyB
  have h2 : N * N ≤ N' * N' := Nat.mul_le_mul h h
  have h3 : N * (980 + 280 * N + 160 * (N * N)) ≤ N' * (980 + 280 * N' + 160 * (N' * N')) :=
    Nat.mul_le_mul h (by omega)
  omega

/-- **The price of `gnbF (gnbPow n)` from above**: the translation is provable
within the cubic bound of an input of size `1200 + 120 n`. With
`gnbLens_price`, its least budget lies between `(n + 3) / 2` and
`gnbPolyB (1200 + 120 n)`, while the source stays within `gnbK0`. -/
theorem gnbLens_price_upper (n : Nat) :
    glProv Mon.pres (gnbPolyB (1200 + 120 * n)) (gmJ (gnbF (gnbPow n)) gnbJc) := by
  rw [gnbF_J]
  exact (gnbUB_poly_prov (d := gnbPowD n) gzLin_mon rfl (gnbPowD_check n)).mono
    (gnbPolyB_mono (gnbPowN_le n))

/-- **The lens is not free**: a well-formed morphism and a judgement provable
within `gnbK0` whose translation is not provable within `gnbK0`. -/
theorem gnbLens_not_id :
    gmWF gnbPc Mon.pres (gnbF (gnbPow (2 * gnbK0))) ∧ glProv gnbPc gnbK0 gnbJc ∧
      ¬ glProv Mon.pres gnbK0 (gmJ (gnbF (gnbPow (2 * gnbK0))) gnbJc) := by
  obtain ⟨h1, h2, -, h4⟩ := gnbLens_price (2 * gnbK0)
  exact ⟨h1, h2, fun h => by have := h4 _ h; omega⟩

/-- **No bound uniform in the morphism**: for every candidate `f` some
well-formed morphism of the family breaks `glProv P k J → glProv Q (f k) (gmJ F J)`
at `k = gnbK0`. -/
theorem gnbLens_no_uniform (f : Nat → Nat) :
    ∃ n, gmWF gnbPc Mon.pres (gnbF (gnbPow n)) ∧ glProv gnbPc gnbK0 gnbJc ∧
      ¬ glProv Mon.pres (f gnbK0) (gmJ (gnbF (gnbPow n)) gnbJc) := by
  obtain ⟨h1, h2, -, h4⟩ := gnbLens_price (2 * f gnbK0)
  exact ⟨2 * f gnbK0, h1, h2, fun h => by have := h4 _ h; omega⟩

end Gat
end TreeCalculus

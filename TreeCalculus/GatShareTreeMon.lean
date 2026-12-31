/-
# The shared checker tree on the monoid contexts: polynomial against exponential

`GatShareMon` gives the context of `n` copies of `M` (the theory of monoids) a
shared certificate `gshMonCert n` of `(n + 1)(n + 6) / 2` entries, while every
accepted tree derivation has at least `4 · 2ⁿ − 3` nodes; `GatCostSize` turns
the latter into a cost: every accepting run of the tree checker `gxCheckT` on
it costs at least `2500 (4 · 2ⁿ − 3) + 18` steps (`gzMonCtx_cost`). Here the
shared checker tree `gscCheckT` of `GatShareTree` accepts `gshMonCert n` within
a polynomial number of steps of `EvalC`, and the two are compared.

**The size of the certificate.** In the code of `gshMonCert n` every entry has
at most `4n + 35` nodes (`gscMonCert_sz`: the context of `a` copies of `M` has
`4a + 1` nodes, `gscRepSz`), so the whole code has at most
`N (4n + 36) + 1` nodes for `N = (n + 1)(n + 6) / 2` entries (`gscCert_sz_le`). The largest
declaration of monoids has at most 100 nodes (`gscMon_maxDecl`).

**The cost.** With `gscCheckT_upper`, the tree accepts `gshMonCert n` within

  `40,000,000 · (n + 1)⁵` steps   (`gscMon_cost`),

a polynomial of degree 5 (degree 2 from the number of entries, 1 from the
size of an entry, 2 from looking premises up in the list of established
judgements). So budgeted provability with sharing, `gscProvT`, reaches the
context of `n` copies at a polynomial budget (`gscMon_provT`, `gscMon_reach`),
while with tree derivations a budget `k` reaches it only if `10000 · 2ⁿ ≤ k + 7482`
(`gscMon_tree_reach`, from `gzMonCtx_budget`): length logarithmic in the
budget. From `n = 40` on the polynomial is below the exponential
(`gscPolyExp`): there the shared tree accepts within a budget at which no
derivation of the same judgement is accepted by `gxCheckT`
(**`gscMon_contrast`**), and every accepting run of `gxCheckT` costs more
than the shared tree's bound (`gscMon_runs`).

**Against `glProv`.** Budgeted provability by the tree checker, `glProv P k J`
of `GatRefl`, implies shared provability with explicit costs
(`gsc_of_glProv`): a derivation accepted within `k` steps has at most
`(k − 18) / 2500` nodes (`gzProv_size`), so it shares into an accepted
certificate of at most that many entries (`gshOfCheck`), which `gscCheckT`
accepts within the bound of `gscCheckT_upper`. That bound also depends on the
size of the certificate's code, which `k` does not bound here (see below). For
the monoid contexts the implication has a closed form (`gscMon_of_glProv`):
`glProv Mon.pres k (ctx n)` gives `2ⁿ ≤ k` and shared provability within
`40,000,000 (log₂ k + 1)⁵`, a budget polynomial in `log₂ k`.

* `gscRepSz`, `gscTeleSz`, `gscSortSz`, `gscArgsSz`, `gscEntry_sz`
* `gscRow_sz`, `gscLevel_sz`, **`gscMonCert_sz`**, `gscCert_sz_le`, `gscMon_maxDecl`
* `gscMonPoly`, **`gscMon_cost`**  **`∃ m, EvalC gscCheckT (gscEnc Mon.pres (gshMonCert n)) tt m ∧
                                  m ≤ 40000000 * (n + 1) ^ 5`**
* **`gscMon_provT`**, `gscMon_reach`, **`gscMon_tree_reach`**
* `gscPolyExp_aux`, **`gscPolyExp`**   `40 ≤ n → 40000000 * (n + 1) ^ 5 < 2500 * (4 * 2 ^ n - 3) + 18`
* **`gscMon_contrast`**             for `n ≥ 40`: `gscProvT Mon.pres B (ctx n) ∧ ¬ glProv Mon.pres B (ctx n)`
                                  with `B = 40000000 * (n + 1) ^ 5`
* `gscMon_runs`                   every accepting run of `gxCheckT` on the context costs more than `B`
* **`gsc_of_glProv`**, **`gscMon_of_glProv`**   tree provability within `k` gives shared provability

Not proved here. The converse comparison: a bound of tree provability by
shared provability (unsharing can be exponential, `GatShare`). In
`gsc_of_glProv`, a bound of the size of the certificate's code by `k`: the
judgements of a derivation are the goals `check` builds, which the tree
checker need not read in full (the lower bound of `GatCostSize` counts nodes,
not goal sizes), and substitution can make goals larger than the input; so the
general implication is stated with the certificate's size as a parameter. The
constants are generous: degree 5 is what this proof gives, not a measured
growth, and 40 is a threshold from which the comparison is proved (this bound
already falls below the exponential one at 39), not where the actual costs
cross; the tree is not run here. The certificate compared is the particular one of
`GatShareMon`; nothing here bounds the cost of other accepted certificates of
the same judgement.
-/
import TreeCalculus.GatShareTree
import TreeCalculus.GatShareMon

namespace TreeCalculus
namespace Gat
open Examples

/-! ## Sizes of the codes -/

theorem gscRepSz : ∀ a : Nat, Tree.gcSz (gtCtx (List.replicate a Mon.M)) = 4 * a + 1
  | 0 => rfl
  | a + 1 => by
    have ih := gscRepSz a
    have hM : Tree.gcSz (gtSrt Mon.M) = 3 := rfl
    show Tree.gcSz (.fork (gtSrt Mon.M) (gtCtx (List.replicate a Mon.M))) = _
    simp only [Tree.gcSz, hM, ih] <;> omega

theorem gscTeleSz (a b : Nat) : Tree.gcSz (gtJ (gshTeleJ a b)) = 4 * (a + b) + 5 := by
  show Tree.gcSz (.fork (Tree.num 0)
    (.fork (gtCtx (List.replicate a Mon.M)) (gtCtx (List.replicate b Mon.M)))) = _
  simp only [Tree.gcSz, Tree.gcSz_num, gscRepSz] <;> omega

theorem gscSortSz (a : Nat) : Tree.gcSz (gtJ (gshSortJ a)) = 4 * a + 8 := by
  have hM : Tree.gcSz (gtSrt Mon.M) = 3 := rfl
  show Tree.gcSz (.fork (Tree.num 1) (.fork (gtCtx (List.replicate a Mon.M)) (gtSrt Mon.M))) = _
  simp only [Tree.gcSz, Tree.gcSz_num, gscRepSz, hM] <;> omega

theorem gscArgsSz (a : Nat) : Tree.gcSz (gtJ (gshArgsJ a)) = 4 * a + 14 := by
  show Tree.gcSz (.fork (Tree.num 5)
    (.fork (gtCtx (List.replicate a Mon.M)) (.fork .leaf (.fork .leaf .leaf)))) = _
  simp only [Tree.gcSz, Tree.gcSz_num, gscRepSz] <;> omega

theorem gscEntry_sz (J : Judgement) (r : GshRule) :
    Tree.gcSz (gscEntry (J, r)) = Tree.gcSz (gtJ J) + Tree.gcSz (gscRule r) + 1 := by
  show Tree.gcSz (.fork (gtJ J) (gscRule r)) = _
  simp only [Tree.gcSz]

/-- Every entry of the row `gshRow a b` has at most `4 (a + b) + 10` nodes. -/
theorem gscRow_sz : ∀ (b a : Nat) (x : Judgement × GshRule), x ∈ gshRow a b →
    Tree.gcSz (gscEntry x) ≤ 4 * (a + b) + 10
  | 0, a, x, hx => by
    have hx' : x = (gshTeleJ a 0, .teleNil) := List.mem_singleton.1 hx
    subst hx'
    have hr : Tree.gcSz (gscRule .teleNil) = 3 := rfl
    rw [gscEntry_sz, gscTeleSz, hr]
    omega
  | b + 1, a, x, hx => by
    rcases List.mem_append.1 hx with hx' | hx'
    · have := gscRow_sz b (a + 1) x hx'
      omega
    · have hx'' : x = (gshTeleJ a (b + 1), .teleCons) := List.mem_singleton.1 hx'
      subst hx''
      have hr : Tree.gcSz (gscRule .teleCons) = 4 := rfl
      rw [gscEntry_sz, gscTeleSz, hr]
      omega

/-- Every entry of level `s` has at most `4s + 35` nodes. -/
theorem gscLevel_sz (s : Nat) (x : Judgement × GshRule) (hx : x ∈ gshLevel s) :
    Tree.gcSz (gscEntry x) ≤ 4 * s + 35 := by
  rcases List.mem_append.1 hx with hx' | hx'
  · have := gscRow_sz s 0 x hx'
    omega
  · rcases List.mem_cons.1 hx' with hx'' | hx''
    · subst hx''
      have hr : Tree.gcSz (gscRule .argsNil) = 20 := rfl
      rw [gscEntry_sz, gscArgsSz, hr]
      omega
    · have h3 : x = (gshSortJ s, .sortSym) := List.mem_singleton.1 hx''
      subst h3
      have hr : Tree.gcSz (gscRule .sortSym) = 5 := rfl
      rw [gscEntry_sz, gscSortSz, hr]
      omega

/-- **Every entry of the code of `gshMonCert n` has at most `4n + 35` nodes.** -/
theorem gscMonCert_sz : ∀ (n : Nat) (x : Judgement × GshRule), x ∈ gshMonCert n →
    Tree.gcSz (gscEntry x) ≤ 4 * n + 35
  | 0, x, hx => gscLevel_sz 0 x hx
  | n + 1, x, hx => by
    rcases List.mem_append.1 hx with hx' | hx'
    · have := gscMonCert_sz n x hx'
      omega
    · exact gscLevel_sz (n + 1) x hx'

/-- A certificate whose entries have at most `B` nodes has a code of at most
`N (B + 1) + 1` nodes. -/
theorem gscCert_sz_le (B : Nat) : ∀ c : GshCert, (∀ x ∈ c, Tree.gcSz (gscEntry x) ≤ B) →
    Tree.gcSz (gscCert c) ≤ c.length * (B + 1) + 1
  | [], _ => by
    show Tree.gcSz .leaf ≤ _
    simp [Tree.gcSz]
  | x :: c, h => by
    have ih := gscCert_sz_le B c (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    show Tree.gcSz (.fork (gscEntry x) (gscCert c)) ≤ _
    simp only [Tree.gcSz, List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

/-- The largest declaration of monoids has at most 100 nodes. -/
theorem gscMon_maxDecl : gcMaxDecl Mon.pres ≤ 100 := by decide +kernel

/-! ## The cost on the monoid contexts -/

/-- The arithmetic: the bound of `gscCheckT_upper` for `N` entries and code
size `s`, with `2N ≤ (n + 1)(n + 6)` and `s ≤ N (4n + 39) + 1`, is at most
`40,000,000 (n + 1)⁵`. -/
theorem gscMonPoly (n N s D : Nat) (hN : 2 * N ≤ (n + 1) * (n + 6))
    (hs : s ≤ N * (4 * n + 39) + 1) (hD : D ≤ 100) :
    437 * (N * (1300 + 40 * D + 160 * s) + 40) + 18 ≤ 40000000 * (n + 1) ^ 5 := by
  have hA : (n + 1) * (n + 6) ≤ (n + 1) * (6 * (n + 1)) := Nat.mul_le_mul_left (n + 1) (by omega)
  have hB : (n + 1) * (6 * (n + 1)) = 6 * ((n + 1) * (n + 1)) := Nat.mul_left_comm (n + 1) 6 (n + 1)
  have hN3 : N ≤ 3 * ((n + 1) * (n + 1)) := by omega
  have hM1 : N * (4 * n + 39) ≤ N * (39 * (n + 1)) := Nat.mul_le_mul_left N (by omega)
  have hM2 : N * (39 * (n + 1)) = 39 * (N * (n + 1)) := Nat.mul_left_comm N 39 (n + 1)
  have hM3 : N * (n + 1) ≤ 3 * ((n + 1) * (n + 1)) * (n + 1) := Nat.mul_le_mul_right (n + 1) hN3
  have hM4 : 3 * ((n + 1) * (n + 1)) * (n + 1) = 3 * ((n + 1) * (n + 1) * (n + 1)) :=
    Nat.mul_assoc 3 ((n + 1) * (n + 1)) (n + 1)
  have hQ1 : 1 * 1 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hC1 : 1 * 1 * 1 ≤ (n + 1) * (n + 1) * (n + 1) := Nat.mul_le_mul hQ1 (by omega)
  have hper : 1300 + 40 * D + 160 * s ≤ 24180 * ((n + 1) * (n + 1) * (n + 1)) := by omega
  have hP1 : N * (1300 + 40 * D + 160 * s) ≤
      3 * ((n + 1) * (n + 1)) * (24180 * ((n + 1) * (n + 1) * (n + 1))) := Nat.mul_le_mul hN3 hper
  have hP2 : 3 * ((n + 1) * (n + 1)) * (24180 * ((n + 1) * (n + 1) * (n + 1))) =
      3 * (24180 * ((n + 1) * (n + 1) * ((n + 1) * (n + 1) * (n + 1)))) :=
    (Nat.mul_assoc 3 _ _).trans (congrArg (3 * ·) (Nat.mul_left_comm _ 24180 _))
  have hF : (n + 1) * (n + 1) * ((n + 1) * (n + 1) * (n + 1)) = (n + 1) ^ 5 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hF1 : 1 * 1 * (1 * 1 * 1) ≤ (n + 1) * (n + 1) * ((n + 1) * (n + 1) * (n + 1)) :=
    Nat.mul_le_mul hQ1 hC1
  rw [hF] at hP2 hF1
  omega

/-- **The shared checker tree accepts the context of `n` copies of `M` within
`40,000,000 (n + 1)⁵` steps.** -/
theorem gscMon_cost (n : Nat) :
    ∃ m, Tree.EvalC gscCheckT (gscEnc Mon.pres (gshMonCert n)) Tree.tt m ∧
      m ≤ 40000000 * (n + 1) ^ 5 := by
  obtain ⟨m, hm, hle⟩ := gscCheckT_upper Mon.pres (gshMonCert n)
  rw [(gshMon_shared n).1] at hm
  refine ⟨m, hm, Nat.le_trans hle ?_⟩
  have hs := gscCert_sz_le (4 * n + 35) (gshMonCert n) (gscMonCert_sz n)
  have hs' : (gshMonCert n).length * (4 * n + 35 + 1) ≤ (gshMonCert n).length * (4 * n + 39) :=
    Nat.mul_le_mul_left _ (by omega)
  exact gscMonPoly n _ _ _ (Nat.le_of_eq (gshMonCert_length n)) (by omega) gscMon_maxDecl

/-- **With sharing, the context of `n` copies is provable within a polynomial
budget of tree steps.** -/
theorem gscMon_provT (n : Nat) :
    gscProvT Mon.pres (40000000 * (n + 1) ^ 5) (.ctx (List.replicate n Mon.M)) := by
  obtain ⟨m, hm, hle⟩ := gscMon_cost n
  exact ⟨gshMonCert n, (gshMon_shared n).2.1, m, hle, hm⟩

/-- Every budget `k ≥ 40,000,000 (n + 1)⁵` reaches the context of `n` copies with sharing … -/
theorem gscMon_reach {k n : Nat} (h : 40000000 * (n + 1) ^ 5 ≤ k) :
    gscProvT Mon.pres k (.ctx (List.replicate n Mon.M)) :=
  gscProvT_mono (gscMon_provT n) h

/-- … while with tree derivations a budget `k` reaches it only if
`10000 · 2ⁿ ≤ k + 7482`. -/
theorem gscMon_tree_reach {k n : Nat} (h : glProv Mon.pres k (.ctx (List.replicate n Mon.M))) :
    10000 * 2 ^ n ≤ k + 7482 := by
  have := gzMonCtx_budget h
  omega

/-! ## Polynomial below exponential from 40 on -/

theorem gscPolyExp_aux : ∀ k : Nat, 40000000 * (k + 41) ^ 5 < 2500 * (4 * 2 ^ (k + 40) - 3) + 18
  | 0 => by decide +kernel
  | k + 1 => by
    have ih := gscPolyExp_aux k
    have h1 : (8 * (k + 1 + 41)) ^ 5 ≤ (9 * (k + 41)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    rw [Nat.mul_pow, Nat.mul_pow] at h1
    have h8 : (8 : Nat) ^ 5 = 32768 := by decide
    have h9 : (9 : Nat) ^ 5 = 59049 := by decide
    rw [h8, h9] at h1
    have h2 : 2 ^ (k + 1 + 40) = 2 ^ (k + 40) * 2 := by
      have e : k + 1 + 40 = (k + 40) + 1 := by omega
      rw [e]
      exact Nat.pow_succ _ _
    rw [h2]
    omega

/-- **From `n = 40` on, the polynomial bound is below the exponential lower bound.** -/
theorem gscPolyExp {n : Nat} (hn : 40 ≤ n) :
    40000000 * (n + 1) ^ 5 < 2500 * (4 * 2 ^ n - 3) + 18 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 40 := ⟨n - 40, by omega⟩
  have := gscPolyExp_aux k
  rwa [show k + 40 + 1 = k + 41 by omega]

/-- **Sharing against trees, in tree steps**: for `n ≥ 40`, the context of `n`
copies of `M` is provable with sharing within `40,000,000 (n + 1)⁵` steps, and
not provable by the tree checker within the same budget. -/
theorem gscMon_contrast {n : Nat} (hn : 40 ≤ n) :
    gscProvT Mon.pres (40000000 * (n + 1) ^ 5) (.ctx (List.replicate n Mon.M)) ∧
    ¬ glProv Mon.pres (40000000 * (n + 1) ^ 5) (.ctx (List.replicate n Mon.M)) := by
  refine ⟨gscMon_provT n, fun h => ?_⟩
  have h1 := gzMonCtx_budget h
  have h2 := gscPolyExp hn
  omega

/-- For `n ≥ 40`, every accepting run of `gxCheckT` on any derivation of the
context of `n` copies costs more than the shared tree's bound. -/
theorem gscMon_runs {n m : Nat} {d : Deriv} (hn : 40 ≤ n)
    (h : Tree.EvalC gxCheckT (gtEnc Mon.pres (.ctx (List.replicate n Mon.M)) d) Tree.tt m) :
    40000000 * (n + 1) ^ 5 < m := by
  have h1 := gzMonCtx_cost h
  have h2 := gscPolyExp hn
  omega

/-! ## Against `glProv` -/

/-- **Tree provability gives shared provability, with explicit costs**: a
judgement provable by `gxCheckT` within `k` steps has an accepted certificate
of at most `(k − 18) / 2500` entries, which `gscCheckT` accepts within the
bound of `gscCheckT_upper`. -/
theorem gsc_of_glProv {P : Pres} {k : Nat} {J : Judgement} (h : glProv P k J) :
    ∃ c : GshCert, gshCheck P c = true ∧ J ∈ gshJs c ∧ 2500 * c.length + 18 ≤ k ∧
      gscProvT P (437 * (c.length * (1300 + 40 * gcMaxDecl P + 160 * Tree.gcSz (gscCert c)) + 40) + 18)
        J := by
  obtain ⟨d, hd, hk⟩ := gzProv_size h
  obtain ⟨c, hc, hJ, hl⟩ := gshOfCheck hd
  exact ⟨c, hc, hJ, by omega, gscProvT_of_check hc hJ⟩

/-- **For the monoid contexts, in closed form**: provability by `gxCheckT`
within `k` gives `2ⁿ ≤ k`, and provability with sharing within
`40,000,000 (log₂ k + 1)⁵` tree steps. -/
theorem gscMon_of_glProv {k n : Nat} (h : glProv Mon.pres k (.ctx (List.replicate n Mon.M))) :
    2 ^ n ≤ k ∧
      gscProvT Mon.pres (40000000 * (Nat.log2 k + 1) ^ 5) (.ctx (List.replicate n Mon.M)) := by
  have h1 := gscMon_tree_reach h
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hk : 2 ^ n ≤ k := by omega
  have hn : n ≤ Nat.log2 k := (Nat.le_log2 (by omega)).2 hk
  exact ⟨hk, gscProvT_mono (gscMon_provT n)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5))⟩

end Gat
end TreeCalculus

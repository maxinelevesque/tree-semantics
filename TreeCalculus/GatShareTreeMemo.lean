/-
# Memo, then the shared tree: the exponential derivations checked in polynomial tree steps

`GatShareMemo` runs a memoized checker (`gshMemo`, a Lean function) on tree
derivations: on every accepted tree derivation of the context of `n` copies of
`M`, which has at least `4 · 2ⁿ − 3` nodes, it makes at most `(n + 1)(n + 6) + 1`
node visits and writes out an accepted shared certificate of at most
`(n + 1)(n + 6) / 2` entries (`gshMemo_mon`). Here that certificate is handed
to the shared checker tree `gscCheckT` of `GatShareTree`, which accepts it
within `40,000,000 · (n + 1)⁵` steps of `EvalC` (`gscMemo_mon`).

So the pipeline "memoize the tree derivation, then check the table as a tree"
turns every one of the exponentially large accepted derivations into a
polynomial amount of tree work for the checking step, whereas `gxCheckT`
itself needs at least `2500 (4 · 2ⁿ − 3) + 18` steps on each of them
(`gzMonCtx_cost`), more than this bound from `n = 40` on (`gscMemo_contrast`).

**Why the bound holds for every such derivation, not only the canonical one.**
The memo adds only judgements of the grid `gshGrid n` (`gshMemo_spec`), and
their codes have at most `4n + 14` nodes (`gscGrid_sz`). The rule written next
to a judgement is the rule of the derivation node, which is whatever the
input says; but an accepted entry's rule must apply to its judgement
(`gscEntries_ok`), and on the telescope, sort and argument judgements of the
grid only rules without data apply, whose codes have at most 23 nodes
(`gscRule_grid`). So every entry has at most `4n + 38` nodes, and the bound of
`GatShareMon`'s certificate goes through (`gscMonPoly`).

* `gscEntries_ok`                 an accepted entry's own rule applies to its judgement
* `gscGrid_cases`, **`gscGrid_sz`**, **`gscRule_grid`**
* **`gscMemo_mon`**               **on every accepted tree derivation `d` of the context of `n`
                                  copies: the memo returns `(c, v)` with `v ≤ (n + 1)(n + 6) + 1`,
                                  and `gscCheckT` accepts `c` within `40000000 * (n + 1) ^ 5` steps,
                                  while `4 · 2ⁿ ≤ |d| + 3`**
* **`gscMemo_contrast`**          for `n ≥ 40`, every accepting run of `gxCheckT` on `d` costs more

Not proved here, and the reason this is weaker than what was asked. The memo
is a Lean function; it is not compiled to a tree, so its own work (the node
visits, the lookups in its table, and computing its fuel `|d| + 1`, which
traverses the whole exponential derivation) is not counted in tree steps; only
the check of the table it writes is. disp's memoizing evaluator (`EvalMS` of
`Optimal`) is not run on `gxCheckT` here (`GatMemoCheck*` does): that would need a simulation of `EvalMS`
through compiled first-order code, as `GatCostSim` does for `EvalC`, which is
not done. In that setting a repeated first-order call `f a` is one tree
application of the fixed entry closure of `f` to `a`, so a memo keyed on
applications would answer it, but no theorem here says so. Nothing here bounds
the memo's tree derivations from below beyond `gzMonCtx_cost`.
-/
import TreeCalculus.GatShareTreeMon
import TreeCalculus.GatShareMemo

namespace TreeCalculus
namespace Gat
open Examples

/-- **The rule of an accepted entry applies to its judgement.** -/
theorem gscEntries_ok {P : Pres} : ∀ (c : GshCert) {K : List Judgement},
    gshCheckFrom P K c = true → ∀ (J : Judgement) (r : GshRule), (J, r) ∈ c →
      ∃ ps, gshPrems P r J = some ps
  | [], _, _, J, r, he => by simp at he
  | (J', r') :: c, K, h, J, r, he => by
    simp only [gshCheckFrom, Bool.and_eq_true] at h
    rcases List.mem_cons.1 he with he | he
    · cases he
      obtain ⟨ps, hps, _⟩ := gshOK_iff.1 h.1
      exact ⟨ps, hps⟩
    · exact gscEntries_ok c h.2 J r he

/-- The judgements of the grid: telescopes, sorts and argument lists. -/
theorem gscGrid_cases {n : Nat} {J : Judgement} (hJ : J ∈ gshGrid n) :
    (∃ a b, a + b ≤ n ∧ J = gshTeleJ a b) ∨ (∃ a, a ≤ n ∧ J = gshSortJ a) ∨
      (∃ a, a ≤ n ∧ J = gshArgsJ a) := by
  simp only [gshGrid, List.mem_append, List.mem_map, List.mem_range] at hJ
  rcases hJ with hJ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact Or.inl (gshTri_mem n J hJ)
  · exact Or.inr (Or.inl ⟨a, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨a, by omega, rfl⟩)

/-- **A judgement of the grid has a code of at most `4n + 14` nodes.** -/
theorem gscGrid_sz {n : Nat} {J : Judgement} (hJ : J ∈ gshGrid n) :
    Tree.gcSz (gtJ J) ≤ 4 * n + 14 := by
  rcases gscGrid_cases hJ with ⟨a, b, hab, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [gscTeleSz]; omega
  · rw [gscSortSz]; omega
  · rw [gscArgsSz]; omega

/-- **A rule that applies to a judgement of the grid has a code of at most 23
nodes**: the rules with data (a sort, a term, an axiom and a substitution)
apply only to typings and equations. -/
theorem gscRule_grid {n : Nat} {r : GshRule} {J : Judgement} {ps : List Judgement}
    (hJ : J ∈ gshGrid n) (h : gshPrems Mon.pres r J = some ps) : Tree.gcSz (gscRule r) ≤ 23 := by
  have hform := gscGrid_cases hJ
  cases r <;> first
    | decide
    | (exfalso; rcases hform with ⟨a, b, _, rfl⟩ | ⟨a, _, rfl⟩ | ⟨a, _, rfl⟩ <;>
         simp [gshPrems, gshTeleJ, gshSortJ, gshArgsJ] at h)

/-- **Memo, then the shared tree**: on every accepted tree derivation of the
context of `n` copies of `M`, the memoized checker makes at most
`(n + 1)(n + 6) + 1` node visits and writes a certificate that `gscCheckT`
accepts within `40,000,000 (n + 1)⁵` steps, while the derivation has at least
`4 · 2ⁿ − 3` nodes. -/
theorem gscMemo_mon {n : Nat} {d : Deriv}
    (h : check Mon.pres (.ctx (List.replicate n Mon.M)) d = true) :
    ∃ c v, gshMemo Mon.pres (gxDerivSize d + 1) [] (.ctx (List.replicate n Mon.M)) d =
        some (c, v) ∧
      v ≤ (n + 1) * (n + 6) + 1 ∧ 4 * 2 ^ n ≤ gxDerivSize d + 3 ∧
      Judgement.ctx (List.replicate n Mon.M) ∈ gshJs c ∧
      ∃ m, Tree.EvalC gscCheckT (gscEnc Mon.pres c) Tree.tt m ∧ m ≤ 40000000 * (n + 1) ^ 5 := by
  obtain ⟨c, v, hm, hc, hJ, hlen, hv, hnodes⟩ := gshMemo_mon h
  obtain ⟨c', hc_eq, -, -, hcount⟩ :=
    gshMemo_spec (Inv := fun J => J ∈ gshGrid n) (ρ := gshRank n)
      (fun r J ps hJ hp => gshGrid_step n r J ps hJ hp) _ [] _ d c v hm
  obtain ⟨-, hx, -⟩ := hcount (gshGrid_tele (a := 0) (b := n) (by omega))
  have e : c = c' := by simpa using hc_eq
  have hx' : ∀ x ∈ gshJs c, x ∈ gshGrid n := fun x hxc => (hx x (e ▸ hxc)).1
  have hent : ∀ x ∈ c, Tree.gcSz (gscEntry x) ≤ 4 * n + 38 := by
    intro x hxc
    obtain ⟨J, r⟩ := x
    obtain ⟨ps, hps⟩ := gscEntries_ok c hc J r hxc
    have hg : J ∈ gshGrid n := hx' J (List.mem_map_of_mem hxc)
    rw [gscEntry_sz]
    have h1 := gscGrid_sz hg
    have h2 := gscRule_grid hg hps
    omega
  refine ⟨c, v, hm, hv, hnodes, hJ, ?_⟩
  obtain ⟨m, hm', hle⟩ := gscCheckT_upper Mon.pres c
  rw [hc] at hm'
  refine ⟨m, hm', Nat.le_trans hle ?_⟩
  have hs := gscCert_sz_le (4 * n + 38) c hent
  have hs' : c.length * (4 * n + 38 + 1) ≤ c.length * (4 * n + 39) :=
    Nat.mul_le_mul_left _ (by omega)
  exact gscMonPoly n _ _ _ hlen (by omega) gscMon_maxDecl

/-- For `n ≥ 40`, the tree checker pays more on the derivation than the shared
tree on the memo's table. -/
theorem gscMemo_contrast {n m : Nat} {d : Deriv} (hn : 40 ≤ n)
    (h : Tree.EvalC gxCheckT (gtEnc Mon.pres (.ctx (List.replicate n Mon.M)) d) Tree.tt m) :
    ∃ c v m', gshMemo Mon.pres (gxDerivSize d + 1) [] (.ctx (List.replicate n Mon.M)) d =
        some (c, v) ∧ Tree.EvalC gscCheckT (gscEnc Mon.pres c) Tree.tt m' ∧ m' < m := by
  obtain ⟨c, v, hm, -, -, -, m', hm', hle⟩ := gscMemo_mon (gxCheckT_tt.1 h.eval)
  have := gscMon_runs hn h
  exact ⟨c, v, m', hm, hm', by omega⟩

end Gat
end TreeCalculus

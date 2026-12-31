/-
# disp's memo checks the exponential monoid derivations in cubic time

In the theory of monoids every accepted tree derivation of the context of
`n` copies of `M` has at least `4 · 2ⁿ − 3` nodes (`gzMonCtx_nodes`), and the
checker tree `gxCheckT` pays at least 2,500 `EvalC` steps per node
(`gzMonCtx_cost`). The nodes repeat: the derivation of `T(a, b + 1)` (the
telescope `M` (`a` times) `⊢ M` (`b + 1` times)) contains the derivation of
`S(a)` (`M` in the context of `a` copies), which contains one of the context
`T(0, a)` again. Here disp's memoizing evaluator (`EvalMS`, from the empty
table) is run on the checker tree applied to such a derivation, and its count
is bounded by a cubic polynomial in `n`.

**Every accepted derivation is the canonical one.** In monoids each of the
judgements `T(a, b)`, `S(a)`, `A(a)` (the empty argument list in the context
of `a` copies) has exactly one rule, and the nodes record nothing, so each
has exactly one accepted derivation: `gmoDT a b`, `gmoDS a`, `gmoDA a`
(`gmoMon_unique`). The canonical derivation of `T(a, b + 1)` is
`teleCons (gmoDS a) (gmoDT (a + 1) b)` (`gmoDT_succ`), `gmoDS a` is
`sortSym (gmoDA a)` and `gmoDA a` is `argsNil (gmoDT 0 a)`.

**The cover.** `gmoMonF n` pairs every judgement of `gshGrid n` (the
`(n + 1)(n + 6) / 2` judgements `T(a, b)` with `a + b ≤ n`, `S(a)` and `A(a)`
with `a ≤ n`, of `GatShareMemo`) with its canonical derivation. It is closed
under premises (`gmoMonF_closed`), and at each member the checker's node
costs at most `437 (gcLoc + 100) + 18 ≤ 69,920 n + 2,254,938` tree steps
outside its hits (`gmoMon_weight`; the goals have codes of at most
`4n + 14` nodes, `gmoMon_goalSz`).

**The bound** (`gmoMon_memo`). For every accepted derivation `d` of the
context of `n` copies of `M`, the memoizing evaluator runs the checker tree
on `gtEnc Mon.pres (ctx (Mⁿ)) d`, accepts, and its count is at most

  `(n + 1)(n + 6)(34,960 n + 1,127,469)`,

cubic in `n`, while every `EvalC` run of the same tree costs at least
`2500 (4 · 2ⁿ − 3) + 18`. So repeated sub-derivations do produce repeated
applications of the checker tree to the same code, and the memo answers
them (see `GatMemoCheckRules` for why the compiled checker does not thread
state that would prevent it).

**Budgeted provability with the memo** (`gmoProv`): some derivation of `J`
is accepted by the checker tree within `k` dispatches of the memoizing
evaluator from the empty table. It is sound (`gmoProv_sound`), and the
context of `n` copies is provable within the cubic budget above
(`gmoProv_mon`). At `n = 20` that budget, 997,361,274, is below the
10,485,752,518 `EvalC` steps that `glProv` would need (`gmoMon_contrast`).

* `gmoTeleAux`, **`gmoDT`**, `gmoDS`, `gmoDA`, `gmoDT_zero`, **`gmoDT_succ`**
* **`gmoMon_unique`**              each of `T(a, b)`, `S(a)`, `A(a)` has exactly the canonical
                                   accepted derivation
* `gmoKids_T0`, `gmoKids_TS`, `gmoKids_S`, `gmoKids_A`   the premises of the canonical nodes
* `gmoCanon`, **`gmoMonF`**, `gmoMonF_len`, **`gmoMonF_closed`**
* `gmoCtxSz`, `gmoMon_goalSz`, `gmoMon_maxDecl`, **`gmoMon_weight`**
* **`gmoMon_memo`**                **`check Mon.pres (ctx (Mⁿ)) d = true →
                                   (∃ m M', EvalMS .app [] gxCheckT (gtEnc …) tt m M') ∧
                                   ∀ r m M', EvalMS .app [] gxCheckT (gtEnc …) r m M' →
                                   m ≤ (n + 1) (n + 6) (34960 n + 1127469)`**
* **`gmoProv`**, `gmoProv_sound`, **`gmoProv_mon`**, **`gmoMon_contrast`**

What is counted. The count is `EvalMS`'s: one per dispatch on a fork head,
lookups and insertions free whatever the size of the keys (the keys here are
codes of the whole presentation, judgement and derivation). That is the
repository's model of disp's memo (`Optimal`); a real memo table that hashes
or compares such keys pays for it, and nothing here measures that.

Not proved here. Only an upper bound: how close the memoizing evaluator
comes to it is not measured, and the constant is generous (the per-node
bound of `GatCostFO` is 200 to 550 times the measured costs). The lower bound
on disp's count with the memo off is in `GatMemoCheckLower`, not here; the
contrast proved here is with `EvalC`. The result is for this family, whose
judgements each have one derivation; for a derivation without repeated
sub-derivations at repeated goals the memo saves nothing on the checker's
nodes (`gmoCheckT_memo` then sums over all of them).
-/
import TreeCalculus.GatMemoCheckRules
import TreeCalculus.GatShareMemo

namespace TreeCalculus
namespace Gat
open Examples

/-! ## The canonical derivations -/

/-- `gmoTeleAux s b` is the canonical derivation of `T(s − b, b)` (for
`b ≤ s`); indexing by the total `s` makes the recursion lexicographic. -/
def gmoTeleAux : Nat → Nat → Deriv
  | _, 0 => .teleNil
  | s, b + 1 =>
    if b < s then .teleCons (.sortSym (.argsNil (gmoTeleAux (s - (b + 1)) (s - (b + 1)))))
      (gmoTeleAux s b)
    else .teleNil
termination_by s b => (s, b)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- The canonical derivation of `M` (`a` times) `⊢ M` (`b` times). -/
def gmoDT (a b : Nat) : Deriv := gmoTeleAux (a + b) b

/-- The canonical derivation of the empty argument list in the context of
`a` copies. -/
def gmoDA (a : Nat) : Deriv := .argsNil (gmoDT 0 a)

/-- The canonical derivation of `M` in the context of `a` copies. -/
def gmoDS (a : Nat) : Deriv := .sortSym (gmoDA a)

theorem gmoDT_zero (a : Nat) : gmoDT a 0 = .teleNil := by
  simp only [gmoDT, gmoTeleAux]

theorem gmoDT_succ (a b : Nat) : gmoDT a (b + 1) = .teleCons (gmoDS a) (gmoDT (a + 1) b) := by
  simp only [gmoDT, gmoDS, gmoDA, gmoTeleAux]
  split
  · have e1 : a + (b + 1) - (b + 1) = a := by omega
    have e2 : 0 + a = a := by omega
    have e3 : a + 1 + b = a + (b + 1) := by omega
    rw [e1, e2, e3]
  · omega

/-! ## Every accepted derivation is the canonical one -/

/-- **Uniqueness.** In monoids, `T(a, b)`, `S(a)` and `A(a)` each have exactly
one accepted derivation, the canonical one. -/
theorem gmoMon_unique : ∀ d : Deriv,
    (∀ a b, check Mon.pres (gshTeleJ a b) d = true → d = gmoDT a b) ∧
    (∀ a, check Mon.pres (gshSortJ a) d = true → d = gmoDS a) ∧
    (∀ a, check Mon.pres (gshArgsJ a) d = true → d = gmoDA a) := by
  intro d
  induction d with
  | teleNil =>
    refine ⟨fun a b h => ?_, fun a h => by simp [check, gshSortJ] at h,
      fun a h => by simp [check, gshArgsJ] at h⟩
    cases b with
    | zero => exact (gmoDT_zero a).symm
    | succ b => simp [check, gshTeleJ, List.replicate_succ] at h
  | teleCons dA dΔ ihA ihΔ =>
    refine ⟨fun a b h => ?_, fun a h => by simp [check, gshSortJ] at h,
      fun a h => by simp [check, gshArgsJ] at h⟩
    cases b with
    | zero => simp [check, gshTeleJ] at h
    | succ b =>
      simp only [gshTeleJ, List.replicate_succ, check, Bool.and_eq_true] at h
      have h2 := h.2
      rw [← gcRep_snoc] at h2
      rw [ihA.2.1 a h.1, ihΔ.1 (a + 1) b h2, gmoDT_succ]
  | sortSym dσ ih =>
    refine ⟨fun a b h => by simp [check, gshTeleJ] at h, fun a h => ?_,
      fun a h => by simp [check, gshArgsJ] at h⟩
    have h' : check Mon.pres (gshArgsJ a) dσ = true := by
      simpa [check, gshSortJ, gshArgsJ, Mon.M, Mon.pres] using h
    show Deriv.sortSym dσ = Deriv.sortSym (gmoDA a)
    rw [ih.2.2 a h']
  | argsNil dΓ ih =>
    refine ⟨fun a b h => by simp [check, gshTeleJ] at h, fun a h => by simp [check, gshSortJ] at h,
      fun a h => ?_⟩
    have h' : check Mon.pres (gshTeleJ 0 a) dΓ = true := by
      simpa [check, gshArgsJ, gshTeleJ, Judgement.ctx] using h
    show Deriv.argsNil dΓ = Deriv.argsNil (gmoDT 0 a)
    rw [ih.1 0 a h']
  | _ =>
    exact ⟨fun a b h => by simp [check, gshTeleJ] at h, fun a h => by simp [check, gshSortJ] at h,
      fun a h => by simp [check, gshArgsJ] at h⟩

/-! ## The premises of the canonical nodes -/

theorem gmoKids_T0 (a : Nat) : gmoKids Mon.pres (gshTeleJ a 0) (gmoDT a 0) = [] := by
  simp [gmoDT_zero, gmoKids]

theorem gmoKids_TS (a b : Nat) :
    gmoKids Mon.pres (gshTeleJ a (b + 1)) (gmoDT a (b + 1)) =
      [(gshSortJ a, gmoDS a), (gshTeleJ (a + 1) b, gmoDT (a + 1) b)] := by
  rw [gmoDT_succ]
  show gmoKids Mon.pres (.tele (List.replicate a Mon.M) (Mon.M :: List.replicate b Mon.M))
    (.teleCons (gmoDS a) (gmoDT (a + 1) b)) = _
  simp only [gmoKids, gshSortJ, gshTeleJ]
  rw [gcRep_snoc]

theorem gmoKids_S (a : Nat) :
    gmoKids Mon.pres (gshSortJ a) (gmoDS a) = [(gshArgsJ a, gmoDA a)] := by
  simp [gmoKids, gmoDS, gshSortJ, gshArgsJ, Mon.M, Mon.pres]

theorem gmoKids_A (a : Nat) :
    gmoKids Mon.pres (gshArgsJ a) (gmoDA a) = [(gshTeleJ 0 a, gmoDT 0 a)] := by
  simp [gmoKids, gmoDA, gshArgsJ, gshTeleJ, Judgement.ctx]

/-! ## The cover -/

/-- The canonical derivation of a judgement of the grid, read off its shape. -/
def gmoCanon : Judgement → Deriv
  | .tele Γ Δ => gmoDT Γ.length Δ.length
  | .sort Γ _ => gmoDS Γ.length
  | .args Γ _ _ _ => gmoDA Γ.length
  | _ => .teleNil

theorem gmoCanon_T (a b : Nat) : gmoCanon (gshTeleJ a b) = gmoDT a b := by
  simp [gmoCanon, gshTeleJ]

theorem gmoCanon_S (a : Nat) : gmoCanon (gshSortJ a) = gmoDS a := by
  simp [gmoCanon, gshSortJ]

theorem gmoCanon_A (a : Nat) : gmoCanon (gshArgsJ a) = gmoDA a := by
  simp [gmoCanon, gshArgsJ]

/-- **The cover**: the judgements of the grid, each with its canonical
derivation. -/
def gmoMonF (n : Nat) : List (Judgement × Deriv) := (gshGrid n).map fun J => (J, gmoCanon J)

theorem gmoMonF_len (n : Nat) : 2 * (gmoMonF n).length = (n + 1) * (n + 6) := by
  simp only [gmoMonF, List.length_map]; exact gshGrid_len n

theorem gmoMonF_mem {n : Nat} {J : Judgement} (h : J ∈ gshGrid n) : (J, gmoCanon J) ∈ gmoMonF n :=
  List.mem_map.2 ⟨J, h, rfl⟩

/-- The grid, by shape. -/
theorem gmoGrid_cases {n : Nat} {J : Judgement} (hJ : J ∈ gshGrid n) :
    (∃ a b, a + b ≤ n ∧ J = gshTeleJ a b) ∨ (∃ a, a ≤ n ∧ J = gshSortJ a) ∨
      (∃ a, a ≤ n ∧ J = gshArgsJ a) := by
  simp only [gshGrid, List.mem_append, List.mem_map, List.mem_range] at hJ
  rcases hJ with hJ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact Or.inl (gshTri_mem n J hJ)
  · exact Or.inr (Or.inl ⟨a, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨a, by omega, rfl⟩)

/-- **The cover is closed under premises.** -/
theorem gmoMonF_closed (n : Nat) :
    ∀ q ∈ gmoMonF n, ∀ k ∈ gmoKids Mon.pres q.1 q.2, k ∈ gmoMonF n := by
  intro q hq k hk
  obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hq
  rcases gmoGrid_cases hJ with ⟨a, b, hab, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · simp only [gmoCanon_T] at hk
    cases b with
    | zero => rw [gmoKids_T0] at hk; cases hk
    | succ b =>
      rw [gmoKids_TS] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · have := gmoMonF_mem (gshGrid_sort (n := n) (a := a) (by omega))
        rwa [gmoCanon_S] at this
      · have := gmoMonF_mem (gshGrid_tele (n := n) (a := a + 1) (b := b) (by omega))
        rwa [gmoCanon_T] at this
  · simp only [gmoCanon_S] at hk
    rw [gmoKids_S] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    have := gmoMonF_mem (gshGrid_args (n := n) (a := a) ha)
    rwa [gmoCanon_A] at this
  · simp only [gmoCanon_A] at hk
    rw [gmoKids_A] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    have := gmoMonF_mem (gshGrid_tele (n := n) (a := 0) (b := a) (by omega))
    rwa [gmoCanon_T] at this

/-! ## The weight of a node -/

theorem gmoCtxSz : ∀ a : Nat, Tree.gcSz (gtCtx (List.replicate a Mon.M)) = 4 * a + 1
  | 0 => rfl
  | a + 1 => by
    have ih := gmoCtxSz a
    simp only [gtCtx, List.replicate_succ, List.map_cons, Tree.encEnv, Tree.gcSz] at ih ⊢
    rw [ih]
    (try simp [gtSrt, Mon.M, gtTms, Tree.gcSz, Tree.num])
    (try omega)

/-- The goals of the grid have codes of at most `4 n + 14` nodes. -/
theorem gmoMon_goalSz {n : Nat} {J : Judgement} (hJ : J ∈ gshGrid n) :
    Tree.gcSz (gtJ J) ≤ 4 * n + 14 := by
  rcases gmoGrid_cases hJ with ⟨a, b, hab, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · simp only [gshTeleJ, gtJ, Tree.gcSz, gmoCtxSz, Tree.gcSz_num]; omega
  · simp only [gshSortJ, gtJ, Tree.gcSz, gmoCtxSz, Tree.gcSz_num]
    (try simp [gtSrt, Mon.M, gtTms, Tree.gcSz, Tree.num])
    (try omega)
  · simp only [gshArgsJ, gtJ, Tree.gcSz, gmoCtxSz, Tree.gcSz_num]
    (try simp [gtTms, gtCtx, Tree.encEnv, Tree.gcSz])
    (try omega)

theorem gmoMon_maxDecl : gcMaxDecl Mon.pres ≤ 100 := by decide +kernel

theorem gmoCanon_nodeSz {n : Nat} {J : Judgement} (hJ : J ∈ gshGrid n) :
    gcNodeSz (gmoCanon J) = 0 := by
  rcases gmoGrid_cases hJ with ⟨a, b, hab, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · rw [gmoCanon_T]
    cases b with
    | zero => rw [gmoDT_zero]; rfl
    | succ b => rw [gmoDT_succ]; rfl
  · rw [gmoCanon_S]; rfl
  · rw [gmoCanon_A]; rfl

/-- **The weight of a node of the grid**: at most `69,920 n + 2,254,938`. -/
theorem gmoMon_weight {n : Nat} {J : Judgement} (hJ : J ∈ gshGrid n) :
    437 * (gcLoc Mon.pres J (gmoCanon J) + 100) + 18 ≤ 69920 * n + 2254938 := by
  have h1 := gmoMon_goalSz hJ
  have h2 := gmoMon_maxDecl
  have h3 := gmoCanon_nodeSz hJ
  simp only [gcLoc, h3]
  omega

/-! ## The bound -/

/-- **disp's memo on the monoid contexts.** For every accepted derivation of
the context of `n` copies of `M`, the memoizing evaluator, from the empty
table, runs the checker tree, accepts, and dispatches at most
`(n + 1)(n + 6)(34960 n + 1127469)` times. -/
theorem gmoMon_memo {n : Nat} {d : Deriv}
    (h : check Mon.pres (.ctx (List.replicate n Mon.M)) d = true) :
    (∃ m M', Tree.EvalMS .app [] gxCheckT (gtEnc Mon.pres (.ctx (List.replicate n Mon.M)) d)
      Tree.tt m M') ∧
    ∀ r m M', Tree.EvalMS .app [] gxCheckT (gtEnc Mon.pres (.ctx (List.replicate n Mon.M)) d)
      r m M' → m ≤ (n + 1) * (n + 6) * (34960 * n + 1127469) := by
  have hd : d = gmoDT 0 n := (gmoMon_unique d).1 0 n h
  refine ⟨?_, fun r m M' hm => ?_⟩
  · have he := gxCheckT_total Mon.pres (.ctx (List.replicate n Mon.M)) d
    rw [h] at he
    obtain ⟨k, hk⟩ := he.evalD.disp
    exact hk.memoS Tree.MemoOK.nil
  · have hJ : (Judgement.ctx (List.replicate n Mon.M), d) ∈ gmoMonF n := by
      have := gmoMonF_mem (gshGrid_tele (n := n) (a := 0) (b := n) (by omega))
      rw [gmoCanon_T, gshTeleJ_ctx, ← hd] at this
      exact this
    have hb := gmoCheckT_memo (gmoMonF_closed n) hJ hm
    have hs : Tree.gmoSum (gmoW Mon.pres) ((gmoMonF n).map (gmoKey Mon.pres)) ≤
        ((gmoMonF n).map (gmoKey Mon.pres)).length * (69920 * n + 2254938) := by
      apply Tree.gmoSum_le
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      obtain ⟨J, hJ', rfl⟩ := List.mem_map.1 hq
      rw [gmoW_key]
      exact gmoMon_weight hJ'
    have hl := gmoMonF_len n
    rw [List.length_map] at hs
    have e : 69920 * n + 2254938 = 2 * (34960 * n + 1127469) := by omega
    rw [e, ← Nat.mul_assoc, Nat.mul_comm (gmoMonF n).length 2, hl] at hs
    exact Nat.le_trans hb hs

/-! ## Budgeted provability with the memo -/

/-- **Provable within `k` with disp's memo**: some derivation of `J` is
accepted by the checker tree within `k` dispatches of the memoizing
evaluator, started from the empty table. -/
def gmoProv (P : Pres) (k : Nat) (J : Judgement) : Prop :=
  ∃ d m M', Tree.EvalMS .app [] gxCheckT (gtEnc P J d) Tree.tt m M' ∧ m ≤ k

/-- Sound: an accepted run means an accepted derivation. -/
theorem gmoProv_sound {P : Pres} {k : Nat} {J : Judgement} (h : gmoProv P k J) :
    Derivable P J := by
  obtain ⟨d, m, M', hm, _⟩ := h
  have e := Tree.EvalD.det (hm.evalD Tree.MemoOK.nil).1 (gxCheckT_total P J d).evalD
  cases hc : check P J d with
  | true => exact check_sound d hc
  | false => rw [hc] at e; simp [gtBool, Tree.tt] at e

/-- **The context of `n` copies of `M` is provable with the memo within a
cubic budget.** -/
theorem gmoProv_mon (n : Nat) :
    gmoProv Mon.pres ((n + 1) * (n + 6) * (34960 * n + 1127469))
      (.ctx (List.replicate n Mon.M)) := by
  obtain ⟨d, m, hc⟩ := gzMonCtx_accepted n
  have h := gxCheckT_tt.1 hc.eval
  obtain ⟨⟨m', M', hm⟩, hb⟩ := gmoMon_memo h
  exact ⟨d, m', M', hm, hb _ _ _ hm⟩

/-- **The contrast at `n = 20`**: with the memo the context of twenty copies
is provable within 997,361,274 dispatches; within that budget no `EvalC` run
of the checker tree accepts it (it needs at least 10,485,752,518 steps). -/
theorem gmoMon_contrast :
    gmoProv Mon.pres 997361274 (.ctx (List.replicate 20 Mon.M)) ∧
      ¬ glProv Mon.pres 997361274 (.ctx (List.replicate 20 Mon.M)) := by
  refine ⟨gmoProv_mon 20, fun h => ?_⟩
  exact absurd (gzMonCtx_budget h) (by decide)

end Gat
end TreeCalculus

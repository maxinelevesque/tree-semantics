/-
# Shared derivations of monoid contexts: quadratic instead of exponential

In the theory of monoids, every accepted tree derivation of the context
`x₁ : M, …, xₙ : M` has at least `4 · 2ⁿ − 3` nodes (`gzMonCtx_nodes`): the
derivation of the `i`-th `M` contains a derivation of the context of the
first `i` copies, so the tree doubles at every step. With the shared
certificates of `GatShare` the same context costs a quadratic number of
entries, and no fewer.

**The judgements involved.** Write `T(a, b)` for the telescope judgement
`M, …, M (a copies) ⊢ M, …, M (b copies)` (`gshTeleJ a b`), so the context of
`n` copies is `T(0, n)`; `S(a)` for the sort judgement `M, …, M (a copies) ⊢ M`
(`gshSortJ`); and `A(a)` for the empty argument list in that context
(`gshArgsJ`). In monoids each has exactly one rule: `T(a, b + 1)` needs `S(a)`
and `T(a + 1, b)`, `S(a)` needs `A(a)`, `A(a)` needs `T(0, a)`, and `T(a, 0)`
needs nothing (`gshMon_tele_inv`, `gshMon_sort_inv`, `gshMon_args_inv`).

**The certificate.** `gshMonCert n` lists, level by level for `s = 0, …, n`,
the judgements `T(s, 0), T(s − 1, 1), …, T(0, s)`, then `A(s)` and `S(s)`. It
is accepted, establishes the context of `n` copies, and has exactly
`(n + 1)(n + 6) / 2` entries (`gshMon_shared`).

**The lower bound.** The judgements of an accepted certificate are closed
under the premises of the rules that establish them (`gshCheckFrom_closed`).
Closing `T(0, n)` under the unique rules above gives every `T(a, b)` with
`a + b ≤ n`, which are `(n + 1)(n + 2) / 2` distinct judgements; so every
accepted certificate of the context of `n` copies has at least that many
entries (`gshMon_lower`). With `gzMonCtx_nodes` this gives **`gshMon_contrast`**:
quadratic for shared certificates, exponential for trees. In budgets: the
context of `n` copies is provable within `k` entries if `(n + 1)(n + 6) ≤ 2k`
and only if `(n + 1)(n + 2) ≤ 2k` (`gshMon_prov`, `gshMon_prov_lower`), so a
budget of `k` entries reaches context lengths of order `√k`, where a budget of
`k` tree nodes reaches only `log₂ k` (`gzMonCtx_nodes`).

**A lemma enlarges a whole class.** With the single lemma `T(0, n)` (the
context of `n` copies) given, the sort `M` in that context is provable within
2 entries and every variable `xᵢ : M` within 1 (`gshMon_cached`,
`gshMon_cached_var`), for every `n`. Without lemmas the sort needs at least
`(n + 1)(n + 2) / 2` entries (`gshMon_uncached`); so for every `n ≥ 1` the
lemma strictly enlarges what is provable within 2 entries (`gshMon_strict`).

* `gshTeleJ`, `gshSortJ`, `gshArgsJ`, `gshTeleJ_inj`
* `gshMon_teleNil`, `gshMon_teleCons`, `gshMon_argsNil`, `gshMon_sortSym`,
  `gshMon_tele_inv`, `gshMon_sort_inv`, `gshMon_args_inv`
* `gshRow`, `gshLevel`, **`gshMonCert`**, `gshRow_check`, `gshLevel_check`,
  `gshMonCert_check`, `gshMonCert_length`
* **`gshMon_shared`**              **`gshCheck Mon.pres (gshMonCert n) = true ∧
                                  .ctx (replicate n M) ∈ gshJs (gshMonCert n) ∧
                                  2 * (gshMonCert n).length = (n + 1) * (n + 6)`**
* `GshClosed`, `gshClosed_of_check`, `gshClosed_row`, `gshClosed_tri`,
  `gshDiag`, `gshTri`, `gshTri_nodup`, `gshTri_len`
* **`gshMon_lower`**               **`gshCheck Mon.pres c = true → .ctx (replicate n M) ∈ gshJs c →
                                  (n + 1) * (n + 2) ≤ 2 * c.length`**
* **`gshMon_contrast`**            the three together with `gzMonCtx_nodes`
* `gshMon_prov`, `gshMon_prov_lower`
* **`gshMon_cached`**, `gshMon_cached_var`, **`gshMon_uncached`**, **`gshMon_strict`**

Not proved here. Sizes are counted in entries. The entries of `gshMonCert n`
store judgements with up to `n` copies of `M` on each side, so its written
size is cubic in `n` (not proved; the tree derivations it is compared with
store nothing at their nodes). The lower bound for a variable `xᵢ : M`
without lemmas is not proved (conversion gives typings more than one rule).
Nothing here is about the tree checker's cost in tree steps.
-/
import TreeCalculus.GatShare
import TreeCalculus.GatCostSize

namespace TreeCalculus
namespace Gat
open Examples

/-! ## The judgements of the monoid contexts -/

/-- `M, …, M (a copies) ⊢ M, …, M (b copies)`. -/
def gshTeleJ (a b : Nat) : Judgement := .tele (List.replicate a Mon.M) (List.replicate b Mon.M)

/-- `M, …, M (a copies) ⊢ M`. -/
def gshSortJ (a : Nat) : Judgement := .sort (List.replicate a Mon.M) Mon.M

/-- The empty argument list in the context of `a` copies of `M`. -/
def gshArgsJ (a : Nat) : Judgement := .args (List.replicate a Mon.M) [] [] []

theorem gshTeleJ_ctx (n : Nat) : gshTeleJ 0 n = .ctx (List.replicate n Mon.M) := rfl

theorem gshTeleJ_inj {a b a' b' : Nat} (h : gshTeleJ a b = gshTeleJ a' b') : a = a' ∧ b = b' := by
  simp only [gshTeleJ, Judgement.tele.injEq] at h
  exact ⟨by simpa using congrArg List.length h.1, by simpa using congrArg List.length h.2⟩

theorem gshMon_teleNil (a : Nat) : gshPrems Mon.pres .teleNil (gshTeleJ a 0) = some [] := rfl

theorem gshMon_teleCons (a b : Nat) :
    gshPrems Mon.pres .teleCons (gshTeleJ a (b + 1)) = some [gshSortJ a, gshTeleJ (a + 1) b] := by
  show gshPrems Mon.pres .teleCons
      (.tele (List.replicate a Mon.M) (Mon.M :: List.replicate b Mon.M)) =
    some [.sort (List.replicate a Mon.M) Mon.M,
      .tele (List.replicate (a + 1) Mon.M) (List.replicate b Mon.M)]
  rw [gcRep_snoc]
  rfl

theorem gshMon_argsNil (a : Nat) : gshPrems Mon.pres .argsNil (gshArgsJ a) = some [gshTeleJ 0 a] :=
  rfl

theorem gshMon_sortSym (a : Nat) : gshPrems Mon.pres .sortSym (gshSortJ a) = some [gshArgsJ a] :=
  rfl

/-- `T(a, b + 1)` has one rule, with premises `S(a)` and `T(a + 1, b)`. -/
theorem gshMon_tele_inv {r : GshRule} {a b : Nat} {ps : List Judgement}
    (h : gshPrems Mon.pres r (gshTeleJ a (b + 1)) = some ps) :
    ps = [gshSortJ a, gshTeleJ (a + 1) b] := by
  cases r <;> first
    | (rw [gshMon_teleCons] at h; exact (Option.some.inj h).symm)
    | (simp [gshPrems, gshTeleJ, List.replicate_succ] at h)

/-- `S(a)` has one rule, with premise `A(a)`. -/
theorem gshMon_sort_inv {r : GshRule} {a : Nat} {ps : List Judgement}
    (h : gshPrems Mon.pres r (gshSortJ a) = some ps) : ps = [gshArgsJ a] := by
  cases r <;> first
    | (rw [gshMon_sortSym] at h; exact (Option.some.inj h).symm)
    | (simp [gshPrems, gshSortJ] at h)

/-- `A(a)` has one rule, with premise `T(0, a)`. -/
theorem gshMon_args_inv {r : GshRule} {a : Nat} {ps : List Judgement}
    (h : gshPrems Mon.pres r (gshArgsJ a) = some ps) : ps = [gshTeleJ 0 a] := by
  cases r <;> first
    | (rw [gshMon_argsNil] at h; exact (Option.some.inj h).symm)
    | (simp [gshPrems, gshArgsJ] at h)

/-! ## The certificate -/

/-- `T(a + b, 0), T(a + b − 1, 1), …, T(a, b)`: the row of telescopes ending
at `T(a, b)`. -/
def gshRow : Nat → Nat → GshCert
  | a, 0 => [(gshTeleJ a 0, .teleNil)]
  | a, b + 1 => gshRow (a + 1) b ++ [(gshTeleJ a (b + 1), .teleCons)]

/-- Level `s`: the row ending at the context `T(0, s)`, then `A(s)` and `S(s)`. -/
def gshLevel (s : Nat) : GshCert :=
  gshRow 0 s ++ [(gshArgsJ s, .argsNil), (gshSortJ s, .sortSym)]

/-- **The shared certificate of the context of `n` copies of `M`**: levels
`0, …, n`. -/
def gshMonCert : Nat → GshCert
  | 0 => gshLevel 0
  | s + 1 => gshMonCert s ++ gshLevel (s + 1)

theorem gshRow_check (K : List Judgement) : ∀ (b a : Nat), (∀ j, j < b → gshSortJ (a + j) ∈ K) →
    gshCheckFrom Mon.pres K (gshRow a b) = true ∧ gshTeleJ a b ∈ gshJs (gshRow a b)
  | 0, a, _ => by
    refine ⟨?_, by simp [gshRow]⟩
    simp only [gshRow, gshCheckFrom, Bool.and_true]
    exact gshOK_iff.2 ⟨[], gshMon_teleNil a, by simp⟩
  | b + 1, a, hK => by
    have ih := gshRow_check K b (a + 1) (fun j hj => by
      have := hK (j + 1) (by omega)
      rwa [show a + (j + 1) = a + 1 + j by omega] at this)
    refine ⟨?_, by simp [gshRow]⟩
    simp only [gshRow, gshCheckFrom_append, ih.1, Bool.true_and, gshCheckFrom, Bool.and_true]
    refine gshOK_iff.2 ⟨_, gshMon_teleCons a b, ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · subst hp
      exact List.mem_append_left _ (by simpa using hK 0 (by omega))
    · subst hp
      exact List.mem_append_right _ ih.2

theorem gshLevel_check (K : List Judgement) (s : Nat) (hK : ∀ j, j < s → gshSortJ j ∈ K) :
    gshCheckFrom Mon.pres K (gshLevel s) = true ∧ gshTeleJ 0 s ∈ gshJs (gshLevel s) ∧
      gshSortJ s ∈ gshJs (gshLevel s) := by
  have hr := gshRow_check K s 0 (fun j hj => by simpa using hK j hj)
  refine ⟨?_, by simp [gshLevel, hr.2], by simp [gshLevel]⟩
  simp only [gshLevel, gshCheckFrom_append, hr.1, Bool.true_and, gshCheckFrom, Bool.and_true,
    Bool.and_eq_true]
  constructor
  · refine gshOK_iff.2 ⟨_, gshMon_argsNil s, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact List.mem_append_right _ hr.2
  · refine gshOK_iff.2 ⟨_, gshMon_sortSym s, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp

theorem gshMonCert_check : ∀ s, gshCheck Mon.pres (gshMonCert s) = true ∧
    ∀ a, a ≤ s → gshSortJ a ∈ gshJs (gshMonCert s) ∧ gshTeleJ 0 a ∈ gshJs (gshMonCert s)
  | 0 => by
    have h := gshLevel_check [] 0 (fun j hj => absurd hj (Nat.not_lt_zero j))
    refine ⟨h.1, fun a ha => ?_⟩
    have : a = 0 := by omega
    subst this
    exact ⟨h.2.2, h.2.1⟩
  | s + 1 => by
    obtain ⟨h1, h2⟩ := gshMonCert_check s
    have h := gshLevel_check (gshJs (gshMonCert s)) (s + 1) (fun j hj => (h2 j (by omega)).1)
    refine ⟨?_, fun a ha => ?_⟩
    · simp only [gshMonCert, gshCheck_append, h1, h.1, Bool.true_and]
    · simp only [gshMonCert, gshJs_append, List.mem_append]
      rcases Nat.lt_or_ge a (s + 1) with hlt | hge
      · exact ⟨Or.inl (h2 a (by omega)).1, Or.inl (h2 a (by omega)).2⟩
      · have : a = s + 1 := by omega
        subst this
        exact ⟨Or.inr h.2.2, Or.inr h.2.1⟩

theorem gshRow_length : ∀ b a, (gshRow a b).length = b + 1
  | 0, _ => rfl
  | b + 1, a => by simp [gshRow, gshRow_length b (a + 1)]

theorem gshLevel_length (s : Nat) : (gshLevel s).length = s + 3 := by
  simp [gshLevel, gshRow_length]

theorem gshMonCert_length : ∀ s, 2 * (gshMonCert s).length = (s + 1) * (s + 6)
  | 0 => by simp [gshMonCert, gshLevel_length]
  | s + 1 => by
    have ih := gshMonCert_length s
    simp only [gshMonCert, List.length_append, gshLevel_length]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

/-- **The context of `n` copies of `M` has an accepted shared certificate of
`(n + 1)(n + 6) / 2` entries.** -/
theorem gshMon_shared (n : Nat) :
    gshCheck Mon.pres (gshMonCert n) = true ∧
    Judgement.ctx (List.replicate n Mon.M) ∈ gshJs (gshMonCert n) ∧
    2 * (gshMonCert n).length = (n + 1) * (n + 6) :=
  ⟨(gshMonCert_check n).1, ((gshMonCert_check n).2 n (Nat.le_refl n)).2, gshMonCert_length n⟩

/-! ## The lower bound -/

/-- A list of judgements closed under the premises of rules of monoids that
establish its members. -/
def GshClosed (S : List Judgement) : Prop :=
  ∀ x ∈ S, ∃ r ps, gshPrems Mon.pres r x = some ps ∧ ∀ p ∈ ps, p ∈ S

theorem gshClosed_of_check {c : GshCert} (h : gshCheck Mon.pres c = true) : GshClosed (gshJs c) := by
  intro x hx
  obtain ⟨r, ps, hps, hin⟩ := gshCheckFrom_closed c h x hx
  exact ⟨r, ps, hps, fun p hp => (hin p hp).resolve_left (by simp)⟩

theorem gshClosed_tele {S : List Judgement} (hS : GshClosed S) {a b : Nat}
    (h : gshTeleJ a (b + 1) ∈ S) : gshSortJ a ∈ S ∧ gshTeleJ (a + 1) b ∈ S := by
  obtain ⟨r, ps, hps, hin⟩ := hS _ h
  rw [gshMon_tele_inv hps] at hin
  exact ⟨hin _ (by simp), hin _ (by simp)⟩

theorem gshClosed_sort {S : List Judgement} (hS : GshClosed S) {a : Nat}
    (h : gshSortJ a ∈ S) : gshArgsJ a ∈ S := by
  obtain ⟨r, ps, hps, hin⟩ := hS _ h
  rw [gshMon_sort_inv hps] at hin
  exact hin _ (by simp)

theorem gshClosed_args {S : List Judgement} (hS : GshClosed S) {a : Nat}
    (h : gshArgsJ a ∈ S) : gshTeleJ 0 a ∈ S := by
  obtain ⟨r, ps, hps, hin⟩ := hS _ h
  rw [gshMon_args_inv hps] at hin
  exact hin _ (by simp)

/-- Along a row: `T(a, b)` brings in `T(a + j, b − j)` and, for `j < b`, the
context `T(0, a + j)`. -/
theorem gshClosed_row {S : List Judgement} (hS : GshClosed S) : ∀ (b a : Nat),
    gshTeleJ a b ∈ S → ∀ j, j ≤ b →
      gshTeleJ (a + j) (b - j) ∈ S ∧ (j < b → gshTeleJ 0 (a + j) ∈ S)
  | 0, a, h, j, hj => by
    have : j = 0 := by omega
    subst this
    exact ⟨by simpa using h, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
  | b + 1, a, h, j, hj => by
    obtain ⟨hs, ht⟩ := gshClosed_tele hS h
    cases j with
    | zero =>
      refine ⟨by simpa using h, fun _ => ?_⟩
      simpa using gshClosed_args hS (gshClosed_sort hS hs)
    | succ j =>
      have ih := gshClosed_row hS b (a + 1) ht j (by omega)
      have e1 : a + (j + 1) = a + 1 + j := by omega
      have e2 : b + 1 - (j + 1) = b - j := by omega
      rw [e1, e2]
      exact ⟨ih.1, fun hj' => ih.2 (by omega)⟩

/-- **The closure of a context `T(0, m)` contains every `T(a, b)` with
`a + b ≤ m`.** -/
theorem gshClosed_tri {S : List Judgement} (hS : GshClosed S) : ∀ (N m : Nat), m ≤ N →
    gshTeleJ 0 m ∈ S → ∀ a b, a + b ≤ m → gshTeleJ a b ∈ S := by
  intro N
  induction N with
  | zero =>
    intro m hm h a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hm0 : m = 0 := by omega
    subst ha hb hm0
    exact h
  | succ N ih =>
    intro m hm h a b hab
    have hrow := gshClosed_row hS m 0 h
    rcases Nat.lt_or_ge (a + b) m with hlt | hge
    · have h1 := (hrow (a + b) (by omega)).2 hlt
      rw [Nat.zero_add] at h1
      exact ih (a + b) (by omega) h1 a b (Nat.le_refl _)
    · have h1 := (hrow a (by omega)).1
      have e : m - a = b := by omega
      rw [Nat.zero_add, e] at h1
      exact h1

/-- The diagonal `T(a, b), T(a − 1, b + 1), …, T(0, a + b)`. -/
def gshDiag : Nat → Nat → List Judgement
  | 0, b => [gshTeleJ 0 b]
  | a + 1, b => gshTeleJ (a + 1) b :: gshDiag a (b + 1)

/-- The triangle of all `T(a, b)` with `a + b ≤ m`, diagonal by diagonal. -/
def gshTri : Nat → List Judgement
  | 0 => gshDiag 0 0
  | m + 1 => gshTri m ++ gshDiag (m + 1) 0

theorem gshDiag_mem : ∀ (a b : Nat) (x : Judgement), x ∈ gshDiag a b →
    ∃ a' b', a' ≤ a ∧ a' + b' = a + b ∧ x = gshTeleJ a' b'
  | 0, b, x, h => by
    simp only [gshDiag, List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨0, b, Nat.le_refl 0, rfl, h⟩
  | a + 1, b, x, h => by
    simp only [gshDiag, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨a + 1, b, Nat.le_refl _, rfl, h⟩
    · obtain ⟨a', b', h1, h2, h3⟩ := gshDiag_mem a (b + 1) x h
      exact ⟨a', b', by omega, by omega, h3⟩

theorem gshDiag_len : ∀ (a b : Nat), (gshDiag a b).length = a + 1
  | 0, _ => rfl
  | a + 1, b => by simp [gshDiag, gshDiag_len a (b + 1)]

theorem gshDiag_nodup : ∀ (a b : Nat), (gshDiag a b).Nodup
  | 0, _ => by simp [gshDiag]
  | a + 1, b => by
    simp only [gshDiag, List.nodup_cons]
    refine ⟨fun hm => ?_, gshDiag_nodup a (b + 1)⟩
    obtain ⟨a', b', h1, _, h3⟩ := gshDiag_mem a (b + 1) _ hm
    have := (gshTeleJ_inj h3).1
    omega

theorem gshTri_mem : ∀ (m : Nat) (x : Judgement), x ∈ gshTri m →
    ∃ a b, a + b ≤ m ∧ x = gshTeleJ a b
  | 0, x, h => by
    obtain ⟨a', b', _, h2, h3⟩ := gshDiag_mem 0 0 x h
    exact ⟨a', b', by omega, h3⟩
  | m + 1, x, h => by
    simp only [gshTri, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨a, b, h1, h2⟩ := gshTri_mem m x h
      exact ⟨a, b, by omega, h2⟩
    · obtain ⟨a', b', _, h2, h3⟩ := gshDiag_mem (m + 1) 0 x h
      exact ⟨a', b', by omega, h3⟩

theorem gshTri_nodup : ∀ m, (gshTri m).Nodup
  | 0 => gshDiag_nodup 0 0
  | m + 1 => by
    simp only [gshTri]
    refine List.nodup_append.2 ⟨gshTri_nodup m, gshDiag_nodup (m + 1) 0, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, b, h1, rfl⟩ := gshTri_mem m x hx
    obtain ⟨a', b', _, h2, rfl⟩ := gshDiag_mem (m + 1) 0 y hy
    have := gshTeleJ_inj hxy
    omega

theorem gshTri_len : ∀ m, 2 * (gshTri m).length = (m + 1) * (m + 2)
  | 0 => rfl
  | m + 1 => by
    have ih := gshTri_len m
    simp only [gshTri, List.length_append, gshDiag_len]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

/-- A list closed under the rules' premises and containing the context of `n`
copies has at least `(n + 1)(n + 2) / 2` members. -/
theorem gshClosed_lower {S : List Judgement} (hS : GshClosed S) {n : Nat}
    (h : gshTeleJ 0 n ∈ S) : (n + 1) * (n + 2) ≤ 2 * S.length := by
  have hsub : gshTri n ⊆ S := by
    intro x hx
    obtain ⟨a, b, hab, rfl⟩ := gshTri_mem n x hx
    exact gshClosed_tri hS n n (Nat.le_refl _) h a b hab
  have h1 := (gshTri_nodup n).length_le_of_subset hsub
  have h2 := gshTri_len n
  omega

/-- **Every accepted shared certificate of the context of `n` copies of `M`
has at least `(n + 1)(n + 2) / 2` entries.** -/
theorem gshMon_lower {n : Nat} {c : GshCert} (h : gshCheck Mon.pres c = true)
    (hJ : Judgement.ctx (List.replicate n Mon.M) ∈ gshJs c) : (n + 1) * (n + 2) ≤ 2 * c.length := by
  have := gshClosed_lower (gshClosed_of_check h) (n := n) hJ
  rwa [gshJs_length] at this

/-- **Shared certificates against trees, for the context of `n` copies of
`M`**: an accepted certificate of `(n + 1)(n + 6) / 2` entries exists, every
accepted certificate has at least `(n + 1)(n + 2) / 2`, and every accepted tree
derivation has at least `4 · 2ⁿ − 3` nodes. -/
theorem gshMon_contrast (n : Nat) :
    (∃ c : GshCert, gshCheck Mon.pres c = true ∧
      Judgement.ctx (List.replicate n Mon.M) ∈ gshJs c ∧ 2 * c.length = (n + 1) * (n + 6)) ∧
    (∀ c : GshCert, gshCheck Mon.pres c = true →
      Judgement.ctx (List.replicate n Mon.M) ∈ gshJs c → (n + 1) * (n + 2) ≤ 2 * c.length) ∧
    (∀ d : Deriv, check Mon.pres (.ctx (List.replicate n Mon.M)) d = true →
      4 * 2 ^ n ≤ gxDerivSize d + 3) :=
  ⟨⟨gshMonCert n, gshMon_shared n⟩, fun _ h hJ => gshMon_lower h hJ,
    fun d h => gzMonCtx_nodes n d h⟩

/-- Within a budget of `k` entries, the context of `n` copies is provable when
`(n + 1)(n + 6) ≤ 2k` … -/
theorem gshMon_prov {n k : Nat} (hk : (n + 1) * (n + 6) ≤ 2 * k) :
    gshProv Mon.pres [] k (.ctx (List.replicate n Mon.M)) := by
  obtain ⟨h1, h2, h3⟩ := gshMon_shared n
  exact gshProv_nil_iff.2 ⟨gshMonCert n, by omega, h1, h2⟩

/-- … and only when `(n + 1)(n + 2) ≤ 2k`. -/
theorem gshMon_prov_lower {n k : Nat} (h : gshProv Mon.pres [] k (.ctx (List.replicate n Mon.M))) :
    (n + 1) * (n + 2) ≤ 2 * k := by
  obtain ⟨c, hl, hc, hm⟩ := gshProv_nil_iff.1 h
  have := gshMon_lower hc hm
  omega

/-! ## One lemma, a whole class of cheap questions -/

/-- **With the context of `n` copies as a lemma, the sort `M` in it is provable
within 2 entries**, for every `n`. -/
theorem gshMon_cached (n : Nat) : gshProv Mon.pres [gshTeleJ 0 n] 2 (gshSortJ n) := by
  refine ⟨[(gshArgsJ n, .argsNil), (gshSortJ n, .sortSym)], Nat.le_refl _, ?_, by simp⟩
  simp only [gshCheckFrom, Bool.and_true, Bool.and_eq_true]
  constructor
  · exact gshOK_iff.2 ⟨_, gshMon_argsNil n, fun p hp => by simp at hp; simp [hp]⟩
  · exact gshOK_iff.2 ⟨_, gshMon_sortSym n, fun p hp => by simp at hp; simp [hp]⟩

/-- With the same lemma, each variable `xᵢ : M` (`i < n`) is provable within one
entry. -/
theorem gshMon_cached_var {n i : Nat} (hi : i < n) :
    gshProv Mon.pres [gshTeleJ 0 n] 1 (.tm (List.replicate n Mon.M) (.var i) Mon.M) := by
  refine ⟨[(.tm (List.replicate n Mon.M) (.var i) Mon.M, .var)], Nat.le_refl _, ?_, by simp⟩
  simp only [gshCheckFrom, Bool.and_true]
  refine gshOK_iff.2 ⟨[.ctx (List.replicate n Mon.M)], ?_, ?_⟩
  · simp [gshPrems, hi]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact List.mem_singleton.2 rfl

/-- **Without lemmas, the sort `M` in the context of `n` copies needs at least
`(n + 1)(n + 2) / 2` entries.** -/
theorem gshMon_uncached {n k : Nat} (h : gshProv Mon.pres [] k (gshSortJ n)) :
    (n + 1) * (n + 2) ≤ 2 * k := by
  obtain ⟨c, hl, hc, hm⟩ := gshProv_nil_iff.1 h
  have hS := gshClosed_of_check hc
  have := gshClosed_lower hS (gshClosed_args hS (gshClosed_sort hS hm))
  rw [gshJs_length] at this
  omega

/-- **The lemma strictly enlarges what is provable within 2 entries**, for
every `n ≥ 1`. -/
theorem gshMon_strict {n : Nat} (hn : 1 ≤ n) :
    gshProv Mon.pres [gshTeleJ 0 n] 2 (gshSortJ n) ∧ ¬ gshProv Mon.pres [] 2 (gshSortJ n) := by
  refine ⟨gshMon_cached n, fun h => ?_⟩
  have h1 := gshMon_uncached h
  have h2 : 2 * 3 ≤ (n + 1) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

end Gat
end TreeCalculus

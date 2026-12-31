/-
# Memo versus sharing: a memoized checker writes a shared certificate

A tree derivation with repeated subderivations can be checked as it is, with
a memo: keep a table of the judgements already established, and when a node's
goal is in the table, accept it without looking at its subderivation. This
module defines such a checker on tree derivations and relates it to the
shared certificates of `GatShare`: **the table a memoized run writes is a
shared certificate**, accepted from the table it started with. So memo and
sharing are the same thing seen from two sides: the memo discovers the
sharing that a tree derivation leaves implicit.

**The memoized checker.** `gshMemo P f T J d` (with fuel `f`) checks the tree
derivation `d` of `J` starting from the table `T`, a certificate. A goal
already in the table is a hit and costs one visit. Otherwise the node's rule
is checked by one step of the checker (`gshPrems`), the subderivations are
checked in turn at the premises, threading the table (`gshMemoL`), and the
entry `(J, rule)` is appended. It returns the new table and the number of
nodes visited.

* It writes a certificate: a run from `T` returns `T ++ c` with `c` accepted
  by `gshCheckFrom` from the judgements of `T`, and `J` in the new table
  (`gshMemo_spec`). Hence it is **sound** from any table of derivable
  judgements (`gshMemo_sound`).
* It is **complete**: with fuel above the size of `d`, it accepts every
  accepted tree derivation, from every table (`gshMemo_complete`).
* **Counting.** Given a class of judgements `Inv` closed under the premises
  of the rules, with a rank that premises strictly decrease (so no goal can
  recur below itself), a run on a goal in `Inv` adds only judgements of `Inv`,
  keeps the table free of repetitions, and visits at most `2 |c| + 1` nodes
  for the `c` entries it adds (`gshMemo_spec`).

**The monoid contexts.** The judgements `T(a, b)` (`a + b ≤ n`), `S(a)` and
`A(a)` (`a ≤ n`) of `GatShareMon` form such a class (`gshGrid`, with the rank
`gshRank`), of `(n + 1)(n + 6) / 2` judgements. So for **every** accepted tree
derivation `d` of the context of `n` copies of `M` (which has at least
`4 · 2ⁿ − 3` nodes) the memoized checker accepts `d` writing an accepted shared
certificate of at most `(n + 1)(n + 6) / 2` entries and visiting at most
`(n + 1)(n + 6) + 1` nodes (`gshMemo_mon`): quadratically many node visits on
an input of exponential size. Visits exclude table lookups, comparisons and
table operations, and the fuel supplied, `gxDerivSize d + 1`, is computed by
traversing the whole (exponential) tree; that preparation is not counted.

* `gshMemoL`, **`gshMemo`**, `GshMemoSpec`
* `gshMemoL_spec`, **`gshMemo_spec`**   a run returns `T ++ c` with `c` accepted from `T`;
                                     with `Inv`/rank: no repetitions, at most `2|c| + 1` visits
* **`gshMemo_sound`**                **`(∀ x ∈ gshJs T, Derivable P x) → gshMemo P f T J d =
                                     some (T', v) → Derivable P J`**
* `gshMemoL_complete`, **`gshMemo_complete`**   **`check P J d = true → gxDerivSize d < f →
                                     ∃ T' v, gshMemo P f T J d = some (T', v)`**
* `gshRank`, `gshGrid`, `gshGrid_len`, `gshGrid_step`
* `gshMemo_mon_nonvacuous`          accepted tree derivations of every monoid context exist
* **`gshMemo_mon`**                  **memo on any accepted tree derivation of the context of
                                     `n` copies: accepted, a certificate of at most
                                     `(n + 1)(n + 6) / 2` entries, at most `(n + 1)(n + 6) + 1`
                                     visits, while the derivation has `≥ 4 · 2ⁿ − 3` nodes**

Not proved here. Visits are counted in nodes, not in the cost of the table
lookups (each scans the table) or of comparing judgements; the memoized
checker is a Lean function, not a tree, and the memo of disp's evaluator
(`EvalMS` of `Optimal`) is not run on the checker tree `gxCheckT`, so nothing
here says that disp's memo makes `gxCheckT` polynomial on these inputs.
Visits are always at most twice the entries appended plus one, by binary
branching alone (a miss appends an entry, a hit ends its branch). What needs
a ranked class is the bound on the entries: outside one, a goal may recur
below itself (a symmetry of a symmetry), and the memo, which records a goal
only when its check is finished, checks the inner occurrence again and may
append duplicate judgements.
-/
import TreeCalculus.GatShareMon

namespace TreeCalculus
namespace Gat
open Examples

/-! ## The memoized checker -/

/-- Run a node checker on each premise with its subderivation, threading the
table and adding up the visits. -/
def gshMemoL (m : GshCert → Judgement → Deriv → Option (GshCert × Nat)) :
    GshCert → List Judgement → List Deriv → Option (GshCert × Nat)
  | T, [], [] => some (T, 0)
  | T, p :: ps, e :: es => match m T p e with
    | some (T1, v1) => match gshMemoL m T1 ps es with
      | some (T2, v2) => some (T2, v1 + v2)
      | none => none
    | none => none
  | _, _, _ => none

/-- **The memoized checker** with fuel `f`: on a goal already in the table,
accept at once; otherwise check the node's rule, its subderivations at the
premises, and record the goal. Returns the table and the number of visits. -/
def gshMemo (P : Pres) : Nat → GshCert → Judgement → Deriv → Option (GshCert × Nat)
  | 0, _, _, _ => none
  | f + 1, T, J, d =>
    if gshMem J (gshJs T) then some (T, 1) else
    match gshPrems P (gshRuleOf d) J with
    | none => none
    | some ps => match gshMemoL (gshMemo P f) T ps (gshSubs d) with
      | some (T', v) => some (T' ++ [(J, gshRuleOf d)], v + 1)
      | none => none

/-- What a run of a node checker guarantees: it extends the table by an
accepted certificate containing the goal; and for goals in `Inv`, it adds only
judgements of `Inv` of rank at most the goal's, keeps the table free of
repetitions, and visits at most twice the entries added, plus one. -/
def GshMemoSpec (P : Pres) (Inv : Judgement → Prop) (ρ : Judgement → Nat)
    (m : GshCert → Judgement → Deriv → Option (GshCert × Nat)) : Prop :=
  ∀ (T : GshCert) (J : Judgement) (d : Deriv) (T' : GshCert) (v : Nat), m T J d = some (T', v) →
    ∃ c, T' = T ++ c ∧ gshCheckFrom P (gshJs T) c = true ∧ J ∈ gshJs T' ∧
      (Inv J → v ≤ 2 * c.length + 1 ∧ (∀ x ∈ gshJs c, Inv x ∧ ρ x ≤ ρ J) ∧
        ((gshJs T).Nodup → (gshJs T').Nodup))

theorem gshMemoL_spec {P : Pres} {Inv : Judgement → Prop} {ρ : Judgement → Nat}
    {m : GshCert → Judgement → Deriv → Option (GshCert × Nat)} (hm : GshMemoSpec P Inv ρ m) :
    ∀ (ps : List Judgement) (es : List Deriv) (T T' : GshCert) (v : Nat),
      gshMemoL m T ps es = some (T', v) →
      ∃ c, T' = T ++ c ∧ gshCheckFrom P (gshJs T) c = true ∧ (∀ p ∈ ps, p ∈ gshJs T') ∧
        ps.length = es.length ∧
        ((∀ p ∈ ps, Inv p) → v ≤ 2 * c.length + ps.length ∧
          (∀ x ∈ gshJs c, Inv x ∧ ∃ p ∈ ps, ρ x ≤ ρ p) ∧ ((gshJs T).Nodup → (gshJs T').Nodup))
  | [], [], T, T', v, h => by
    simp only [gshMemoL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl, by simp, rfl, fun _ => ⟨by simp, by simp, id⟩⟩
  | [], _ :: _, _, _, _, h => by simp [gshMemoL] at h
  | _ :: _, [], _, _, _, h => by simp [gshMemoL] at h
  | p :: ps, e :: es, T, T', v, h => by
    simp only [gshMemoL] at h
    split at h
    · next T1 v1 h1 =>
      split at h
      · next T2 v2 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c1, rfl, hc1, hp1, hI1⟩ := hm _ _ _ _ _ h1
        obtain ⟨c2, rfl, hc2, hp2, hlen, hI2⟩ := gshMemoL_spec hm ps es _ _ _ h2
        refine ⟨c1 ++ c2, by simp, ?_, ?_, by simp [hlen], fun hI => ?_⟩
        · rw [gshCheckFrom_append, hc1, Bool.true_and]
          simpa using hc2
        · intro q hq
          rcases List.mem_cons.1 hq with hq | hq
          · subst hq
            rw [gshJs_append]
            exact List.mem_append_left _ hp1
          · exact hp2 q hq
        · obtain ⟨hv1, hx1, hn1⟩ := hI1 (hI p (by simp))
          obtain ⟨hv2, hx2, hn2⟩ := hI2 (fun q hq => hI q (by simp [hq]))
          refine ⟨?_, ?_, fun hT => hn2 (hn1 hT)⟩
          · simp only [List.length_append, List.length_cons]
            omega
          · intro x hx
            rw [gshJs_append, List.mem_append] at hx
            rcases hx with hx | hx
            · exact ⟨(hx1 x hx).1, p, by simp, (hx1 x hx).2⟩
            · obtain ⟨hIx, q, hq, hle⟩ := hx2 x hx
              exact ⟨hIx, q, by simp [hq], hle⟩
      · simp at h
    · simp at h

/-- **The memoized checker writes a certificate**, and counts as promised on
a class closed under premises with a rank they decrease. -/
theorem gshMemo_spec {P : Pres} {Inv : Judgement → Prop} {ρ : Judgement → Nat}
    (hR : ∀ (r : GshRule) (J : Judgement) (ps : List Judgement), Inv J →
      gshPrems P r J = some ps → ∀ p ∈ ps, Inv p ∧ ρ p < ρ J) :
    ∀ f, GshMemoSpec P Inv ρ (gshMemo P f)
  | 0 => by
    intro T J d T' v h
    simp [gshMemo] at h
  | f + 1 => by
    intro T J d T' v h
    have ih := gshMemo_spec hR f
    simp only [gshMemo] at h
    split at h
    · next hJ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, rfl, gshMem_iff.1 hJ, fun _ => ⟨by simp, by simp, id⟩⟩
    · next hJ =>
      split at h
      · simp at h
      · next ps hps =>
        split at h
        · next T2 vL hL =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨cL, rfl, hcL, hmem, hlen, hcount⟩ := gshMemoL_spec ih ps (gshSubs d) T _ vL hL
          refine ⟨cL ++ [(J, gshRuleOf d)], by simp, ?_, by simp, fun hInv => ?_⟩
          · rw [gshCheckFrom_append, hcL, Bool.true_and]
            simp only [gshCheckFrom, Bool.and_true]
            exact gshOK_iff.2 ⟨ps, hps, fun p hp => by simpa using hmem p hp⟩
          · have hpI : ∀ p ∈ ps, Inv p := fun p hp => (hR _ _ _ hInv hps p hp).1
            obtain ⟨hv, hx, hnd⟩ := hcount hpI
            have h2 := gshSubs_length d
            refine ⟨?_, ?_, ?_⟩
            · simp only [List.length_append, List.length_singleton]
              omega
            · intro x hx'
              rw [gshJs_append, List.mem_append] at hx'
              rcases hx' with hx' | hx'
              · obtain ⟨hI, p, hp, hle⟩ := hx x hx'
                exact ⟨hI, by have := (hR _ _ _ hInv hps p hp).2; omega⟩
              · simp only [gshJs_cons, gshJs_nil, List.mem_singleton] at hx'
                subst hx'
                exact ⟨hInv, Nat.le_refl _⟩
            · intro hT
              have h1 := hnd hT
              have hnot : J ∉ gshJs (T ++ cL) := by
                intro hm
                rw [gshJs_append, List.mem_append] at hm
                rcases hm with hm | hm
                · exact hJ (gshMem_iff.2 hm)
                · obtain ⟨_, p, hp, hle⟩ := hx J hm
                  have := (hR _ _ _ hInv hps p hp).2
                  omega
              have e : gshJs (T ++ cL ++ [(J, gshRuleOf d)]) = gshJs (T ++ cL) ++ [J] := by simp
              rw [e]
              refine List.nodup_append.2 ⟨h1, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
              intro a ha b hb hab
              simp only [List.mem_singleton] at hb
              rw [hab, hb] at ha
              exact hnot ha
        · simp at h

/-- **The memoized checker is sound** from any table of derivable judgements,
and keeps the table derivable. -/
theorem gshMemo_sound {P : Pres} {f : Nat} {T : GshCert} {J : Judgement} {d : Deriv}
    {T' : GshCert} {v : Nat} (hT : ∀ x ∈ gshJs T, Derivable P x)
    (h : gshMemo P f T J d = some (T', v)) : Derivable P J ∧ ∀ x ∈ gshJs T', Derivable P x := by
  obtain ⟨c, rfl, hc, hJ, _⟩ :=
    gshMemo_spec (Inv := fun _ => False) (ρ := fun _ => 0) (fun _ _ _ h => h.elim) f T J d _ v h
  have hall := gshCheckFrom_sound c hT hc
  rw [gshJs_append] at hJ
  exact ⟨hall J hJ, fun x hx => hall x (by rwa [gshJs_append] at hx)⟩

theorem gshMemoL_complete {P : Pres} {m : GshCert → Judgement → Deriv → Option (GshCert × Nat)} :
    ∀ {ps : List Judgement} {es : List Deriv}, GshF2 (fun p e => check P p e = true) ps es →
      (∀ p e, check P p e = true → e ∈ es → ∀ T, ∃ T' v, m T p e = some (T', v)) →
      ∀ T, ∃ T' v, gshMemoL m T ps es = some (T', v) := by
  intro ps es h
  induction h with
  | nil => intro _ T; exact ⟨T, 0, rfl⟩
  | @cons p e ps es hpe _ ih =>
    intro hm T
    obtain ⟨T1, v1, h1⟩ := hm p e hpe (by simp) T
    obtain ⟨T2, v2, h2⟩ := ih (fun p' e' hp' he' => hm p' e' hp' (by simp [he'])) T1
    exact ⟨T2, v1 + v2, by simp [gshMemoL, h1, h2]⟩

/-- **The memoized checker is complete**: with fuel above the size of the
derivation it accepts every accepted tree derivation, from any table. -/
theorem gshMemo_complete {P : Pres} : ∀ (f : Nat) (d : Deriv) {J : Judgement},
    check P J d = true → gxDerivSize d < f → ∀ T, ∃ T' v, gshMemo P f T J d = some (T', v)
  | 0, _, _, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, d, J, h, hf, T => by
    by_cases hJ : gshMem J (gshJs T) = true
    · exact ⟨T, 1, by simp [gshMemo, hJ]⟩
    · obtain ⟨ps, hps, hall⟩ := gshCheck_node d h
      have hsz := gshSubs_size d
      have hlt : ∀ e ∈ gshSubs d, gxDerivSize e < f := by
        intro e he
        have : gxDerivSize e ≤ ((gshSubs d).map gxDerivSize).sum :=
          gshLeSum _ (List.mem_map_of_mem he)
        omega
      obtain ⟨T2, v2, h2⟩ := gshMemoL_complete (m := gshMemo P f) hall
        (fun p e hp he T => gshMemo_complete f e hp (hlt e he) T) T
      exact ⟨T2 ++ [(J, gshRuleOf d)], v2 + 1, by simp [gshMemo, hJ, hps, h2]⟩

/-! ## The monoid contexts -/

/-- A rank on the judgements of the monoid contexts up to `n` copies, which
the premises of every rule decrease. -/
def gshRank (n : Nat) : Judgement → Nat
  | .tele Γ Δ => (n + 3) * (Γ.length + Δ.length) + Δ.length
  | .sort Γ _ => (n + 4) * Γ.length + 2
  | .args Γ _ _ _ => (n + 4) * Γ.length + 1
  | _ => 0

theorem gshRank_tele (n a b : Nat) : gshRank n (gshTeleJ a b) = (n + 3) * (a + b) + b := by
  simp [gshRank, gshTeleJ]

theorem gshRank_sort (n a : Nat) : gshRank n (gshSortJ a) = (n + 4) * a + 2 := by
  simp [gshRank, gshSortJ]

theorem gshRank_args (n a : Nat) : gshRank n (gshArgsJ a) = (n + 4) * a + 1 := by
  simp [gshRank, gshArgsJ]

/-- The judgements of the monoid contexts up to `n` copies: `T(a, b)` with
`a + b ≤ n`, `S(a)` and `A(a)` with `a ≤ n`. -/
def gshGrid (n : Nat) : List Judgement :=
  gshTri n ++ ((List.range (n + 1)).map gshSortJ ++ (List.range (n + 1)).map gshArgsJ)

theorem gshGrid_len (n : Nat) : 2 * (gshGrid n).length = (n + 1) * (n + 6) := by
  have := gshTri_len n
  simp only [gshGrid, List.length_append, List.length_map, List.length_range]
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at this ⊢
  omega

theorem gshDiag_mem' : ∀ (a b a' b' : Nat), a' ≤ a → a' + b' = a + b → gshTeleJ a' b' ∈ gshDiag a b
  | 0, b, a', b', h1, h2 => by
    have ha : a' = 0 := by omega
    subst ha
    have hb : b' = b := by omega
    subst hb
    simp [gshDiag]
  | a + 1, b, a', b', h1, h2 => by
    simp only [gshDiag, List.mem_cons]
    rcases Nat.lt_or_ge a' (a + 1) with hlt | hge
    · exact Or.inr (gshDiag_mem' a (b + 1) a' b' (by omega) (by omega))
    · have ha : a' = a + 1 := by omega
      have hb : b' = b := by omega
      subst ha hb
      exact Or.inl rfl

theorem gshTri_mem' : ∀ (m a b : Nat), a + b ≤ m → gshTeleJ a b ∈ gshTri m
  | 0, a, b, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    simp [gshTri, gshDiag]
  | m + 1, a, b, h => by
    simp only [gshTri, List.mem_append]
    rcases Nat.lt_or_ge m (a + b) with hlt | hge
    · exact Or.inr (gshDiag_mem' (m + 1) 0 a b (by omega) (by omega))
    · exact Or.inl (gshTri_mem' m a b hge)

theorem gshGrid_tele {n a b : Nat} (h : a + b ≤ n) : gshTeleJ a b ∈ gshGrid n :=
  List.mem_append_left _ (gshTri_mem' n a b h)

theorem gshGrid_sort {n a : Nat} (h : a ≤ n) : gshSortJ a ∈ gshGrid n :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.2 ⟨a, List.mem_range.2 (by omega), rfl⟩))

theorem gshGrid_args {n a : Nat} (h : a ≤ n) : gshArgsJ a ∈ gshGrid n :=
  List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.2 ⟨a, List.mem_range.2 (by omega), rfl⟩))

/-- `T(a, 0)` has one rule, with no premises. -/
theorem gshMon_tele0_inv {r : GshRule} {a : Nat} {ps : List Judgement}
    (h : gshPrems Mon.pres r (gshTeleJ a 0) = some ps) : ps = [] := by
  cases r <;> first
    | (rw [gshMon_teleNil] at h; exact (Option.some.inj h).symm)
    | (simp [gshPrems, gshTeleJ] at h)

/-- **The grid is closed under the premises of every rule, and they decrease
the rank.** -/
theorem gshGrid_step (n : Nat) (r : GshRule) (J : Judgement) (ps : List Judgement)
    (hJ : J ∈ gshGrid n) (h : gshPrems Mon.pres r J = some ps) :
    ∀ p ∈ ps, p ∈ gshGrid n ∧ gshRank n p < gshRank n J := by
  intro p hp
  simp only [gshGrid, List.mem_append, List.mem_map, List.mem_range] at hJ
  rcases hJ with hJ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · obtain ⟨a, b, hab, rfl⟩ := gshTri_mem n J hJ
    cases b with
    | zero =>
      rw [gshMon_tele0_inv h] at hp
      simp at hp
    | succ b =>
      rw [gshMon_tele_inv h] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨gshGrid_sort (by omega), ?_⟩
        rw [gshRank_sort, gshRank_tele]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        omega
      · refine ⟨gshGrid_tele (by omega), ?_⟩
        rw [gshRank_tele, gshRank_tele]
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        omega
  · rw [gshMon_sort_inv h] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    refine ⟨gshGrid_args (by omega), ?_⟩
    rw [gshRank_args, gshRank_sort]
    omega
  · rw [gshMon_args_inv h] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    refine ⟨gshGrid_tele (by omega), ?_⟩
    rw [gshRank_tele, gshRank_args]
    simp only [Nat.add_mul, Nat.zero_add]
    omega

/-- The hypothesis of `gshMemo_mon` holds for every `n`. -/
theorem gshMemo_mon_nonvacuous (n : Nat) :
    ∃ d, check Mon.pres (.ctx (List.replicate n Mon.M)) d = true :=
  check_complete (gcMonCtx n)

/-- **Memo on the monoid contexts**: on every accepted tree derivation `d` of
the context of `n` copies of `M` (at least `4 · 2ⁿ − 3` nodes), the memoized
checker from the empty table accepts, writing an accepted shared certificate
of at most `(n + 1)(n + 6) / 2` entries and visiting at most
`(n + 1)(n + 6) + 1` nodes. -/
theorem gshMemo_mon {n : Nat} {d : Deriv}
    (h : check Mon.pres (.ctx (List.replicate n Mon.M)) d = true) :
    ∃ c v, gshMemo Mon.pres (gxDerivSize d + 1) [] (.ctx (List.replicate n Mon.M)) d =
        some (c, v) ∧
      gshCheck Mon.pres c = true ∧ Judgement.ctx (List.replicate n Mon.M) ∈ gshJs c ∧
      2 * c.length ≤ (n + 1) * (n + 6) ∧ v ≤ (n + 1) * (n + 6) + 1 ∧
      4 * 2 ^ n ≤ gxDerivSize d + 3 := by
  obtain ⟨T', v, hm⟩ := gshMemo_complete _ d h (Nat.lt_succ_self _) []
  obtain ⟨c, hc_eq, hc, hJ, hcount⟩ :=
    gshMemo_spec (Inv := fun J => J ∈ gshGrid n) (ρ := gshRank n)
      (fun r J ps hJ hp => gshGrid_step n r J ps hJ hp) _ [] _ d T' v hm
  have hc_eq' : T' = c := by simpa using hc_eq
  subst hc_eq'
  obtain ⟨hv, hx, hnd⟩ := hcount (gshGrid_tele (a := 0) (b := n) (by omega))
  have hsub : gshJs T' ⊆ gshGrid n := fun x hx' => (hx x hx').1
  have hle := (hnd (by simp)).length_le_of_subset hsub
  rw [gshJs_length] at hle
  have hg := gshGrid_len n
  exact ⟨T', v, hm, hc, hJ, by omega, by omega, gzMonCtx_nodes n d h⟩

end Gat
end TreeCalculus

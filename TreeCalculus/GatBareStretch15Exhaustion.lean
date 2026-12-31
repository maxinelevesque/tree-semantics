/-
# Exhaustion forces original bare run certificates beyond their budget

UNCOMPILED continuation. Core/Family remain unchanged and are not imported.
The literal original search eagerly builds its candidate list before any
acceptance test. We expose the real compiled map call in that construction,
prove its list-length lower bound from `gcRunC` constructors, and transfer it
by the existing exact compiler simulation and `EvalC` determinism.

The operational lower bound is exponential, at least `4^(k-1)+18` for k>=6.
We separately bridge *depth* fuel to total steps: a successful `Tree.ap d`
has fewer than `3^d` EvalC steps. Consequently every successful evaluation of
the original bare source with first budget k>=6 needs ap fuel strictly above
k. ALL direct old-checker `.run` certificates of its second query are thereby
excluded at budget k, including noncanonical unary-fuel trees.

Not proved here. The literal eventual equal-budget self-play result remains
open. A short second-query certificate might use MP and symbolic reflection;
this module does not exclude those rules. Tree.ap depth, EvalC steps and
stored certificate nodes are kept separate; allocation, live/peak storage,
checker runtime and output-writing cost are not identified with any of them.
-/
import TreeCalculus.GatBoundConExecBareDiag
import TreeCalculus.GatArenaLower
import TreeCalculus.GatSearchUpper

namespace TreeCalculus
namespace Gat

/-- No candidate can accept the actual DB-cooperates first query. -/
theorem r15BareStretch_DB_candidate_reject (k j : Nat) (t : Tree) :
    gpwAccB gpbAx (gpwN k) t (gpwEv gfbDB (gbsBareP k j) Tree.tt) = false := by
  cases h : gpwAccB gpbAx (gpwN k) t (gpwEv gfbDB (gbsBareP k j) Tree.tt) with
  | false => rfl
  | true =>
    obtain ⟨c, hc, hb⟩ := gpwAccB_iff.1 h
    have hp : gpwPrv gpbAx k (gpwEv gfbDB (gbsBareP k j) Tree.tt) :=
      ⟨t, c, hc, by simpa only [gpwVal_N] using hb⟩
    obtain ⟨n, hn⟩ := gpwSound_prv gpbAx_true hp
    exact False.elim (gpbTT_ne_FF (gpvAp_K hn))

/-- Actual list traversal: each input cell forces the recursive map call.
This is a lower bound on compiled weight, not merely on list length. -/
theorem r15BareStretch_map_weight : ∀ l : List Tree,
    ∀ (r : Tree) (a w : Nat),
      Tree.gcRunC gpwProg [Tree.encEnv l] gpwMapStemF r a w → l.length ≤ w
  | [], _, _, _, _ => Nat.zero_le _
  | t :: l, r, a, w, h => by
    unfold gpwMapStemF at h
    cases h with
    | caseLeaf h1 _ => cases h1 with | var hv => simp [Tree.encEnv] at hv
    | caseStem h1 _ => cases h1 with | var hv => simp [Tree.encEnv] at hv
    | caseFork h1 h2 =>
      cases h1 with
      | var hv =>
        simp [Tree.encEnv] at hv
        obtain ⟨rfl, rfl⟩ := hv
        cases h2 with
        | fork _ ht =>
          cases ht with
          | call ha hf hb =>
            cases ha with
            | var hv =>
              simp at hv
              subst hv
              have ef : gpwProg[13]? = some gpwMapStemF := rfl
              rw [ef] at hf
              cases hf
              have ih := r15BareStretch_map_weight l _ _ _ hb
              simp only [List.length_cons]
              omega

/-- Locate the literal map call in one original generator step. -/
theorem r15BareStretch_step_weight {l : List Tree} {r : Tree} {a w : Nat}
    (h : Tree.gcRunC gpwProg [Tree.encEnv l] gpwStepF r a w) : l.length ≤ w := by
  unfold gpwStepF at h
  cases h with
  | fork _ h2 =>
    cases h2 with
    | call ha _ _ =>
      cases ha with
      | fork hmap _ =>
        cases hmap with
        | call hx hf hm =>
          cases hx with
          | var hv =>
            simp at hv
            subst hv
            have ef : gpwProg[13]? = some gpwMapStemF := rfl
            rw [ef] at hf
            cases hf
            have hl := r15BareStretch_map_weight l _ _ _ hm
            omega

/-- At positive budget v the final step really maps the entire previous
stratum, whose length is `gsuCount (v-1)`. No early-search claim is used. -/
theorem r15BareStretch_all_weight (v : Nat) (kN : Tree) (hv : gpwVal kN = v)
    {r : Tree} {a w : Nat}
    (h : Tree.gcRunC gpwProg [kN] gpwAllF r a w) : gsuCount (v - 1) ≤ w := by
  cases v with
  | zero => simp [gsuCount]
  | succ v =>
    have hz : gpwZeroB kN = false := by rw [gpwZeroB_eq]; simp [hv]
    have zr : Tree.Run gpwProg [kN] (.call 4 (.var 0)) Tree.leaf := by
      have h0 := Tree.Run.call (P := gpwProg) (env := [kN]) (f := 4) (e := .var 0)
        (Tree.Run.var rfl) rfl (gpwZero_run kN)
      rw [hz] at h0
      exact h0
    unfold gpwAllF at h
    cases h with
    | caseLeaf h1 h2 =>
      cases h2 with
      | call ha hf hb =>
        cases ha with
        | call ha2 hf2 hb2 =>
          have ef18 : gpwProg[18]? = some gpwAllF := rfl
          rw [ef18] at hf2
          cases hf2
          have ed := Tree.Run.det (garRunC_run ha2)
            (Tree.Run.call (Tree.Run.var rfl) rfl (gpwDec_run kN))
          subst ed
          have er := Tree.Run.det (garRunC_run hb2)
            (gpwAll_run v (gpwDec kN) (by rw [gpwDec_val]; omega))
          subst er
          have ef17 : gpwProg[17]? = some gpwStepF := rfl
          rw [ef17] at hf
          cases hf
          have hl := r15BareStretch_step_weight hb
          rw [gsuAll_length] at hl
          simp only [Nat.add_sub_cancel]
          omega
    | caseStem h1 _ =>
      have e := Tree.Run.det (garRunC_run h1) zr
      cases e
    | caseFork h1 _ =>
      have e := Tree.Run.det (garRunC_run h1) zr
      cases e

/-- Extract the real eager generator call from the original search body. -/
theorem r15BareStretch_search_weight {A kN s r : Tree} {a w : Nat}
    (h : Tree.gcRunC gpwProg [.fork A (.fork kN s)] gpwSearchF r a w) :
    gsuCount (gpwVal kN - 1) ≤ w := by
  unfold gpwSearchF at h
  cases h with
  | caseLeaf h1 _ => cases h1 with | var hv => simp at hv
  | caseStem h1 _ => cases h1 with | var hv => simp at hv
  | caseFork h1 h2 =>
    cases h1 with
    | var hv =>
      simp at hv
      obtain ⟨rfl, rfl⟩ := hv
      cases h2 with
      | caseLeaf h3 _ => cases h3 with | var hv => simp at hv
      | caseStem h3 _ => cases h3 with | var hv => simp at hv
      | caseFork h3 h4 =>
        cases h3 with
        | var hv =>
          simp at hv
          obtain ⟨rfl, rfl⟩ := hv
          cases h4 with
          | call ha _ _ =>
            cases ha with
            | fork _ h6 =>
              cases h6 with
              | fork _ h8 =>
                cases h8 with
                | fork _ h10 =>
                  cases h10 with
                  | call ha' hf' hb' =>
                    cases ha' with
                    | var hv =>
                      simp at hv
                      subst hv
                      have ef : gpwProg[18]? = some gpwAllF := rfl
                      rw [ef] at hf'
                      cases hf'
                      have hl := r15BareStretch_all_weight _ _ rfl hb'
                      omega

/-- Exact compiler simulation supplies the operational lower bound. -/
theorem r15BareStretch_search_count_lower {A kN s r : Tree} {m : Nat}
    (h : Tree.EvalC gpwSearchT (.fork A (.fork kN s)) r m) :
    gsuCount (gpwVal kN - 1) + 18 ≤ m := by
  have hr := (gpwSearchT_run _ _).2 h.eval
  obtain ⟨a, w, hc⟩ := Tree.gcRunC_of_run hr
  have he : Tree.EvalC gpwSearchT (.fork A (.fork kN s)) r (w + 18) :=
    gcEntry_sim (f := 20) (body := gpwSearchF) rfl hc
  have hd := (Tree.EvalC.det h he).2
  have hl := r15BareStretch_search_weight hc
  omega

theorem r15BareStretch_count_four : ∀ a : Nat, 4 ^ (a + 5) ≤ gsuCount (a + 5)
  | 0 => by decide +kernel
  | a + 1 => by
    have ih := r15BareStretch_count_four a
    have hp : 4 ≤ 4 ^ (a + 5) := by
      have hh := Nat.pow_le_pow_right (by omega : 0 < 4) (show 1 ≤ a + 5 by omega)
      simpa using hh
    have hc : 4 ≤ gsuCount (a + 5) := Nat.le_trans hp ih
    have hm := Nat.mul_le_mul_left (gsuCount (a + 5)) hc
    have hi := Nat.mul_le_mul_left 4 ih
    rw [show a + 1 + 5 = (a + 5) + 1 by omega, gsuCount, Nat.pow_succ]
    omega

theorem r15BareStretch_four_vs_three : ∀ a : Nat, 3 ^ (a + 6) < 4 ^ (a + 5)
  | 0 => by decide +kernel
  | a + 1 => by
    have ih := r15BareStretch_four_vs_three a
    have h3 : 3 ^ (a + 1 + 6) = 3 ^ (a + 6) * 3 := by
      simpa only [show a + 1 + 6 = (a + 6) + 1 by omega]
        using (Nat.pow_succ 3 (a + 6))
    have h4 : 4 ^ (a + 1 + 5) = 4 ^ (a + 5) * 4 := by
      simpa only [show a + 1 + 5 = (a + 5) + 1 by omega]
        using (Nat.pow_succ 4 (a + 5))
    rw [h3, h4]
    omega

theorem r15BareStretch_count_exceeds_depth {k : Nat} (hk : 6 ≤ k) :
    3 ^ k < gsuCount (k - 1) := by
  have he : k = (k - 6) + 6 := by omega
  have h1 := r15BareStretch_four_vs_three (k - 6)
  have h2 := r15BareStretch_count_four (k - 6)
  calc
    3 ^ k = 3 ^ ((k - 6) + 6) := congrArg (fun n => 3 ^ n) he
    _ < 4 ^ ((k - 6) + 5) := h1
    _ ≤ gsuCount ((k - 6) + 5) := h2
    _ = gsuCount (k - 1) := congrArg gsuCount (by omega)

/-- The recurrence also retains its genuine doubly exponential growth. -/
theorem r15BareStretch_count_double : ∀ a : Nat,
    2 ^ (2 ^ a) ≤ gsuCount (a + 2)
  | 0 => by decide +kernel
  | a + 1 => by
    have ih := r15BareStretch_count_double a
    have hm := Nat.mul_le_mul ih ih
    calc
      2 ^ (2 ^ (a + 1)) = 2 ^ (2 ^ a + 2 ^ a) := by
        rw [Nat.pow_succ]
        congr 1
        omega
      _ = 2 ^ (2 ^ a) * 2 ^ (2 ^ a) := Nat.pow_add _ _ _
      _ ≤ gsuCount (a + 2) * gsuCount (a + 2) := hm
      _ ≤ 1 + gsuCount (a + 2) + gsuCount (a + 2) * gsuCount (a + 2) := by omega
      _ = gsuCount (a + 1 + 2) := by
        change _ = gsuCount ((a + 2) + 1)
        rfl

/-- The original bare wrappers really execute that first search, for every
opponent and either final answer. The result is independent of early success. -/
theorem r15BareStretch_bare_count_lower (k j : Nat) {Y r : Tree} {m : Nat}
    (h : Tree.EvalC (gbsBareP k j) Y r m) : gsuCount (k - 1) + 18 < m := by
  unfold gbsBareP gbsBarePBOf at h
  cases h with
  | s h1 _ _ =>
    unfold gbsBareP1 gfbComp at h1
    cases h1 with
    | s _ h5 _ =>
      unfold gbsBareC1 gfbComp at h5
      cases h5 with
      | s h7 h8 h9 =>
        cases h7
        obtain ⟨n, hn, hq⟩ := gbsBareQ1_run gpwSearchT gpbAx k j Y
        obtain ⟨e, he⟩ := Tree.EvalC.det h8 hq
        subst e
        have hl := r15BareStretch_search_count_lower h9
        rw [gpwVal_N] at hl
        omega

theorem r15BareStretch_bare_double_exponential {k j : Nat} (hk : 3 ≤ k)
    {Y r : Tree} {m : Nat} (h : Tree.EvalC (gbsBareP k j) Y r m) :
    2 ^ (2 ^ (k - 3)) + 18 < m := by
  have hc := r15BareStretch_count_double (k - 3)
  have he : (k - 3) + 2 = k - 1 := by omega
  rw [he] at hc
  have hl := r15BareStretch_bare_count_lower k j h
  omega

/-- A successful depth-d ap has fewer than 3^d actual evaluation nodes.
This bridges the two metrics in the direction needed for .run exclusion. -/
theorem r15BareStretch_ap_cost : ∀ d : Nat, ∀ f x r : Tree,
    Tree.ap d f x = some r → ∃ m, Tree.EvalC f x r m ∧ m < 3 ^ d := by
  intro d
  induction d with
  | zero => intro f x r h; simp [Tree.ap] at h
  | succ d ih =>
    intro f x r h
    have hp : 0 < 3 ^ d := Nat.pow_pos (by omega)
    match f, x with
    | .leaf, z =>
      simp [Tree.ap] at h
      subst h
      exact ⟨1, .leaf _, by rw [Nat.pow_succ]; omega⟩
    | .stem u, z =>
      simp [Tree.ap] at h
      subst h
      exact ⟨1, .stem _ _, by rw [Nat.pow_succ]; omega⟩
    | .fork .leaf y, z =>
      simp [Tree.ap] at h
      subst h
      exact ⟨1, .k _ _, by rw [Nat.pow_succ]; omega⟩
    | .fork (.stem a) b, z =>
      simp only [Tree.ap] at h
      cases ha : Tree.ap d a z with
      | none => simp [ha] at h
      | some az =>
        cases hb : Tree.ap d b z with
        | none => simp [ha, hb] at h
        | some bz =>
          simp only [ha, hb] at h
          obtain ⟨m1, h1, b1⟩ := ih _ _ _ ha
          obtain ⟨m2, h2, b2⟩ := ih _ _ _ hb
          obtain ⟨m3, h3, b3⟩ := ih _ _ _ h
          exact ⟨_, .s h1 h2 h3, by rw [Nat.pow_succ]; omega⟩
    | .fork (.fork w a) b, .leaf =>
      simp [Tree.ap] at h
      subst h
      exact ⟨1, .tleaf _ _ _, by rw [Nat.pow_succ]; omega⟩
    | .fork (.fork w a) b, .stem u =>
      simp only [Tree.ap] at h
      obtain ⟨m, hm, hb⟩ := ih _ _ _ h
      exact ⟨_, .tstem hm, by rw [Nat.pow_succ]; omega⟩
    | .fork (.fork w a) b, .fork u v =>
      simp only [Tree.ap] at h
      cases hb : Tree.ap d b u with
      | none => simp [hb] at h
      | some bu =>
        simp only [hb] at h
        obtain ⟨m1, h1, b1⟩ := ih _ _ _ hb
        obtain ⟨m2, h2, b2⟩ := ih _ _ _ h
        exact ⟨_, .tfork h1 h2, by rw [Nat.pow_succ]; omega⟩

/-- In particular every literal diagonal-source DB run exceeds k, with an
exponential bound independent of the old quarter-k reflection estimate. -/
theorem r15BareStretch_bare_exponential {k j : Nat} (hk : 6 ≤ k)
    {Y r : Tree} {m : Nat} (h : Tree.EvalC (gbsBareP k j) Y r m) : 3 ^ k < m := by
  have hl := r15BareStretch_bare_count_lower k j h
  have he := r15BareStretch_count_exceeds_depth hk
  omega

/-- All successful depth fuels exceed the first proof budget, for every
opponent. No assumption about symbolic reflection certificates is made. -/
theorem r15BareStretch_bare_ap_lower {k j d : Nat} (hk : 6 ≤ k)
    {Y r : Tree} (h : Tree.ap d (gbsBareP k j) Y = some r) : k < d := by
  obtain ⟨m, hm, hb⟩ := r15BareStretch_ap_cost d _ _ _ h
  have hl := r15BareStretch_bare_exponential hk hm
  apply Nat.lt_of_not_le
  intro hd
  have hp := Nat.pow_le_pow_right (by omega : 0 < 3) hd
  omega

/-- The depth obstruction itself is exponential. The double-exponential
number of actual execution nodes cannot fit in an evaluation tree of depth
at most 2^(k-4), since that tree has branching degree at most three. -/
theorem r15BareStretch_bare_ap_exponential {k j d : Nat} (hk : 4 ≤ k)
    {Y r : Tree} (h : Tree.ap d (gbsBareP k j) Y = some r) : 2 ^ (k - 4) < d := by
  obtain ⟨m, hm, hb⟩ := r15BareStretch_ap_cost d _ _ _ h
  have hl := r15BareStretch_bare_double_exponential (by omega) hm
  apply Nat.lt_of_not_le
  intro hd
  have he : 2 * 2 ^ (k - 4) = 2 ^ (k - 3) := by
    rw [show k - 3 = (k - 4) + 1 by omega, Nat.pow_succ]
    omega
  have hd2 : 2 * d ≤ 2 ^ (k - 3) := by omega
  have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hd2
  have hbases : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by omega) d
  have hfour : 4 ^ d = 2 ^ (2 * d) := by
    change (2 ^ 2) ^ d = 2 ^ (2 * d)
    exact (Nat.pow_mul 2 2 d).symm
  rw [hfour] at hbases
  omega

theorem r15BareStretch_fuel_lt_size : ∀ t : Tree, gpwFuel t < t.size
  | .leaf => by simp [gpwFuel, Tree.size]
  | .stem t => by have ih := r15BareStretch_fuel_lt_size t; simp only [gpwFuel, Tree.size]; omega
  | .fork a b => by simp only [gpwFuel, Tree.size]; omega

/-- Every possible raw .run witness for the original second query exceeds
k, even when its unary fuel payload is a noncanonical tree. -/
theorem r15BareStretch_direct_run_grade {k : Nat} (hk : 6 ≤ k) {u : Tree}
    (hu : Tree.ap (gpwFuel u) (gbsBareP k k) gfbDB = some Tree.ff) :
    k < (gpwPRun u (gbsBareP k k) gfbDB).size := by
  have hd := r15BareStretch_bare_ap_lower hk hu
  have hs := r15BareStretch_fuel_lt_size u
  simp only [gpwPRun, Tree.size]
  omega

/-- Exact stored trees for direct .run certificates inherit the exponential
depth lower bound, rather than merely a lower bound on total runtime. -/
theorem r15BareStretch_direct_run_exponential_grade {k : Nat} (hk : 4 ≤ k) {u : Tree}
    (hu : Tree.ap (gpwFuel u) (gbsBareP k k) gfbDB = some Tree.ff) :
    2 ^ (k - 4) < (gpwPRun u (gbsBareP k k) gfbDB).size := by
  have hd := r15BareStretch_bare_ap_exponential hk hu
  have hs := r15BareStretch_fuel_lt_size u
  simp only [gpwPRun, Tree.size]
  omega

/-- Literal old-checker acceptance of a direct run tree cannot fit within
the diagonal budget. This covers ALL fuel trees u and all returned grades c. -/
theorem r15BareStretch_no_direct_run {k : Nat} (hk : 6 ≤ k) (u : Tree) :
    ¬ ∃ c, gpwChk gpbAx .leaf (gpwPRun u (gbsBareP k k) gfbDB) =
      some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c) ∧ c ≤ k := by
  rintro ⟨c, hc, hb⟩
  have hr := gpwChk_iff.1 hc
  have hs := gpwR_size hr rfl
  cases hr with
  | run hv =>
    have hl := r15BareStretch_direct_run_grade hk hv
    omega

/-- A nonvacuous diagonal-source application: the DB execution exists,
exceeds the exponential bound, and every direct .run attempt at grade k fails. -/
theorem r15BareStretch_diagonal_exhaustion (k : Nat) (hk : 6 ≤ k) :
    (∃ m, Tree.EvalC (gbsBareP k k) gfbDB Tree.ff m ∧
      2 ^ (2 ^ (k - 3)) + 18 < m ∧ 3 ^ k < m) ∧
    (∀ u, ¬ ∃ c, gpwChk gpbAx .leaf (gpwPRun u (gbsBareP k k) gfbDB) =
      some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c) ∧ c ≤ k) := by
  obtain ⟨m, hm⟩ := (gbsBareP_DB k k).cost
  exact ⟨⟨m, hm, r15BareStretch_bare_double_exponential (by omega) hm,
    r15BareStretch_bare_exponential hk hm⟩, r15BareStretch_no_direct_run hk⟩

/-- Positive control: a literal direct run certificate DOES exist at a larger
grade. The exclusion above is a budget theorem, not a rejection of all runs. -/
theorem r15BareStretch_direct_run_above_budget (k : Nat) (hk : 6 ≤ k) :
    ∃ u, let t := gpwPRun u (gbsBareP k k) gfbDB
      gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, t.size) ∧
        k < t.size := by
  obtain ⟨m, hm⟩ := (gbsBareP_DB k k).cost
  have hv : Tree.ap (gpwFuel (Tree.num m)) (gbsBareP k k) gfbDB = some Tree.ff := by
    rw [gpwFuel_num]
    exact hm.ap
  have hr : GpwChkR gpbAx .leaf (gpwPRun (Tree.num m) (gbsBareP k k) gfbDB)
      (gpwEv (gbsBareP k k) gfbDB Tree.ff) _ := .run hv
  have he := gpwR_size hr rfl
  have hc := gpwChk_of_R hr
  rw [he] at hc
  exact ⟨Tree.num m, hc, r15BareStretch_direct_run_grade hk hv⟩

/-- Any hypothesized affordable second certificate has a genuinely different
tree from every direct run witness. No claim about its remaining rule trace
is hidden in this conclusion. -/
theorem r15BareStretch_affordable_second_not_direct {k : Nat} (hk : 6 ≤ k)
    (hp : gpwPrv gpbAx k (gpwEv (gbsBareP k k) gfbDB Tree.ff)) :
    ∃ t, gpwChk gpbAx .leaf t =
      some (gpwEv (gbsBareP k k) gfbDB Tree.ff, t.size) ∧ t.size ≤ k ∧
      ∀ u, t ≠ gpwPRun u (gbsBareP k k) gfbDB := by
  obtain ⟨t, c, ht, hc⟩ := hp
  have he := gpwR_size ht rfl
  have hchk := gpwChk_of_R ht
  rw [he] at hchk
  refine ⟨t, hchk, by omega, ?_⟩
  intro u hu
  apply r15BareStretch_no_direct_run hk u
  refine ⟨c, ?_, hc⟩
  simpa only [hu] using gpwChk_of_R ht

/-- Only the outer evaluation tag is inspected. -/
def r15BareStretchIsEval : Tree → Bool
  | .fork (.stem .leaf) _ => true
  | _ => false

theorem r15BareStretch_axiom_not_eval (Y : Tree) :
    r15BareStretchIsEval (gpbOut gpwSearchT Y) = false := by
  rcases Y with _ | (_ | p | ⟨p, q⟩) | ⟨(_ | t | ⟨x, y⟩), v⟩ <;> rfl

/-- Structural provenance for ANY closed original evaluation theorem:
its outer certificate rule is MP or run. Original axiom outputs, seals,
necessitation and congruence cannot themselves have an evaluation head. -/
theorem r15BareStretch_eval_root {ctx t s : Tree} {c : Nat}
    (h : GpwChkR gpbAx ctx t s c) : ctx = .leaf →
    r15BareStretchIsEval s = true →
    (∃ p q, t = gpwPMP p q) ∨ (∃ u f x, t = gpwPRun u f x) := by
  cases h with
  | k => intro _ hs; simp [r15BareStretchIsEval, gpwImp] at hs
  | s => intro _ hs; simp [r15BareStretchIsEval, gpwSAx, gpwImp] at hs
  | mp hp hq => intro _ _; exact Or.inl ⟨_, _, rfl⟩
  | run hv => intro _ _; exact Or.inr ⟨_, _, _, rfl⟩
  | nec hp hc => intro _ hs; simp [r15BareStretchIsEval, gpwQ, gpwBox] at hs
  | bc h1 h2 => intro _ hs; simp [r15BareStretchIsEval, gpwImp] at hs
  | @tmpl ctx hs kN T s c hT hc =>
    intro _ ht
    cases hs <;> simp [r15BareStretchIsEval, gpwChain, gpwQ, gpwBox, gpwImp] at ht
  | hyp hi => intro he _; subst he; simp [gpwNth] at hi
  | @ax ctx n Y s hv =>
    intro _ hs
    have he := Tree.Eval.det (Tree.ap_sound _ _ _ _ hv) (gpbAx_eval gpwSearchT Y)
    subst he
    rw [r15BareStretch_axiom_not_eval] at hs
    cases hs

/-- Every affordable diagonal second certificate must end in an actual MP
node with the displayed accepted premises and exact additive grade. This
does not assert that an R3 node occurs deeper in those premises. -/
theorem r15BareStretch_affordable_second_mp {k : Nat} (hk : 6 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t =
      some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c)) (hb : c ≤ k) :
    ∃ p q A a b, t = gpwPMP p q ∧
      GpwChkR gpbAx .leaf p (gpwImp A (gpwEv (gbsBareP k k) gfbDB Tree.ff)) a ∧
      GpwChkR gpbAx .leaf q A b ∧ c = a + b + 5 := by
  have hr := gpwChk_iff.1 hc
  have hs := gpwR_size hr rfl
  rcases r15BareStretch_eval_root hr rfl rfl with ⟨p, q, ht⟩ | ⟨u, f, x, ht⟩
  · subst t
    cases hr with
    | mp hp hq => exact ⟨_, _, _, _, _, rfl, hp, hq, rfl⟩
  · subst t
    cases hr with
    | run hv =>
      have hl := r15BareStretch_direct_run_grade hk hv
      omega

def r15BareStretchExhaustionThreshold : Nat := 2 * gbsBarePc + 1606

/-- The new obstruction persists when the source itself fits within k.
Thus it is not another application of the Core's source-size guard. -/
theorem r15BareStretch_exhaustion_source_fits {k : Nat}
    (hk : r15BareStretchExhaustionThreshold ≤ k) : (gbsBareP k k).size ≤ k := by
  have hl := gpwLogThr (Q := 5) (gpwB_sq k)
    (show 64 * 5 * 5 ≤ k by dsimp only [r15BareStretchExhaustionThreshold] at hk; omega)
  have hn := gpwN_size k
  dsimp only [r15BareStretchExhaustionThreshold] at hk
  rw [gbsBareP_size]
  omega

/-- Arbitrarily large original diagonal sources fit in the common budget,
really defect against DB after doubly exponential work, and nevertheless
have no direct run certificate at that common budget. -/
theorem r15BareStretch_exhaustion_unbounded (N : Nat) :
    ∃ k, N ≤ k ∧ (gbsBareP k k).size ≤ k ∧
      (∃ m, Tree.EvalC (gbsBareP k k) gfbDB Tree.ff m ∧
        2 ^ (2 ^ (k - 3)) + 18 < m ∧ 3 ^ k < m) ∧
      (∀ u, ¬ ∃ c, gpwChk gpbAx .leaf (gpwPRun u (gbsBareP k k) gfbDB) =
        some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c) ∧ c ≤ k) := by
  let k := N + r15BareStretchExhaustionThreshold
  have hk : r15BareStretchExhaustionThreshold ≤ k := by dsimp [k]; omega
  have hs : 6 ≤ k := by dsimp [k, r15BareStretchExhaustionThreshold]; omega
  have hh := r15BareStretch_diagonal_exhaustion k hs
  exact ⟨k, by dsimp [k]; omega, r15BareStretch_exhaustion_source_fits hk, hh.1, hh.2⟩

end Gat
end TreeCalculus

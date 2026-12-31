/-
# A search that trusts itself: graded Löb for the search tree

`GatReflLob` builds a checker that consults itself on marked certificates and
reads the two halves of graded Löb off it: self-trust is sound at every grade
(`glR_sound`, from `glob_all`) and total at no grade (`glR_total_fails`).
Here the same construction is made for the search tree `gsSearchT` of
`GatSearchRun`, reusing the machinery (`fixD`, `glob_all`, `GBox`, `TBox`,
`Within`, the marks `glMark`): `gsR = fixD gsRStep` answers a search request
`gsIn P pool n k J` by running `gsSearchT`, and a *marked* request `△ u` by
consulting itself on `u` and trusting the answer, without checking it again.

**Requests and right answers.** A request is a search input under any number
of marks, or a leaf (`gsReqC`). An answer `r` is right (`gsVerdict`) when, if
it is `△ c`, then `c` is the code of a derivation that `check` accepts for the
judgement of the request: a found derivation is a real one. A leaf answer
("not found") is always right.

**Self-trust is sound one grade down** (`gsR_sound`): the step preserves the
box `GBox gsReqC gsVerdict` at every grade (on a mark it returns the answer of
the tree one unfolding down, which is right by the box; on a request it
returns the checked search's answer), so by `glob_all` the fixed point's
answers are right at every grade, whatever the number of marks. As for the
checker, a mark costs exactly 22 of disp's steps and 21 copies (`gsR_tower`).

**Total self-trust fails at every grade** (`gsR_total_fails`): "every
request on which the search succeeds is answered with a derivation within
`(N, K)`" is false for every `(N, K)`, since `N + 1` marks already cost more
than `N` steps, although each such request is answered at some budget
(`gsR_complete`). Together with `gsBudget_incomplete` (no fuel of the search
itself is complete) this is the search's form of the graded-Löb boundary:
trusting one's own answers is safe for "what is found is right", and no
single uniform budget covers every marked request. (The failure of totality
comes from padding: arbitrarily many marks around one request, each costing
steps; it is the unbounded cost of self-consultation, not a new
counterexample to a Löb rule for the total box.)

* `gsCodeArm`, `gsArmAt`, `gsRBody`, `gsRStep`, **`gsR`**   the self-consulting search, as trees
* `gsRStep_eval`, `gsRStep_disp`, `gsRStep_ds`, `gsRBody_req_eval`, `gsRBody_stem_disp`,
  `gsRBody_stem_ds`               its runs
* `gsIsReq`, `gsReqC`, `gsAnsOK`, `gsVerdict`, `gsValid`   requests and right answers
* `gsRBody_box`, **`gsR_sound`**   **`GBox gsReqC gsVerdict N K gsR`** for all `N K`
* `gsR_stem_within`, **`gsR_tower`**   a mark costs exactly 22 steps and 21 copies
* `gsR_req`, **`gsR_complete`**, `gsR_found`   a marked request is answered by the search's
                                  answer at some budget, and a found answer is a checked derivation
* **`gsR_total_fails`**            the total box fails for `gsR` at every grade

Not proved here. The self-consultation is on marked requests, not on the
subgoals inside the search: the first-order language of `GatSearchProg`
cannot call a tree given as data, so a search whose recursive calls go
through its own fixed point (a lemma cache trusted one grade down) is not
built; the marks model only the outermost "ask myself" step. The disp cost of
`gsSearchT` on a request is not computed (only that it finishes), so the
grades here and the fuel of `gsSearchWith` are not compared. As in
`GatReflLob`, this is a program consulting itself on a request format, not a
theory proving statements about its own provability.
-/
import TreeCalculus.GatSearchRun
import TreeCalculus.GatReflLob

namespace TreeCalculus
namespace Gat
open Examples
open Tree.GradedLob (GBox TBox Within glob_all fixD_disp_iff fixD_ds_iff dStep dCopy)
open Tree.SymM (fixD)

/-! ## The self-consulting search as trees -/

/-- The arm for a plain request `△ p q`: `S (K (△ (△ (K gsSearchT)))) △`. -/
def gsCodeArm : Tree :=
  .fork (.stem (.fork .leaf (.stem (.stem (.fork .leaf gsSearchT))))) .leaf

/-- What the arm gives on `p`: `S (K gsSearchT) (△ p)`. -/
def gsArmAt (p : Tree) : Tree := .fork (.stem (.fork .leaf gsSearchT)) (.stem p)

theorem gsCodeArm_eval (p : Tree) : Tree.Eval gsCodeArm p (gsArmAt p) :=
  .s (.k _ p) (.leaf p) (.stem _ _)

theorem gsArmAt_eval {p q r : Tree} (h : Tree.Eval gsSearchT (.fork p q) r) :
    Tree.Eval (gsArmAt p) q r :=
  .s (.k _ q) (.stem p q) h

/-- **The body over `X`**: on a leaf it answers `△` (not found), on a mark
`△ u` it asks `X` about `u`, on a request `△ p q` it runs `gsSearchT`. -/
def gsRBody (X : Tree) : Tree := .fork (.fork .leaf X) gsCodeArm

/-- The step `X ↦ gsRBody X`, as the tree `S (S (K △) (△ △)) (K gsCodeArm)`. -/
def gsRStep : Tree :=
  .fork (.stem (.fork (.stem (.fork .leaf .leaf)) (.stem .leaf))) (.fork .leaf gsCodeArm)

/-- **The self-consulting search**: the fixed point of `gsRStep`. -/
def gsR : Tree := fixD gsRStep

theorem gsRStep_notK : Tree.isKLit gsRStep = false := rfl

theorem gsRBody_notK (X : Tree) : Tree.isKLit (gsRBody X) = false := rfl

theorem gsRBody_dStep (X : Tree) : dStep (gsRBody X) = 19 := by simp [dStep, gsRBody_notK]

theorem gsRBody_dCopy (X : Tree) : dCopy (gsRBody X) = 19 := by simp [dCopy, gsRBody_notK]

theorem gsRStep_eval (X : Tree) : Tree.Eval gsRStep X (gsRBody X) :=
  .s (.s (.k _ X) (.stem _ X) (.leaf _)) (.k _ X) (.stem _ _)

/-- The step costs disp exactly 2 steps. -/
theorem gsRStep_disp (X : Tree) : Tree.EvalDisp gsRStep X (gsRBody X) 2 := by
  have h1 : Tree.EvalDisp (.fork (.stem (.fork .leaf .leaf)) (.stem .leaf)) X
      (.stem (.fork .leaf X)) 1 :=
    glDisp_cast (Tree.EvalDisp.s (Tree.EvalDisp.k .leaf X) (fun _ h => by cases h)
      (Tree.EvalDisp.stem .leaf X) (Tree.EvalDisp.leaf _)) (by simp [Tree.kc, Tree.isKLit])
  exact glDisp_cast (Tree.EvalDisp.s h1 (fun _ h => by cases h) (Tree.EvalDisp.k gsCodeArm X)
    (Tree.EvalDisp.stem _ gsCodeArm)) (by simp [Tree.kc, Tree.isKLit])

/-- The step makes exactly 2 copies. -/
theorem gsRStep_ds (X : Tree) : Tree.EvalDS gsRStep X (gsRBody X) 2 := by
  have h1 : Tree.EvalDS (.fork (.stem (.fork .leaf .leaf)) (.stem .leaf)) X
      (.stem (.fork .leaf X)) 1 :=
    glDS_cast (Tree.EvalDS.s (Tree.EvalDS.k .leaf X) (fun _ h => by cases h)
      (Tree.EvalDS.stem .leaf X) (Tree.EvalDS.leaf _)) rfl
  exact glDS_cast (Tree.EvalDS.s h1 (fun _ h => by cases h) (Tree.EvalDS.k gsCodeArm X)
    (Tree.EvalDS.stem _ gsCodeArm)) rfl

/-- On a request the body runs the search tree. -/
theorem gsRBody_req_eval (X : Tree) (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) :
    Tree.Eval (gsRBody X) (gsIn P pool n k J) (gtOpt gtDeriv (gsSearchWith P pool J n k)) :=
  .tfork (gsCodeArm_eval _) (gsArmAt_eval (gsSearchT_total P pool n k J))

theorem gsRBody_stem_disp {X u r : Tree} {n : Nat} :
    Tree.EvalDisp (gsRBody X) (.stem u) r n ↔ ∃ n', Tree.EvalDisp X u r n' ∧ n = n' + 1 := by
  constructor
  · intro h
    unfold gsRBody at h
    cases h with
    | tstem h => exact ⟨_, h, rfl⟩
  · rintro ⟨n', h, rfl⟩
    exact .tstem h

theorem gsRBody_stem_ds {X u r : Tree} {k : Nat} :
    Tree.EvalDS (gsRBody X) (.stem u) r k ↔ Tree.EvalDS X u r k := by
  constructor
  · intro h
    unfold gsRBody at h
    cases h with
    | tstem h => exact h
  · intro h
    exact .tstem h

/-! ## Requests and right answers -/

/-- `a` is a search input. -/
def gsIsReq (a : Tree) : Prop := ∃ P pool n k J, a = gsIn P pool n k J

/-- **Requests**: a search input under marks, or a leaf. -/
def gsReqC : Tree → Prop
  | .leaf => True
  | .stem u => gsReqC u
  | .fork p q => gsIsReq (.fork p q)

/-- **What a found answer must be**: the code of a derivation that `check`
accepts for the judgement of the request. -/
def gsAnsOK : Tree → Tree → Prop
  | .leaf, _ => False
  | .stem u, c => gsAnsOK u c
  | .fork p q, c => ∃ P pool n k J d, Tree.fork p q = gsIn P pool n k J ∧ c = gtDeriv d ∧
      check P J d = true

/-- **A right answer**: if it is a find `△ c`, then `c` is a checked derivation. -/
def gsVerdict (a r : Tree) : Prop := ∀ c, r = .stem c → gsAnsOK a c

/-- **A request on which the search succeeds.** -/
def gsValid : Tree → Prop
  | .leaf => False
  | .stem u => gsValid u
  | .fork p q => ∃ P pool n k J d, Tree.fork p q = gsIn P pool n k J ∧
      gsSearchWith P pool J n k = some d

theorem gsReqC_mark (a : Tree) : ∀ m, gsReqC (glMark m a) = gsReqC a
  | 0 => rfl
  | m + 1 => gsReqC_mark a m

theorem gsAnsOK_mark (a c : Tree) : ∀ m, gsAnsOK (glMark m a) c = gsAnsOK a c
  | 0 => rfl
  | m + 1 => gsAnsOK_mark a c m

theorem gsValid_mark (a : Tree) : ∀ m, gsValid (glMark m a) = gsValid a
  | 0 => rfl
  | m + 1 => gsValid_mark a m

/-! ## Self-trust is sound one grade down -/

/-- **The step preserves right answers at every grade**: a mark is answered
by `X` within the same budget, a request by the checked search. -/
theorem gsRBody_box {X : Tree} {n k : Nat} (hX : GBox gsReqC gsVerdict n k X) :
    GBox gsReqC gsVerdict n k (gsRBody X) := by
  intro a r ha hw
  obtain ⟨n', k', h1, h2, l1, l2⟩ := hw
  cases a with
  | leaf =>
    unfold gsRBody at h1
    cases h1 with
    | tleaf =>
      intro c h
      cases h
  | stem u =>
    obtain ⟨n'', h1', rfl⟩ := gsRBody_stem_disp.1 h1
    exact hX u r ha ⟨n'', k', h1', gsRBody_stem_ds.1 h2, by omega, l2⟩
  | fork p q =>
    obtain ⟨P, pool, n0, k0, J, e⟩ := ha
    have hr := (gsRBody_req_eval X P pool n0 k0 J).evalD
    rw [← e] at hr
    have er := h1.evalD.det hr
    subst er
    intro c hc
    cases hs : gsSearchWith P pool J n0 k0 with
    | none => rw [hs] at hc; simp [gtOpt] at hc
    | some d =>
      rw [hs] at hc
      simp only [gtOpt, Tree.stem.injEq] at hc
      exact ⟨P, pool, n0, k0, J, d, e, hc.symm, gsSearchWith_sound hs⟩

/-- **The self-consulting search is sound at every grade** (`glob_all`):
every derivation it returns within any budget, under any number of marks, is
accepted by `check` for the judgement of the request. -/
theorem gsR_sound (N K : Nat) : GBox gsReqC gsVerdict N K gsR :=
  glob_all gsRStep_notK (fun _ _ X hX => ⟨gsRBody X, (gsRStep_eval X).evalD, gsRBody_box hX⟩) N K

/-- What a found answer to a marked request gives. -/
theorem gsR_found {P : Pres} {pool : List Tm} {n k : Nat} {J : Judgement} {m N K : Nat} {c : Tree}
    (h : Within N K gsR (glMark m (gsIn P pool n k J)) (.stem c)) :
    ∃ d, c = gtDeriv d ∧ check P J d = true := by
  have hc : gsReqC (glMark m (gsIn P pool n k J)) := by
    rw [gsReqC_mark]; exact ⟨P, pool, n, k, J, rfl⟩
  have := gsR_sound N K _ _ hc h c rfl
  rw [gsAnsOK_mark] at this
  obtain ⟨P', pool', n', k', J', d, e, rfl, hd⟩ := this
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := gsIn_injective e
  exact ⟨d, rfl, hd⟩

/-! ## The exact price of a mark -/

theorem gsR_unfold_disp {a r : Tree} {n : Nat} :
    Tree.EvalDisp gsR a r n ↔ ∃ n2, Tree.EvalDisp (gsRBody gsR) a r n2 ∧ n = n2 + 21 := by
  unfold gsR
  rw [fixD_disp_iff gsRStep_notK]
  constructor
  · rintro ⟨G, n1, n2, hG, h2, rfl⟩
    obtain ⟨e1, e2⟩ := hG.det (gsRStep_disp (fixD gsRStep))
    subst e1 e2
    exact ⟨n2, h2, by rw [gsRBody_dStep]; omega⟩
  · rintro ⟨n2, h2, rfl⟩
    exact ⟨_, 2, n2, gsRStep_disp _, h2, by rw [gsRBody_dStep]; omega⟩

theorem gsR_unfold_ds {a r : Tree} {k : Nat} :
    Tree.EvalDS gsR a r k ↔ ∃ k2, Tree.EvalDS (gsRBody gsR) a r k2 ∧ k = k2 + 21 := by
  unfold gsR
  rw [fixD_ds_iff gsRStep_notK]
  constructor
  · rintro ⟨G, k1, k2, hG, h2, rfl⟩
    obtain ⟨e1, e2⟩ := hG.det (gsRStep_ds (fixD gsRStep))
    subst e1 e2
    exact ⟨k2, h2, by rw [gsRBody_dCopy]; omega⟩
  · rintro ⟨k2, h2, rfl⟩
    exact ⟨_, 2, k2, gsRStep_ds _, h2, by rw [gsRBody_dCopy]; omega⟩

theorem gsR_stem_disp {u r : Tree} {n : Nat} :
    Tree.EvalDisp gsR (.stem u) r n ↔ ∃ n', Tree.EvalDisp gsR u r n' ∧ n = n' + 22 := by
  constructor
  · intro h
    obtain ⟨n2, h2, rfl⟩ := gsR_unfold_disp.1 h
    obtain ⟨n', h', rfl⟩ := gsRBody_stem_disp.1 h2
    exact ⟨n', h', by omega⟩
  · rintro ⟨n', h', rfl⟩
    exact gsR_unfold_disp.2 ⟨n' + 1, gsRBody_stem_disp.2 ⟨n', h', rfl⟩, by omega⟩

theorem gsR_stem_ds {u r : Tree} {k : Nat} :
    Tree.EvalDS gsR (.stem u) r k ↔ ∃ k', Tree.EvalDS gsR u r k' ∧ k = k' + 21 := by
  constructor
  · intro h
    obtain ⟨k2, h2, rfl⟩ := gsR_unfold_ds.1 h
    exact ⟨k2, gsRBody_stem_ds.1 h2, rfl⟩
  · rintro ⟨k', h', rfl⟩
    exact gsR_unfold_ds.2 ⟨k', gsRBody_stem_ds.2 h', rfl⟩

/-- **One mark is one grade down.** -/
theorem gsR_stem_within {u r : Tree} {N K : Nat} :
    Within N K gsR (.stem u) r ↔ 22 ≤ N ∧ 21 ≤ K ∧ Within (N - 22) (K - 21) gsR u r := by
  constructor
  · rintro ⟨n, k, h1, h2, l1, l2⟩
    obtain ⟨n', h1', rfl⟩ := gsR_stem_disp.1 h1
    obtain ⟨k', h2', rfl⟩ := gsR_stem_ds.1 h2
    exact ⟨by omega, by omega, n', k', h1', h2', by omega, by omega⟩
  · rintro ⟨l1, l2, n', k', h1, h2, l3, l4⟩
    exact ⟨n' + 22, k' + 21, gsR_stem_disp.2 ⟨n', h1, rfl⟩, gsR_stem_ds.2 ⟨k', h2, rfl⟩,
      by omega, by omega⟩

/-- **The tower of marks**: `m` marks cost exactly `22m` steps and `21m`
copies. -/
theorem gsR_tower {a r : Tree} : ∀ (m : Nat) {N K : Nat},
    Within N K gsR (glMark m a) r ↔
      22 * m ≤ N ∧ 21 * m ≤ K ∧ Within (N - 22 * m) (K - 21 * m) gsR a r
  | 0, N, K => by simp [glMark]
  | m + 1, N, K => by
    rw [show glMark (m + 1) a = .stem (glMark m a) from rfl, gsR_stem_within, gsR_tower m,
      show N - 22 - 22 * m = N - 22 * (m + 1) by omega,
      show K - 21 - 21 * m = K - 21 * (m + 1) by omega]
    constructor
    · rintro ⟨_, _, _, _, h⟩
      exact ⟨by omega, by omega, h⟩
    · rintro ⟨_, _, h⟩
      exact ⟨by omega, by omega, by omega, by omega, h⟩

/-! ## Every request is answered at some budget; none suffices for all -/

/-- On a plain request `gsR` gives the checked search's answer, at some budget. -/
theorem gsR_req (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) :
    ∃ N K, Within N K gsR (gsIn P pool n k J) (gtOpt gtDeriv (gsSearchWith P pool J n k)) := by
  have hD := (gsRBody_req_eval gsR P pool n k J).evalD
  obtain ⟨a, ha⟩ := hD.disp
  obtain ⟨b, hb⟩ := hD.copies
  exact ⟨a + 21, b + 21, a + 21, b + 21, gsR_unfold_disp.2 ⟨a, ha, rfl⟩,
    gsR_unfold_ds.2 ⟨b, hb, rfl⟩, Nat.le_refl _, Nat.le_refl _⟩

/-- **Every marked request is answered, at some budget, with the search's
answer.** -/
theorem gsR_complete (P : Pres) (pool : List Tm) (n k : Nat) (J : Judgement) (m : Nat) :
    ∃ N K, Within N K gsR (glMark m (gsIn P pool n k J)) (gtOpt gtDeriv (gsSearchWith P pool J n k)) := by
  obtain ⟨N, K, hw⟩ := gsR_req P pool n k J
  refine ⟨N + 22 * m, K + 21 * m, (gsR_tower m).2 ⟨by omega, by omega, ?_⟩⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact hw

/-- A request on which the search succeeds: `⊢ [] tele` in monoids, fuel 1. -/
def gsReq0 : Tree := gsIn Mon.pres [] 1 0 (.tele [] [])

theorem gsReq0_valid : gsValid gsReq0 := ⟨Mon.pres, [], 1, 0, .tele [] [], .teleNil, rfl, rfl⟩

/-- **The total box fails for the self-consulting search at every grade**: no
budget `(N, K)` answers every request on which the search succeeds with a
find, since `N + 1` marks cost more than `N` steps. Each such request is
answered at *some* budget (`gsR_complete`); none suffices for all. -/
theorem gsR_total_fails (N K : Nat) : ¬ TBox gsValid (fun _ r => r ≠ .leaf) N K gsR := by
  intro h
  obtain ⟨r, hw, -⟩ := h (glMark (N + 1) gsReq0) (by rw [gsValid_mark]; exact gsReq0_valid)
  have := ((gsR_tower (N + 1)).1 hw).1
  omega

end Gat
end TreeCalculus

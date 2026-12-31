/-
# Knowing on a budget, computed: non-omniscience and the cost of nesting

The computational instance of `GatBudgetKnow`. The agents share the sized
proof system of `GatProvLobXSys` (proofs are trees, cost is size, the checker
is `gpwChk`, the axiom scheme a tree `Ax`), and differ in their budgets: agent
`i` with budget `ρ i` knows the sentence `φ` when the checker accepts a proof
of `φ` of cost at most `ρ i`, that is `gpwPrv Ax (ρ i) φ`. "Agent with budget
`k` knows `φ`" is itself a sentence, the quoted box `□ₖ φ = gpwBx k φ`, true
exactly when `gpwPrv Ax k φ` (`gpwQ_true`). Everyone knows `φ` at the profile
`ρ` when every agent does (`gbwEK`). In this shared system that is knowledge at
the least budget (`gbwEK_min`); agents with different systems, which name each
other's checkers, are in `GatBudgetKnowBot`.

**A size measure that proofs pay for.** `gbwMu` reads a sentence as the part
of it that a proof must write down: the consequent of an implication, the
program and the input of an evaluation claim (not its value), and for a quoted
box its numeral, 7, and the measure of the sentence inside. For every proof
under hypotheses `ctx` (`gbwMu_chk`),

  `GpwChkR Ax ctx t s c → gbwMu s ≤ 2 (|t| + |ctx|) + A`,

provided every output of the axiom scheme on `Y` has measure at most
`2|Y| + A` (`GbwAxBd Ax A`; `gpwAx0` has `A = 0`, `gbwAx0_bd`; FairBot's
scheme has `A = |gpwSearchT| + |gfbAx| + 3`, `GatBudgetKnowBot`). The factor 2
is for the scheme, whose inputs may be read twice. So a sentence known at
budget `r` has measure at most `2r + 2 + A` (`gbwPrv_mu`).

**Depth costs.** `gbwNest [k₁, …, kₙ] φ = □_{k₁} … □_{kₙ} φ`. Its measure is
exactly `Σ (|⌜kⱼ⌝| + 7) + gbwMu φ ≥ 8n` (`gbwMu_nest`, `gbwNestSum_ge`), so

  `2r + 2 + A < 8n → ¬ gpwPrv Ax r (□_{k₁} … □_{kₙ} φ)`   (`gbwNest_not_prv_len`),

for every sentence `φ` and every grades `kⱼ`. Conversely a proof of `φ` of
cost `m` gives the nest at cost `m + Σ (|⌜kⱼ⌝| + 7)` by necessitation, when
each grade covers the cost of what is inside it (`gbwSched`, `gbwNest_prv`):
the least cost of a depth-`n` nest lies between `(Σ − 2 − A)/2` and `m + Σ`.

**Iterated common knowledge is unreachable at every finite budget.** The
iterate `E_ρ^n φ` is read along chains: for every chain of agents
`i₁ … iₙ`, the sentence `□_{ρ i₁} … □_{ρ iₙ} φ` is true (`gbwEIt`; `E^1` is
`gbwEK`, `gbwEIt_one`); common knowledge is every iterate (`gbwCKc`). If all
budgets are at most `r` and there is an agent, then for every sentence `φ`

  `2r + 2 + A < 8n → ¬ E_ρ^{n+1} φ`   (`gbwCK_unreachable`),  hence `¬ C_ρ φ`   (`gbwCKc_false`).

Truth itself fails, not only knowledge: `□_k X` is true only if `X` has a
proof within `k`. The source of this bound is sentence size, and nothing
deeper: each box of this language writes a budget numeral and its own
structure into the sentence (and in `GatBudgetKnowBot`, the checker's search
tree), and a proof must write down (the measure of) what it proves. It is not
a general impossibility of nested knowledge: in Artemov and Kuznets's `S4_step`
and structured modalities, where `|!k| = |k| + 1`, nested knowledge is cheap,
and a language with a compact notation for `Eⁿ` would not have this bound. With a growing family of finite budget ladders every level
is reached for every known fact (`gbwTower`, `gbwTower_true`): level `j` at the
budget that pays for level `j − 1`. The outer budget grows with the depth, so
this is not common knowledge under one fixed schedule with a finite outer budget.

**Non-omniscience.** For every budget `r` there is a sentence `ψ` that is
provably equivalent to `⊥ ⇒ (⊥ ⇒ ⊥)` (known at budget 5), is provable, and is
not known at budget `r` (`gbwNotOmni`; `ψ` is a tower of `r + A + 1` boxes):
knowledge at a fixed budget is closed neither under consequence nor under
provable equivalence (`gbwNotRE`), while every frame of `GatBudgetKnow` is
(`gbwRE`). Closure holds with an additive cost: modus ponens costs 5
(`gpwPrv_mp`, round 9's checker), so `E_ρ (φ ⇒ ψ)` and `E_{ρ'} φ` give
`E_{ρ + ρ' + 5} ψ` (`gbwEK_mp`); inside the system, distribution concludes at
grade `a + b + 5` (`gpwPrv_dist`), and conjunction of tests costs 7 in round
10's frame (`gnsNu_conj`). This is the picture of Artemov and Kuznets
("Logical omniscience as infeasibility", 2014): knowledge is the existence of
a feasible proof, and the cost of a consequence is paid by the agent. In
their terms the knowledge assertion "the checker accepts a proof of `φ` of
cost at most `r`" carries its effort `r` in binary; the weak feasibility test
(their Def. 3.3) is not studied here.

* `gbwMu`, `gbwMu_imp`, `gbwMu_ev`, `gbwMu_q`, **`gbwMu_le`**, `gbwMu_chain`
* `GbwAxBd`, **`gbwMu_chk`**, **`gbwPrv_mu`**, `gbwAx0_bd`
                                  **`GbwAxBd Ax A → gpwPrv Ax r s → gbwMu s ≤ 2r + 2 + A`**
* `gbwNest`, `gbwNestSum`, **`gbwMu_nest`**, `gbwNestSum_ge`, `gbwNest_true_cons`
* **`gbwNest_not_prv_len`**       **`2r + 2 + A < 8 |ks| → ¬ gpwPrv Ax r (gbwNest ks φ)`**;
                                  `gbwRep_not_true`: `□ₖ^{n+1} φ` is false once `2k + 2 + A < 8n`
* `gbwSched`, **`gbwNest_prv`**   the nest at cost `m + Σ (|⌜k⌝| + 7)`
* `gbwEK`, `gbwEK_min`, `gbwEK_mono`, **`gbwEK_mp`**, `gbwEIt`, `gbwEIt_one`, `gbwCKc`
* **`gbwCK_unreachable`**, **`gbwCKc_false`**   iterated knowledge at bounded budgets fails
* `gbwTower`, `gbwTower_sched`, `gbwTower_len`, **`gbwTower_true`**   every level, with growing budgets
* `gbwBase`, **`gbwNotOmni`**, **`gbwNotRE`**

Not proved here. The lower bound is in the measure `gbwMu`, which counts what a
proof writes; it is linear and loose (factor 2 and the slack `A`), and no
exact least cost of any nest is computed. The bound needs a bound `A` on the
axiom scheme's outputs; a scheme that outputs large sentences from small
inputs would escape it. Knowledge here is of sentences of one shared system;
an agent with budget `k` is the box `□ₖ`, and the iterate is defined along
chains of boxes (there is no conjunction in the language to state "everyone
knows" as one sentence); with a shared system "everyone knows" is knowledge at
the least budget. Closure under known implication at the larger of the two
budgets is not refuted: `gbwMu` cannot separate `ψ` from `φ ⇒ ψ`, and no other
lower-bound technique is developed. The computational instance is not
presented as a frame of `GatBudgetKnow` (knowledge here is intensional, and
`gbwNotRE` shows no frame can represent it sentence by sentence).
-/
import TreeCalculus.GatProvLobXSys

namespace TreeCalculus
namespace Gat

/-! ## The measure -/

/-- **What a proof of a sentence must write down**: the consequent of an
implication, the program and input of an evaluation claim, the numeral and the
inner sentence of a quoted box; `0` for other trees. -/
def gbwMu : Tree → Nat
  | .fork .leaf (.fork _ ψ) => gbwMu ψ
  | .fork (.stem .leaf) (.fork f (.fork x _)) => f.size + x.size + 1
  | .fork (.stem (.stem .leaf)) (.fork kN (.fork (.fork .leaf s) .leaf)) => kN.size + gbwMu s + 7
  | _ => 0

theorem gbwMu_imp (φ ψ : Tree) : gbwMu (gpwImp φ ψ) = gbwMu ψ := by
  first | rfl | simp [gpwImp, gbwMu]

theorem gbwMu_ev (f x v : Tree) : gbwMu (gpwEv f x v) = f.size + x.size + 1 := by
  first | rfl | simp [gpwEv, gbwMu]

theorem gbwMu_q (kN s : Tree) : gbwMu (gpwQ kN s) = kN.size + gbwMu s + 7 := by
  first | rfl | simp [gpwQ, gpwBox, gbwMu]

theorem gbwMu_bx (k : Nat) (s : Tree) : gbwMu (gpwBx k s) = (gpwN k).size + gbwMu s + 7 :=
  gbwMu_q _ _

theorem gbwMu_le_aux : ∀ (n : Nat) (t : Tree), t.size ≤ n → gbwMu t ≤ t.size
  | 0, t, h => by have := gpwSize_pos t; omega
  | n + 1, t, h => by
    have ih := gbwMu_le_aux n
    revert h
    rw [gbwMu.eq_def]
    split
    · intro h
      exact Nat.le_trans (ih _ (by simp only [Tree.size] at h; omega))
        (by simp only [Tree.size]; omega)
    · intro _
      simp only [Tree.size]
      omega
    · intro h
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left
        (ih _ (by simp only [Tree.size] at h; omega)) _) _) ?_
      simp only [Tree.size]
      omega
    · intro _
      exact Nat.zero_le _

/-- The measure is at most the size. -/
theorem gbwMu_le (t : Tree) : gbwMu t ≤ t.size := gbwMu_le_aux _ t (Nat.le_refl _)

theorem gbwMu_chain : ∀ (hs X : Tree), gbwMu (gpwChain hs X) = gbwMu X
  | .leaf, _ => rfl
  | .stem _, _ => rfl
  | .fork e r, X => by
    show gbwMu (gpwImp (gpwQ (gpwEntK e) (gpwEntS e)) (gpwChain r X)) = gbwMu X
    rw [gbwMu_imp, gbwMu_chain r X]

theorem gbwNth_size : ∀ (ctx : Tree) (i : Nat) (e : Tree), gpwNth ctx i = some e →
    e.size ≤ ctx.size
  | .leaf, _, _, h => by simp [gpwNth] at h
  | .stem _, _, _, h => by simp [gpwNth] at h
  | .fork a r, 0, e, h => by
    simp only [gpwNth, Option.some.injEq] at h
    subst h
    simp only [Tree.size]
    omega
  | .fork a r, i + 1, e, h => by
    have := gbwNth_size r i e h
    simp only [Tree.size]
    omega

theorem gbwEntS_size : ∀ e : Tree, (gpwEntS e).size ≤ e.size
  | .leaf => Nat.le_refl _
  | .stem _ => by simp only [gpwEntS, Tree.size]; omega
  | .fork _ _ => by simp only [gpwEntS, Tree.size]; omega

/-! ## Proofs pay for the measure -/

/-- **The axiom scheme is bounded by `A`**: every output on `Y` has measure at
most `2|Y| + A`. -/
def GbwAxBd (Ax : Tree) (A : Nat) : Prop :=
  ∀ n Y s, Tree.ap n Ax Y = some s → gbwMu s ≤ 2 * Y.size + A

/-- **Every accepted sentence has measure at most twice the proof and its
hypotheses, plus the scheme's slack.** -/
theorem gbwMu_chk {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) :
    ∀ {ctx t s : Tree} {c : Nat}, GpwChkR Ax ctx t s c → gbwMu s ≤ 2 * (t.size + ctx.size) + A := by
  intro ctx t s c h
  induction h with
  | k ctx φ ψ =>
    simp only [gbwMu_imp]
    have := gbwMu_le φ
    simp only [gpwPK, Tree.size]
    omega
  | s ctx φ ψ χ =>
    simp only [gpwSAx, gbwMu_imp]
    have := gbwMu_le χ
    simp only [gpwPS, Tree.size]
    omega
  | mp _ _ ih1 ih2 =>
    rw [gbwMu_imp] at ih1
    simp only [gpwPMP, Tree.size]
    omega
  | run _ =>
    rw [gbwMu_ev]
    simp only [gpwPRun, Tree.size]
    omega
  | nec _ _ ih =>
    rw [gbwMu_q]
    simp only [gpwPNec, Tree.size]
    omega
  | @bc ctx kN n f x m g y r h1 h2 =>
    rw [gbwMu_imp]
    have := gbwMu_le (gpwBox kN g y)
    simp only [gpwBox, gpwPBc, Tree.size] at this ⊢
    omega
  | tmpl _ _ ih =>
    rw [gbwMu_chain, gbwMu_q]
    simp only [gpwPSeal, Tree.size]
    omega
  | @hyp ctx i e he =>
    have h1 := gbwMu_le (gpwEntS e)
    have h2 := gbwEntS_size e
    have h3 := gbwNth_size ctx _ e he
    simp only [gpwPHyp, Tree.size]
    omega
  | @ax ctx n Y s hs =>
    have := hA _ _ _ hs
    simp only [gpwPAx, Tree.size]
    omega

/-- **A sentence known at budget `r` has measure at most `2r + 2 + A`.** -/
theorem gbwPrv_mu {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) {r : Nat} {s : Tree} :
    gpwPrv Ax r s → gbwMu s ≤ 2 * r + 2 + A
  | ⟨t, c, h, hc⟩ => by
    have h1 := gbwMu_chk hA h
    have h2 := gpwR_size h rfl
    simp only [Tree.size] at h1
    omega

/-- The trivial scheme is bounded with `A = 0`. -/
theorem gbwAx0_bd : GbwAxBd gpwAx0 0 := by
  intro n Y s h
  have e := gpvAp_K h
  subst e
  rw [gbwMu_imp]
  have := gbwMu_le Tree.leaf
  have := gpwSize_pos Y
  simp only [Tree.size] at *
  omega

/-! ## Nested knowledge -/

/-- `□_{k₁} … □_{kₙ} φ`. -/
def gbwNest : List Nat → Tree → Tree
  | [], φ => φ
  | k :: ks, φ => gpwBx k (gbwNest ks φ)

/-- What the boxes of a nest add to the measure: `Σ (|⌜k⌝| + 7)`. -/
def gbwNestSum : List Nat → Nat
  | [] => 0
  | k :: ks => gbwNestSum ks + (gpwN k).size + 7

theorem gbwMu_nest : ∀ (ks : List Nat) (φ : Tree), gbwMu (gbwNest ks φ) = gbwNestSum ks + gbwMu φ
  | [], φ => by simp [gbwNest, gbwNestSum]
  | k :: ks, φ => by
    simp only [gbwNest, gbwNestSum, gbwMu_bx, gbwMu_nest ks φ]
    omega

theorem gbwNestSum_ge : ∀ ks : List Nat, 8 * ks.length ≤ gbwNestSum ks
  | [] => Nat.le_refl _
  | k :: ks => by
    have := gbwNestSum_ge ks
    have := gpwSize_pos (gpwN k)
    simp only [gbwNestSum, List.length_cons]
    omega

/-- The outermost box is knowledge of the rest. -/
theorem gbwNest_true_cons (Ax : Tree) (k : Nat) (ks : List Nat) (φ : Tree) :
    gpwTrue Ax (gbwNest (k :: ks) φ) ↔ gpwPrv Ax k (gbwNest ks φ) := by
  show gpwTrue Ax (gpwQ (gpwN k) (gbwNest ks φ)) ↔ _
  rw [gpwQ_true, gpwVal_N]

/-- **A nest is not known below its measure.** -/
theorem gbwNest_not_prv {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) {r : Nat} (ks : List Nat)
    (φ : Tree) (h : 2 * r + 2 + A < gbwNestSum ks + gbwMu φ) : ¬ gpwPrv Ax r (gbwNest ks φ) := by
  intro hp
  have := gbwPrv_mu hA hp
  rw [gbwMu_nest] at this
  omega

/-- **Depth costs**: a nest of more than `(2r + 2 + A)/8` boxes is not known
at budget `r`, whatever the sentence and the grades. -/
theorem gbwNest_not_prv_len {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) {r : Nat}
    (ks : List Nat) (φ : Tree) (h : 2 * r + 2 + A < 8 * ks.length) :
    ¬ gpwPrv Ax r (gbwNest ks φ) :=
  gbwNest_not_prv hA ks φ (by have := gbwNestSum_ge ks; omega)

/-- **The iterate at one fixed budget is false from depth `n + 1` on**, for
every sentence, once `2k + 2 + A < 8n`. -/
theorem gbwRep_not_true {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) (k : Nat) (φ : Tree)
    {n : Nat} (hn : 2 * k + 2 + A < 8 * n) :
    ¬ gpwTrue Ax (gbwNest (List.replicate (n + 1) k) φ) := by
  rw [List.replicate_succ, gbwNest_true_cons]
  exact gbwNest_not_prv_len hA _ φ (by simp only [List.length_replicate]; exact hn)

/-- Each grade of the nest pays for what is inside it. -/
def gbwSched (m : Nat) : List Nat → Prop
  | [] => True
  | k :: ks => m + gbwNestSum ks ≤ k ∧ gbwSched m ks

/-- **The nest by necessitation**, at cost `m + Σ (|⌜k⌝| + 7)`. -/
theorem gbwNest_prv {Ax φ : Tree} {m : Nat} (h : gpwPrv Ax m φ) :
    ∀ ks : List Nat, gbwSched m ks → gpwPrv Ax (m + gbwNestSum ks) (gbwNest ks φ)
  | [], _ => by simp only [gbwNest, gbwNestSum, Nat.add_zero]; exact h
  | k :: ks, ⟨hk, hs⟩ => by
    have := gpwPrv_nec (gbwNest_prv h ks hs) hk
    exact gpwPrv_mono (by simp only [gbwNestSum]; omega) this

/-! ## Everyone knows, iterated, and common knowledge -/

/-- **Everyone knows** `φ` at the profile `ρ`. -/
def gbwEK (Ax : Tree) {I : Type} (ρ : I → Nat) (φ : Tree) : Prop := ∀ i, gpwPrv Ax (ρ i) φ

/-- With a shared system, everyone knows iff the poorest agent knows. -/
theorem gbwEK_min (Ax : Tree) {I : Type} (ρ : I → Nat) (i₀ : I) (h0 : ∀ i, ρ i₀ ≤ ρ i)
    (φ : Tree) : gbwEK Ax ρ φ ↔ gpwPrv Ax (ρ i₀) φ :=
  ⟨fun h => h i₀, fun h i => gpwPrv_mono (h0 i) h⟩

theorem gbwEK_mono {Ax : Tree} {I : Type} {ρ ρ' : I → Nat} (h : ∀ i, ρ i ≤ ρ' i) {φ : Tree}
    (hk : gbwEK Ax ρ φ) : gbwEK Ax ρ' φ :=
  fun i => gpwPrv_mono (h i) (hk i)

/-- **Closure with an additive cost**: modus ponens costs 5. -/
theorem gbwEK_mp {Ax : Tree} {I : Type} {ρ ρ' : I → Nat} {φ ψ : Tree}
    (h1 : gbwEK Ax ρ (gpwImp φ ψ)) (h2 : gbwEK Ax ρ' φ) :
    gbwEK Ax (fun i => ρ i + ρ' i + 5) ψ :=
  fun i => gpwPrv_mp (h1 i) (h2 i)

/-- **The iterate along chains**: for every chain `i₁ … iₙ` of agents,
`□_{ρ i₁} … □_{ρ iₙ} φ` is true. -/
def gbwEIt (Ax : Tree) {I : Type} (ρ : I → Nat) (n : Nat) (φ : Tree) : Prop :=
  ∀ c : List I, c.length = n → gpwTrue Ax (gbwNest (c.map ρ) φ)

/-- **Common knowledge**: every iterate. -/
def gbwCKc (Ax : Tree) {I : Type} (ρ : I → Nat) (φ : Tree) : Prop := ∀ n, gbwEIt Ax ρ n φ

theorem gbwEIt_one (Ax : Tree) {I : Type} (ρ : I → Nat) (φ : Tree) :
    gbwEIt Ax ρ 1 φ ↔ gbwEK Ax ρ φ := by
  constructor
  · intro h i
    exact (gbwNest_true_cons Ax (ρ i) [] φ).1 (h [i] rfl)
  · intro h c hc
    match c, hc with
    | [], hc => exact absurd hc (by simp)
    | [i], _ => exact (gbwNest_true_cons Ax (ρ i) [] φ).2 (h i)
    | _ :: _ :: _, hc => exact absurd hc (by simp only [List.length_cons]; omega)

/-- **Iterated knowledge at bounded budgets fails**, for every sentence: if
every budget is at most `r` and `2r + 2 + A < 8n`, then `E_ρ^{n+1} φ` is false. -/
theorem gbwCK_unreachable {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) {I : Type} (ρ : I → Nat)
    (i₀ : I) {r : Nat} (hr : ∀ i, ρ i ≤ r) (φ : Tree) {n : Nat} (hn : 2 * r + 2 + A < 8 * n) :
    ¬ gbwEIt Ax ρ (n + 1) φ := by
  intro h
  have h1 := h (List.replicate (n + 1) i₀) (by simp)
  rw [List.replicate_succ, List.map_cons, gbwNest_true_cons] at h1
  exact gbwNest_not_prv_len hA _ φ
    (by simp only [List.length_map, List.length_replicate]; exact hn)
    (gpwPrv_mono (hr i₀) h1)

/-- **Common knowledge is unreachable at every finite budget**: it fails at
level `r + A + 2`. -/
theorem gbwCKc_false {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) {I : Type} (ρ : I → Nat)
    (i₀ : I) {r : Nat} (hr : ∀ i, ρ i ≤ r) (φ : Tree) : ¬ gbwCKc Ax ρ φ :=
  fun h => gbwCK_unreachable hA ρ i₀ hr φ (n := r + A + 1) (by omega) (h _)

/-- A schedule of growing budgets: level `j` pays for level `j − 1`. -/
def gbwTower (m : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (m + gbwNestSum (gbwTower m n)) :: gbwTower m n

theorem gbwTower_sched (m : Nat) : ∀ n, gbwSched m (gbwTower m n)
  | 0 => trivial
  | n + 1 => ⟨Nat.le_refl _, gbwTower_sched m n⟩

theorem gbwTower_len (m : Nat) : ∀ n, (gbwTower m n).length = n
  | 0 => rfl
  | n + 1 => by simp only [gbwTower, List.length_cons, gbwTower_len m n]

/-- **With growing budgets every level is reached**: a fact known at `m` gives
a true nest of every depth along the tower. -/
theorem gbwTower_true {Ax φ : Tree} {m : Nat} (h : gpwPrv Ax m φ) (n : Nat) :
    gpwTrue Ax (gbwNest (gbwTower m (n + 1)) φ) := by
  show gpwTrue Ax (gbwNest ((m + gbwNestSum (gbwTower m n)) :: gbwTower m n) φ)
  rw [gbwNest_true_cons]
  exact gbwNest_prv h _ (gbwTower_sched m n)

/-! ## Non-omniscience -/

/-- `⊥ ⇒ (⊥ ⇒ ⊥)`, an instance of K. -/
def gbwBase : Tree := gpwImp .leaf (gpwImp .leaf .leaf)

theorem gbwBase_prv (Ax : Tree) : gpwPrv Ax 5 gbwBase := by
  show gpwPrv Ax (Tree.leaf.size + Tree.leaf.size + 3) (gpwImp .leaf (gpwImp .leaf .leaf))
  exact gpwPrv_K Ax _ _

/-- **Knowledge at a fixed budget is not closed under consequence**: for every
budget `r` there is a provable sentence `ψ`, provably equivalent to a sentence
known at budget 5, that is not known at budget `r`. -/
theorem gbwNotOmni {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) (r : Nat) :
    ∃ ψ, gpwPrv Ax 5 gbwBase ∧ (∃ m, gpwPrv Ax m (gpwImp gbwBase ψ)) ∧
      (∃ m, gpwPrv Ax m (gpwImp ψ gbwBase)) ∧ (∃ m, gpwPrv Ax m ψ) ∧ ¬ gpwPrv Ax r ψ := by
  have hψ := gbwNest_prv (gbwBase_prv Ax) (gbwTower 5 (r + A + 1)) (gbwTower_sched 5 _)
  refine ⟨gbwNest (gbwTower 5 (r + A + 1)) gbwBase, gbwBase_prv Ax,
    ⟨_, gpwPrv_mp (gpwPrv_K Ax _ gbwBase) hψ⟩,
    ⟨_, gpwPrv_mp (gpwPrv_K Ax gbwBase _) (gbwBase_prv Ax)⟩, ⟨_, hψ⟩, ?_⟩
  exact gbwNest_not_prv_len hA _ _ (by rw [gbwTower_len]; omega)

/-- **Knowledge is not invariant under provable equivalence**: from budget 5
on, two provably equivalent sentences, one known and one not. -/
theorem gbwNotRE {Ax : Tree} {A : Nat} (hA : GbwAxBd Ax A) {r : Nat} (hr : 5 ≤ r) :
    ∃ φ ψ, (∃ m, gpwPrv Ax m (gpwImp φ ψ)) ∧ (∃ m, gpwPrv Ax m (gpwImp ψ φ)) ∧
      gpwPrv Ax r φ ∧ ¬ gpwPrv Ax r ψ := by
  obtain ⟨ψ, h0, h1, h2, -, h4⟩ := gbwNotOmni hA r
  exact ⟨gbwBase, ψ, h1, h2, gpwPrv_mono hr h0, h4⟩

end Gat
end TreeCalculus

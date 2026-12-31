/-
# The arena's bots as closed trees: CliqueBot, a similarity bot, grounded simulation, and their exact behaviour

A bot is a closed tree `A`; given the opponent's code `B` it answers
`Eval A B r`, `tt` for Cooperate and `ff` for Defect. DefectBot and
CooperateBot are round 10's `gfbDB = △ △ ff` and `gfbCB = △ △ tt`. The bots here
share one engine: `garBot P = gfbSelf (garW P)` with
`garW P = △ (△ (△ △ garX)) (△ P)`, so that on an opponent `Y` the bot runs
`garF (△ (△ P Y) (garW P))`, where `garF` is function 2 of `garProg`
(`GatArenaProg`) and `P = △ τ κ` holds a tag `τ` and a kind `κ`. The bot
gets its own code by self-application (`gfbSelf`, round 10): it rebuilds
`gfbSelf W` from `W`. Every run costs exactly `69` steps more than the weight
of its first-order run (`garBot_run`).

**CliqueBot** `garCQ τ` (kind `△`): cooperates exactly with its own code
(`garCQ_coop_iff`), at the exact cost `1881 + garEqW Y (garCQ τ)`
(`garCQ_eval`).

**The similarity bot** `garSM τ` (kind `△ △`): cooperates exactly with the
trees that equal it outside the tag, that is with every `garSM t`
(`garSM_coop_iff`). It reads the opponent's tag (`garTag`), rebuilds itself
with that tag, and compares; the cost is at most `4864 + garEqW Y (garSM (garTag Y))`.

**Grounded simulation** `garGS d b` (kind `△ d ⌜b⌝`): runs the opponent
against itself with an `EvalC` budget `b` (the interpreter of `GatArenaProg`);
if that run halts within `b` steps it answers what the opponent answered,
otherwise it answers the default `d`. Exactly (`garGS_iff`):

  `Eval (garGS d b) Y r ↔ (∃ j ≤ b, EvalC Y (garGS d b) r j) ∨ (r = d ∧ every run of Y (garGS d b) costs more than b)`.

It always halts (`garGS_total`): mutual simulation terminates because each
simulation is fuel-bounded, whatever the opponent does. Costs: a copied answer
of cost `j` costs more than `j` and at most `4000 j + 2855`; a timeout costs more
than `b` and at most `4000 (b + 1) + 2456`.

**Self-play is the default** (`garGS_self`): `garGS d b` answers `d` against
itself, for every `d` and `b`, in more than `b` steps. The proof is a diagonal
argument on costs: if the simulation of the self-play halted within `b`, its
cost `j` would also be the cost of the self-play (determinism), which contains
the interpreter's run, which costs more than `j`. Likewise two simulators with
the same default and any budgets answer that default to each other
(`garGS_pair`).

**The dilemma of deterministic grounding** (`garGS_dilemma`, `garGS_not_both`):
for every default and budget, `garGS d b` cooperates with itself exactly when
`d = tt`; when `d = tt` the explicit tree `garE` ("play the opponent against
itself, then defect", `△ (△ (K (K ff))) (S I I)`) exploits it: `garE` answers
`ff` while `garGS tt b` answers `tt`, because `garE`'s run contains the
self-play of `garGS`, which outlasts the budget. When `d ≠ tt` it is
unexploitable: it answers `tt` only by copying a real answer `tt`. So no member of
this family is both self-cooperative and unexploitable. This is the
deterministic counterpart of why ε-grounded FairBot (Oesterheld, "Robust
program equilibrium", Theory and Decision 2019) is randomized.

* `garF`, `garXB`, `garX`, `garW`, `garBot`, **`garBot_run`**   the engine
* `garCQ`, `garSM`, `garGS`, `garE`, `garI`   the bots
* `garMain_cq`, `garMain_sm`, `garMain_gs_ok`, `garMain_gs_to`   the dispatcher's runs
* **`garCQ_eval`**, **`garCQ_coop_iff`**, `garCQ_def`, `garCQ_unexpl`   CliqueBot
* `garTag_SM`, `garSM_eval`, **`garSM_coop_iff`**, `garSM_def`, `garSM_unexpl`   the similarity bot
* `garGS_copy`, `garGS_default`, **`garGS_iff`**, `garGS_total`   the simulator, exactly
* **`garGS_self`**, **`garGS_pair`**, `garE_run`, **`garGS_exploited`**, `garGS_unexpl`,
  **`garGS_dilemma`**, `garGS_not_both`   self-play, pairs, and the dilemma
* `garEqW_GS_CQ`, `garCQ_GS_cost`, `garEqW_GS_SM`, `garSM_GS_cost`, `garCQ_DB_cost`,
  `garCQ_CB_cost`   exact costs of some games

Not proved here. Mixed strategies, and so ε-grounding itself, are not
covered: every bot is deterministic. Round 13 `GatArenaDilemma` extends
the dilemma to semantic realizations of well-founded adaptive probe policies
with finite executions and adequate sequential costs. It does not characterize
every conceivable simulation bot or provide a uniform compiler. A bot that
also inspects code (for example, a similarity check before simulating) is
outside this policy observation model. The cost bounds of the simulator are not tight (the
constant 4000 is a bound on the interpreter's weight per step). The budget is
an `EvalC` budget on the opponent's run against the simulator itself; other
notions of budget (depth, wall time) are not treated.
-/
import TreeCalculus.GatArenaProg

namespace TreeCalculus
namespace Gat

/-! ## The engine -/

/-- The dispatcher, compiled. -/
def garF : Tree := Tree.fxEntry garProg 2

/-- `λu. λw. garF (△ u w)`. -/
def garXB : Tree.Expr (Option (Option Empty)) :=
  .app (.const garF) (gpvMkF (.var (some none)) (.var none))

def garX : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs garXB)

/-- The self-application part: on `Y` it gives `garX (△ P Y)`. -/
def garW (P : Tree) : Tree := .fork (.stem (.fork .leaf garX)) (.stem P)

/-- **A bot of the arena**, with parameters `P = △ τ κ`. -/
def garBot (P : Tree) : Tree := gfbSelf (garW P)

/-- **CliqueBot** with tag `τ`. -/
def garCQ (τ : Tree) : Tree := garBot (.fork τ .leaf)

/-- **The similarity bot** with tag `τ`. -/
def garSM (τ : Tree) : Tree := garBot (.fork τ (.stem .leaf))

/-- **Grounded simulation** with default `d` and budget `b`. -/
def garGS (d : Tree) (b : Nat) : Tree := garBot (.fork .leaf (.fork d (Tree.num b)))

/-- The identity `S K K`-style tree `△ (△ (△ △)) △`. -/
def garI : Tree := .fork (.stem (.stem .leaf)) .leaf

/-- **The exploiter**: play the opponent against itself, then defect
(`S (K (K ff)) (S I I)`). -/
def garE : Tree := .fork (.stem (.fork .leaf gfbDB)) (.fork (.stem garI) garI)

/-- **The engine's run**: a bot costs `69` more than the weight of its
first-order run. -/
theorem garBot_run {P Y r : Tree} {k N : Nat}
    (h : Tree.gcRunC garProg [.fork (.fork P Y) (garW P)] garMainF r k N) :
    Tree.EvalC (garBot P) Y r (N + 69) := by
  have hF : Tree.EvalC garF (.fork (.fork P Y) (garW P)) r (N + 18) :=
    gcEntry_sim (f := 2) (body := garMainF) rfl h
  have hx1 : Tree.EvalC garX (.fork P Y) (Tree.Expr.lam (Tree.Expr.ext gfbE0 (.fork P Y)) garXB)
      (gfbAbsCost garXB + Tree.Expr.overhead (Tree.Expr.abs garXB)) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 (.fork P Y)) garXB)
  have hb : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 (.fork P Y)) (garW P)) garXB r
      (0 + (0 + 0 + 2) + (N + 18)) :=
    Tree.Expr.EvC.app (Tree.Expr.EvC.const garF)
      (gpvMkF_ev (Tree.Expr.EvC.var (some none)) (Tree.Expr.EvC.var none)) hF
  have hx2 := Tree.Expr.lam_cost hb
  have hW : Tree.EvalC (garW P) Y (Tree.Expr.lam (Tree.Expr.ext gfbE0 (.fork P Y)) garXB)
      (1 + 1 + (gfbAbsCost garXB + Tree.Expr.overhead (Tree.Expr.abs garXB)) + 1) :=
    Tree.EvalC.s (Tree.EvalC.k garX Y) (Tree.EvalC.stem P Y) hx1
  exact (gfbSelf_run hW hx2).cast
    (by simp only [garXB, gpvMkF, gfbAbsCost, Tree.Expr.abs, Tree.Expr.overhead]; omega)

/-! ## The dispatcher's runs -/

theorem garMain_cq (τ Y : Tree) :
    ∃ k, Tree.gcRunC garProg [.fork (.fork (.fork τ .leaf) Y) (garW (.fork τ .leaf))] garMainF
      (gtBool (decide (Y = garCQ τ))) k (1812 + garEqW Y (garCQ τ)) := by
  obtain ⟨k1, r1⟩ := garEq_run Y (garCQ τ)
  exact garMk
    (by
      repeat gar_nav
      gar_call r1
      repeat gar_nav)
    (by omega)

theorem garMain_sm (τ Y : Tree) :
    ∃ k N, Tree.gcRunC garProg [.fork (.fork (.fork τ (.stem .leaf)) Y) (garW (.fork τ (.stem .leaf)))]
      garMainF (gtBool (decide (Y = garSM (garTag Y)))) k N ∧
      N ≤ 4795 + garEqW Y (garSM (garTag Y)) := by
  obtain ⟨k1, N1, r1, u1⟩ := garTag_run Y
  obtain ⟨k2, r2⟩ := garEq_run Y (garSM (garTag Y))
  exact garMkLe
    (by
      repeat gar_nav
      gar_call r1
      repeat gar_nav
      gar_call r2
      repeat gar_nav)
    (by omega)

theorem garMain_gs_ok {d Y r : Tree} {b j : Nat} (h : Tree.EvalC Y (garGS d b) r j) (hj : j ≤ b) :
    ∃ k N, Tree.gcRunC garProg [.fork (.fork (.fork .leaf (.fork d (Tree.num b))) Y)
      (garW (.fork .leaf (.fork d (Tree.num b))))] garMainF r k N ∧ j < N ∧ N ≤ 4000 * j + 2786 := by
  obtain ⟨k1, N1, r1, l1, u1⟩ := garSim_ok h (b - j)
  rw [show b - j + j = b by omega] at r1
  exact garMkB
    (by
      repeat gar_nav
      gar_call r1
      repeat gar_nav)
    (by omega) (by omega)

theorem garMain_gs_to {d Y : Tree} {b : Nat} (h : ∀ r j, Tree.EvalC Y (garGS d b) r j → b < j) :
    ∃ k N, Tree.gcRunC garProg [.fork (.fork (.fork .leaf (.fork d (Tree.num b))) Y)
      (garW (.fork .leaf (.fork d (Tree.num b))))] garMainF d k N ∧ b < N ∧
      N ≤ 4000 * (b + 1) + 2387 := by
  obtain ⟨k1, N1, r1, l1, u1⟩ := garSim_fail b Y (garGS d b) h
  exact garMkB
    (by
      repeat gar_nav
      gar_call r1
      repeat gar_nav)
    (by omega) (by omega)

/-! ## Booleans -/

theorem garB_tt {p : Prop} [Decidable p] : gtBool (decide p) = Tree.tt ↔ p := by
  by_cases h : p <;> simp [h, gtBool, Tree.tt]

theorem garB_ff {p : Prop} [Decidable p] (h : ¬ p) : gtBool (decide p) = Tree.ff := by
  simp [h, gtBool, Tree.ff]

/-! ## CliqueBot -/

/-- **CliqueBot's run, with its exact cost.** -/
theorem garCQ_eval (τ Y : Tree) :
    Tree.EvalC (garCQ τ) Y (gtBool (decide (Y = garCQ τ))) (1881 + garEqW Y (garCQ τ)) := by
  obtain ⟨k, h⟩ := garMain_cq τ Y
  exact (garBot_run h).cast (by omega)

/-- **CliqueBot cooperates exactly with its own code.** -/
theorem garCQ_coop_iff (τ Y : Tree) : Tree.Eval (garCQ τ) Y Tree.tt ↔ Y = garCQ τ := by
  have h := (garCQ_eval τ Y).eval
  constructor
  · intro ht
    exact garB_tt.1 (Tree.Eval.det h ht)
  · intro e
    have e' := garB_tt.2 e
    rw [e'] at h
    exact h

theorem garCQ_def {τ Y : Tree} (hY : Y ≠ garCQ τ) : Tree.Eval (garCQ τ) Y Tree.ff := by
  have h := (garCQ_eval τ Y).eval
  rw [garB_ff hY] at h
  exact h

/-- CliqueBot is unexploitable. -/
theorem garCQ_unexpl (τ Y : Tree) (h : Tree.Eval (garCQ τ) Y Tree.tt) :
    Tree.Eval Y (garCQ τ) Tree.tt := by
  have e := (garCQ_coop_iff τ Y).1 h
  subst e
  exact h

/-! ## The similarity bot -/

theorem garTag_SM (t : Tree) : garTag (garSM t) = t := rfl

/-- **The similarity bot's run**, with a bound on its cost. -/
theorem garSM_eval (τ Y : Tree) : ∃ n, n ≤ 4864 + garEqW Y (garSM (garTag Y)) ∧
    Tree.EvalC (garSM τ) Y (gtBool (decide (Y = garSM (garTag Y)))) n := by
  obtain ⟨k, N, h, hN⟩ := garMain_sm τ Y
  exact ⟨_, by omega, garBot_run h⟩

/-- **The similarity bot cooperates exactly with the trees that equal it
outside the tag.** -/
theorem garSM_coop_iff (τ Y : Tree) : Tree.Eval (garSM τ) Y Tree.tt ↔ ∃ t, Y = garSM t := by
  obtain ⟨n, _, h'⟩ := garSM_eval τ Y
  have h := h'.eval
  constructor
  · intro ht
    exact ⟨_, garB_tt.1 (Tree.Eval.det h ht)⟩
  · rintro ⟨t, e⟩
    have e2 : Y = garSM (garTag Y) := by rw [e, garTag_SM]
    have e' := garB_tt.2 e2
    rw [e'] at h
    exact h

theorem garSM_def {τ Y : Tree} (hY : ∀ t, Y ≠ garSM t) : Tree.Eval (garSM τ) Y Tree.ff := by
  obtain ⟨n, _, h'⟩ := garSM_eval τ Y
  have h := h'.eval
  rw [garB_ff (hY _)] at h
  exact h

/-- The similarity bot is unexploitable. -/
theorem garSM_unexpl (τ Y : Tree) (h : Tree.Eval (garSM τ) Y Tree.tt) :
    Tree.Eval Y (garSM τ) Tree.tt := by
  obtain ⟨t, e⟩ := (garSM_coop_iff τ Y).1 h
  subst e
  exact (garSM_coop_iff t (garSM τ)).2 ⟨τ, rfl⟩

/-! ## Grounded simulation -/

/-- **A run within the budget is copied.** -/
theorem garGS_copy {d Y r : Tree} {b j : Nat} (h : Tree.EvalC Y (garGS d b) r j) (hj : j ≤ b) :
    ∃ n, Tree.EvalC (garGS d b) Y r n ∧ j < n ∧ n ≤ 4000 * j + 2855 := by
  obtain ⟨k, N, hr, l, u⟩ := garMain_gs_ok h hj
  exact ⟨_, garBot_run hr, by omega, by omega⟩

/-- **A timeout gives the default.** -/
theorem garGS_default {d Y : Tree} {b : Nat} (h : ∀ r j, Tree.EvalC Y (garGS d b) r j → b < j) :
    ∃ n, Tree.EvalC (garGS d b) Y d n ∧ b < n ∧ n ≤ 4000 * (b + 1) + 2456 := by
  obtain ⟨k, N, hr, l, u⟩ := garMain_gs_to h
  exact ⟨_, garBot_run hr, by omega, by omega⟩

/-- **Grounded simulation, exactly.** -/
theorem garGS_iff (d : Tree) (b : Nat) (Y r : Tree) :
    Tree.Eval (garGS d b) Y r ↔
      (∃ j, j ≤ b ∧ Tree.EvalC Y (garGS d b) r j) ∨
      (r = d ∧ ∀ r' j, Tree.EvalC Y (garGS d b) r' j → b < j) := by
  constructor
  · intro h
    by_cases hs : ∃ r' j, Tree.EvalC Y (garGS d b) r' j ∧ j ≤ b
    · obtain ⟨r', j, hj, hjb⟩ := hs
      obtain ⟨n, hn, -⟩ := garGS_copy hj hjb
      have e := Tree.Eval.det hn.eval h
      subst e
      exact Or.inl ⟨j, hjb, hj⟩
    · have hf : ∀ r' j, Tree.EvalC Y (garGS d b) r' j → b < j := fun r' j hj =>
        Nat.lt_of_not_le (fun hle => hs ⟨r', j, hj, hle⟩)
      obtain ⟨n, hn, -⟩ := garGS_default hf
      exact Or.inr ⟨Tree.Eval.det h hn.eval, hf⟩
  · rintro (⟨j, hjb, hj⟩ | ⟨e, hf⟩)
    · obtain ⟨n, hn, -⟩ := garGS_copy hj hjb
      exact hn.eval
    · subst e
      obtain ⟨n, hn, -⟩ := garGS_default hf
      exact hn.eval

/-- **The simulator always halts.** -/
theorem garGS_total (d : Tree) (b : Nat) (Y : Tree) : ∃ r n, Tree.EvalC (garGS d b) Y r n := by
  by_cases hs : ∃ r' j, Tree.EvalC Y (garGS d b) r' j ∧ j ≤ b
  · obtain ⟨r', j, hj, hjb⟩ := hs
    obtain ⟨n, hn, -⟩ := garGS_copy hj hjb
    exact ⟨_, _, hn⟩
  · have hf : ∀ r' j, Tree.EvalC Y (garGS d b) r' j → b < j := fun r' j hj =>
      Nat.lt_of_not_le (fun hle => hs ⟨r', j, hj, hle⟩)
    obtain ⟨n, hn, -⟩ := garGS_default hf
    exact ⟨_, _, hn⟩

/-- **Self-play gives the default**, for every default and budget, and outlasts
the budget. -/
theorem garGS_self (d : Tree) (b : Nat) :
    ∃ n, Tree.EvalC (garGS d b) (garGS d b) d n ∧ b < n ∧ n ≤ 4000 * (b + 1) + 2456 := by
  by_cases hs : ∃ r j, Tree.EvalC (garGS d b) (garGS d b) r j ∧ j ≤ b
  · obtain ⟨r, j, hj, hjb⟩ := hs
    obtain ⟨n, hn, hl, -⟩ := garGS_copy hj hjb
    have e := (Tree.EvalC.det hj hn).2
    exfalso
    omega
  · have hf : ∀ r j, Tree.EvalC (garGS d b) (garGS d b) r j → b < j := fun r j hj =>
      Nat.lt_of_not_le (fun hle => hs ⟨r, j, hj, hle⟩)
    exact garGS_default hf

/-- **Two simulators with the same default answer it to each other**, whatever
their budgets. -/
theorem garGS_pair (d : Tree) (b b' : Nat) :
    Tree.Eval (garGS d b) (garGS d b') d ∧ Tree.Eval (garGS d b') (garGS d b) d := by
  by_cases hs : ∃ r j, Tree.EvalC (garGS d b') (garGS d b) r j ∧ j ≤ b
  · obtain ⟨r, j, hj, hjb⟩ := hs
    obtain ⟨n, hn, hl, -⟩ := garGS_copy hj hjb
    have h2 : ∀ r' j', Tree.EvalC (garGS d b) (garGS d b') r' j' → b' < j' := by
      intro r' j' h'
      have e := Tree.EvalC.det hn h'
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      refine Nat.lt_of_not_le (fun hle => ?_)
      obtain ⟨n', hn', hl', -⟩ := garGS_copy hn hle
      have := (Tree.EvalC.det hj hn').2
      omega
    obtain ⟨m, hm, -⟩ := garGS_default h2
    have e := Tree.EvalC.det hj hm
    obtain ⟨e1, -⟩ := e
    subst e1
    exact ⟨hn.eval, hm.eval⟩
  · have hf : ∀ r j, Tree.EvalC (garGS d b') (garGS d b) r j → b < j := fun r j hj =>
      Nat.lt_of_not_le (fun hle => hs ⟨r, j, hj, hle⟩)
    obtain ⟨n, hn, -⟩ := garGS_default hf
    refine ⟨hn.eval, ?_⟩
    by_cases hle : n ≤ b'
    · obtain ⟨m, hm, -⟩ := garGS_copy hn hle
      exact hm.eval
    · have h2 : ∀ r' j', Tree.EvalC (garGS d b) (garGS d b') r' j' → b' < j' := by
        intro r' j' h'
        have := (Tree.EvalC.det hn h').2
        omega
      obtain ⟨m, hm, -⟩ := garGS_default h2
      exact hm.eval

theorem garI_run (Y : Tree) : Tree.EvalC garI Y Y 4 :=
  Tree.EvalC.s (Tree.EvalC.stem _ _) (Tree.EvalC.leaf _) (Tree.EvalC.k _ _)

/-- The exploiter runs its opponent against itself, then defects. -/
theorem garE_run {Y s : Tree} {n : Nat} (h : Tree.EvalC Y Y s n) :
    Tree.EvalC garE Y Tree.ff (n + 12) :=
  (Tree.EvalC.s (Tree.EvalC.k gfbDB Y) (Tree.EvalC.s (garI_run Y) (garI_run Y) h)
    (Tree.EvalC.k Tree.ff s)).cast (by omega)

/-- **The exploiter gets the simulator's default while defecting.** -/
theorem garGS_exploited (d : Tree) (b : Nat) :
    Tree.Eval (garGS d b) garE d ∧ Tree.Eval garE (garGS d b) Tree.ff := by
  obtain ⟨n, hn, hl, -⟩ := garGS_self d b
  have hE := garE_run hn
  have hf : ∀ r j, Tree.EvalC garE (garGS d b) r j → b < j := by
    intro r j h
    have := (Tree.EvalC.det h hE).2
    omega
  obtain ⟨m, hm, -⟩ := garGS_default hf
  exact ⟨hm.eval, hE.eval⟩

/-- With a default other than `tt`, the simulator is unexploitable: it
cooperates only by copying a real `tt`. -/
theorem garGS_unexpl {d : Tree} (hd : d ≠ Tree.tt) (b : Nat) (Y : Tree)
    (h : Tree.Eval (garGS d b) Y Tree.tt) : Tree.Eval Y (garGS d b) Tree.tt := by
  rcases (garGS_iff d b Y Tree.tt).1 h with ⟨j, -, hj⟩ | ⟨e, -⟩
  · exact hj.eval
  · exact absurd e.symm hd

/-- **The dilemma of deterministic grounding.** For every default `d` and
budget `b`: the simulator cooperates with itself exactly when `d = tt`; with
`d = tt` the exploiter `garE` defects against it and gets its cooperation; with
`d ≠ tt` it is unexploitable. -/
theorem garGS_dilemma (d : Tree) (b : Nat) :
    (Tree.Eval (garGS d b) (garGS d b) Tree.tt ↔ d = Tree.tt) ∧
    (d = Tree.tt → Tree.Eval (garGS d b) garE Tree.tt ∧ Tree.Eval garE (garGS d b) Tree.ff) ∧
    (d ≠ Tree.tt → ∀ Y, Tree.Eval (garGS d b) Y Tree.tt → Tree.Eval Y (garGS d b) Tree.tt) := by
  obtain ⟨n, hn, -⟩ := garGS_self d b
  refine ⟨⟨fun h => Tree.Eval.det hn.eval h, fun e => e ▸ hn.eval⟩, ?_, fun hd => garGS_unexpl hd b⟩
  intro e
  subst e
  exact garGS_exploited Tree.tt b

/-- **No grounded simulator of this family is both self-cooperative and
unexploitable.** -/
theorem garGS_not_both (d : Tree) (b : Nat) :
    ¬ (Tree.Eval (garGS d b) (garGS d b) Tree.tt ∧
      ∀ Y, Tree.Eval (garGS d b) Y Tree.tt → Tree.Eval Y (garGS d b) Tree.tt) := by
  rintro ⟨hs, hu⟩
  obtain ⟨h1, h2, -⟩ := garGS_dilemma d b
  obtain ⟨he1, he2⟩ := h2 (h1.1 hs)
  have := Tree.Eval.det he2 (hu garE he1)
  simp [Tree.tt, Tree.ff] at this

/-! ## Exact costs of some games -/

theorem garEqW_GS_CQ (d τ : Tree) (b : Nat) : garEqW (garGS d b) (garCQ τ) = 8510 := by
  simp [garEqW, garGS, garCQ, garBot, garW, gfbSelf]

/-- **CliqueBot against the simulator: `ff`, in exactly 10391 steps.** -/
theorem garCQ_GS_cost (d τ : Tree) (b : Nat) : Tree.EvalC (garCQ τ) (garGS d b) Tree.ff 10391 := by
  have h := garCQ_eval τ (garGS d b)
  have hne : garGS d b ≠ garCQ τ := by simp [garGS, garCQ, garBot, garW, gfbSelf]
  rw [garB_ff hne, garEqW_GS_CQ] at h
  exact h

theorem garEqW_GS_SM (d : Tree) (b : Nat) : garEqW (garGS d b) (garSM .leaf) = 8614 := by
  simp [garEqW, garGS, garSM, garBot, garW, gfbSelf]

/-- **The similarity bot against the simulator: `ff`, in at most 13478 steps.** -/
theorem garSM_GS_cost (d τ : Tree) (b : Nat) :
    ∃ n, n ≤ 13478 ∧ Tree.EvalC (garSM τ) (garGS d b) Tree.ff n := by
  obtain ⟨n, hn, h⟩ := garSM_eval τ (garGS d b)
  have ht : garTag (garGS d b) = .leaf := rfl
  have hne : garGS d b ≠ garSM .leaf := by simp [garGS, garSM, garBot, garW, gfbSelf]
  rw [ht, garB_ff hne] at h
  rw [ht, garEqW_GS_SM] at hn
  exact ⟨n, hn, h⟩

/-- CliqueBot against DefectBot: `ff`, in exactly 4460 steps. -/
theorem garCQ_DB_cost (τ : Tree) : Tree.EvalC (garCQ τ) gfbDB Tree.ff 4460 := by
  have h := garCQ_eval τ gfbDB
  have hne : gfbDB ≠ garCQ τ := by simp [gfbDB, garCQ, garBot, garW, gfbSelf]
  have hw : garEqW gfbDB (garCQ τ) = 2579 := by
    simp [garEqW, gfbDB, garCQ, garBot, garW, gfbSelf, Tree.ff]
  rw [garB_ff hne, hw] at h
  exact h

/-- CliqueBot against CooperateBot: `ff`, in exactly 4578 steps. -/
theorem garCQ_CB_cost (τ : Tree) : Tree.EvalC (garCQ τ) gfbCB Tree.ff 4578 := by
  have h := garCQ_eval τ gfbCB
  have hne : gfbCB ≠ garCQ τ := by simp [gfbCB, garCQ, garBot, garW, gfbSelf]
  have hw : garEqW gfbCB (garCQ τ) = 2697 := by
    simp [garEqW, gfbCB, garCQ, garBot, garW, gfbSelf, Tree.tt]
  rw [garB_ff hne, hw] at h
  exact h

end Gat
end TreeCalculus

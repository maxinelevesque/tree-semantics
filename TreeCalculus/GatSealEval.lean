/-
# Sealed evaluation for plain tree calculus

The repository's sealed evaluation (`Sealing`, `SealingFn`, `SealingK`) runs
disp's evaluator `EvalDisp`, with its K-discard and fast paths. The evaluation
claims of the provability systems (`GatProvLobXSys`, `GatFairBot`) are about
the plain evaluator `Tree.Eval`, with its cost `Tree.EvalC`. Here is sealed
evaluation for the plain five rules.

**Trees with variables** (`GsvT`): leaves, stems, forks and variables `var i`.
A variable stands for an unknown tree: an input of the run, or the answer of a
call. Filling the variables by `σ : ℕ → Tree` gives a tree (`gsvFill`).

**Sealed evaluation** (`GsvEval a b r n cs`): the five rules of `Tree.EvalC`,
on trees with variables, with the same count `n`, plus one rule for applying a
variable: `var i` applied to `z` is a *call* `⟨var i, z, r⟩`, recorded in the
list `cs`, whose answer `r` is a tree with variables that the run names
(`GsvEval.call`). No rule triages on a variable, or has a variable at the place
where the rule kind is read (`gsvEval_triage_var`, `gsvEval_head_var`); a
variable can be copied, built into data, and called. The answer of a call may be
any template: a fresh variable (the answer is unknown), or a shape such as
`tt` (the run continues on that shape, and the call's hypothesis says the call
returns it). That is how a run branches on a call's answer: one branch per
sealed run, chosen by naming the answer.

**One sealed run stands for every run whose calls answer** (`GsvEval.fill`): if
`GsvEval a b r n cs`, then for every filling `σ` and every cost `m c` of the
calls, if each call in `cs`, filled, evaluates to its filled answer at cost
`m c`, then `EvalC (σ a) (σ b) (σ r) (n + Σ_{c ∈ cs} m c)`. Without costs:
`GsvEval.fill_eval`. A run on trees without variables is a sealed run with no
calls (`gsvEval_of`), so plain runs are the case `cs = []`.

**The walker** `gsvRun f ans a b` computes a sealed run with fuel `f`, taking
the answers of the calls, in order, from the list `ans`. It is sound
(`gsvRun_sound`), and complete for sealed runs: a sealed run with count `n` and
calls `cs` is found with any fuel at least `n + |cs|` when `ans` lists the
answers the run names (`GsvEval.run`).

**Abstraction, sealed** (`GsvEvC`, `gsvLam`, `gsvLam_cost`): applicative
expressions evaluated with trees with variables in the environment, and the
closure `gsvLam ρ e` of `Tree.Expr.lam`, with the same exact static overhead as
`Tree.Expr.lam_cost`: running a closure on an unknown argument costs what its
body costs plus `Tree.Expr.overhead e`. For an environment without variables
the closure is the old one (`gsvLam_of`).

* `GsvT`, `GsvCall`, `gsvOf`, `gsvFill`, `gsvFill_of`      trees with variables, calls, filling
* **`GsvEval`**, `GsvEval.cast`                            sealed evaluation with its count and calls
* **`GsvEval.fill`**                 **`GsvEval a b r n cs → (∀ c ∈ cs, EvalC (σ c.fn) (σ c.arg)
                                   (σ c.ans) (m c)) → EvalC (σ a) (σ b) (σ r) (n + Σ m c)`**
* `GsvEval.fill_eval`, `gsvEval_of`, `gsvEval_triage_var`, `gsvEval_head_var`
* **`gsvRun`**, **`gsvRun_sound`**, **`GsvEval.run`**   the walker, sound and complete
* `GsvEvC`, `gsvExt`, `gsvLam`, `gsvLam_of`, **`gsvLam_cost`**   abstraction on unknowns

Not proved here. There is no converse of the fill theorem (that the calls of
the sealed run terminate when the filled run does, as `EvalN.answers_of_run`
gives for disp's evaluator): with answers named by the run, the filled run
continues on the named answer, not necessarily on the call's actual one. There
is no completeness in the other sense: nothing says a sealed run exists for a
function that never inspects its unknowns. Branching is one branch per run;
there is no theorem combining the branches of a case split on a call's answer,
and the examples (`GatSealEvalSys`, `GatSealEvalBot`) name answers that are
variables or the final result `tt`: none continues by inspecting a named answer.
The walker is a Lean function, not a tree.
-/
import TreeCalculus.Programs

namespace TreeCalculus
namespace Gat

/-! ## Trees with variables -/

/-- Trees with variables: a variable stands for an unknown tree, an input or the
answer of a call. -/
inductive GsvT where
  | leaf : GsvT
  | stem : GsvT → GsvT
  | fork : GsvT → GsvT → GsvT
  | var : Nat → GsvT
  deriving DecidableEq, Repr

/-- A call of a variable made by a sealed run: the function (a variable), the
argument, and the answer the run assumes for it. -/
structure GsvCall where
  fn : GsvT
  arg : GsvT
  ans : GsvT
  deriving DecidableEq, Repr

/-- A tree as a tree with no variables. -/
def gsvOf : Tree → GsvT
  | .leaf => .leaf
  | .stem t => .stem (gsvOf t)
  | .fork t s => .fork (gsvOf t) (gsvOf s)

/-- Fill the variables by `σ`. -/
def gsvFill (σ : Nat → Tree) : GsvT → Tree
  | .leaf => .leaf
  | .stem u => .stem (gsvFill σ u)
  | .fork u v => .fork (gsvFill σ u) (gsvFill σ v)
  | .var i => σ i

theorem gsvFill_of (σ : Nat → Tree) : ∀ t : Tree, gsvFill σ (gsvOf t) = t
  | .leaf => rfl
  | .stem t => by simp only [gsvOf, gsvFill, gsvFill_of σ t]
  | .fork t s => by simp only [gsvOf, gsvFill, gsvFill_of σ t, gsvFill_of σ s]

/-! ## Sealed evaluation -/

/-- **Sealed evaluation** of plain tree calculus: the five rules of
`Tree.EvalC` on trees with variables, with the same count, and calls of
variables, each recorded with the answer the run names for it. No rule triages
on a variable or reads the rule kind from a variable. -/
inductive GsvEval : GsvT → GsvT → GsvT → Nat → List GsvCall → Prop where
  | leaf (z : GsvT) : GsvEval .leaf z (.stem z) 1 []
  | stem (u z : GsvT) : GsvEval (.stem u) z (.fork u z) 1 []
  | k (y z : GsvT) : GsvEval (.fork .leaf y) z y 1 []
  | s {x y z xz yz r : GsvT} {n1 n2 n3 : Nat} {c1 c2 c3 : List GsvCall} :
      GsvEval x z xz n1 c1 → GsvEval y z yz n2 c2 → GsvEval xz yz r n3 c3 →
      GsvEval (.fork (.stem x) y) z r (n1 + n2 + n3 + 1) (c1 ++ c2 ++ c3)
  | tleaf (w x y : GsvT) : GsvEval (.fork (.fork w x) y) .leaf w 1 []
  | tstem {w x y u r : GsvT} {n : Nat} {c : List GsvCall} :
      GsvEval x u r n c → GsvEval (.fork (.fork w x) y) (.stem u) r (n + 1) c
  | tfork {w x y u v yu r : GsvT} {n1 n2 : Nat} {c1 c2 : List GsvCall} :
      GsvEval y u yu n1 c1 → GsvEval yu v r n2 c2 →
      GsvEval (.fork (.fork w x) y) (.fork u v) r (n1 + n2 + 1) (c1 ++ c2)
  | call (i : Nat) (z r : GsvT) : GsvEval (.var i) z r 0 [⟨.var i, z, r⟩]

theorem GsvEval.cast {a b r : GsvT} {n n' : Nat} {cs cs' : List GsvCall}
    (h : GsvEval a b r n cs) (e1 : n = n') (e2 : cs = cs') : GsvEval a b r n' cs' := by
  subst e1; subst e2; exact h

/-- No rule triages on a variable. -/
theorem gsvEval_triage_var {w x y r : GsvT} {i n : Nat} {cs : List GsvCall} :
    ¬ GsvEval (.fork (.fork w x) y) (.var i) r n cs := by
  intro h; cases h

/-- No rule reads the rule kind from a variable. -/
theorem gsvEval_head_var {y z r : GsvT} {i n : Nat} {cs : List GsvCall} :
    ¬ GsvEval (.fork (.var i) y) z r n cs := by
  intro h; cases h

/-- **One sealed run stands for every run whose calls answer.** For every
filling `σ`, if every call, filled, evaluates to its filled answer at cost
`m c`, the filled run evaluates to the filled result at the sealed count plus
the costs of the calls. -/
theorem GsvEval.fill {a b r : GsvT} {n : Nat} {cs : List GsvCall} (h : GsvEval a b r n cs)
    (σ : Nat → Tree) (m : GsvCall → Nat)
    (hc : ∀ c ∈ cs, Tree.EvalC (gsvFill σ c.fn) (gsvFill σ c.arg) (gsvFill σ c.ans) (m c)) :
    Tree.EvalC (gsvFill σ a) (gsvFill σ b) (gsvFill σ r) (n + (cs.map m).sum) := by
  induction h with
  | leaf z => exact (Tree.EvalC.leaf _).cast (by simp)
  | stem u z => exact (Tree.EvalC.stem _ _).cast (by simp)
  | k y z => exact (Tree.EvalC.k _ _).cast (by simp)
  | s _ _ _ ih1 ih2 ih3 =>
    have e1 := ih1 (fun c h' => hc c (List.mem_append_left _ (List.mem_append_left _ h')))
    have e2 := ih2 (fun c h' => hc c (List.mem_append_left _ (List.mem_append_right _ h')))
    have e3 := ih3 (fun c h' => hc c (List.mem_append_right _ h'))
    exact (Tree.EvalC.s e1 e2 e3).cast (by simp only [List.map_append, List.sum_append]; omega)
  | tleaf w x y => exact (Tree.EvalC.tleaf _ _ _).cast (by simp)
  | tstem _ ih =>
    exact (Tree.EvalC.tstem (ih hc)).cast (by omega)
  | tfork _ _ ih1 ih2 =>
    have e1 := ih1 (fun c h' => hc c (List.mem_append_left _ h'))
    have e2 := ih2 (fun c h' => hc c (List.mem_append_right _ h'))
    exact (Tree.EvalC.tfork e1 e2).cast (by simp only [List.map_append, List.sum_append]; omega)
  | call i z r => exact (hc _ (List.mem_singleton_self _)).cast (by simp)

/-- The fill theorem without costs. -/
theorem GsvEval.fill_eval {a b r : GsvT} {n : Nat} {cs : List GsvCall} (h : GsvEval a b r n cs)
    (σ : Nat → Tree)
    (hc : ∀ c ∈ cs, Tree.Eval (gsvFill σ c.fn) (gsvFill σ c.arg) (gsvFill σ c.ans)) :
    Tree.Eval (gsvFill σ a) (gsvFill σ b) (gsvFill σ r) := by
  induction h with
  | leaf z => exact Tree.Eval.leaf _
  | stem u z => exact Tree.Eval.stem _ _
  | k y z => exact Tree.Eval.k _ _
  | s _ _ _ ih1 ih2 ih3 =>
    exact Tree.Eval.s
      (ih1 (fun c h' => hc c (List.mem_append_left _ (List.mem_append_left _ h'))))
      (ih2 (fun c h' => hc c (List.mem_append_left _ (List.mem_append_right _ h'))))
      (ih3 (fun c h' => hc c (List.mem_append_right _ h')))
  | tleaf w x y => exact Tree.Eval.tleaf _ _ _
  | tstem _ ih => exact Tree.Eval.tstem (ih hc)
  | tfork _ _ ih1 ih2 =>
    exact Tree.Eval.tfork (ih1 (fun c h' => hc c (List.mem_append_left _ h')))
      (ih2 (fun c h' => hc c (List.mem_append_right _ h')))
  | call i z r => exact hc _ (List.mem_singleton_self _)

/-- **A plain run is a sealed run with no calls.** -/
theorem gsvEval_of {a b r : Tree} {n : Nat} (h : Tree.EvalC a b r n) :
    GsvEval (gsvOf a) (gsvOf b) (gsvOf r) n [] := by
  induction h with
  | leaf z => exact GsvEval.leaf _
  | stem u z => exact GsvEval.stem _ _
  | k y z => exact GsvEval.k _ _
  | s _ _ _ ih1 ih2 ih3 => exact (GsvEval.s ih1 ih2 ih3).cast rfl rfl
  | tleaf w x y => exact GsvEval.tleaf _ _ _
  | tstem _ ih => exact GsvEval.tstem ih
  | tfork _ _ ih1 ih2 => exact (GsvEval.tfork ih1 ih2).cast rfl rfl

/-! ## The walker -/

/-- **The walker**: a sealed run with fuel, taking the answers of the calls, in
order, from the list given. It returns the result, the count, the calls, and
the answers left over. -/
def gsvRun : Nat → List GsvT → GsvT → GsvT → Option (GsvT × Nat × List GsvCall × List GsvT)
  | 0, _, _, _ => none
  | _ + 1, ans, .leaf, z => some (.stem z, 1, [], ans)
  | _ + 1, ans, .stem u, z => some (.fork u z, 1, [], ans)
  | _ + 1, ans, .fork .leaf y, _ => some (y, 1, [], ans)
  | f + 1, ans, .fork (.stem x) y, z =>
    match gsvRun f ans x z with
    | some (xz, n1, c1, ans1) =>
      match gsvRun f ans1 y z with
      | some (yz, n2, c2, ans2) =>
        match gsvRun f ans2 xz yz with
        | some (r, n3, c3, ans3) => some (r, n1 + n2 + n3 + 1, c1 ++ c2 ++ c3, ans3)
        | none => none
      | none => none
    | none => none
  | _ + 1, ans, .fork (.fork w _) _, .leaf => some (w, 1, [], ans)
  | f + 1, ans, .fork (.fork _ x) _, .stem u =>
    match gsvRun f ans x u with
    | some (r, n, c, ans1) => some (r, n + 1, c, ans1)
    | none => none
  | f + 1, ans, .fork (.fork _ _) y, .fork u v =>
    match gsvRun f ans y u with
    | some (yu, n1, c1, ans1) =>
      match gsvRun f ans1 yu v with
      | some (r, n2, c2, ans2) => some (r, n1 + n2 + 1, c1 ++ c2, ans2)
      | none => none
    | none => none
  | _ + 1, _, .fork (.fork _ _) _, .var _ => none
  | _ + 1, _, .fork (.var _) _, _ => none
  | _ + 1, ans, .var i, z =>
    match ans with
    | r :: ans1 => some (r, 0, [⟨.var i, z, r⟩], ans1)
    | [] => none

/-- **The walker is sound.** -/
theorem gsvRun_sound : ∀ (f : Nat) (ans : List GsvT) (a b r : GsvT) (n : Nat)
    (cs : List GsvCall) (rest : List GsvT),
    gsvRun f ans a b = some (r, n, cs, rest) → GsvEval a b r n cs := by
  intro f
  induction f with
  | zero => intro ans a b r n cs rest h; simp [gsvRun] at h
  | succ f ih =>
    intro ans a b r n cs rest h
    match a, b with
    | .leaf, z =>
      simp only [gsvRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .leaf z
    | .stem u, z =>
      simp only [gsvRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .stem u z
    | .fork .leaf y, z =>
      simp only [gsvRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .k y z
    | .fork (.stem x) y, z =>
      simp only [gsvRun] at h
      rcases h1 : gsvRun f ans x z with _ | ⟨xz, n1, c1, ans1⟩
      · simp [h1] at h
      rcases h2 : gsvRun f ans1 y z with _ | ⟨yz, n2, c2, ans2⟩
      · simp [h1, h2] at h
      rcases h3 : gsvRun f ans2 xz yz with _ | ⟨r', n3, c3, ans3⟩
      · simp [h1, h2, h3] at h
      simp only [h1, h2, h3, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .s (ih _ _ _ _ _ _ _ h1) (ih _ _ _ _ _ _ _ h2) (ih _ _ _ _ _ _ _ h3)
    | .fork (.fork w x) y, .leaf =>
      simp only [gsvRun, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .tleaf w x y
    | .fork (.fork w x) y, .stem u =>
      simp only [gsvRun] at h
      rcases h1 : gsvRun f ans x u with _ | ⟨r', n1, c1, ans1⟩
      · simp [h1] at h
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .tstem (ih _ _ _ _ _ _ _ h1)
    | .fork (.fork w x) y, .fork u v =>
      simp only [gsvRun] at h
      rcases h1 : gsvRun f ans y u with _ | ⟨yu, n1, c1, ans1⟩
      · simp [h1] at h
      rcases h2 : gsvRun f ans1 yu v with _ | ⟨r', n2, c2, ans2⟩
      · simp [h1, h2] at h
      simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .tfork (ih _ _ _ _ _ _ _ h1) (ih _ _ _ _ _ _ _ h2)
    | .fork (.fork _ _) _, .var _ => simp [gsvRun] at h
    | .fork (.var _) _, _ => simp [gsvRun] at h
    | .var i, z =>
      cases ans with
      | nil => simp [gsvRun] at h
      | cons r0 ans1 =>
        simp only [gsvRun, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact .call i z r0

/-- **The walker finds every sealed run**, with fuel at least the count plus the
number of calls, when it is given the answers the run names. -/
theorem GsvEval.run {a b r : GsvT} {n : Nat} {cs : List GsvCall} (h : GsvEval a b r n cs) :
    ∀ (f : Nat) (rest : List GsvT), n + cs.length ≤ f →
      gsvRun f (cs.map GsvCall.ans ++ rest) a b = some (r, n, cs, rest) := by
  induction h with
  | leaf z =>
    intro f rest hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [gsvRun]
  | stem u z =>
    intro f rest hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [gsvRun]
  | k y z =>
    intro f rest hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [gsvRun]
  | @s x y z xz yz r n1 n2 n3 c1 c2 c3 _ _ _ ih1 ih2 ih3 =>
    intro f rest hf
    simp only [List.length_append] at hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have e : (c1 ++ c2 ++ c3).map GsvCall.ans ++ rest
        = c1.map GsvCall.ans ++ (c2.map GsvCall.ans ++ (c3.map GsvCall.ans ++ rest)) := by
      simp [List.map_append, List.append_assoc]
    rw [e]
    simp only [gsvRun, ih1 f' _ (by omega), ih2 f' _ (by omega), ih3 f' _ (by omega)]
  | tleaf w x y =>
    intro f rest hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [gsvRun]
  | @tstem w x y u r n c _ ih =>
    intro f rest hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [gsvRun, ih f' _ (by omega)]
  | @tfork w x y u v yu r n1 n2 c1 c2 _ _ ih1 ih2 =>
    intro f rest hf
    simp only [List.length_append] at hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have e : (c1 ++ c2).map GsvCall.ans ++ rest
        = c1.map GsvCall.ans ++ (c2.map GsvCall.ans ++ rest) := by
      simp [List.map_append, List.append_assoc]
    rw [e]
    simp only [gsvRun, ih1 f' _ (by omega), ih2 f' _ (by omega)]
  | call i z r =>
    intro f rest hf
    simp only [List.length_cons, List.length_nil] at hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [gsvRun]

/-! ## Abstraction on unknowns -/

section
variable {V : Type}

/-- Applicative expressions evaluated with trees with variables in the
environment: count and calls. -/
inductive GsvEvC (ρ : V → GsvT) : Tree.Expr V → GsvT → Nat → List GsvCall → Prop where
  | var (x : V) : GsvEvC ρ (.var x) (ρ x) 0 []
  | const (t : Tree) : GsvEvC ρ (.const t) (gsvOf t) 0 []
  | app {e1 e2 : Tree.Expr V} {a b r : GsvT} {n1 n2 n3 : Nat} {c1 c2 c3 : List GsvCall} :
      GsvEvC ρ e1 a n1 c1 → GsvEvC ρ e2 b n2 c2 → GsvEval a b r n3 c3 →
      GsvEvC ρ (.app e1 e2) r (n1 + n2 + n3) (c1 ++ c2 ++ c3)

theorem GsvEvC.cast {ρ : V → GsvT} {e : Tree.Expr V} {r : GsvT} {n n' : Nat}
    {cs cs' : List GsvCall} (h : GsvEvC ρ e r n cs) (e1 : n = n') (e2 : cs = cs') :
    GsvEvC ρ e r n' cs' := by
  subst e1; subst e2; exact h

/-- Extend an environment with a value for the newest variable. -/
def gsvExt (ρ : V → GsvT) (v : GsvT) : Option V → GsvT
  | none => v
  | some x => ρ x

/-- The closure of `Tree.Expr.lam`, with trees with variables in the environment. -/
def gsvLam (ρ : V → GsvT) : Tree.Expr (Option V) → GsvT
  | .var none => .fork (.stem (.stem .leaf)) .leaf
  | .var (some x) => .fork .leaf (ρ x)
  | .const a => .fork .leaf (gsvOf a)
  | .app p q => .fork (.stem (gsvLam ρ p)) (gsvLam ρ q)

/-- For an environment without variables, the closure is `Tree.Expr.lam`. -/
theorem gsvLam_of (ρ : V → Tree) : ∀ e : Tree.Expr (Option V),
    gsvOf (Tree.Expr.lam ρ e) = gsvLam (fun x => gsvOf (ρ x)) e
  | .var none => rfl
  | .var (some _) => rfl
  | .const _ => rfl
  | .app p q => by
    simp only [Tree.Expr.lam, gsvOf, gsvLam, gsvLam_of ρ p, gsvLam_of ρ q]

/-- **Abstraction has the same exact static cost on unknowns.** -/
theorem gsvLam_cost {ρ : V → GsvT} : ∀ {e : Tree.Expr (Option V)} {v r : GsvT} {n : Nat}
    {cs : List GsvCall}, GsvEvC (gsvExt ρ v) e r n cs →
      GsvEval (gsvLam ρ e) v r (n + Tree.Expr.overhead e) cs := by
  intro e
  induction e with
  | var x =>
    intro v r n cs h
    cases x with
    | none =>
      cases h
      exact (GsvEval.s (GsvEval.stem _ _) (GsvEval.leaf _) (GsvEval.k _ _)).cast
        (by simp [Tree.Expr.overhead]) rfl
    | some x =>
      cases h
      exact (GsvEval.k _ _).cast (by simp [Tree.Expr.overhead]) rfl
  | const a =>
    intro v r n cs h
    cases h
    exact (GsvEval.k _ _).cast (by simp [Tree.Expr.overhead]) rfl
  | app p q ihp ihq =>
    intro v r n cs h
    cases h with
    | app h1 h2 h3 =>
      exact (GsvEval.s (ihp h1) (ihq h2) h3).cast (by simp only [Tree.Expr.overhead]; omega) rfl

end

end Gat
end TreeCalculus

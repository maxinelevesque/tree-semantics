/-
# Searching for GAT derivations, within a budget, always checked

Until now every derivation was supplied from outside and only checked. Here a
search finds them. `gsSearchWith P pool J n k` is a goal-directed,
depth-first proof search with two budgets and a finite *pool* of terms to try
where a rule needs data the goal does not determine. Its answer is always run
through the checker `check` before it is returned, so it is sound by
construction (`gsSearchWith_sound`).

**The search.** `gsFind` follows the rules of `check` backwards. The rules
whose premises the goal determines (telescopes, symbol applications,
variables, argument lists, reflexivity, congruence) are applied directly. The
rules that need data are tried on finite lists of candidates:
* an axiom instance `ax j σ` (and `sortAx j σ`): `σ` is found by first-order
  matching of the axiom against the goal (`gsMatchAll`), and otherwise drawn
  from the tuples of pool terms (`gsTuples`); every candidate is verified
  (`l[σ] = t`, `r[σ] = u`, `B[σ] = A`) before its premises are searched;
* the middle term of `trans`: the root rewrites of the left side by the term
  axioms, in both directions (`gsRw`), then the pool;
* the sort of `conv` and `convEq`: the syntactic sort of the term (`gsSyn`),
  then the sorts in the pool; the middle sort of `sortTrans`: the pool.
Candidates that would only repeat the goal (a conversion to the goal's own
sort, a middle term equal to an end) are skipped. Rules are tried in a fixed
order and the first success is returned.

**Two budgets.** The fuel `n` bounds the height of the derivation (every rule
costs one unit). The equational budget `k` bounds the number of *equational*
rules (`conv`, `symm`, `trans`, `convEq`, `sortSymm`, `sortTrans`) on any
branch: these do not make the goal smaller, and with one budget for
everything a failing search branched on them at every level (in a Python
port of a one-budget version, each unit of fuel multiplied the work on a
failing goal by about four).
Typing derivations are tall but need no choices, so they get fuel and no
equational budget. `gsSearch P J k` uses `k` for both and the pool `gsTerms k`.

**What is proved.**
* Soundness by construction: the final check (`gsSearchWith_sound`); the raw
  search is sound too (`gsFind_sound`), so the final check never rejects
  (`gsSearchWith_eq`), and it only builds derivations no taller than its fuel
  (`gsFind_height`).
* Completeness relative to the budgets and the pool: if `d` is accepted, its
  height is at most `n`, its equational height (`gsEqH`) at most `k`, and the
  data it records (conversion sorts, middle terms, substitution entries) lie
  in the pool, the search finds a derivation (`gsFind_complete`), not
  necessarily `d`.
* **Completeness in the limit**: `gsSearch P J k` uses the pool `gsTerms k` of
  all terms of size at most `k`; every derivable judgement is found at every
  budget from some `k₀` on (`gsSearch_complete`), and
  `Derivable P J ↔ ∃ k d, gsSearch P J k = some d` (`derivable_iff_gsSearch`).
* **No budget is complete**: at fuel `n`, whatever the equational budget and
  the pool, the search misses the context of `n` copies of `M` in the theory
  of monoids, which is derivable (`gsBudget_incomplete`, `gsSearch_misses`),
  by `GatCost`'s bound on the height of telescope derivations
  (`gcTele_height`). This is the search's form of `gcBudget_incomplete`.

* `gsOr`, `gsMap`, `gsBoth`, `gsDown`   first success, a node over found premises, spending
                                  the equational budget
* `gsMatch`, `gsMatchL`, `gsAllSome`, `gsNones`, **`gsMatchAll`**   first-order matching
* `gsConsAll`, `gsProd`, `gsTuples`, `gsOptL`, `gsCands`   candidate substitutions
* `gsRw1`, `gsRw`, `gsSorts`, `gsSyn`  candidate middle terms and sorts
* `gsTeleStep`, `gsSortStep`, `gsTmSyn`, `gsConvLoop`, `gsTmStep`, `gsRefl`, `gsSigLoop`,
  `gsAxLoop`, `gsOpCong`, `gsTransLoop`, `gsConvEqLoop`, `gsTmEqStep`, `gsSortRefl`,
  `gsSortAxLoop`, `gsSortCong`, `gsSortTransLoop`, `gsSortEqStep`, `gsArgsStep`,
  `gsArgsEqStep`, `gsStep`         one step of the search, given the search one level down
* **`gsFind`**, **`gsSearchWith`**, **`gsSearch`**   the search (raw, checked, with the
                                  generated pool)
* **`gsSearchWith_sound`**        **`gsSearchWith P pool J n k = some d → check P J d = true`**
* `gsFind_sound`, **`gsFind_height`**, `gsSearchWith_eq`
* `gsOK`, `gsEqH`, **`gsFind_complete`**   **`check P J d = true → gcHeight d ≤ n →
                                  gsEqH d ≤ k → gsOK pool d → (gsFind P pool n k J).isSome`**
* `gsSz`, `gsLists`, `gsTerms`, `gsTerms_mem`, `gsDM`, `gsOK_terms`   the pool of all terms up
                                  to a size, and the size of a derivation's data
* **`gsSearch_complete`**, **`derivable_iff_gsSearch`**
                                  **`Derivable P J → ∃ k₀, ∀ k, k₀ ≤ k → (gsSearch P J k).isSome`**
* **`gsBudget_incomplete`**, `gsSearch_misses`
                                  **`∃ J, Derivable Mon.pres J ∧ ∀ pool k,
                                  gsSearchWith Mon.pres pool J n k = none`**, every `n`
* `gsUnitMid_found`, `gsIdId_found`, `gsAssoc_found`   the kernel runs the search: with an
                                  empty pool it finds `(x e) y = x y` in monoids (and not with one
                                  unit less fuel), `id ∘ (id ∘ f) = f` in categories (and not
                                  without equational budget), and associativity backwards

**What kind of search, and its limits.** It is goal-directed backward search
with depth-first backtracking and a fixed rule order, not blind enumeration;
the pool is the only blind part, and completeness rests on it. With an empty
pool it is incomplete even for unbounded budgets (a middle term that is
neither a root rewrite of the left side nor in the pool is never tried, nor a
substitution entry that matching leaves undetermined). A failing goal is
explored down to the full budgets, and a nonempty pool multiplies the
candidates at every equational step and axiom instance; the generated pool
`gsTerms k` is far too large to run except for tiny `k`, so in practice the
pool is given by hand. The budgets count rules, not steps; steps of the tree
are measured in `GatSearchDemo`.

Not proved here. Monotonicity of success in the budgets and in the pool (only
"from some `k₀` on" for each judgement). That the search finds a derivation
of minimal height or size (it returns the first found). Any bound on the work
of the search. Completeness of the goal-directed part without the pool (for
instance that matching finds every substitution an axiom instance needs, or
that one conversion suffices); the heuristic candidates are only ever
checked, never relied on. Tactic combinators (sequencing, alternation,
congruence closure) as checked transformers of derivations are not built.
-/
import TreeCalculus.GatCost

namespace TreeCalculus
namespace Gat
open Examples

/-! ## Combinators -/

/-- The first of two answers that succeeds. -/
def gsOr : Option Deriv → Option Deriv → Option Deriv
  | some d, _ => some d
  | none, o => o

/-- A node over one found premise. -/
def gsMap (f : Deriv → Deriv) : Option Deriv → Option Deriv
  | some d => some (f d)
  | none => none

/-- A node over two found premises. -/
def gsBoth (f : Deriv → Deriv → Deriv) : Option Deriv → Option Deriv → Option Deriv
  | some a, some b => some (f a b)
  | _, _ => none

theorem gsOr_eq_some {a b : Option Deriv} {d : Deriv} (h : gsOr a b = some d) :
    a = some d ∨ b = some d := by
  cases a with
  | some x => simp only [gsOr] at h; exact Or.inl h
  | none => exact Or.inr h

theorem gsMap_eq_some {f : Deriv → Deriv} {a : Option Deriv} {d : Deriv} (h : gsMap f a = some d) :
    ∃ x, a = some x ∧ d = f x := by
  cases a with
  | some x => simp only [gsMap, Option.some.injEq] at h; exact ⟨x, rfl, h.symm⟩
  | none => simp [gsMap] at h

theorem gsBoth_eq_some {f : Deriv → Deriv → Deriv} {a b : Option Deriv} {d : Deriv}
    (h : gsBoth f a b = some d) : ∃ x y, a = some x ∧ b = some y ∧ d = f x y := by
  cases a with
  | none => simp [gsBoth] at h
  | some x =>
    cases b with
    | none => simp [gsBoth] at h
    | some y => simp only [gsBoth, Option.some.injEq] at h; exact ⟨x, y, rfl, rfl, h.symm⟩

theorem gsOr_isSome_l {a : Option Deriv} (b : Option Deriv) (h : a.isSome) : (gsOr a b).isSome := by
  cases a with
  | some x => rfl
  | none => simp at h

theorem gsOr_isSome_r (a : Option Deriv) {b : Option Deriv} (h : b.isSome) : (gsOr a b).isSome := by
  cases a with
  | some x => rfl
  | none => exact h

theorem gsMap_isSome (f : Deriv → Deriv) {a : Option Deriv} (h : a.isSome) : (gsMap f a).isSome := by
  cases a with
  | some x => rfl
  | none => simp at h

theorem gsBoth_isSome (f : Deriv → Deriv → Deriv) {a b : Option Deriv} (ha : a.isSome)
    (hb : b.isSome) : (gsBoth f a b).isSome := by
  cases a with
  | none => simp at ha
  | some x =>
    cases b with
    | none => simp at hb
    | some y => rfl

/-! ## Matching and candidate substitutions -/

/-- A sort expression read as the operation term of the same shape (its code
is the same, `gtSrt A = gtTm (gsSrtTm A)`). -/
def gsSrtTm (A : Srt) : Tm := .op A.sym A.args

theorem gsSrtTm_inj {A B : Srt} (h : gsSrtTm A = gsSrtTm B) : A = B := by
  cases A; cases B
  simp only [gsSrtTm, Tm.op.injEq] at h
  rw [h.1, h.2]

theorem gsSrtTm_subst (σ : List Tm) (A : Srt) : (gsSrtTm A).subst σ = gsSrtTm (A.subst σ) := by
  simp only [gsSrtTm, Tm.subst, Srt.subst]

mutual
/-- **First-order matching** of a pattern against a term, extending a partial
assignment of the pattern's variables (`none` = not yet determined). -/
def gsMatch : Tm → Tm → List (Option Tm) → Option (List (Option Tm))
  | .var i, t, a => match a[i]? with
    | some none => some (a.set i (some t))
    | some (some t') => if t' = t then some a else none
    | none => none
  | .op f ps, .op g ts, a => if f = g then gsMatchL ps ts a else none
  | .op _ _, .var _, _ => none
/-- Matching of lists of patterns against lists of terms. -/
def gsMatchL : List Tm → List Tm → List (Option Tm) → Option (List (Option Tm))
  | [], [], a => some a
  | p :: ps, t :: ts, a => match gsMatch p t a with
    | some a' => gsMatchL ps ts a'
    | none => none
  | _, _, _ => none
end

/-- A total assignment as a substitution. -/
def gsAllSome : List (Option Tm) → Option (List Tm)
  | [] => some []
  | none :: _ => none
  | some t :: a => match gsAllSome a with
    | some ts => some (t :: ts)
    | none => none

/-- The empty assignment for the variables of `Δ`. -/
def gsNones : Ctx → List (Option Tm)
  | [] => []
  | _ :: Δ => none :: gsNones Δ

/-- **The substitution found by matching** `pats` against `tgts`, if matching
succeeds and determines every variable of `Δ`. -/
def gsMatchAll (Δ : Ctx) (pats tgts : List Tm) : Option (List Tm) :=
  match gsMatchL pats tgts (gsNones Δ) with
  | some a => gsAllSome a
  | none => none

/-- `p` put in front of every list. -/
def gsConsAll (p : Tm) : List (List Tm) → List (List Tm)
  | [] => []
  | σ :: T => (p :: σ) :: gsConsAll p T

/-- `ps × T`, as lists. -/
def gsProd : List Tm → List (List Tm) → List (List Tm)
  | [], _ => []
  | p :: ps, T => gsConsAll p T ++ gsProd ps T

/-- **All lists of pool terms of the length of `Δ`.** -/
def gsTuples (pool : List Tm) : Ctx → List (List Tm)
  | [] => [[]]
  | _ :: Δ => gsProd pool (gsTuples pool Δ)

/-- An optional substitution as a list of at most one. -/
def gsOptL : Option (List Tm) → List (List Tm)
  | some σ => [σ]
  | none => []

/-- **The candidate substitutions** for an instance of an axiom with context
`Δ`: the one found by matching, then the tuples of pool terms. -/
def gsCands (pool : List Tm) (Δ : Ctx) (pats tgts : List Tm) : List (List Tm) :=
  gsOptL (gsMatchAll Δ pats tgts) ++ gsTuples pool Δ

/-- The rewrite of `t` at the root by `l → r`, if `l` matches `t` and
determines every variable of `Δ`. -/
def gsRw1 (Δ : Ctx) (l r t : Tm) : List Tm :=
  match gsMatchAll Δ [l] [t] with
  | some σ => [r.subst σ]
  | none => []

/-- **The root rewrites of `t`** by the term axioms of a presentation, in
both directions: the candidate middle terms of `trans`. -/
def gsRw (t : Tm) : Pres → List Tm
  | [] => []
  | .ax Δ l r _ :: Ps => gsRw1 Δ l r t ++ (gsRw1 Δ r l t ++ gsRw t Ps)
  | .sort _ :: Ps => gsRw t Ps
  | .op _ _ :: Ps => gsRw t Ps
  | .sortAx _ _ _ :: Ps => gsRw t Ps

/-- The pool terms that read as sorts (the operation terms). -/
def gsSorts : List Tm → List Srt
  | [] => []
  | .var _ :: ps => gsSorts ps
  | .op s a :: ps => ⟨s, a⟩ :: gsSorts ps

/-- **The syntactic sort of a term**, if its head determines one: the sort of
a variable in the context, or the instantiated result sort of an operation. -/
def gsSyn (P : Pres) (Γ : Ctx) : Tm → List Srt
  | .var i => match Γ[i]? with
    | some B => [B]
    | none => []
  | .op f σ => match P[f]? with
    | some (.op _ B) => [B.subst σ]
    | _ => []

/-! ## One step of the search

Each function takes the search one level down and tries the rules for one
form of judgement. There are two budgets: the fuel `n` bounds the height of
the derivation (every rule costs one), and the equational budget `k` bounds
the number of *equational* rules on any branch: `conv`, `symm`, `trans`,
`convEq`, `sortSymm`, `sortTrans`, the rules that do not make the goal smaller
and on which a failing search would otherwise branch at every level. The
other rules are syntax-directed (or, for axiom instances, goal-directed by
matching) and cost no equational budget. `S k` is the search one level down
at equational budget `k`. -/

/-- Spend one unit of the equational budget, if there is one. -/
def gsDown : Nat → (Nat → Option Deriv) → Option Deriv
  | 0, _ => none
  | k + 1, f => f k

theorem gsDown_eq_some {k : Nat} {f : Nat → Option Deriv} {d : Deriv} (h : gsDown k f = some d) :
    ∃ k', k = k' + 1 ∧ f k' = some d := by
  cases k with
  | zero => simp [gsDown] at h
  | succ k' => exact ⟨k', rfl, h⟩

section Step
variable (P : Pres) (pool : List Tm) (S : Judgement → Option Deriv)

/-- Telescopes: `teleNil`, or `teleCons`. -/
def gsTeleStep (Γ : Ctx) : Ctx → Option Deriv
  | [] => some .teleNil
  | A :: Δ => gsBoth .teleCons (S (.sort Γ A)) (S (.tele (Γ ++ [A]) Δ))

/-- Sorts: `sortSym`. -/
def gsSortStep (Γ : Ctx) (A : Srt) : Option Deriv :=
  match P[A.sym]? with
  | some (.sort Δ) => gsMap .sortSym (S (.args Γ A.args A.args Δ))
  | _ => none

/-- Terms at their syntactic sort: `var`, `op`. -/
def gsTmSyn (Γ : Ctx) (A : Srt) : Tm → Option Deriv
  | .var i => match Γ[i]? with
    | some B => if B = A then gsMap .var (S (.ctx Γ)) else none
    | none => none
  | .op f σ => match P[f]? with
    | some (.op Δ B) => if B.subst σ = A then gsMap .op (S (.args Γ σ σ Δ)) else none
    | _ => none

/-- `conv`, over candidate sorts. -/
def gsConvLoop (Γ : Ctx) (t : Tm) (A : Srt) : List Srt → Option Deriv
  | [] => none
  | A' :: As => if A' = A then gsConvLoop Γ t A As else
      gsOr (gsBoth (.conv A') (S (.tm Γ t A')) (S (.sortEq Γ A' A))) (gsConvLoop Γ t A As)

/-- `refl`. -/
def gsRefl (Γ : Ctx) (t u : Tm) (A : Srt) : Option Deriv :=
  if t = u then gsMap .refl (S (.tm Γ t A)) else none

/-- Axiom instances over candidate substitutions: `mk σ d` once `σ` is
verified (`pats[σ] = tgts`) and `args Γ σ σ Δ` is found. -/
def gsSigLoop (Γ Δ : Ctx) (pats tgts : List Tm) (mk : List Tm → Deriv → Deriv) :
    List (List Tm) → Option Deriv
  | [] => none
  | σ :: σs => if Tm.substL σ pats = tgts then
      gsOr (gsMap (mk σ) (S (.args Γ σ σ Δ))) (gsSigLoop Γ Δ pats tgts mk σs)
    else gsSigLoop Γ Δ pats tgts mk σs

/-- `ax`, over the declarations from position `j` on. -/
def gsAxLoop (Γ : Ctx) (t u : Tm) (A : Srt) : Nat → Pres → Option Deriv
  | _, [] => none
  | j, .ax Δ l r B :: Ps =>
    gsOr (gsSigLoop S Γ Δ [l, r, gsSrtTm B] [t, u, gsSrtTm A] (.ax j)
        (gsCands pool Δ [l, r, gsSrtTm B] [t, u, gsSrtTm A]))
      (gsAxLoop Γ t u A (j + 1) Ps)
  | j, .sort _ :: Ps => gsAxLoop Γ t u A (j + 1) Ps
  | j, .op _ _ :: Ps => gsAxLoop Γ t u A (j + 1) Ps
  | j, .sortAx _ _ _ :: Ps => gsAxLoop Γ t u A (j + 1) Ps

/-- `opCong`. -/
def gsOpCong (Γ : Ctx) (t u : Tm) (A : Srt) : Option Deriv :=
  match t, u with
  | .op f σ, .op g τ =>
    if f = g then
      (match P[f]? with
        | some (.op Δ B) => if B.subst σ = A then gsMap .opCong (S (.argsEq Γ σ σ τ Δ)) else none
        | _ => none)
    else none
  | _, _ => none

/-- `trans`, over candidate middle terms. -/
def gsTransLoop (Γ : Ctx) (t v : Tm) (A : Srt) : List Tm → Option Deriv
  | [] => none
  | w :: ws => if w = t then gsTransLoop Γ t v A ws else if w = v then gsTransLoop Γ t v A ws else
      gsOr (gsBoth (.trans w) (S (.tmEq Γ t w A)) (S (.tmEq Γ w v A))) (gsTransLoop Γ t v A ws)

/-- `convEq`, over candidate sorts. -/
def gsConvEqLoop (Γ : Ctx) (t u : Tm) (A : Srt) : List Srt → Option Deriv
  | [] => none
  | A' :: As => if A' = A then gsConvEqLoop Γ t u A As else
      gsOr (gsBoth (.convEq A') (S (.tmEq Γ t u A')) (S (.sortEq Γ A' A))) (gsConvEqLoop Γ t u A As)

/-- `sortRefl`. -/
def gsSortRefl (Γ : Ctx) (A B : Srt) : Option Deriv :=
  if A = B then gsMap .sortRefl (S (.sort Γ A)) else none

/-- `sortAx`, over the declarations from position `j` on. -/
def gsSortAxLoop (Γ : Ctx) (A B : Srt) : Nat → Pres → Option Deriv
  | _, [] => none
  | j, .sortAx Δ A0 B0 :: Ps =>
    gsOr (gsSigLoop S Γ Δ [gsSrtTm A0, gsSrtTm B0] [gsSrtTm A, gsSrtTm B] (.sortAx j)
        (gsCands pool Δ [gsSrtTm A0, gsSrtTm B0] [gsSrtTm A, gsSrtTm B]))
      (gsSortAxLoop Γ A B (j + 1) Ps)
  | j, .sort _ :: Ps => gsSortAxLoop Γ A B (j + 1) Ps
  | j, .op _ _ :: Ps => gsSortAxLoop Γ A B (j + 1) Ps
  | j, .ax _ _ _ _ :: Ps => gsSortAxLoop Γ A B (j + 1) Ps

/-- `sortCong`. -/
def gsSortCong (Γ : Ctx) (A B : Srt) : Option Deriv :=
  if A.sym = B.sym then
    (match P[A.sym]? with
      | some (.sort Δ) => gsMap .sortCong (S (.argsEq Γ A.args A.args B.args Δ))
      | _ => none)
  else none

/-- `sortTrans`, over candidate middle sorts. -/
def gsSortTransLoop (Γ : Ctx) (A B : Srt) : List Srt → Option Deriv
  | [] => none
  | C :: Cs => if C = A then gsSortTransLoop Γ A B Cs else if C = B then gsSortTransLoop Γ A B Cs else
      gsOr (gsBoth (.sortTrans C) (S (.sortEq Γ A C)) (S (.sortEq Γ C B))) (gsSortTransLoop Γ A B Cs)

/-- Argument lists. -/
def gsArgsStep (Γ : Ctx) (σ : List Tm) : List Tm → Ctx → Option Deriv
  | [], [] => gsMap .argsNil (S (.ctx Γ))
  | t :: ts, A :: Δ => gsBoth .argsCons (S (.tm Γ t (A.subst σ))) (S (.args Γ σ ts Δ))
  | _, _ => none

/-- Lists of equations. -/
def gsArgsEqStep (Γ : Ctx) (σ : List Tm) : List Tm → List Tm → Ctx → Option Deriv
  | [], [], [] => gsMap .argsEqNil (S (.ctx Γ))
  | s :: ss, t :: ts, A :: Δ =>
    gsBoth .argsEqCons (S (.tmEq Γ s t (A.subst σ))) (S (.argsEq Γ σ ss ts Δ))
  | _, _, _ => none

end Step

section Step2
variable (P : Pres) (pool : List Tm) (S : Nat → Judgement → Option Deriv) (k : Nat)

/-- Terms: at the syntactic sort, else (spending equational budget) by a
conversion. -/
def gsTmStep (Γ : Ctx) (t : Tm) (A : Srt) : Option Deriv :=
  gsOr (gsTmSyn P (S k) Γ A t)
    (gsDown k fun k' => gsConvLoop (S k') Γ t A (gsSyn P Γ t ++ gsSorts pool))

/-- Term equations: `refl`, `ax`, `opCong`, then (spending equational budget)
`trans`, `symm`, `convEq`, in this order. -/
def gsTmEqStep (Γ : Ctx) (t u : Tm) (A : Srt) : Option Deriv :=
  gsOr (gsRefl (S k) Γ t u A)
    (gsOr (gsAxLoop pool (S k) Γ t u A 0 P)
      (gsOr (gsOpCong P (S k) Γ t u A)
        (gsDown k fun k' =>
          gsOr (gsTransLoop (S k') Γ t u A (gsRw t P ++ pool))
            (gsOr (gsMap .symm (S k' (.tmEq Γ u t A)))
              (gsConvEqLoop (S k') Γ t u A (gsSyn P Γ t ++ gsSorts pool))))))

/-- Sort equations: `sortRefl`, `sortAx`, `sortCong`, then (spending
equational budget) `sortTrans`, `sortSymm`. -/
def gsSortEqStep (Γ : Ctx) (A B : Srt) : Option Deriv :=
  gsOr (gsSortRefl (S k) Γ A B)
    (gsOr (gsSortAxLoop pool (S k) Γ A B 0 P)
      (gsOr (gsSortCong P (S k) Γ A B)
        (gsDown k fun k' =>
          gsOr (gsSortTransLoop (S k') Γ A B (gsSorts pool))
            (gsMap .sortSymm (S k' (.sortEq Γ B A))))))

/-- **One step of the search**, by the form of the judgement. -/
def gsStep : Judgement → Option Deriv
  | .tele Γ Δ => gsTeleStep (S k) Γ Δ
  | .sort Γ A => gsSortStep P (S k) Γ A
  | .tm Γ t A => gsTmStep P pool S k Γ t A
  | .tmEq Γ t u A => gsTmEqStep P pool S k Γ t u A
  | .sortEq Γ A B => gsSortEqStep P pool S k Γ A B
  | .args Γ σ ts Δ => gsArgsStep (S k) Γ σ ts Δ
  | .argsEq Γ σ ss ts Δ => gsArgsEqStep (S k) Γ σ ss ts Δ

end Step2

/-- **The raw search with fuel `n` and equational budget `k`**: each level of
the derivation costs one unit of fuel, each equational rule one unit of `k`. -/
def gsFind (P : Pres) (pool : List Tm) : Nat → Nat → Judgement → Option Deriv
  | 0, _, _ => none
  | n + 1, k, J => gsStep P pool (gsFind P pool n) k J

/-- **The search, always checked**: the raw search's answer is returned only
if `check` accepts it. -/
def gsSearchWith (P : Pres) (pool : List Tm) (J : Judgement) (n k : Nat) : Option Deriv :=
  match gsFind P pool n k J with
  | some d => if check P J d = true then some d else none
  | none => none

/-- **Soundness by construction**: whatever the search returns, the checker
accepted. -/
theorem gsSearchWith_sound {P : Pres} {pool : List Tm} {J : Judgement} {n k : Nat} {d : Deriv}
    (h : gsSearchWith P pool J n k = some d) : check P J d = true := by
  unfold gsSearchWith at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem gsSearchWith_derivable {P : Pres} {pool : List Tm} {J : Judgement} {n k : Nat}
    {d : Deriv} (h : gsSearchWith P pool J n k = some d) : Derivable P J :=
  check_sound d (gsSearchWith_sound h)

/-! ## The raw search is sound, within its fuel -/

/-- What the search guarantees of an answer at fuel `n`. -/
def GsGood (P : Pres) (n : Nat) (J : Judgement) (d : Deriv) : Prop :=
  check P J d = true ∧ gcHeight d ≤ n

theorem gsH1 {a n : Nat} (h : a ≤ n) : a + 1 ≤ n + 1 := Nat.succ_le_succ h

theorem gsH2 {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) : max a b + 1 ≤ n + 1 :=
  Nat.succ_le_succ (Nat.max_le.2 ⟨ha, hb⟩)

section Sound
variable {P : Pres} {pool : List Tm} {S : Judgement → Option Deriv} {n : Nat}

theorem gsSigLoop_some {Γ Δ : Ctx} {pats tgts : List Tm} {mk : List Tm → Deriv → Deriv} :
    ∀ {σs : List (List Tm)} {d : Deriv}, gsSigLoop S Γ Δ pats tgts mk σs = some d →
      ∃ σ x, Tm.substL σ pats = tgts ∧ S (.args Γ σ σ Δ) = some x ∧ d = mk σ x
  | [], d, h => by simp [gsSigLoop] at h
  | σ :: σs, d, h => by
    simp only [gsSigLoop] at h
    by_cases hv : Tm.substL σ pats = tgts
    · rw [ite_eq_left hv] at h
      rcases gsOr_eq_some h with h | h
      · obtain ⟨x, hx, rfl⟩ := gsMap_eq_some h
        exact ⟨σ, x, hv, hx, rfl⟩
      · exact gsSigLoop_some h
    · rw [ite_eq_right hv] at h
      exact gsSigLoop_some h

theorem gsSubstL3 {σ : List Tm} {a b c x y z : Tm} (h : Tm.substL σ [a, b, c] = [x, y, z]) :
    a.subst σ = x ∧ b.subst σ = y ∧ c.subst σ = z := by
  simp only [Tm.substL, List.cons.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem gsSubstL2 {σ : List Tm} {a b x y : Tm} (h : Tm.substL σ [a, b] = [x, y]) :
    a.subst σ = x ∧ b.subst σ = y := by
  simp only [Tm.substL, List.cons.injEq] at h
  exact ⟨h.1, h.2.1⟩

theorem gsAxLoop_good (hS : ∀ J d, S J = some d → GsGood P n J d) {Γ : Ctx} {t u : Tm} {A : Srt} :
    ∀ (j : Nat) (Ps : Pres), (∀ i D, Ps[i]? = some D → P[j + i]? = some D) →
      ∀ d, gsAxLoop pool S Γ t u A j Ps = some d → GsGood P (n + 1) (.tmEq Γ t u A) d
  | _, [], _, d, h => by simp [gsAxLoop] at h
  | j, D :: Ps, hP, d, h => by
    have hP' : ∀ i E, Ps[i]? = some E → P[j + 1 + i]? = some E := fun i E hi => by
      have := hP (i + 1) E (by simpa using hi)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    cases D with
    | ax Δ l r B =>
      simp only [gsAxLoop] at h
      rcases gsOr_eq_some h with h | h
      · obtain ⟨σ, x, hv, hx, rfl⟩ := gsSigLoop_some h
        obtain ⟨e1, e2, e3⟩ := gsSubstL3 hv
        rw [gsSrtTm_subst] at e3
        have e3 := gsSrtTm_inj e3
        have hj : P[j]? = some (.ax Δ l r B) := by simpa using hP 0 _ rfl
        obtain ⟨c, hh⟩ := hS _ _ hx
        refine ⟨?_, gsH1 hh⟩
        simp [check, hj, e1, e2, e3, c]
      · exact gsAxLoop_good hS (j + 1) Ps hP' d h
    | sort _ => simp only [gsAxLoop] at h; exact gsAxLoop_good hS (j + 1) Ps hP' d h
    | op _ _ => simp only [gsAxLoop] at h; exact gsAxLoop_good hS (j + 1) Ps hP' d h
    | sortAx _ _ _ => simp only [gsAxLoop] at h; exact gsAxLoop_good hS (j + 1) Ps hP' d h

theorem gsSortAxLoop_good (hS : ∀ J d, S J = some d → GsGood P n J d) {Γ : Ctx} {A B : Srt} :
    ∀ (j : Nat) (Ps : Pres), (∀ i D, Ps[i]? = some D → P[j + i]? = some D) →
      ∀ d, gsSortAxLoop pool S Γ A B j Ps = some d → GsGood P (n + 1) (.sortEq Γ A B) d
  | _, [], _, d, h => by simp [gsSortAxLoop] at h
  | j, D :: Ps, hP, d, h => by
    have hP' : ∀ i E, Ps[i]? = some E → P[j + 1 + i]? = some E := fun i E hi => by
      have := hP (i + 1) E (by simpa using hi)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this
    cases D with
    | sortAx Δ A0 B0 =>
      simp only [gsSortAxLoop] at h
      rcases gsOr_eq_some h with h | h
      · obtain ⟨σ, x, hv, hx, rfl⟩ := gsSigLoop_some h
        obtain ⟨e1, e2⟩ := gsSubstL2 hv
        rw [gsSrtTm_subst] at e1 e2
        have e1 := gsSrtTm_inj e1
        have e2 := gsSrtTm_inj e2
        have hj : P[j]? = some (.sortAx Δ A0 B0) := by simpa using hP 0 _ rfl
        obtain ⟨c, hh⟩ := hS _ _ hx
        refine ⟨?_, gsH1 hh⟩
        simp [check, hj, e1, e2, c]
      · exact gsSortAxLoop_good hS (j + 1) Ps hP' d h
    | sort _ => simp only [gsSortAxLoop] at h; exact gsSortAxLoop_good hS (j + 1) Ps hP' d h
    | op _ _ => simp only [gsSortAxLoop] at h; exact gsSortAxLoop_good hS (j + 1) Ps hP' d h
    | ax _ _ _ _ => simp only [gsSortAxLoop] at h; exact gsSortAxLoop_good hS (j + 1) Ps hP' d h

theorem gsConvLoop_good (hS : ∀ J d, S J = some d → GsGood P n J d) {Γ : Ctx} {t : Tm} {A : Srt} :
    ∀ (As : List Srt) d, gsConvLoop S Γ t A As = some d → GsGood P (n + 1) (.tm Γ t A) d
  | [], d, h => by simp [gsConvLoop] at h
  | A' :: As, d, h => by
    simp only [gsConvLoop] at h
    by_cases e : A' = A
    · rw [ite_eq_left e] at h; exact gsConvLoop_good hS As d h
    · rw [ite_eq_right e] at h
      rcases gsOr_eq_some h with h | h
      · obtain ⟨x, y, hx, hy, rfl⟩ := gsBoth_eq_some h
        obtain ⟨c1, h1⟩ := hS _ _ hx
        obtain ⟨c2, h2⟩ := hS _ _ hy
        exact ⟨by simp [check, c1, c2], gsH2 h1 h2⟩
      · exact gsConvLoop_good hS As d h

theorem gsConvEqLoop_good (hS : ∀ J d, S J = some d → GsGood P n J d) {Γ : Ctx} {t u : Tm}
    {A : Srt} : ∀ (As : List Srt) d, gsConvEqLoop S Γ t u A As = some d →
      GsGood P (n + 1) (.tmEq Γ t u A) d
  | [], d, h => by simp [gsConvEqLoop] at h
  | A' :: As, d, h => by
    simp only [gsConvEqLoop] at h
    by_cases e : A' = A
    · rw [ite_eq_left e] at h; exact gsConvEqLoop_good hS As d h
    · rw [ite_eq_right e] at h
      rcases gsOr_eq_some h with h | h
      · obtain ⟨x, y, hx, hy, rfl⟩ := gsBoth_eq_some h
        obtain ⟨c1, h1⟩ := hS _ _ hx
        obtain ⟨c2, h2⟩ := hS _ _ hy
        exact ⟨by simp [check, c1, c2], gsH2 h1 h2⟩
      · exact gsConvEqLoop_good hS As d h

theorem gsTransLoop_good (hS : ∀ J d, S J = some d → GsGood P n J d) {Γ : Ctx} {t v : Tm}
    {A : Srt} : ∀ (ws : List Tm) d, gsTransLoop S Γ t v A ws = some d →
      GsGood P (n + 1) (.tmEq Γ t v A) d
  | [], d, h => by simp [gsTransLoop] at h
  | w :: ws, d, h => by
    simp only [gsTransLoop] at h
    by_cases e1 : w = t
    · rw [ite_eq_left e1] at h; exact gsTransLoop_good hS ws d h
    · rw [ite_eq_right e1] at h
      by_cases e2 : w = v
      · rw [ite_eq_left e2] at h; exact gsTransLoop_good hS ws d h
      · rw [ite_eq_right e2] at h
        rcases gsOr_eq_some h with h | h
        · obtain ⟨x, y, hx, hy, rfl⟩ := gsBoth_eq_some h
          obtain ⟨c1, h1⟩ := hS _ _ hx
          obtain ⟨c2, h2⟩ := hS _ _ hy
          exact ⟨by simp [check, c1, c2], gsH2 h1 h2⟩
        · exact gsTransLoop_good hS ws d h

theorem gsSortTransLoop_good (hS : ∀ J d, S J = some d → GsGood P n J d) {Γ : Ctx} {A B : Srt} :
    ∀ (Cs : List Srt) d, gsSortTransLoop S Γ A B Cs = some d → GsGood P (n + 1) (.sortEq Γ A B) d
  | [], d, h => by simp [gsSortTransLoop] at h
  | C :: Cs, d, h => by
    simp only [gsSortTransLoop] at h
    by_cases e1 : C = A
    · rw [ite_eq_left e1] at h; exact gsSortTransLoop_good hS Cs d h
    · rw [ite_eq_right e1] at h
      by_cases e2 : C = B
      · rw [ite_eq_left e2] at h; exact gsSortTransLoop_good hS Cs d h
      · rw [ite_eq_right e2] at h
        rcases gsOr_eq_some h with h | h
        · obtain ⟨x, y, hx, hy, rfl⟩ := gsBoth_eq_some h
          obtain ⟨c1, h1⟩ := hS _ _ hx
          obtain ⟨c2, h2⟩ := hS _ _ hy
          exact ⟨by simp [check, c1, c2], gsH2 h1 h2⟩
        · exact gsSortTransLoop_good hS Cs d h

theorem gsMap1_good (hS : ∀ J d, S J = some d → GsGood P n J d) {f : Deriv → Deriv} {J J' : Judgement}
    (hf : ∀ x, check P J' x = true → check P J (f x) = true) (hh : ∀ x, gcHeight (f x) = gcHeight x + 1)
    {d : Deriv} (h : gsMap f (S J') = some d) : GsGood P (n + 1) J d := by
  obtain ⟨x, hx, rfl⟩ := gsMap_eq_some h
  obtain ⟨c, hc⟩ := hS _ _ hx
  exact ⟨hf x c, by rw [hh]; exact gsH1 hc⟩

theorem gsBoth_good (hS : ∀ J d, S J = some d → GsGood P n J d) {f : Deriv → Deriv → Deriv}
    {J J1 J2 : Judgement}
    (hf : ∀ x y, check P J1 x = true → check P J2 y = true → check P J (f x y) = true)
    (hh : ∀ x y, gcHeight (f x y) = max (gcHeight x) (gcHeight y) + 1)
    {d : Deriv} (h : gsBoth f (S J1) (S J2) = some d) : GsGood P (n + 1) J d := by
  obtain ⟨x, y, hx, hy, rfl⟩ := gsBoth_eq_some h
  obtain ⟨c1, h1⟩ := hS _ _ hx
  obtain ⟨c2, h2⟩ := hS _ _ hy
  exact ⟨hf x y c1 c2, by rw [hh]; exact gsH2 h1 h2⟩

end Sound

section Sound2
variable {P : Pres} {pool : List Tm} {S : Nat → Judgement → Option Deriv} {n : Nat}

/-- **One step of the search is sound**, given that the level below is. -/
theorem gsStep_good (hS : ∀ k J d, S k J = some d → GsGood P n J d) :
    ∀ k J d, gsStep P pool S k J = some d → GsGood P (n + 1) J d := by
  intro k J d h
  cases J with
  | tele Γ Δ =>
    cases Δ with
    | nil =>
      simp only [gsStep, gsTeleStep, Option.some.injEq] at h
      subst h
      exact ⟨by simp [check], by simp [gcHeight]⟩
    | cons A Δ =>
      simp only [gsStep, gsTeleStep] at h
      exact gsBoth_good (hS k) (fun x y c1 c2 => by simp [check, c1, c2]) (fun _ _ => rfl) h
  | sort Γ A =>
    obtain ⟨s, σ⟩ := A
    simp only [gsStep, gsSortStep] at h
    cases hs : P[s]? with
    | none => simp [hs] at h
    | some D =>
      cases D with
      | sort Δ =>
        simp only [hs] at h
        exact gsMap1_good (hS k) (fun x c => by simp [check, hs, c]) (fun _ => rfl) h
      | op _ _ => simp [hs] at h
      | ax _ _ _ _ => simp [hs] at h
      | sortAx _ _ _ => simp [hs] at h
  | tm Γ t A =>
    simp only [gsStep, gsTmStep] at h
    rcases gsOr_eq_some h with h | h
    · cases t with
      | var i =>
        simp only [gsTmSyn] at h
        cases hi : Γ[i]? with
        | none => simp [hi] at h
        | some B =>
          simp only [hi] at h
          by_cases e : B = A
          · rw [ite_eq_left e] at h
            exact gsMap1_good (hS k) (fun x c => by simp [check, hi, e, c]) (fun _ => rfl) h
          · rw [ite_eq_right e] at h; cases h
      | op f σ =>
        simp only [gsTmSyn] at h
        cases hf : P[f]? with
        | none => simp [hf] at h
        | some D =>
          cases D with
          | op Δ B =>
            simp only [hf] at h
            by_cases e : B.subst σ = A
            · rw [ite_eq_left e] at h
              exact gsMap1_good (hS k) (fun x c => by simp [check, hf, e, c]) (fun _ => rfl) h
            · rw [ite_eq_right e] at h; cases h
          | sort _ => simp [hf] at h
          | ax _ _ _ _ => simp [hf] at h
          | sortAx _ _ _ => simp [hf] at h
    · obtain ⟨k', -, h⟩ := gsDown_eq_some h
      exact gsConvLoop_good (hS k') _ d h
  | tmEq Γ t u A =>
    simp only [gsStep, gsTmEqStep] at h
    rcases gsOr_eq_some h with h | h
    · simp only [gsRefl] at h
      by_cases e : t = u
      · rw [ite_eq_left e] at h
        exact gsMap1_good (hS k) (fun x c => by subst e; simp [check, c]) (fun _ => rfl) h
      · rw [ite_eq_right e] at h; cases h
    rcases gsOr_eq_some h with h | h
    · exact gsAxLoop_good (hS k) 0 P (fun i D h => by simpa using h) d h
    rcases gsOr_eq_some h with h | h
    · cases t with
      | var i => cases u <;> simp [gsOpCong] at h
      | op f σ =>
        cases u with
        | var _ => simp [gsOpCong] at h
        | op g τ =>
          by_cases e : f = g
          · subst e
            cases hf : P[f]? with
            | none => simp [gsOpCong, hf] at h
            | some D =>
              cases D with
              | op Δ B =>
                by_cases e2 : B.subst σ = A
                · simp only [gsOpCong, hf, e2] at h
                  exact gsMap1_good (hS k) (fun x c => by simp [check, hf, e2, c]) (fun _ => rfl) h
                · simp [gsOpCong, hf, e2] at h
              | sort _ => simp [gsOpCong, hf] at h
              | ax _ _ _ _ => simp [gsOpCong, hf] at h
              | sortAx _ _ _ => simp [gsOpCong, hf] at h
          · simp [gsOpCong, e] at h
    obtain ⟨k', -, h⟩ := gsDown_eq_some h
    rcases gsOr_eq_some h with h | h
    · exact gsTransLoop_good (hS k') _ d h
    rcases gsOr_eq_some h with h | h
    · exact gsMap1_good (hS k') (fun x c => by simp [check, c]) (fun _ => rfl) h
    · exact gsConvEqLoop_good (hS k') _ d h
  | sortEq Γ A B =>
    simp only [gsStep, gsSortEqStep] at h
    rcases gsOr_eq_some h with h | h
    · simp only [gsSortRefl] at h
      by_cases e : A = B
      · rw [ite_eq_left e] at h
        exact gsMap1_good (hS k) (fun x c => by subst e; simp [check, c]) (fun _ => rfl) h
      · rw [ite_eq_right e] at h; cases h
    rcases gsOr_eq_some h with h | h
    · exact gsSortAxLoop_good (hS k) 0 P (fun i D h => by simpa using h) d h
    rcases gsOr_eq_some h with h | h
    · obtain ⟨s, σ⟩ := A
      obtain ⟨s', τ⟩ := B
      simp only [gsSortCong] at h
      by_cases e : s = s'
      · rw [ite_eq_left e] at h
        cases hs : P[s]? with
        | none => simp [hs] at h
        | some D =>
          cases D with
          | sort Δ =>
            simp only [hs] at h
            exact gsMap1_good (hS k) (fun x c => by subst e; simp [check, hs, c]) (fun _ => rfl) h
          | op _ _ => simp [hs] at h
          | ax _ _ _ _ => simp [hs] at h
          | sortAx _ _ _ => simp [hs] at h
      · rw [ite_eq_right e] at h; cases h
    obtain ⟨k', -, h⟩ := gsDown_eq_some h
    rcases gsOr_eq_some h with h | h
    · exact gsSortTransLoop_good (hS k') _ d h
    · exact gsMap1_good (hS k') (fun x c => by simp [check, c]) (fun _ => rfl) h
  | args Γ σ ts Δ =>
    cases ts with
    | nil =>
      cases Δ with
      | nil =>
        simp only [gsStep, gsArgsStep] at h
        exact gsMap1_good (hS k) (fun x c => by simp [check, c]) (fun _ => rfl) h
      | cons _ _ => simp [gsStep, gsArgsStep] at h
    | cons t ts =>
      cases Δ with
      | nil => simp [gsStep, gsArgsStep] at h
      | cons A Δ =>
        simp only [gsStep, gsArgsStep] at h
        exact gsBoth_good (hS k) (fun x y c1 c2 => by simp [check, c1, c2]) (fun _ _ => rfl) h
  | argsEq Γ σ ss ts Δ =>
    cases ss with
    | nil =>
      cases ts with
      | nil =>
        cases Δ with
        | nil =>
          simp only [gsStep, gsArgsEqStep] at h
          exact gsMap1_good (hS k) (fun x c => by simp [check, c]) (fun _ => rfl) h
        | cons _ _ => simp [gsStep, gsArgsEqStep] at h
      | cons _ _ => simp [gsStep, gsArgsEqStep] at h
    | cons s ss =>
      cases ts with
      | nil => simp [gsStep, gsArgsEqStep] at h
      | cons t ts =>
        cases Δ with
        | nil => simp [gsStep, gsArgsEqStep] at h
        | cons A Δ =>
          simp only [gsStep, gsArgsEqStep] at h
          exact gsBoth_good (hS k) (fun x y c1 c2 => by simp [check, c1, c2]) (fun _ _ => rfl) h

end Sound2

/-- **The raw search is sound, and stays within its fuel**: every answer at
fuel `n` is accepted by `check` and has height at most `n`. -/
theorem gsFind_good (P : Pres) (pool : List Tm) :
    ∀ (n k : Nat) (J : Judgement) (d : Deriv), gsFind P pool n k J = some d → GsGood P n J d
  | 0, _, _, _, h => by simp [gsFind] at h
  | n + 1, k, J, d, h => gsStep_good (gsFind_good P pool n) k J d h

theorem gsFind_sound {P : Pres} {pool : List Tm} {n k : Nat} {J : Judgement} {d : Deriv}
    (h : gsFind P pool n k J = some d) : check P J d = true := (gsFind_good P pool n k J d h).1

/-- **The search builds derivations no taller than its fuel.** -/
theorem gsFind_height {P : Pres} {pool : List Tm} {n k : Nat} {J : Judgement} {d : Deriv}
    (h : gsFind P pool n k J = some d) : gcHeight d ≤ n := (gsFind_good P pool n k J d h).2

/-- The final check never rejects: the checked search is the raw search. -/
theorem gsSearchWith_eq (P : Pres) (pool : List Tm) (J : Judgement) (n k : Nat) :
    gsSearchWith P pool J n k = gsFind P pool n k J := by
  unfold gsSearchWith
  split
  · next d hf => rw [ite_eq_left (gsFind_sound hf), hf]
  · next hf => rw [hf]

/-! ## Completeness relative to the pool -/

/-- **The data a derivation records lies in the pool**: the sorts of
conversions and sort transitivities, the middle terms of transitivities, and
the entries of the substitutions of axiom instances. -/
def gsOK (pool : List Tm) : Deriv → Prop
  | .teleNil => True
  | .teleCons a b => gsOK pool a ∧ gsOK pool b
  | .sortSym d => gsOK pool d
  | .var d => gsOK pool d
  | .op d => gsOK pool d
  | .conv A a b => gsSrtTm A ∈ pool ∧ gsOK pool a ∧ gsOK pool b
  | .refl d => gsOK pool d
  | .symm d => gsOK pool d
  | .trans u a b => u ∈ pool ∧ gsOK pool a ∧ gsOK pool b
  | .convEq A a b => gsSrtTm A ∈ pool ∧ gsOK pool a ∧ gsOK pool b
  | .opCong d => gsOK pool d
  | .ax _ σ d => (∀ x ∈ σ, x ∈ pool) ∧ gsOK pool d
  | .sortRefl d => gsOK pool d
  | .sortSymm d => gsOK pool d
  | .sortTrans B a b => gsSrtTm B ∈ pool ∧ gsOK pool a ∧ gsOK pool b
  | .sortCong d => gsOK pool d
  | .sortAx _ σ d => (∀ x ∈ σ, x ∈ pool) ∧ gsOK pool d
  | .argsNil d => gsOK pool d
  | .argsCons a b => gsOK pool a ∧ gsOK pool b
  | .argsEqNil d => gsOK pool d
  | .argsEqCons a b => gsOK pool a ∧ gsOK pool b

theorem gsSorts_mem : ∀ {pool : List Tm} {A : Srt}, gsSrtTm A ∈ pool → A ∈ gsSorts pool
  | [], _, h => by simp at h
  | p :: ps, A, h => by
    rcases List.mem_cons.1 h with h' | h'
    · subst h'; simp [gsSrtTm, gsSorts]
    · cases p with
      | var _ => simp only [gsSorts]; exact gsSorts_mem h'
      | op s a => simp only [gsSorts]; exact List.mem_cons_of_mem _ (gsSorts_mem h')

theorem gsConsAll_mem (p : Tm) : ∀ {T : List (List Tm)} {σ : List Tm}, σ ∈ T → (p :: σ) ∈ gsConsAll p T
  | [], _, h => by simp at h
  | τ :: T, σ, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h; simp [gsConsAll]
    · simp only [gsConsAll]; exact List.mem_cons_of_mem _ (gsConsAll_mem p h)

theorem gsProd_mem : ∀ {ps : List Tm} {T : List (List Tm)} {p : Tm} {σ : List Tm},
    p ∈ ps → σ ∈ T → (p :: σ) ∈ gsProd ps T
  | [], _, _, _, h, _ => by simp at h
  | q :: ps, T, p, σ, hp, hσ => by
    simp only [gsProd, List.mem_append]
    rcases List.mem_cons.1 hp with h | h
    · subst h; exact Or.inl (gsConsAll_mem _ hσ)
    · exact Or.inr (gsProd_mem h hσ)

theorem gsTuples_mem (pool : List Tm) : ∀ {Δ : Ctx} {σ : List Tm}, σ.length = Δ.length →
    (∀ x ∈ σ, x ∈ pool) → σ ∈ gsTuples pool Δ
  | [], [], _, _ => by simp [gsTuples]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | _ :: Δ, x :: σ, h, hx => by
    simp only [gsTuples]
    exact gsProd_mem (hx x (by simp)) (gsTuples_mem pool (by simpa using h)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)))

/-- An accepted argument list is as long as its telescope. -/
theorem gsArgs_len {P : Pres} : ∀ (d : Deriv) {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx},
    check P (.args Γ σ ts Δ) d = true → ts.length = Δ.length := by
  intro d
  induction d with
  | argsNil _ _ =>
    intro Γ σ ts Δ h
    cases ts <;> cases Δ <;> simp [check] at h ⊢
  | argsCons _ _ _ ih =>
    intro Γ σ ts Δ h
    cases ts <;> cases Δ <;> simp only [check, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at h
    simp [ih h.2]
  | _ => intro Γ σ ts Δ h; simp [check] at h

section Complete
variable {P : Pres} {pool : List Tm} {S : Judgement → Option Deriv}

theorem gsSigLoop_isSome {Γ Δ : Ctx} {pats tgts : List Tm} {mk : List Tm → Deriv → Deriv}
    {σ : List Tm} (hv : Tm.substL σ pats = tgts) (hs : (S (.args Γ σ σ Δ)).isSome) :
    ∀ {σs : List (List Tm)}, σ ∈ σs → (gsSigLoop S Γ Δ pats tgts mk σs).isSome
  | [], h => by simp at h
  | τ :: σs, h => by
    simp only [gsSigLoop]
    rcases List.mem_cons.1 h with h | h
    · subst h
      rw [ite_eq_left hv]
      exact gsOr_isSome_l _ (gsMap_isSome _ hs)
    · by_cases e : Tm.substL τ pats = tgts
      · rw [ite_eq_left e]; exact gsOr_isSome_r _ (gsSigLoop_isSome hv hs h)
      · rw [ite_eq_right e]; exact gsSigLoop_isSome hv hs h

theorem gsAxLoop_isSome {Γ : Ctx} {t u : Tm} {A : Srt} {Δ : Ctx} {l r : Tm} {B : Srt}
    {σ : List Tm} (hv : Tm.substL σ [l, r, gsSrtTm B] = [t, u, gsSrtTm A])
    (hσ : σ ∈ gsCands pool Δ [l, r, gsSrtTm B] [t, u, gsSrtTm A])
    (hs : (S (.args Γ σ σ Δ)).isSome) :
    ∀ (j i : Nat) (Ps : Pres), Ps[i]? = some (.ax Δ l r B) → (gsAxLoop pool S Γ t u A j Ps).isSome
  | _, _, [], h => by simp at h
  | j, 0, D :: Ps, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [gsAxLoop]
    exact gsOr_isSome_l _ (gsSigLoop_isSome hv hs hσ)
  | j, i + 1, D :: Ps, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := gsAxLoop_isSome hv hσ hs (j + 1) i Ps h
    cases D with
    | ax _ _ _ _ => simp only [gsAxLoop]; exact gsOr_isSome_r _ ih
    | sort _ => simp only [gsAxLoop]; exact ih
    | op _ _ => simp only [gsAxLoop]; exact ih
    | sortAx _ _ _ => simp only [gsAxLoop]; exact ih

theorem gsSortAxLoop_isSome {Γ : Ctx} {A B : Srt} {Δ : Ctx} {A0 B0 : Srt}
    {σ : List Tm} (hv : Tm.substL σ [gsSrtTm A0, gsSrtTm B0] = [gsSrtTm A, gsSrtTm B])
    (hσ : σ ∈ gsCands pool Δ [gsSrtTm A0, gsSrtTm B0] [gsSrtTm A, gsSrtTm B])
    (hs : (S (.args Γ σ σ Δ)).isSome) :
    ∀ (j i : Nat) (Ps : Pres), Ps[i]? = some (.sortAx Δ A0 B0) →
      (gsSortAxLoop pool S Γ A B j Ps).isSome
  | _, _, [], h => by simp at h
  | j, 0, D :: Ps, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [gsSortAxLoop]
    exact gsOr_isSome_l _ (gsSigLoop_isSome hv hs hσ)
  | j, i + 1, D :: Ps, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := gsSortAxLoop_isSome hv hσ hs (j + 1) i Ps h
    cases D with
    | sortAx _ _ _ => simp only [gsSortAxLoop]; exact gsOr_isSome_r _ ih
    | sort _ => simp only [gsSortAxLoop]; exact ih
    | op _ _ => simp only [gsSortAxLoop]; exact ih
    | ax _ _ _ _ => simp only [gsSortAxLoop]; exact ih

theorem gsConvLoop_isSome {Γ : Ctx} {t : Tm} {A A' : Srt} (hne : A' ≠ A)
    (h1 : (S (.tm Γ t A')).isSome) (h2 : (S (.sortEq Γ A' A)).isSome) :
    ∀ {As : List Srt}, A' ∈ As → (gsConvLoop S Γ t A As).isSome
  | [], h => by simp at h
  | C :: As, h => by
    simp only [gsConvLoop]
    rcases List.mem_cons.1 h with h | h
    · subst h
      rw [ite_eq_right hne]
      exact gsOr_isSome_l _ (gsBoth_isSome _ h1 h2)
    · by_cases e : C = A
      · rw [ite_eq_left e]; exact gsConvLoop_isSome hne h1 h2 h
      · rw [ite_eq_right e]; exact gsOr_isSome_r _ (gsConvLoop_isSome hne h1 h2 h)

theorem gsConvEqLoop_isSome {Γ : Ctx} {t u : Tm} {A A' : Srt} (hne : A' ≠ A)
    (h1 : (S (.tmEq Γ t u A')).isSome) (h2 : (S (.sortEq Γ A' A)).isSome) :
    ∀ {As : List Srt}, A' ∈ As → (gsConvEqLoop S Γ t u A As).isSome
  | [], h => by simp at h
  | C :: As, h => by
    simp only [gsConvEqLoop]
    rcases List.mem_cons.1 h with h | h
    · subst h
      rw [ite_eq_right hne]
      exact gsOr_isSome_l _ (gsBoth_isSome _ h1 h2)
    · by_cases e : C = A
      · rw [ite_eq_left e]; exact gsConvEqLoop_isSome hne h1 h2 h
      · rw [ite_eq_right e]; exact gsOr_isSome_r _ (gsConvEqLoop_isSome hne h1 h2 h)

theorem gsTransLoop_isSome {Γ : Ctx} {t v w : Tm} {A : Srt} (n1 : w ≠ t) (n2 : w ≠ v)
    (h1 : (S (.tmEq Γ t w A)).isSome) (h2 : (S (.tmEq Γ w v A)).isSome) :
    ∀ {ws : List Tm}, w ∈ ws → (gsTransLoop S Γ t v A ws).isSome
  | [], h => by simp at h
  | x :: ws, h => by
    simp only [gsTransLoop]
    rcases List.mem_cons.1 h with h | h
    · subst h
      rw [ite_eq_right n1, ite_eq_right n2]
      exact gsOr_isSome_l _ (gsBoth_isSome _ h1 h2)
    · by_cases e1 : x = t
      · rw [ite_eq_left e1]; exact gsTransLoop_isSome n1 n2 h1 h2 h
      · rw [ite_eq_right e1]
        by_cases e2 : x = v
        · rw [ite_eq_left e2]; exact gsTransLoop_isSome n1 n2 h1 h2 h
        · rw [ite_eq_right e2]; exact gsOr_isSome_r _ (gsTransLoop_isSome n1 n2 h1 h2 h)

theorem gsSortTransLoop_isSome {Γ : Ctx} {A B C : Srt} (n1 : C ≠ A) (n2 : C ≠ B)
    (h1 : (S (.sortEq Γ A C)).isSome) (h2 : (S (.sortEq Γ C B)).isSome) :
    ∀ {Cs : List Srt}, C ∈ Cs → (gsSortTransLoop S Γ A B Cs).isSome
  | [], h => by simp at h
  | x :: Cs, h => by
    simp only [gsSortTransLoop]
    rcases List.mem_cons.1 h with h | h
    · subst h
      rw [ite_eq_right n1, ite_eq_right n2]
      exact gsOr_isSome_l _ (gsBoth_isSome _ h1 h2)
    · by_cases e1 : x = A
      · rw [ite_eq_left e1]; exact gsSortTransLoop_isSome n1 n2 h1 h2 h
      · rw [ite_eq_right e1]
        by_cases e2 : x = B
        · rw [ite_eq_left e2]; exact gsSortTransLoop_isSome n1 n2 h1 h2 h
        · rw [ite_eq_right e2]; exact gsOr_isSome_r _ (gsSortTransLoop_isSome n1 n2 h1 h2 h)

end Complete

theorem gsH_max_l {a b k : Nat} (h : max a b + 1 ≤ k) : a + 1 ≤ k :=
  Nat.le_trans (Nat.succ_le_succ (Nat.le_max_left a b)) h

theorem gsH_max_r {a b k : Nat} (h : max a b + 1 ≤ k) : b + 1 ≤ k :=
  Nat.le_trans (Nat.succ_le_succ (Nat.le_max_right a b)) h

theorem gsK_pos {a k : Nat} (h : a + 1 ≤ k) : ∃ k', k = k' + 1 ∧ a ≤ k' :=
  ⟨k - 1, by omega, by omega⟩

theorem gsM2 {a b n : Nat} (h : max a b ≤ n) : a ≤ n ∧ b ≤ n :=
  ⟨Nat.le_trans (Nat.le_max_left _ _) h, Nat.le_trans (Nat.le_max_right _ _) h⟩

theorem gsM3 {a b c n : Nat} (h : max a (max b c) ≤ n) : a ≤ n ∧ b ≤ n ∧ c ≤ n :=
  ⟨Nat.le_trans (Nat.le_max_left _ _) h,
   Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) h,
   Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) h⟩

/-- **The equational height** of a derivation: the largest number of
equational rules (`conv`, `symm`, `trans`, `convEq`, `sortSymm`,
`sortTrans`) on a branch. -/
def gsEqH : Deriv → Nat
  | .teleNil => 0
  | .teleCons a b => max (gsEqH a) (gsEqH b)
  | .sortSym d => gsEqH d
  | .var d => gsEqH d
  | .op d => gsEqH d
  | .conv _ a b => max (gsEqH a) (gsEqH b) + 1
  | .refl d => gsEqH d
  | .symm d => gsEqH d + 1
  | .trans _ a b => max (gsEqH a) (gsEqH b) + 1
  | .convEq _ a b => max (gsEqH a) (gsEqH b) + 1
  | .opCong d => gsEqH d
  | .ax _ _ d => gsEqH d
  | .sortRefl d => gsEqH d
  | .sortSymm d => gsEqH d + 1
  | .sortTrans _ a b => max (gsEqH a) (gsEqH b) + 1
  | .sortCong d => gsEqH d
  | .sortAx _ _ d => gsEqH d
  | .argsNil d => gsEqH d
  | .argsCons a b => max (gsEqH a) (gsEqH b)
  | .argsEqNil d => gsEqH d
  | .argsEqCons a b => max (gsEqH a) (gsEqH b)

theorem gsEqH_le : ∀ d : Deriv, gsEqH d ≤ gcHeight d := by
  intro d
  induction d <;> simp only [gsEqH, gcHeight] <;> omega

/-- **Completeness relative to the pool.** If `check` accepts `d`, the fuel
covers its height, the equational budget covers its equational height, and
its data lies in the pool, the search finds a derivation (perhaps another
one). -/
theorem gsFind_complete {P : Pres} {pool : List Tm} :
    ∀ (d : Deriv) (J : Judgement) (n k : Nat), check P J d = true → gcHeight d ≤ n →
      gsEqH d ≤ k → gsOK pool d → (gsFind P pool n k J).isSome := by
  intro d
  induction d with
  | teleNil =>
    intro J n k hc hn _ _
    obtain ⟨n', rfl, -⟩ := gsK_pos (a := 0) hn
    cases J with
    | tele Γ Δ =>
      cases Δ with
      | nil => rfl
      | cons _ _ => simp [check] at hc
    | _ => simp [check] at hc
  | teleCons a b iha ihb =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    have hk' := gsM2 hk
    cases J with
    | tele Γ Δ =>
      cases Δ with
      | nil => simp [check] at hc
      | cons A Δ =>
        simp only [check, Bool.and_eq_true] at hc
        simp only [gsFind, gsStep, gsTeleStep]
        exact gsBoth_isSome _ (iha _ _ _ hc.1 (Nat.le_trans (Nat.le_max_left _ _) hn') hk'.1 hok.1)
          (ihb _ _ _ hc.2 (Nat.le_trans (Nat.le_max_right _ _) hn') hk'.2 hok.2)
    | _ => simp [check] at hc
  | sortSym a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | sort Γ A =>
      obtain ⟨s, σ⟩ := A
      simp only [check] at hc
      cases hs : P[s]? with
      | none => simp [hs] at hc
      | some D =>
        cases D with
        | sort Δ =>
          simp only [hs] at hc
          simp only [gsFind, gsStep, gsSortStep, hs]
          exact gsMap_isSome _ (ih _ _ _ hc hn' hk hok)
        | _ => simp [hs] at hc
    | _ => simp [check] at hc
  | var a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | tm Γ t A =>
      cases t with
      | var i =>
        simp only [check, Bool.and_eq_true] at hc
        cases hi : Γ[i]? with
        | none => simp [hi] at hc
        | some B =>
          simp only [hi, Srt.beq_eq] at hc
          simp only [gsFind, gsStep, gsTmStep]
          apply gsOr_isSome_l
          simp only [gsTmSyn, hi, ite_eq_left hc.1]
          exact gsMap_isSome _ (ih _ _ _ hc.2 hn' hk hok)
      | op _ _ => simp [check] at hc
    | _ => simp [check] at hc
  | op a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | tm Γ t A =>
      cases t with
      | op f σ =>
        simp only [check] at hc
        cases hf : P[f]? with
        | none => simp [hf] at hc
        | some D =>
          cases D with
          | op Δ B =>
            simp only [hf, Bool.and_eq_true, Srt.beq_eq] at hc
            simp only [gsFind, gsStep, gsTmStep]
            apply gsOr_isSome_l
            simp only [gsTmSyn, hf, ite_eq_left hc.1]
            exact gsMap_isSome _ (ih _ _ _ hc.2 hn' hk hok)
          | _ => simp [hf] at hc
      | var _ => simp [check] at hc
    | _ => simp [check] at hc
  | conv A' a b iha ihb =>
    intro J n k hc hn hk hok
    cases J with
    | tm Γ t A =>
      simp only [check, Bool.and_eq_true] at hc
      by_cases e : A' = A
      · subst e
        exact iha _ _ _ hc.1 (Nat.le_trans (Nat.le_succ _) (gsH_max_l hn))
          (Nat.le_trans (Nat.le_succ _) (gsH_max_l hk)) hok.2.1
      · obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
        obtain ⟨k', rfl, hk'⟩ := gsK_pos hk
        simp only [gsFind, gsStep, gsTmStep, gsDown]
        apply gsOr_isSome_r
        exact gsConvLoop_isSome e
          (iha _ _ _ hc.1 (Nat.le_trans (Nat.le_max_left _ _) hn')
            (Nat.le_trans (Nat.le_max_left _ _) hk') hok.2.1)
          (ihb _ _ _ hc.2 (Nat.le_trans (Nat.le_max_right _ _) hn')
            (Nat.le_trans (Nat.le_max_right _ _) hk') hok.2.2)
          (List.mem_append_right _ (gsSorts_mem hok.1))
    | _ => simp [check] at hc
  | refl a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | tmEq Γ t u A =>
      simp only [check, Bool.and_eq_true, Tm.beq_eq] at hc
      obtain ⟨rfl, hc⟩ := hc
      simp only [gsFind, gsStep, gsTmEqStep]
      apply gsOr_isSome_l
      simp only [gsRefl]
      exact gsMap_isSome _ (ih _ _ _ hc hn' hk hok)
    | _ => simp [check] at hc
  | symm a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    obtain ⟨k', rfl, hk'⟩ := gsK_pos hk
    cases J with
    | tmEq Γ t u A =>
      simp only [check] at hc
      simp only [gsFind, gsStep, gsTmEqStep, gsDown]
      exact gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_r _
        (gsOr_isSome_l _ (gsMap_isSome _ (ih _ _ _ hc hn' hk' hok))))))
    | _ => simp [check] at hc
  | trans w a b iha ihb =>
    intro J n k hc hn hk hok
    cases J with
    | tmEq Γ t v A =>
      simp only [check, Bool.and_eq_true] at hc
      by_cases e1 : w = t
      · subst e1
        exact ihb _ _ _ hc.2 (Nat.le_trans (Nat.le_succ _) (gsH_max_r hn))
          (Nat.le_trans (Nat.le_succ _) (gsH_max_r hk)) hok.2.2
      by_cases e2 : w = v
      · subst e2
        exact iha _ _ _ hc.1 (Nat.le_trans (Nat.le_succ _) (gsH_max_l hn))
          (Nat.le_trans (Nat.le_succ _) (gsH_max_l hk)) hok.2.1
      obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
      obtain ⟨k', rfl, hk'⟩ := gsK_pos hk
      simp only [gsFind, gsStep, gsTmEqStep, gsDown]
      refine gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_l _ ?_)))
      exact gsTransLoop_isSome e1 e2
        (iha _ _ _ hc.1 (Nat.le_trans (Nat.le_max_left _ _) hn')
          (Nat.le_trans (Nat.le_max_left _ _) hk') hok.2.1)
        (ihb _ _ _ hc.2 (Nat.le_trans (Nat.le_max_right _ _) hn')
          (Nat.le_trans (Nat.le_max_right _ _) hk') hok.2.2)
        (List.mem_append_right _ hok.1)
    | _ => simp [check] at hc
  | convEq A' a b iha ihb =>
    intro J n k hc hn hk hok
    cases J with
    | tmEq Γ t u A =>
      simp only [check, Bool.and_eq_true] at hc
      by_cases e : A' = A
      · subst e
        exact iha _ _ _ hc.1 (Nat.le_trans (Nat.le_succ _) (gsH_max_l hn))
          (Nat.le_trans (Nat.le_succ _) (gsH_max_l hk)) hok.2.1
      · obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
        obtain ⟨k', rfl, hk'⟩ := gsK_pos hk
        simp only [gsFind, gsStep, gsTmEqStep, gsDown]
        refine gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_r _
          (gsOr_isSome_r _ ?_))))
        exact gsConvEqLoop_isSome e
          (iha _ _ _ hc.1 (Nat.le_trans (Nat.le_max_left _ _) hn')
            (Nat.le_trans (Nat.le_max_left _ _) hk') hok.2.1)
          (ihb _ _ _ hc.2 (Nat.le_trans (Nat.le_max_right _ _) hn')
            (Nat.le_trans (Nat.le_max_right _ _) hk') hok.2.2)
          (List.mem_append_right _ (gsSorts_mem hok.1))
    | _ => simp [check] at hc
  | opCong a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | tmEq Γ t u A =>
      cases t with
      | var _ => simp [check] at hc
      | op f σ =>
        cases u with
        | var _ => simp [check] at hc
        | op g τ =>
          simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, hc⟩ := hc
          cases hf : P[f]? with
          | none => simp [hf] at hc
          | some D =>
            cases D with
            | op Δ B =>
              simp only [hf, Bool.and_eq_true, Srt.beq_eq] at hc
              simp only [gsFind, gsStep, gsTmEqStep]
              refine gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_l _ ?_))
              simp only [gsOpCong, hf, ite_eq_left hc.1]
              exact gsMap_isSome _ (ih _ _ _ hc.2 hn' hk hok)
            | _ => simp [hf] at hc
    | _ => simp [check] at hc
  | ax j σ a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | tmEq Γ t u A =>
      simp only [check] at hc
      cases hj : P[j]? with
      | none => simp [hj] at hc
      | some D =>
        cases D with
        | ax Δ l r B =>
          simp only [hj, Bool.and_eq_true, Tm.beq_eq, Srt.beq_eq] at hc
          obtain ⟨⟨⟨e1, e2⟩, e3⟩, hc⟩ := hc
          have hv : Tm.substL σ [l, r, gsSrtTm B] = [t, u, gsSrtTm A] := by
            simp only [Tm.substL, gsSrtTm_subst, e1, e2, e3]
          have hσ : σ ∈ gsCands pool Δ [l, r, gsSrtTm B] [t, u, gsSrtTm A] :=
            List.mem_append_right _ (gsTuples_mem pool (gsArgs_len a hc) hok.1)
          simp only [gsFind, gsStep, gsTmEqStep]
          refine gsOr_isSome_r _ (gsOr_isSome_l _ ?_)
          exact gsAxLoop_isSome hv hσ (ih _ _ _ hc hn' hk hok.2) 0 j P hj
        | _ => simp [hj] at hc
    | _ => simp [check] at hc
  | sortRefl a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | sortEq Γ A B =>
      simp only [check, Bool.and_eq_true, Srt.beq_eq] at hc
      obtain ⟨rfl, hc⟩ := hc
      simp only [gsFind, gsStep, gsSortEqStep]
      apply gsOr_isSome_l
      simp only [gsSortRefl]
      exact gsMap_isSome _ (ih _ _ _ hc hn' hk hok)
    | _ => simp [check] at hc
  | sortSymm a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    obtain ⟨k', rfl, hk'⟩ := gsK_pos hk
    cases J with
    | sortEq Γ A B =>
      simp only [check] at hc
      simp only [gsFind, gsStep, gsSortEqStep, gsDown]
      exact gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_r _
        (gsMap_isSome _ (ih _ _ _ hc hn' hk' hok)))))
    | _ => simp [check] at hc
  | sortTrans C a b iha ihb =>
    intro J n k hc hn hk hok
    cases J with
    | sortEq Γ A B =>
      simp only [check, Bool.and_eq_true] at hc
      by_cases e1 : C = A
      · subst e1
        exact ihb _ _ _ hc.2 (Nat.le_trans (Nat.le_succ _) (gsH_max_r hn))
          (Nat.le_trans (Nat.le_succ _) (gsH_max_r hk)) hok.2.2
      by_cases e2 : C = B
      · subst e2
        exact iha _ _ _ hc.1 (Nat.le_trans (Nat.le_succ _) (gsH_max_l hn))
          (Nat.le_trans (Nat.le_succ _) (gsH_max_l hk)) hok.2.1
      obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
      obtain ⟨k', rfl, hk'⟩ := gsK_pos hk
      simp only [gsFind, gsStep, gsSortEqStep, gsDown]
      refine gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_l _ ?_)))
      exact gsSortTransLoop_isSome e1 e2
        (iha _ _ _ hc.1 (Nat.le_trans (Nat.le_max_left _ _) hn')
          (Nat.le_trans (Nat.le_max_left _ _) hk') hok.2.1)
        (ihb _ _ _ hc.2 (Nat.le_trans (Nat.le_max_right _ _) hn')
          (Nat.le_trans (Nat.le_max_right _ _) hk') hok.2.2)
        (gsSorts_mem hok.1)
    | _ => simp [check] at hc
  | sortCong a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | sortEq Γ A B =>
      obtain ⟨s, σ⟩ := A
      obtain ⟨s', τ⟩ := B
      simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hc⟩ := hc
      cases hs : P[s]? with
      | none => simp [hs] at hc
      | some D =>
        cases D with
        | sort Δ =>
          simp only [hs] at hc
          simp only [gsFind, gsStep, gsSortEqStep]
          refine gsOr_isSome_r _ (gsOr_isSome_r _ (gsOr_isSome_l _ ?_))
          simp only [gsSortCong, hs]
          exact gsMap_isSome _ (ih _ _ _ hc hn' hk hok)
        | _ => simp [hs] at hc
    | _ => simp [check] at hc
  | sortAx j σ a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | sortEq Γ A B =>
      simp only [check] at hc
      cases hj : P[j]? with
      | none => simp [hj] at hc
      | some D =>
        cases D with
        | sortAx Δ A0 B0 =>
          simp only [hj, Bool.and_eq_true, Srt.beq_eq] at hc
          obtain ⟨⟨e1, e2⟩, hc⟩ := hc
          have hv : Tm.substL σ [gsSrtTm A0, gsSrtTm B0] = [gsSrtTm A, gsSrtTm B] := by
            simp only [Tm.substL, gsSrtTm_subst, e1, e2]
          have hσ : σ ∈ gsCands pool Δ [gsSrtTm A0, gsSrtTm B0] [gsSrtTm A, gsSrtTm B] :=
            List.mem_append_right _ (gsTuples_mem pool (gsArgs_len a hc) hok.1)
          simp only [gsFind, gsStep, gsSortEqStep]
          refine gsOr_isSome_r _ (gsOr_isSome_l _ ?_)
          exact gsSortAxLoop_isSome hv hσ (ih _ _ _ hc hn' hk hok.2) 0 j P hj
        | _ => simp [hj] at hc
    | _ => simp [check] at hc
  | argsNil a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | args Γ σ ts Δ =>
      cases ts with
      | nil =>
        cases Δ with
        | nil =>
          simp only [check] at hc
          simp only [gsFind, gsStep, gsArgsStep]
          exact gsMap_isSome _ (ih _ _ _ hc hn' hk hok)
        | cons _ _ => simp [check] at hc
      | cons _ _ => cases Δ <;> simp [check] at hc
    | _ => simp [check] at hc
  | argsCons a b iha ihb =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    have hk' := gsM2 hk
    cases J with
    | args Γ σ ts Δ =>
      cases ts with
      | nil => cases Δ <;> simp [check] at hc
      | cons t ts =>
        cases Δ with
        | nil => simp [check] at hc
        | cons A Δ =>
          simp only [check, Bool.and_eq_true] at hc
          simp only [gsFind, gsStep, gsArgsStep]
          exact gsBoth_isSome _
            (iha _ _ _ hc.1 (Nat.le_trans (Nat.le_max_left _ _) hn') hk'.1 hok.1)
            (ihb _ _ _ hc.2 (Nat.le_trans (Nat.le_max_right _ _) hn') hk'.2 hok.2)
    | _ => simp [check] at hc
  | argsEqNil a ih =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    cases J with
    | argsEq Γ σ ss ts Δ =>
      cases ss with
      | nil =>
        cases ts with
        | nil =>
          cases Δ with
          | nil =>
            simp only [check] at hc
            simp only [gsFind, gsStep, gsArgsEqStep]
            exact gsMap_isSome _ (ih _ _ _ hc hn' hk hok)
          | cons _ _ => simp [check] at hc
        | cons _ _ => cases Δ <;> simp [check] at hc
      | cons _ _ => cases ts <;> cases Δ <;> simp [check] at hc
    | _ => simp [check] at hc
  | argsEqCons a b iha ihb =>
    intro J n k hc hn hk hok
    obtain ⟨n', rfl, hn'⟩ := gsK_pos hn
    have hk' := gsM2 hk
    cases J with
    | argsEq Γ σ ss ts Δ =>
      cases ss with
      | nil => cases ts <;> cases Δ <;> simp [check] at hc
      | cons s ss =>
        cases ts with
        | nil => cases Δ <;> simp [check] at hc
        | cons t ts =>
          cases Δ with
          | nil => simp [check] at hc
          | cons A Δ =>
            simp only [check, Bool.and_eq_true] at hc
            simp only [gsFind, gsStep, gsArgsEqStep]
            exact gsBoth_isSome _
              (iha _ _ _ hc.1 (Nat.le_trans (Nat.le_max_left _ _) hn') hk'.1 hok.1)
              (ihb _ _ _ hc.2 (Nat.le_trans (Nat.le_max_right _ _) hn') hk'.2 hok.2)
    | _ => simp [check] at hc

/-! ## A pool of all terms up to a size: completeness in the limit -/

mutual
/-- The size of a term: it bounds the variables, the symbols, the number of
arguments and the sizes of the arguments. -/
def gsSz : Tm → Nat
  | .var i => i + 1
  | .op f ts => max f (max ts.length (gsSzL ts)) + 1
/-- The largest size in a list of terms. -/
def gsSzL : List Tm → Nat
  | [] => 0
  | t :: ts => max (gsSz t) (gsSzL ts)
end

theorem gsSzL_mem : ∀ {ts : List Tm} {x : Tm}, x ∈ ts → gsSz x ≤ gsSzL ts
  | [], _, h => by simp at h
  | t :: ts, x, h => by
    simp only [gsSzL]
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (gsSzL_mem h) (Nat.le_max_right _ _)

/-- All lists over `L` of length at most `n`. -/
def gsLists {α : Type} (L : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: L.flatMap (fun x => (gsLists L n).map (x :: ·))

theorem gsLists_mem {α : Type} (L : List α) : ∀ (n : Nat) (l : List α), l.length ≤ n →
    (∀ x ∈ l, x ∈ L) → l ∈ gsLists L n
  | 0, [], _, _ => by simp [gsLists]
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, [], _, _ => by simp [gsLists]
  | n + 1, x :: l, h, hx => by
    simp only [gsLists, List.mem_cons, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨x, hx x (by simp), l, gsLists_mem L n l (by simpa using h)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)), rfl⟩

/-- **All terms of size at most `n`**: the pool of `gsSearch`. -/
def gsTerms : Nat → List Tm
  | 0 => []
  | n + 1 => (List.range (n + 1)).map Tm.var ++
      (List.range (n + 1)).flatMap (fun f => (gsLists (gsTerms n) n).map (Tm.op f))

theorem gsTerms_mem : ∀ (n : Nat) (t : Tm), gsSz t ≤ n → t ∈ gsTerms n
  | 0, .var i, h => by simp [gsSz] at h
  | 0, .op f ts, h => by simp [gsSz] at h
  | n + 1, .var i, h => by
    simp only [gsSz] at h
    simp only [gsTerms, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨i, by omega, rfl⟩
  | n + 1, .op f ts, h => by
    simp only [gsSz] at h
    have h1 : f ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ h)
    have h2 : max ts.length (gsSzL ts) ≤ n :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ h)
    have h3 : ts.length ≤ n := Nat.le_trans (Nat.le_max_left _ _) h2
    have h4 : gsSzL ts ≤ n := Nat.le_trans (Nat.le_max_right _ _) h2
    simp only [gsTerms, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    exact Or.inr ⟨f, by omega, ts, gsLists_mem _ n ts h3
      (fun x hx => gsTerms_mem n x (Nat.le_trans (gsSzL_mem hx) h4)), rfl⟩

/-- The largest size of the data a derivation records. -/
def gsDM : Deriv → Nat
  | .teleNil => 0
  | .teleCons a b => max (gsDM a) (gsDM b)
  | .sortSym d => gsDM d
  | .var d => gsDM d
  | .op d => gsDM d
  | .conv A a b => max (gsSz (gsSrtTm A)) (max (gsDM a) (gsDM b))
  | .refl d => gsDM d
  | .symm d => gsDM d
  | .trans u a b => max (gsSz u) (max (gsDM a) (gsDM b))
  | .convEq A a b => max (gsSz (gsSrtTm A)) (max (gsDM a) (gsDM b))
  | .opCong d => gsDM d
  | .ax _ σ d => max (gsSzL σ) (gsDM d)
  | .sortRefl d => gsDM d
  | .sortSymm d => gsDM d
  | .sortTrans B a b => max (gsSz (gsSrtTm B)) (max (gsDM a) (gsDM b))
  | .sortCong d => gsDM d
  | .sortAx _ σ d => max (gsSzL σ) (gsDM d)
  | .argsNil d => gsDM d
  | .argsCons a b => max (gsDM a) (gsDM b)
  | .argsEqNil d => gsDM d
  | .argsEqCons a b => max (gsDM a) (gsDM b)

/-- **The pool of all terms of size `n` covers every derivation whose data
has size at most `n`.** -/
theorem gsOK_terms (n : Nat) : ∀ d : Deriv, gsDM d ≤ n → gsOK (gsTerms n) d := by
  intro d
  induction d with
  | teleNil => intro _; trivial
  | teleCons a b iha ihb => intro h; have := gsM2 h; exact ⟨iha this.1, ihb this.2⟩
  | sortSym d ih => intro h; exact ih h
  | var d ih => intro h; exact ih h
  | op d ih => intro h; exact ih h
  | conv A a b iha ihb =>
    intro h; have := gsM3 h; exact ⟨gsTerms_mem n _ this.1, iha this.2.1, ihb this.2.2⟩
  | refl d ih => intro h; exact ih h
  | symm d ih => intro h; exact ih h
  | trans u a b iha ihb =>
    intro h; have := gsM3 h; exact ⟨gsTerms_mem n _ this.1, iha this.2.1, ihb this.2.2⟩
  | convEq A a b iha ihb =>
    intro h; have := gsM3 h; exact ⟨gsTerms_mem n _ this.1, iha this.2.1, ihb this.2.2⟩
  | opCong d ih => intro h; exact ih h
  | ax _ σ d ih =>
    intro h; have := gsM2 h
    exact ⟨fun x hx => gsTerms_mem n x (Nat.le_trans (gsSzL_mem hx) this.1), ih this.2⟩
  | sortRefl d ih => intro h; exact ih h
  | sortSymm d ih => intro h; exact ih h
  | sortTrans B a b iha ihb =>
    intro h; have := gsM3 h; exact ⟨gsTerms_mem n _ this.1, iha this.2.1, ihb this.2.2⟩
  | sortCong d ih => intro h; exact ih h
  | sortAx _ σ d ih =>
    intro h; have := gsM2 h
    exact ⟨fun x hx => gsTerms_mem n x (Nat.le_trans (gsSzL_mem hx) this.1), ih this.2⟩
  | argsNil d ih => intro h; exact ih h
  | argsCons a b iha ihb => intro h; have := gsM2 h; exact ⟨iha this.1, ihb this.2⟩
  | argsEqNil d ih => intro h; exact ih h
  | argsEqCons a b iha ihb => intro h; have := gsM2 h; exact ⟨iha this.1, ihb this.2⟩

/-- **The search with budget `k`**: fuel `k`, equational budget `k`, and the
pool of all terms of size at most `k`. -/
def gsSearch (P : Pres) (J : Judgement) (k : Nat) : Option Deriv :=
  gsSearchWith P (gsTerms k) J k k

theorem gsSearch_sound {P : Pres} {J : Judgement} {k : Nat} {d : Deriv}
    (h : gsSearch P J k = some d) : check P J d = true :=
  gsSearchWith_sound h

/-- **Completeness in the limit**: a derivable judgement is found at every
budget from some `k₀` on. -/
theorem gsSearch_complete {P : Pres} {J : Judgement} (h : Derivable P J) :
    ∃ k₀, ∀ k, k₀ ≤ k → (gsSearch P J k).isSome := by
  obtain ⟨d, hd⟩ := check_complete h
  refine ⟨max (gcHeight d) (max (gsEqH d) (gsDM d)), fun k hk => ?_⟩
  have h1 := gsM3 hk
  unfold gsSearch
  rw [gsSearchWith_eq]
  exact gsFind_complete d J k k hd h1.1 h1.2.1 (gsOK_terms k d h1.2.2)

/-- **Derivability is being found by the search at some budget.** -/
theorem derivable_iff_gsSearch {P : Pres} {J : Judgement} :
    Derivable P J ↔ ∃ k d, gsSearch P J k = some d := by
  constructor
  · intro h
    obtain ⟨k₀, hk⟩ := gsSearch_complete h
    have := hk k₀ (Nat.le_refl _)
    cases e : gsSearch P J k₀ with
    | none => rw [e] at this; simp at this
    | some d => exact ⟨k₀, d, e⟩
  · rintro ⟨k, d, h⟩
    exact check_sound d (gsSearch_sound h)

/-! ## No budget is complete -/

/-- The fuel `n` finds no telescope of length `n` or more, whatever the
presentation, the equational budget and the pool. -/
theorem gsFind_tele_none (P : Pres) (pool : List Tm) (n k : Nat) (Γ Δ : Ctx)
    (h : n ≤ Δ.length) : gsFind P pool n k (.tele Γ Δ) = none := by
  cases e : gsFind P pool n k (.tele Γ Δ) with
  | none => rfl
  | some d =>
    have h1 := gsFind_height e
    have h2 := gcTele_height d Γ Δ (gsFind_sound e)
    omega

/-- **No budget of the search is complete**: at fuel `n`, with any
equational budget and any pool, the search misses the context of `n` copies
of `M` in the theory of monoids, which is derivable. -/
theorem gsBudget_incomplete (n : Nat) :
    ∃ J, Derivable Mon.pres J ∧ ∀ pool k, gsSearchWith Mon.pres pool J n k = none :=
  ⟨.ctx (List.replicate n Mon.M), gcMonCtx n, fun pool k => by
    rw [gsSearchWith_eq]
    exact gsFind_tele_none _ _ _ _ _ _ (by simp)⟩

/-- In particular the generated pools do not help: `gsSearch` at budget `k`
misses the context of `k` copies of `M`. -/
theorem gsSearch_misses (k : Nat) :
    Derivable Mon.pres (.ctx (List.replicate k Mon.M)) ∧
      gsSearch Mon.pres (.ctx (List.replicate k Mon.M)) k = none :=
  ⟨gcMonCtx k, by
    unfold gsSearch
    rw [gsSearchWith_eq]
    exact gsFind_tele_none _ _ _ _ _ _ (by simp)⟩

/-! ## The kernel runs the search -/

/-- `x, y : M ⊢ (x e) y = x y : M` in monoids. -/
def gsUnitMidJ : Judgement :=
  .tmEq [Mon.M, Mon.M] (Mon.mul (Mon.mul (v 0) Mon.e) (v 1)) (Mon.mul (v 0) (v 1)) Mon.M

/-- `a b : Ob, f : Hom a b ⊢ id ∘ (id ∘ f) = f : Hom a b` in categories. -/
def gsIdIdJ : Judgement := .tmEq Cat.Γf Cat.lhs (v 2) (Cat.Hom (v 0) (v 1))

/-- `x, y, z : M ⊢ x (y z) = (x y) z : M`, associativity backwards. -/
def gsAssocJ : Judgement :=
  .tmEq [Mon.M, Mon.M, Mon.M] (Mon.mul (v 0) (Mon.mul (v 1) (v 2)))
    (Mon.mul (Mon.mul (v 0) (v 1)) (v 2)) Mon.M

/-- **The search finds `unitMid`** with an empty pool and no equational
budget (congruence, the right unit law, reflexivity), and the checker accepts
what it finds. Fuel 12 is not enough. -/
theorem gsUnitMid_found : (gsSearchWith Mon.pres [] gsUnitMidJ 13 0).isSome = true ∧
    gsSearchWith Mon.pres [] gsUnitMidJ 12 0 = none := by
  decide +kernel

/-- **The search finds `id ∘ (id ∘ f) = f`** with an empty pool and one unit of
equational budget: `trans` through the root rewrite `id ∘ f` of the left
side, then two instances of the unit law. -/
theorem gsIdId_found : (gsSearchWith Cat.pres [] gsIdIdJ 26 1).isSome = true ∧
    gsSearchWith Cat.pres [] gsIdIdJ 26 0 = none := by
  decide +kernel

/-- Associativity backwards: by `symm` of the axiom (no axiom matches the goal
as it stands). -/
theorem gsAssoc_found : (gsSearchWith Mon.pres [] gsAssocJ 19 1).isSome = true := by
  decide +kernel

theorem gsUnitMid_derivable : Derivable Mon.pres gsUnitMidJ := by
  cases e : gsSearchWith Mon.pres [] gsUnitMidJ 13 0 with
  | none => have := gsUnitMid_found.1; rw [e] at this; simp at this
  | some d => exact gsSearchWith_derivable e

end Gat
end TreeCalculus

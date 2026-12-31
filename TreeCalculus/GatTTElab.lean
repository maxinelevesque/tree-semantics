/-
# Generalized algebraic theories: an elaborator that finds conversions

The elaborator of `GatCore` (`tmD`, `synthTm`) infers sorts syntactically and
never converts, so every declaration or judgement whose typing needs a sort
equation has to be given a hand-written conversion (`CwF.d13`, `CwF.d19`).
For a dependent type theory presented as a GAT almost every substitution law
needs one. This module gives a second untrusted elaborator that finds the
conversions itself, by rewriting: a chosen list of axioms, each read in a
chosen direction, is used as a rewriting system, and two terms are equal when
they rewrite to the same term. Every step it takes is recorded as a node of a
derivation tree (an axiom instance, a congruence, a transitivity, a
conversion), so its output is checked by `check` like any other derivation,
and nothing here needs to be trusted: no lemma about the elaborator is proved
or needed.

**How it works.** All functions take a fuel argument and return `Option`.

* `ttSyn`, `ttChk`: infer the sort of a term, and check it against an expected
  sort, inserting a conversion (`Deriv.conv`) along an equation found by
  `ttEqSort` when the inferred and the expected sort differ;
* `ttEqSort`, `ttEqTm`: prove `Γ ⊢ A = B` (congruence on the arguments) and
  `Γ ⊢ s = t : T`: syntactic identity, then congruence, then one rewriting
  step at the head of either side, then rewriting both sides to normal form;
* `ttNf`: innermost rewriting to normal form, with a derivation of
  `Γ ⊢ t = nf t : T`;
* `ttStep`, `ttTryRule`, `ttMatch`: one rewriting step at the head of a term.
  Terms of a GAT carry their implicit arguments (contexts and types) as
  ordinary arguments, so a rewritten term's annotations may differ
  syntactically from what a rule's left side expects (`A[σ][p]` where the
  rule has `A[σ ∘ p]`). Matching is therefore loose at *annotation positions*
  (the first `nann f` arguments of symbol `f`): a mismatch there is
  allowed, and the term is then related to the rule's instance by a
  congruence whose premises `ttEqTm` proves. Repeated pattern variables are
  also matched loosely everywhere (a later occurrence is not compared with the
  first), and any discrepancy is again discharged by that congruence; the
  result is only ever used through `check`.

* `TtCfg`                         a presentation, the rewriting rules `(axiom, direction)`, the
                                  number of annotation arguments of each symbol
* `ttMatch`, `ttMatchL`           loose first-order matching of a rule's left side
* `ttSyn`, `ttChkArgs`, `ttChk`, `ttSynSort`, `ttEqSort`, `ttEqArgs`, `ttConvTo`, `ttCong`,
  `ttEqTm`, `ttReflArgs`, `ttNfArgs`, `ttNf`, `ttTryRule`, `ttStep`
                                  the elaborator, one mutual recursion on fuel
* **`ttCtx`, `ttSort`, `ttTm`, `ttEq`**   derivations of `ctx Γ`, `Γ ⊢ A`, `Γ ⊢ t : A`,
                                  `Γ ⊢ s = t : A` (the default tree when the search fails)
* **`ttAutoPres`**                derivations of the conditions of every declaration, to be
                                  checked by `checkPres`
* `ttChunk`, `ttChunk_split`, `checkPres_eq_ttChunk`   `checkPres` cut into ranges of
                                  declarations, so that kernel evaluation can be split

Not proved here. Anything about the elaborator: it is not shown to terminate
within its fuel, to succeed, or to produce correct trees; its output is used
only through `check` and `checkPres`, whose soundness is proved in `GatCore`.
The rewriting systems given to it are not shown to be confluent or
terminating.
-/
import TreeCalculus.GatCore

namespace TreeCalculus
namespace Gat

/-- Configuration of the elaborator: the presentation, the rewriting rules
(an axiom's position and `true` for left-to-right), and for each symbol the
number of its leading arguments that are annotations (implicit arguments). -/
structure TtCfg where
  P : Pres
  rules : List (Nat × Bool)
  nann : List Nat

/-- The number of leading annotation arguments of symbol `f`. -/
def TtCfg.nannOf (c : TtCfg) (f : Nat) : Nat := c.nann.getD f 0

/-- Chain two optional equality derivations through a middle term (`none`
stands for reflexivity). -/
def ttJoin : Option Deriv → Option Deriv → Tm → Option Deriv
  | none, d, _ => d
  | some d, none, _ => some d
  | some d1, some d2, u => some (.trans u d1 d2)

/-- All entries are bound. -/
def ttAll : List (Option Tm) → Option (List Tm)
  | [] => some []
  | some t :: ts => (ttAll ts).map (t :: ·)
  | none :: _ => none

mutual
/-- Loose matching of a pattern against a term: variables are bound at their
first occurrence; inside annotation positions (`ann = true`) a mismatch is
accepted, to be bridged by a proved equation later. -/
def ttMatch (c : TtCfg) : Tm → Tm → Bool → List (Option Tm) → Option (List (Option Tm))
  | .var i, t, _, θ =>
    if i < θ.length then
      match θ.getD i none with
      | none => some (θ.set i (some t))
      | some _ => some θ
    else none
  | .op f ps, .op g ts, ann, θ =>
    if f == g && ps.length == ts.length then ttMatchL c ps ts ann (c.nannOf f) θ
    else if ann then some θ else none
  | .op _ _, .var _, ann, θ => if ann then some θ else none
/-- Matching argument lists; the first `k` positions are annotations. -/
def ttMatchL (c : TtCfg) : List Tm → List Tm → Bool → Nat → List (Option Tm) →
    Option (List (Option Tm))
  | p :: ps, t :: ts, ann, k, θ =>
    match ttMatch c p t (ann || decide (0 < k)) θ with
    | some θ' => ttMatchL c ps ts ann (k - 1) θ'
    | none => none
  | _, _, _, _, θ => some θ
end

mutual
/-- Infer the sort of a term. -/
def ttSyn (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Option (Srt × Deriv)
  | 0, _ => none
  | _ + 1, .var i => match G[i]? with
    | some A => some (A, .var dG)
    | none => none
  | n + 1, .op f σ => match c.P[f]? with
    | some (.op Δ B) => match ttChkArgs c G dG n σ σ Δ with
      | some d => some (B.subst σ, .op d)
      | none => none
    | _ => none
  termination_by structural n => n

/-- Derive `args Γ σ ts Δ`, converting where needed. -/
def ttChkArgs (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → List Tm → List Tm → Ctx → Option Deriv
  | 0, _, _, _ => none
  | _ + 1, _, [], [] => some (.argsNil dG)
  | n + 1, σ, t :: ts, A :: Δ => match ttChk c G dG n t (A.subst σ) with
    | some d => match ttChkArgs c G dG n σ ts Δ with
      | some ds => some (.argsCons d ds)
      | none => none
    | none => none
  | _ + 1, _, _, _ => none
  termination_by structural n => n

/-- Check a term against a sort, converting along a found sort equation. -/
def ttChk (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Srt → Option Deriv
  | 0, _, _ => none
  | n + 1, t, T => match ttSyn c G dG n t with
    | some (B, d) =>
      if B.beq T then some d else
        match ttEqSort c G dG n B T with
        | some e => some (.conv B d e)
        | none => none
    | none => none
  termination_by structural n => n

/-- Derive a sort expression. -/
def ttSynSort (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Srt → Option Deriv
  | 0, _ => none
  | n + 1, A => match c.P[A.sym]? with
    | some (.sort Δ) => match ttChkArgs c G dG n A.args A.args Δ with
      | some d => some (.sortSym d)
      | none => none
    | _ => none
  termination_by structural n => n

/-- Prove a sort equation, by congruence. -/
def ttEqSort (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Srt → Srt → Option Deriv
  | 0, _, _ => none
  | n + 1, A, B =>
    if A.beq B then
      match ttSynSort c G dG n A with
      | some d => some (.sortRefl d)
      | none => none
    else if A.sym == B.sym then
      match c.P[A.sym]? with
      | some (.sort Δ) => match ttEqArgs c G dG n A.args A.args B.args Δ with
        | some e => some (.sortCong e)
        | none => none
      | _ => none
    else none
  termination_by structural n => n

/-- Prove `argsEq Γ σ ss ts Δ` entrywise. -/
def ttEqArgs (c : TtCfg) (G : Ctx) (dG : Deriv) :
    Nat → List Tm → List Tm → List Tm → Ctx → Option Deriv
  | 0, _, _, _, _ => none
  | _ + 1, _, [], [], [] => some (.argsEqNil dG)
  | n + 1, σ, s :: ss, t :: ts, A :: Δ => match ttEqTm c G dG n s t (A.subst σ) with
    | some d => match ttEqArgs c G dG n σ ss ts Δ with
      | some ds => some (.argsEqCons d ds)
      | none => none
    | none => none
  | _ + 1, _, _, _, _ => none
  termination_by structural n => n

/-- Move an equation `s = t : A` to the sort `T`. -/
def ttConvTo (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Deriv → Srt → Srt → Option Deriv
  | 0, _, _, _ => none
  | n + 1, d, A, T =>
    if A.beq T then some d else
      match ttEqSort c G dG n A T with
      | some e => some (.convEq A d e)
      | none => none
  termination_by structural n => n

/-- Congruence: two terms with the same head symbol. -/
def ttCong (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Tm → Srt → Option Deriv
  | 0, _, _, _ => none
  | n + 1, .op f σ, .op g τ, T =>
    if f == g && σ.length == τ.length then
      match c.P[f]? with
      | some (.op Δ B) => match ttEqArgs c G dG n σ σ τ Δ with
        | some e => ttConvTo c G dG n (.opCong e) (B.subst σ) T
        | none => none
      | _ => none
    else none
  | _ + 1, _, _, _ => none
  termination_by structural n => n

/-- Prove `Γ ⊢ s = t : T`: identity, congruence, a head step on either side,
or normal forms. -/
def ttEqTm (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Tm → Srt → Option Deriv
  | 0, _, _, _ => none
  | n + 1, s, t, T =>
    if s.beq t then
      match ttChk c G dG n s T with
      | some d => some (.refl d)
      | none => none
    else
      match ttCong c G dG n s t T with
      | some d => some d
      | none =>
        match (match ttStep c G dG n s T with
          | some (s1, d1) => match ttEqTm c G dG n s1 t T with
            | some d2 => some (Deriv.trans s1 d1 d2)
            | none => none
          | none => none) with
        | some d => some d
        | none =>
          match (match ttStep c G dG n t T with
            | some (t1, d1) => match ttEqTm c G dG n s t1 T with
              | some d2 => some (Deriv.trans t1 d2 (Deriv.symm d1))
              | none => none
            | none => none) with
          | some d => some d
          | none =>
            match ttNf c G dG n s T with
            | some (s1, ds) => match ttNf c G dG n t T with
              | some (t1, dt) =>
                if s1.beq t1 then
                  ttJoin ds (match dt with
                    | some d => some (.symm d)
                    | none => none) s1
                else none
              | none => none
            | none => none
  termination_by structural n => n

/-- Reflexivity entrywise. -/
def ttReflArgs (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → List Tm → List Tm → Ctx → Option Deriv
  | 0, _, _, _ => none
  | _ + 1, _, [], [] => some (.argsEqNil dG)
  | n + 1, σ, t :: ts, A :: Δ => match ttChk c G dG n t (A.subst σ) with
    | some d => match ttReflArgs c G dG n σ ts Δ with
      | some ds => some (.argsEqCons (.refl d) ds)
      | none => none
    | none => none
  | _ + 1, _, _, _ => none
  termination_by structural n => n

/-- Normalize the arguments `ts` of a symbol, the `i`-th at `Δᵢ[σ]`; the
derivation is `none` when nothing changed. -/
def ttNfArgs (c : TtCfg) (G : Ctx) (dG : Deriv) :
    Nat → List Tm → List Tm → Ctx → Option (List Tm × Option Deriv)
  | 0, _, _, _ => none
  | _ + 1, _, [], [] => some ([], none)
  | n + 1, σ, t :: ts, A :: Δ =>
    match ttNf c G dG n t (A.subst σ) with
    | some (t1, d1) => match ttNfArgs c G dG n σ ts Δ with
      | some (ts1, ds1) =>
        match d1, ds1 with
        | none, none => some (t1 :: ts1, none)
        | _, _ =>
          match (match d1 with
            | some d => some d
            | none => match ttChk c G dG n t (A.subst σ) with
              | some d => some (.refl d)
              | none => none) with
          | some e1 =>
            match (match ds1 with
              | some d => some d
              | none => ttReflArgs c G dG n σ ts Δ) with
            | some es => some (t1 :: ts1, some (.argsEqCons e1 es))
            | none => none
          | none => none
      | none => none
    | none => none
  | _ + 1, _, _, _ => none
  termination_by structural n => n

/-- Innermost rewriting to normal form, with a derivation of `t = nf t : T`
(`none` when `t` is already normal). -/
def ttNf (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Srt → Option (Tm × Option Deriv)
  | 0, _, _ => none
  | _ + 1, .var i, _ => some (.var i, none)
  | n + 1, .op f σ, T => match c.P[f]? with
    | some (.op Δ B) => match ttNfArgs c G dG n σ σ Δ with
      | some (σ1, e) =>
        match (match e with
          | none => some none
          | some e => match ttConvTo c G dG n (.opCong e) (B.subst σ) T with
            | some d => some (some d)
            | none => none) with
        | some d1 =>
          match ttStep c G dG n (.op f σ1) T with
          | none => some (.op f σ1, d1)
          | some (t2, d2) => match ttNf c G dG n t2 T with
            | some (t3, d3) => some (t3, ttJoin (ttJoin d1 (some d2) (.op f σ1)) d3 t2)
            | none => none
        | none => none
      | none => none
    | _ => none
  termination_by structural n => n

/-- One rewriting step at the head of `t` with rule `k` read left to right
(`fwd`) or right to left. -/
def ttTryRule (c : TtCfg) (G : Ctx) (dG : Deriv) :
    Nat → Tm → Srt → Nat → Bool → Option (Tm × Deriv)
  | 0, _, _, _, _ => none
  | n + 1, t, T, k, fwd => match c.P[k]? with
    | some (.ax Δ l r A) =>
      let pat := if fwd then l else r
      let res := if fwd then r else l
      match pat, t with
      | .op f _, .op g _ =>
        if f == g then
          match ttMatch c pat t false (List.replicate Δ.length none) with
          | some θo => match ttAll θo with
            | some θ =>
              let L := pat.subst θ
              match (if L.beq t then some none else
                  match ttCong c G dG n t L T with
                  | some d => some (some d)
                  | none => none) with
              | some dB => match ttChkArgs c G dG n θ θ Δ with
                | some dθ =>
                  let dax : Deriv := if fwd then .ax k θ dθ else .symm (.ax k θ dθ)
                  match ttConvTo c G dG n dax (A.subst θ) T with
                  | some dax' => match ttJoin dB (some dax') L with
                    | some d => some (res.subst θ, d)
                    | none => none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        else none
      | _, _ => none
    | _ => none
  termination_by structural n => n

/-- One rewriting step at the head: the first rule that applies. -/
def ttStep (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Srt → Option (Tm × Deriv)
  | 0, _, _ => none
  | n + 1, t, T => c.rules.findSome? fun r => ttTryRule c G dG n t T r.1 r.2
  termination_by structural n => n
end

/-- Derive the context `pre ++ rest`, given derivations `ds` of the sorts of `pre`. -/
def ttCtxAux (c : TtCfg) (fuel : Nat) : Ctx → List Deriv → Ctx → Option Deriv
  | _, ds, [] => some (teleD ds)
  | pre, ds, A :: rest => match ttSynSort c pre (teleD ds) fuel A with
    | some d => ttCtxAux c fuel (pre ++ [A]) (ds ++ [d]) rest
    | none => none

/-- The fuel used by the top-level functions. -/
def ttFuel : Nat := 300

/-- A derivation of `ctx Γ`. -/
def ttCtx (c : TtCfg) (G : Ctx) : Deriv := (ttCtxAux c ttFuel [] [] G).getD default

/-- A derivation of `Γ ⊢ A`. -/
def ttSort (c : TtCfg) (G : Ctx) (A : Srt) : Deriv :=
  (ttSynSort c G (ttCtx c G) ttFuel A).getD default

/-- A derivation of `Γ ⊢ t : A`, with conversions. -/
def ttTm (c : TtCfg) (G : Ctx) (t : Tm) (A : Srt) : Deriv :=
  (ttChk c G (ttCtx c G) ttFuel t A).getD default

/-- A derivation of `Γ ⊢ s = t : A`, by rewriting. -/
def ttEq (c : TtCfg) (G : Ctx) (s t : Tm) (A : Srt) : Deriv :=
  (ttEqTm c G (ttCtx c G) ttFuel s t A).getD default

/-- Derivations of the conditions of a declaration. -/
def ttAutoDecl (c : TtCfg) : Decl → List Deriv
  | .sort Δ => [ttCtx c Δ]
  | .op Δ B => [ttCtx c Δ, ttSort c Δ B]
  | .ax Δ l r A => [ttCtx c Δ, ttSort c Δ A, ttTm c Δ l A, ttTm c Δ r A]
  | .sortAx Δ A B => [ttCtx c Δ, ttSort c Δ A, ttSort c Δ B]

/-- `ttAutoDecl` at every position, each declaration against the ones before it. -/
def ttAutoPres (P : Pres) (rules : List (Nat × Bool)) (nann : List Nat) : List (List Deriv) :=
  (List.range P.length).map fun k => match P[k]? with
    | some D => ttAutoDecl ⟨P.take k, rules, nann⟩ D
    | none => []

/-! ## Cutting `checkPres` into ranges -/

/-- `checkPres` restricted to the declarations at positions `a, …, a + n - 1`. -/
def ttChunk (P : Pres) (dss : List (List Deriv)) (a n : Nat) : Bool :=
  (List.range' a n).all fun k => match P[k]? with
    | some D => checkDecl (P.take k) D (dss.getD k [])
    | none => false

theorem ttChunk_split (P : Pres) (dss : List (List Deriv)) (a m n : Nat) :
    ttChunk P dss a (m + n) = (ttChunk P dss a m && ttChunk P dss (a + m) n) := by
  unfold ttChunk
  rw [← List.range'_append_1, List.all_append]

theorem checkPres_eq_ttChunk (P : Pres) (dss : List (List Deriv)) :
    checkPres P dss = ttChunk P dss 0 P.length := by
  unfold checkPres ttChunk
  rw [List.range_eq_range']
  -- `rw` may already close the goal (it does in the standalone file).
  all_goals congr 1

end Gat
end TreeCalculus

/-
# Deciding equality in the type theory: syntax, translation, a rewriting elaborator

`TT.pres` (`GatTT`) presents a dependent type theory as a GAT. Its checker
trees only check supplied derivations; nothing decides whether
`Γ ⊢ t = u : A` holds. This module and `GatNbEScheme` (with
`GatNbESchemeApp`, `GatNbESchemePair`, `GatNbESchemeProj`), `GatNbECanon`,
`GatNbESem` and `GatNbEDemo` decide it for one clearly delimited fragment:
equations `◇ ⊢ t = u : Bool` between closed terms of type `Bool` of the
simply typed λ-calculus with `→`, `×` and `Bool`, read into `TT.pres`. The
normal form of such a term is computed by evaluation (normalization by
evaluation at the base type: evaluate in Lean's types, read back `true` or
`false`), a positive answer comes with a derivation tree that `check`
accepts, and the procedure is proved correct both ways. This first module sets up the
pieces.

**The fragment.** `GnTy` is the simple types `bool`, `A ⇒ B`, `A × B`;
`GnTm Γ A` the intrinsically typed terms with de Bruijn variables, `λ`,
application, pairs, projections, `true`, `false` and `if`. Contexts are lists
of types, the most recent variable first.

**The translation into `TT.pres`.** A simple type is translated once, as a
type in the empty context (`gnTy0`: `Bool`, `Π`, `Σ` over `◇`), and moved to
any context `g` by the unique substitution `ε : Sub g ◇`:
`gnA g A₀ = A₀[ε]`. So every type of the fragment is, in every context, a
substitution instance of a closed type, and the type equations the
translation needs (`A₀[ε][σ] = A₀[ε]`, `A₀[ε][p] = A₀[ε]`) are all instances of
one law, `σ = ε` for `σ : Sub Γ ◇` (axiom 23). Contexts are iterated
extensions (`gnCx`), variables are `q` and its weakenings `q[p]…[p]`, and the
term formers are `λ`, `t · u`, `(a, b)`, `fst`, `snd`, `true`, `false` and the
dependent eliminator `if` with the constant motive (`gnTm`).

**An elaborator that knows `◇` is terminal.** The rewriting elaborator of
`GatTTElab` cannot use axiom 23 (its left side is a variable). `gnEqD` is a
variant of it, used, like it, only through `check`: it rewrites any
substitution into `◇` to `ε` (and into `◇` from `◇` to `id`), and its loose
matching binds the variables of a rule at the main arguments of a symbol
before its annotations, so that an annotation that is only equal, not
identical, to the expected one does not capture a variable. Nothing about it
is proved or needed: what it produces is a derivation tree, and everything
that follows uses its output only through `check`.

* `GnTy`, `GnVar`, `GnTm`         the simply typed fragment
* `gnA`, `gnE`, `gnArr0`, `gnPrd0`, **`gnTy0`**, **`gnCx`**, **`gnVarT`**, **`gnTm`**
                                  the translation into `TT.pres`
* `GnDen`, `GnEnv`, **`gnEval`**  the standard semantics (Lean's booleans, functions, pairs)
* `gnBoolTm`, **`gnNorm`**        the normal form of a closed boolean term: `true` or `false`,
                                  by evaluation
* `gnRuleTab`, `gnMatch`, `gnStep`, …, **`gnTmD`**, **`gnEqD`**, `gnNfEqD`
                                  the elaborator (untrusted)

Not proved here. Everything about the fragment is proved in the later
modules; this one only defines. The elaborator is not shown to succeed,
terminate within its fuel, or produce correct trees.
-/
import TreeCalculus.GatTT

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## A rewriting elaborator that uses the terminal object -/

mutual
/-- Loose matching of a rule's left side against a term, as `ttMatch`, except
that at each symbol the main arguments are matched before the annotations, so
that a variable is bound at a main position when it occurs at one. -/
def gnMatch (c : TtCfg) : Tm → Tm → Bool → List (Option Tm) → Option (List (Option Tm))
  | .var i, t, _, θ =>
    if i < θ.length then
      match θ.getD i none with
      | none => some (θ.set i (some t))
      | some _ => some θ
    else none
  | .op f ps, .op g ts, ann, θ =>
    if f == g && ps.length == ts.length then
      match gnMatchL c ps ts ann (c.nannOf f) false θ with
      | some θ' => gnMatchL c ps ts ann (c.nannOf f) true θ'
      | none => none
    else if ann then some θ else none
  | .op _ _, .var _, ann, θ => if ann then some θ else none
/-- Match the argument positions of one kind: the annotations (the first `k`)
when `pass` is `true`, the main arguments otherwise. -/
def gnMatchL (c : TtCfg) : List Tm → List Tm → Bool → Nat → Bool → List (Option Tm) →
    Option (List (Option Tm))
  | p :: ps, t :: ts, ann, k, pass, θ =>
    if decide (0 < k) == pass then
      match gnMatch c p t (ann || decide (0 < k)) θ with
      | some θ' => gnMatchL c ps ts ann (k - 1) pass θ'
      | none => none
    else gnMatchL c ps ts ann (k - 1) pass θ
  | _, _, _, _, _, θ => some θ
end

/-- The rewriting rules `TT.rules`, each with the head symbol of the side it
rewrites from, so that a step tries only the rules whose head matches the
term. (The elaborator of `GatTTElab` tries every rule; the order, and so the
result, is the same.) -/
def gnRuleTab : List (Nat × Bool × Nat) :=
  [(6, true, 5), (7, true, 5), (8, false, 5), (10, true, 9), (11, false, 9), (13, true, 12),
   (18, true, 5), (19, true, 12), (20, false, 12), (24, true, 5), (25, true, 17), (29, true, 28),
   (30, true, 27), (32, true, 31), (33, true, 9), (34, true, 12), (36, true, 35), (38, true, 37),
   (43, true, 41), (44, true, 42), (45, true, 40), (46, true, 9), (47, true, 12), (49, true, 9),
   (52, true, 12), (53, true, 12), (55, true, 54), (56, true, 54), (57, true, 12), (59, true, 9),
   (61, true, 9), (63, true, 60), (64, true, 12), (66, true, 60), (67, true, 12), (69, true, 60),
   (70, true, 12)]

/-- The term is an application of the symbol `h`. -/
def gnHeadIs : Tm → Nat → Bool
  | .op f _, h => f == h
  | .var _, _ => false

/-- The context of axiom 23, `Γ : Con, σ : Sub Γ ◇ ⊢ σ = ε`. -/
def gnTermCtx : Ctx := [Con, Sub (v 0) emp]

mutual
/-- Infer the sort of a term. -/
def gnSyn (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Option (Srt × Deriv)
  | 0, _ => none
  | _ + 1, .var i => match G[i]? with
    | some A => some (A, .var dG)
    | none => none
  | n + 1, .op f σ => match c.P[f]? with
    | some (.op Δ B) => match gnChkArgs c G dG n σ σ Δ with
      | some d => some (B.subst σ, .op d)
      | none => none
    | _ => none
  termination_by structural n => n

/-- Derive `args Γ σ ts Δ`, converting where needed. -/
def gnChkArgs (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → List Tm → List Tm → Ctx → Option Deriv
  | 0, _, _, _ => none
  | _ + 1, _, [], [] => some (.argsNil dG)
  | n + 1, σ, t :: ts, A :: Δ => match gnChk c G dG n t (A.subst σ) with
    | some d => match gnChkArgs c G dG n σ ts Δ with
      | some ds => some (.argsCons d ds)
      | none => none
    | none => none
  | _ + 1, _, _, _ => none
  termination_by structural n => n

/-- Check a term against a sort, converting along a found sort equation. -/
def gnChk (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Srt → Option Deriv
  | 0, _, _ => none
  | n + 1, t, T => match gnSyn c G dG n t with
    | some (B, d) =>
      if B.beq T then some d else
        match gnEqSort c G dG n B T with
        | some e => some (.conv B d e)
        | none => none
    | none => none
  termination_by structural n => n

/-- Derive a sort expression. -/
def gnSynSort (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Srt → Option Deriv
  | 0, _ => none
  | n + 1, A => match c.P[A.sym]? with
    | some (.sort Δ) => match gnChkArgs c G dG n A.args A.args Δ with
      | some d => some (.sortSym d)
      | none => none
    | _ => none
  termination_by structural n => n

/-- Prove a sort equation, by congruence. -/
def gnEqSort (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Srt → Srt → Option Deriv
  | 0, _, _ => none
  | n + 1, A, B =>
    if A.beq B then
      match gnSynSort c G dG n A with
      | some d => some (.sortRefl d)
      | none => none
    else if A.sym == B.sym then
      match c.P[A.sym]? with
      | some (.sort Δ) => match gnEqArgs c G dG n A.args A.args B.args Δ with
        | some e => some (.sortCong e)
        | none => none
      | _ => none
    else none
  termination_by structural n => n

/-- Prove `argsEq Γ σ ss ts Δ` entrywise. -/
def gnEqArgs (c : TtCfg) (G : Ctx) (dG : Deriv) :
    Nat → List Tm → List Tm → List Tm → Ctx → Option Deriv
  | 0, _, _, _, _ => none
  | _ + 1, _, [], [], [] => some (.argsEqNil dG)
  | n + 1, σ, s :: ss, t :: ts, A :: Δ => match gnEqTm c G dG n s t (A.subst σ) with
    | some d => match gnEqArgs c G dG n σ ss ts Δ with
      | some ds => some (.argsEqCons d ds)
      | none => none
    | none => none
  | _ + 1, _, _, _, _ => none
  termination_by structural n => n

/-- Move an equation `s = t : A` to the sort `T`. -/
def gnConvTo (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Deriv → Srt → Srt → Option Deriv
  | 0, _, _, _ => none
  | n + 1, d, A, T =>
    if A.beq T then some d else
      match gnEqSort c G dG n A T with
      | some e => some (.convEq A d e)
      | none => none
  termination_by structural n => n

/-- Congruence: two terms with the same head symbol. -/
def gnCong (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Tm → Srt → Option Deriv
  | 0, _, _, _ => none
  | n + 1, .op f σ, .op g τ, T =>
    if f == g && σ.length == τ.length then
      match c.P[f]? with
      | some (.op Δ B) => match gnEqArgs c G dG n σ σ τ Δ with
        | some e => gnConvTo c G dG n (.opCong e) (B.subst σ) T
        | none => none
      | _ => none
    else none
  | _ + 1, _, _, _ => none
  termination_by structural n => n

/-- Prove `Γ ⊢ s = t : T`: identity, congruence, a head step on either side,
or normal forms. -/
def gnEqTm (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Tm → Srt → Option Deriv
  | 0, _, _, _ => none
  | n + 1, s, t, T =>
    if s.beq t then
      match gnChk c G dG n s T with
      | some d => some (.refl d)
      | none => none
    else
      match gnCong c G dG n s t T with
      | some d => some d
      | none =>
        match (match gnStep c G dG n s T with
          | some (s1, d1) => match gnEqTm c G dG n s1 t T with
            | some d2 => some (Deriv.trans s1 d1 d2)
            | none => none
          | none => none) with
        | some d => some d
        | none =>
          match (match gnStep c G dG n t T with
            | some (t1, d1) => match gnEqTm c G dG n s t1 T with
              | some d2 => some (Deriv.trans t1 d2 (Deriv.symm d1))
              | none => none
            | none => none) with
          | some d => some d
          | none =>
            match gnNf c G dG n s T with
            | some (s1, ds) => match gnNf c G dG n t T with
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
def gnReflArgs (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → List Tm → List Tm → Ctx → Option Deriv
  | 0, _, _, _ => none
  | _ + 1, _, [], [] => some (.argsEqNil dG)
  | n + 1, σ, t :: ts, A :: Δ => match gnChk c G dG n t (A.subst σ) with
    | some d => match gnReflArgs c G dG n σ ts Δ with
      | some ds => some (.argsEqCons (.refl d) ds)
      | none => none
    | none => none
  | _ + 1, _, _, _ => none
  termination_by structural n => n

/-- Normalize the arguments of a symbol; the derivation is `none` when nothing
changed. -/
def gnNfArgs (c : TtCfg) (G : Ctx) (dG : Deriv) :
    Nat → List Tm → List Tm → Ctx → Option (List Tm × Option Deriv)
  | 0, _, _, _ => none
  | _ + 1, _, [], [] => some ([], none)
  | n + 1, σ, t :: ts, A :: Δ =>
    match gnNf c G dG n t (A.subst σ) with
    | some (t1, d1) => match gnNfArgs c G dG n σ ts Δ with
      | some (ts1, ds1) =>
        match d1, ds1 with
        | none, none => some (t1 :: ts1, none)
        | _, _ =>
          match (match d1 with
            | some d => some d
            | none => match gnChk c G dG n t (A.subst σ) with
              | some d => some (.refl d)
              | none => none) with
          | some e1 =>
            match (match ds1 with
              | some d => some d
              | none => gnReflArgs c G dG n σ ts Δ) with
            | some es => some (t1 :: ts1, some (.argsEqCons e1 es))
            | none => none
          | none => none
      | none => none
    | none => none
  | _ + 1, _, _, _ => none
  termination_by structural n => n

/-- Innermost rewriting to normal form, with a derivation of `t = nf t : T`
(`none` when `t` is already normal). -/
def gnNf (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Srt → Option (Tm × Option Deriv)
  | 0, _, _ => none
  | _ + 1, .var i, _ => some (.var i, none)
  | n + 1, .op f σ, T => match c.P[f]? with
    | some (.op Δ B) => match gnNfArgs c G dG n σ σ Δ with
      | some (σ1, e) =>
        match (match e with
          | none => some none
          | some e => match gnConvTo c G dG n (.opCong e) (B.subst σ) T with
            | some d => some (some d)
            | none => none) with
        | some d1 =>
          match gnStep c G dG n (.op f σ1) T with
          | none => some (.op f σ1, d1)
          | some (t2, d2) => match gnNf c G dG n t2 T with
            | some (t3, d3) => some (t3, ttJoin (ttJoin d1 (some d2) (.op f σ1)) d3 t2)
            | none => none
        | none => none
      | none => none
    | _ => none
  termination_by structural n => n

/-- One rewriting step at the head of `t` with rule `k` read left to right
(`fwd`) or right to left. -/
def gnTryRule (c : TtCfg) (G : Ctx) (dG : Deriv) :
    Nat → Tm → Srt → Nat → Bool → Option (Tm × Deriv)
  | 0, _, _, _, _ => none
  | n + 1, t, T, k, fwd => match c.P[k]? with
    | some (.ax Δ l r A) =>
      let pat := if fwd then l else r
      let res := if fwd then r else l
      match pat, t with
      | .op f _, .op g _ =>
        if f == g then
          match gnMatch c pat t false (List.replicate Δ.length none) with
          | some θo => match ttAll θo with
            | some θ =>
              let L := pat.subst θ
              match (if L.beq t then some none else
                  match gnCong c G dG n t L T with
                  | some d => some (some d)
                  | none => none) with
              | some dB => match gnChkArgs c G dG n θ θ Δ with
                | some dθ =>
                  let dax : Deriv := if fwd then .ax k θ dθ else .symm (.ax k θ dθ)
                  match gnConvTo c G dG n dax (A.subst θ) T with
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

/-- One rewriting step at the head. First the terminal object: a term of sort
`Sub Γ ◇` other than `ε` steps to `ε` by axiom 23, and one of sort `Sub ◇ ◇`
other than `id` steps to `id` (both equal `ε`). Then the first rule that
applies. -/
def gnStep (c : TtCfg) (G : Ctx) (dG : Deriv) : Nat → Tm → Srt → Option (Tm × Deriv)
  | 0, _, _ => none
  | n + 1, t, T =>
    let viaTerminal : Option (Tm × Deriv) :=
      match T with
      | ⟨1, [g, d]⟩ =>
        if d.beq emp then
          if g.beq emp then
            if t.beq (idS emp) then none else
              match gnChkArgs c G dG n [emp, t] [emp, t] gnTermCtx,
                gnChkArgs c G dG n [emp, idS emp] [emp, idS emp] gnTermCtx with
              | some d1, some d2 => some (idS emp, .trans (epsS emp) (.ax 23 [emp, t] d1)
                  (.symm (.ax 23 [emp, idS emp] d2)))
              | _, _ => none
          else if t.beq (epsS g) then none else
            match gnChkArgs c G dG n [g, t] [g, t] gnTermCtx with
            | some d1 => some (epsS g, .ax 23 [g, t] d1)
            | none => none
        else none
      | _ => none
    match viaTerminal with
    | some r => some r
    | none => gnRuleTab.findSome? fun r =>
        if gnHeadIs t r.2.2 then gnTryRule c G dG n t T r.1 r.2.1 else none
  termination_by structural n => n
end

/-- Derive the context `pre ++ rest`, given derivations `ds` of the sorts of `pre`. -/
def gnCtxAux (c : TtCfg) (fuel : Nat) : Ctx → List Deriv → Ctx → Option Deriv
  | _, ds, [] => some (teleD ds)
  | pre, ds, A :: rest => match gnSynSort c pre (teleD ds) fuel A with
    | some d => gnCtxAux c fuel (pre ++ [A]) (ds ++ [d]) rest
    | none => none

/-- The elaborator's configuration: `TT.pres` with its rewriting rules. -/
def gnCfg : TtCfg := ⟨TT.pres, TT.rules, TT.nann⟩

/-- A derivation of `ctx Γ`. -/
def gnCtxD (G : Ctx) : Deriv := (gnCtxAux gnCfg ttFuel [] [] G).getD default

/-- A derivation of `Γ ⊢ t : A`, with conversions (the default tree when the
search fails). -/
def gnTmD (G : Ctx) (t : Tm) (A : Srt) : Deriv :=
  (gnChk gnCfg G (gnCtxD G) ttFuel t A).getD default

/-- A derivation of `Γ ⊢ s = t : A`, by rewriting (the default tree when the
search fails). -/
def gnEqD (G : Ctx) (s t : Tm) (A : Srt) : Deriv :=
  (gnEqTm gnCfg G (gnCtxD G) ttFuel s t A).getD default

/-- A derivation of `Γ ⊢ s = t : A` by rewriting both sides to normal form and
comparing, without the search of `gnEqD`. -/
def gnNfEqD (G : Ctx) (s t : Tm) (A : Srt) : Deriv :=
  let dG := gnCtxD G
  match gnNf gnCfg G dG ttFuel s A, gnNf gnCfg G dG ttFuel t A with
  | some (s1, ds), some (t1, dt) =>
    if s1.beq t1 then
      match ttJoin ds (dt.map .symm) s1 with
      | some d => d
      | none => .refl (gnTmD G s A)
    else default
  | _, _ => default

/-! ## The simply typed fragment -/

/-- Simple types: booleans, functions, pairs. -/
inductive GnTy where
  | bool
  | arr (A B : GnTy)
  | prod (A B : GnTy)
  deriving DecidableEq, Repr

/-- Variables of type `A` in a context, as de Bruijn indices: `zero` is the
most recent. -/
inductive GnVar : List GnTy → GnTy → Type where
  | zero {Γ : List GnTy} {A : GnTy} : GnVar (A :: Γ) A
  | succ {Γ : List GnTy} {A B : GnTy} : GnVar Γ A → GnVar (B :: Γ) A

/-- **Intrinsically typed terms** of the simply typed λ-calculus with
functions, pairs and booleans. -/
inductive GnTm : List GnTy → GnTy → Type where
  | var {Γ : List GnTy} {A : GnTy} : GnVar Γ A → GnTm Γ A
  | lam {Γ : List GnTy} {A B : GnTy} : GnTm (A :: Γ) B → GnTm Γ (.arr A B)
  | app {Γ : List GnTy} {A B : GnTy} : GnTm Γ (.arr A B) → GnTm Γ A → GnTm Γ B
  | pair {Γ : List GnTy} {A B : GnTy} : GnTm Γ A → GnTm Γ B → GnTm Γ (.prod A B)
  | fst {Γ : List GnTy} {A B : GnTy} : GnTm Γ (.prod A B) → GnTm Γ A
  | snd {Γ : List GnTy} {A B : GnTy} : GnTm Γ (.prod A B) → GnTm Γ B
  | tt {Γ : List GnTy} : GnTm Γ .bool
  | ff {Γ : List GnTy} : GnTm Γ .bool
  | ite {Γ : List GnTy} {A : GnTy} : GnTm Γ .bool → GnTm Γ A → GnTm Γ A → GnTm Γ A

/-! ## The translation into `TT.pres` -/

/-- A closed type `a₀` moved to the context `g` along `ε : Sub g ◇`: `a₀[ε]`. -/
def gnA (g a0 : Tm) : Tm := tySub g emp a0 (epsS g)

/-- The context `g` extended by the closed type `a₀`: `g.a₀[ε]`. -/
def gnE (g a0 : Tm) : Tm := ext g (gnA g a0)

/-- `Π a₀ b₀` over `◇`, for closed `a₀`, `b₀`: the family is `b₀[ε]` over `◇.a₀`. -/
def gnArr0 (a0 b0 : Tm) : Tm := piTy emp a0 (gnA (ext emp a0) b0)

/-- `Σ a₀ b₀` over `◇`. -/
def gnPrd0 (a0 b0 : Tm) : Tm := sgTy emp a0 (gnA (ext emp a0) b0)

/-- **A simple type as a closed type of `TT.pres`.** -/
def gnTy0 : GnTy → Tm
  | .bool => boolTy emp
  | .arr A B => gnArr0 (gnTy0 A) (gnTy0 B)
  | .prod A B => gnPrd0 (gnTy0 A) (gnTy0 B)

/-- **A context of the fragment as a context of `TT.pres`**: `◇.A₁[ε].A₂[ε]…`. -/
def gnCx : List GnTy → Tm
  | [] => emp
  | A :: Γ => gnE (gnCx Γ) (gnTy0 A)

/-- **Variables**: `q`, and the weakenings `x[p]` of the earlier ones. -/
def gnVarT : {Γ : List GnTy} → {A : GnTy} → GnVar Γ A → Tm
  | _, _, @GnVar.zero Γ A => qS (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A))
  | _, _, @GnVar.succ Γ A B x =>
    tmSub (gnE (gnCx Γ) (gnTy0 B)) (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) (gnVarT x)
      (pS (gnCx Γ) (gnA (gnCx Γ) (gnTy0 B)))

/-- **Terms.** Each former is the symbol of `TT.pres` with its annotations
(context and types) written out; `if` uses the constant motive `A₀[ε]` over
`Γ.Bool`. -/
def gnTm : {Γ : List GnTy} → {A : GnTy} → GnTm Γ A → Tm
  | _, _, .var x => gnVarT x
  | _, _, @GnTm.lam Γ A B t =>
    lamTm (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) (gnA (gnE (gnCx Γ) (gnTy0 A)) (gnTy0 B)) (gnTm t)
  | _, _, @GnTm.app Γ A B t u =>
    aplTm (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) (gnA (gnE (gnCx Γ) (gnTy0 A)) (gnTy0 B)) (gnTm t) (gnTm u)
  | _, _, @GnTm.pair Γ A B x y =>
    prTm (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) (gnA (gnE (gnCx Γ) (gnTy0 A)) (gnTy0 B)) (gnTm x) (gnTm y)
  | _, _, @GnTm.fst Γ A B t =>
    fstTm (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) (gnA (gnE (gnCx Γ) (gnTy0 A)) (gnTy0 B)) (gnTm t)
  | _, _, @GnTm.snd Γ A B t =>
    sndTm (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A)) (gnA (gnE (gnCx Γ) (gnTy0 A)) (gnTy0 B)) (gnTm t)
  | _, _, @GnTm.tt Γ => trueTm (gnCx Γ)
  | _, _, @GnTm.ff Γ => falseTm (gnCx Γ)
  | _, _, @GnTm.ite Γ A b x y =>
    ifTm (gnCx Γ) (gnA (boolE (gnCx Γ)) (gnTy0 A)) (gnTm x) (gnTm y) (gnTm b)

/-- The sort of a translated term of type `A` in `Γ`: `Tm Γ A₀[ε]`. -/
def gnSort (Γ : List GnTy) (A : GnTy) : Srt := TmS (gnCx Γ) (gnA (gnCx Γ) (gnTy0 A))

/-! ## The standard semantics, and the normal form of a closed boolean -/

/-- Simple types as Lean types; pairs are dependent pairs, as in the set model
of `GatTTSem`. Reducible, so that the set model's computations see through it. -/
@[reducible] def GnDen : GnTy → Type
  | .bool => Bool
  | .arr A B => GnDen A → GnDen B
  | .prod A B => (_ : GnDen A) × GnDen B

/-- Environments: `◇` is `PUnit`, `Γ.A` the pairs of an environment of `Γ` and a
value of `A`, as in `GatTTSem`. Reducible, like `GnDen`. -/
@[reducible] def GnEnv : List GnTy → Type
  | [] => PUnit
  | A :: Γ => (_ : GnEnv Γ) × GnDen A

/-- The value of a variable. -/
def gnLook : {Γ : List GnTy} → {A : GnTy} → GnVar Γ A → GnEnv Γ → GnDen A
  | _, _, @GnVar.zero _ _, ρ => ρ.2
  | _, _, @GnVar.succ _ _ _ x, ρ => gnLook x ρ.1

/-- **Evaluation** in the standard semantics. -/
def gnEval : {Γ : List GnTy} → {A : GnTy} → GnTm Γ A → GnEnv Γ → GnDen A
  | _, _, .var x, ρ => gnLook x ρ
  | _, _, .lam t, ρ => fun a => gnEval t ⟨ρ, a⟩
  | _, _, .app t u, ρ => gnEval t ρ (gnEval u ρ)
  | _, _, .pair x y, ρ => ⟨gnEval x ρ, gnEval y ρ⟩
  | _, _, .fst t, ρ => (gnEval t ρ).1
  | _, _, .snd t, ρ => (gnEval t ρ).2
  | _, _, .tt, _ => true
  | _, _, .ff, _ => false
  | _, _, .ite b x y, ρ => cond (gnEval b ρ) (gnEval x ρ) (gnEval y ρ)

/-- The closed term `true` or `false` of `TT.pres`. -/
def gnBoolTm : Bool → Tm
  | true => trueTm emp
  | false => falseTm emp

/-- **The normal form of a closed boolean term**: `true` or `false`, read off
its value. -/
def gnNorm (t : GnTm [] .bool) : Tm := gnBoolTm (gnEval t PUnit.unit)

end Gat
end TreeCalculus

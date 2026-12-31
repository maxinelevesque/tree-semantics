/-
# Shared derivations: certificates with lemmas

A derivation tree (`Deriv`, checked by `check`) re-derives a premise every
time it is used. In monoids every accepted derivation of the context of `n`
copies of `M` has at least `4 · 2ⁿ − 3` nodes (`gzMonCtx_nodes`), although it
mentions only quadratically many distinct judgements. This module gives the
format with sharing: a **shared certificate** is a list of lemmas, each a
judgement together with the rule that derives it, whose premises must be
judgements established earlier in the list (or given in advance). It is a
derivation DAG written in topological order, each node naming its judgement
once.

**One rule at a time.** `GshRule` is what a `Deriv` node records besides its
subderivations (the rule, and the source sort of a conversion, the middle term
or sort of a transitivity, the axiom and substitution of an instance).
`gshPrems P r J` is the one-step version of `check`: it checks the side
conditions of rule `r` at goal `J` exactly as `check` does and returns the
premises, the judgements at which `check` would recurse. It is sound: if the
premises are derivable so is `J` (`gshPrems_sound`); and it is what `check`
does at a node: an accepted node has its premises accepted by its
subderivations (`gshCheck_node`).

**Checking a certificate.** `gshCheckFrom P K c` reads the certificate `c`
from left to right, starting from a list `K` of judgements taken as known (a
*cache of lemmas*). Each entry `(J, r)` must have its rule's side conditions
hold and its premises among `K` and the judgements of the entries before it;
then `J` is added. `gshCheck P c` starts from nothing. The checker is
monotone in the lemmas it is given (`gshCheckFrom_mono`) and composes
(`gshCheckFrom_append`).

**Soundness and completeness.** With correct lemmas, every judgement of an
accepted certificate is derivable (`gshCheckFrom_sound`, `gshCheck_sound`).
Every accepted tree derivation converts into an accepted certificate with at
most as many entries as the tree has nodes (`gshOfCheck`), so derivability is
exactly the existence of an accepted certificate (`gsh_derivable_iff`), and
the sharing format is never larger than the tree format.

**Budgeted provability with lemmas.** `gshProv P K k J`: some certificate of
at most `k` entries, checked from the lemmas `K`, establishes `J` (or `J` is
one of the lemmas). It is monotone in the budget and in the lemmas
(`gshProv_mono`, `gshProv_lemmas_mono`), sound when the lemmas are derivable
(`gshProv_sound`), and with no lemmas it is plain shared provability, which
is implied by tree provability with budget the number of nodes
(`gshProv_of_check`). Learning a lemma costs once: proving `J` within `k` and
then `J'` within `k'` from the lemmas and `J` proves `J'` within `k + k'`
(`gshProv_cut`).

* `GshRule`, **`gshPrems`**, `gshRuleOf`, `gshSubs`, `GshF2`
* **`gshPrems_sound`**              **`gshPrems P r J = some ps → (∀ p ∈ ps, Derivable P p) →
                                   Derivable P J`**
* **`gshCheck_node`**               **`check P J d = true → ∃ ps, gshPrems P (gshRuleOf d) J =
                                   some ps ∧ GshF2 (fun p e => check P p e = true) ps (gshSubs d)`**
* `gshJEq`, `gshMem`, `gshOK`, `GshCert`, `gshJs`, **`gshCheckFrom`**, `gshCheck`
* `gshCheckFrom_append`, `gshCheckFrom_mono`, `gshCheckFrom_closed`
* **`gshCheckFrom_sound`**, **`gshCheck_sound`**   **`gshCheck P c = true → J ∈ gshJs c →
                                   Derivable P J`**
* **`gshOfCheck`**                  **`check P J d = true → ∃ c, gshCheck P c = true ∧
                                   J ∈ gshJs c ∧ c.length ≤ gxDerivSize d`**
* `gsh_derivable_iff`              `Derivable P J ↔ ∃ c, gshCheck P c = true ∧ J ∈ gshJs c`
* **`gshProv`**, `gshProv_mono`, **`gshProv_lemmas_mono`**, **`gshProv_sound`**,
  `gshProv_nil_iff`, **`gshProv_of_check`**, **`gshProv_cut`**

Not proved here. The size of a certificate is counted in entries; each entry
stores its judgement in full, so the size of its written form also grows
with the sizes of the judgements (for the monoid contexts of `GatShareMon`,
each judgement has at most `n` copies of `M` on each side). The certificate
checker is a Lean function only here (`GatShareTree` compiles it to a tree):
it is not compiled to a first-order program
or a tree, and nothing here bounds its cost in tree steps (a lookup scans the
judgements established so far). There is no unsharing function: a tree
derivation of an accepted certificate's judgement exists by soundness and
`check_complete`, but its size can be exponential in the certificate's.
-/
import TreeCalculus.GatRun

namespace TreeCalculus
namespace Gat

/-! ## One rule at a time -/

/-- **A rule with its data**: what a `Deriv` node records besides its
subderivations. -/
inductive GshRule where
  | teleNil
  | teleCons
  | sortSym
  | var
  | op
  | conv (A : Srt)
  | refl
  | symm
  | trans (u : Tm)
  | convEq (A : Srt)
  | opCong
  | ax (k : Nat) (σ : List Tm)
  | sortRefl
  | sortSymm
  | sortTrans (B : Srt)
  | sortCong
  | sortAx (k : Nat) (σ : List Tm)
  | argsNil
  | argsCons
  | argsEqNil
  | argsEqCons
  deriving Repr, Inhabited

/-- **One step of the checker.** The side conditions of rule `r` at goal `J`,
exactly as `check` tests them, and, when they hold, the premises: the
judgements at which `check` recurses, in order. -/
def gshPrems (P : Pres) : GshRule → Judgement → Option (List Judgement)
  | .teleNil, J => match J with
    | .tele _ [] => some []
    | _ => none
  | .teleCons, J => match J with
    | .tele Γ (A :: Δ) => some [.sort Γ A, .tele (Γ ++ [A]) Δ]
    | _ => none
  | .sortSym, J => match J with
    | .sort Γ ⟨S, σ⟩ => match P[S]? with
      | some (.sort Δ) => some [.args Γ σ σ Δ]
      | _ => none
    | _ => none
  | .var, J => match J with
    | .tm Γ (.var i) A => match Γ[i]? with
      | some B => if B.beq A then some [.ctx Γ] else none
      | none => none
    | _ => none
  | .op, J => match J with
    | .tm Γ (.op f σ) A => match P[f]? with
      | some (.op Δ B) => if (B.subst σ).beq A then some [.args Γ σ σ Δ] else none
      | _ => none
    | _ => none
  | .conv A, J => match J with
    | .tm Γ t B => some [.tm Γ t A, .sortEq Γ A B]
    | _ => none
  | .refl, J => match J with
    | .tmEq Γ t u A => if t.beq u then some [.tm Γ t A] else none
    | _ => none
  | .symm, J => match J with
    | .tmEq Γ t u A => some [.tmEq Γ u t A]
    | _ => none
  | .trans u, J => match J with
    | .tmEq Γ t v A => some [.tmEq Γ t u A, .tmEq Γ u v A]
    | _ => none
  | .convEq A, J => match J with
    | .tmEq Γ t u B => some [.tmEq Γ t u A, .sortEq Γ A B]
    | _ => none
  | .opCong, J => match J with
    | .tmEq Γ (.op f σ) (.op g τ) A => match P[f]? with
      | some (.op Δ B) => if (f == g && (B.subst σ).beq A) then some [.argsEq Γ σ σ τ Δ] else none
      | _ => none
    | _ => none
  | .ax k σ, J => match J with
    | .tmEq Γ t u A => match P[k]? with
      | some (.ax Δ l r B) =>
        if ((l.subst σ).beq t && (r.subst σ).beq u && (B.subst σ).beq A) then
          some [.args Γ σ σ Δ] else none
      | _ => none
    | _ => none
  | .sortRefl, J => match J with
    | .sortEq Γ A B => if A.beq B then some [.sort Γ A] else none
    | _ => none
  | .sortSymm, J => match J with
    | .sortEq Γ A B => some [.sortEq Γ B A]
    | _ => none
  | .sortTrans B, J => match J with
    | .sortEq Γ A C => some [.sortEq Γ A B, .sortEq Γ B C]
    | _ => none
  | .sortCong, J => match J with
    | .sortEq Γ ⟨S, σ⟩ ⟨S', τ⟩ => match P[S]? with
      | some (.sort Δ) => if S == S' then some [.argsEq Γ σ σ τ Δ] else none
      | _ => none
    | _ => none
  | .sortAx k σ, J => match J with
    | .sortEq Γ A B => match P[k]? with
      | some (.sortAx Δ A' B') =>
        if ((A'.subst σ).beq A && (B'.subst σ).beq B) then some [.args Γ σ σ Δ] else none
      | _ => none
    | _ => none
  | .argsNil, J => match J with
    | .args Γ _ [] [] => some [.ctx Γ]
    | _ => none
  | .argsCons, J => match J with
    | .args Γ σ (t :: ts) (A :: Δ) => some [.tm Γ t (A.subst σ), .args Γ σ ts Δ]
    | _ => none
  | .argsEqNil, J => match J with
    | .argsEq Γ _ [] [] [] => some [.ctx Γ]
    | _ => none
  | .argsEqCons, J => match J with
    | .argsEq Γ σ (s :: ss) (t :: ts) (A :: Δ) =>
      some [.tmEq Γ s t (A.subst σ), .argsEq Γ σ ss ts Δ]
    | _ => none

theorem gshHead (a : Judgement) (l : List Judgement) : a ∈ a :: l := by simp

theorem gshSecond (a b : Judgement) (l : List Judgement) : b ∈ a :: b :: l := by simp

/-- **One step is sound**: if the side conditions hold and the premises are
derivable, the goal is derivable. -/
theorem gshPrems_sound {P : Pres} (r : GshRule) {J : Judgement} {ps : List Judgement}
    (h : gshPrems P r J = some ps) (hps : ∀ p ∈ ps, Derivable P p) : Derivable P J := by
  cases r with
  | teleNil =>
    rcases J with ⟨Γ, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp [gshPrems] at h
    exact .teleNil
  | teleCons =>
    rcases J with ⟨Γ, _ | ⟨A, Δ⟩⟩ | _ | _ | _ | _ | _ | _ <;> simp [gshPrems] at h
    subst h
    exact .teleCons (hps _ (gshHead _ _)) (hps _ (gshSecond _ _ _))
  | sortSym =>
    rcases J with _ | ⟨Γ, ⟨S, σ⟩⟩ | _ | _ | _ | _ | _ <;> simp [gshPrems] at h
    split at h
    · next Δ hS =>
      simp at h; subst h
      exact .sortSym hS (hps _ (gshHead _ _))
    · simp at h
  | var =>
    rcases J with _ | _ | ⟨Γ, _ | _, A⟩ | _ | _ | _ | _ <;> simp [gshPrems] at h
    split at h
    · next B hB =>
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .var (hps _ (gshHead _ _)) hB
    · simp at h
  | op =>
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, σ⟩, A⟩ | _ | _ | _ | _ <;> simp [gshPrems] at h
    split at h
    · next Δ B hf =>
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .op hf (hps _ (gshHead _ _))
    · simp at h
  | conv A =>
    rcases J with _ | _ | ⟨Γ, t, B⟩ | _ | _ | _ | _ <;> simp [gshPrems] at h
    subst h
    exact .conv (hps _ (gshHead _ _)) (hps _ (gshSecond _ _ _))
  | refl =>
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [gshPrems] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl (hps _ (gshHead _ _))
  | symm =>
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [gshPrems] at h
    subst h
    exact .symm (hps _ (gshHead _ _))
  | trans u =>
    rcases J with _ | _ | _ | ⟨Γ, t, v, A⟩ | _ | _ | _ <;> simp [gshPrems] at h
    subst h
    exact .trans (hps _ (gshHead _ _)) (hps _ (gshSecond _ _ _))
  | convEq A =>
    rcases J with _ | _ | _ | ⟨Γ, t, u, B⟩ | _ | _ | _ <;> simp [gshPrems] at h
    subst h
    exact .convEq (hps _ (gshHead _ _)) (hps _ (gshSecond _ _ _))
  | opCong =>
    rcases J with _ | _ | _ | ⟨Γ, _ | ⟨f, σ⟩, _ | ⟨g, τ⟩, A⟩ | _ | _ | _ <;> simp [gshPrems] at h
    split at h
    · next Δ B hf =>
      simp at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact .opCong hf (hps _ (gshHead _ _))
    · simp at h
  | ax k σ =>
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [gshPrems] at h
    split at h
    · next Δ l r B hk =>
      simp at h; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
      exact .ax hk (hps _ (gshHead _ _))
    · simp at h
  | sortRefl =>
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [gshPrems] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .sortRefl (hps _ (gshHead _ _))
  | sortSymm =>
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [gshPrems] at h
    subst h
    exact .sortSymm (hps _ (gshHead _ _))
  | sortTrans B =>
    rcases J with _ | _ | _ | _ | ⟨Γ, A, C⟩ | _ | _ <;> simp [gshPrems] at h
    subst h
    exact .sortTrans (hps _ (gshHead _ _)) (hps _ (gshSecond _ _ _))
  | sortCong =>
    rcases J with _ | _ | _ | _ | ⟨Γ, ⟨S, σ⟩, ⟨S', τ⟩⟩ | _ | _ <;> simp [gshPrems] at h
    split at h
    · next Δ hS =>
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact .sortCong hS (hps _ (gshHead _ _))
    · simp at h
  | sortAx k σ =>
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [gshPrems] at h
    split at h
    · next Δ A' B' hk =>
      simp at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact .sortAx hk (hps _ (gshHead _ _))
    · simp at h
  | argsNil =>
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _⟩ | _ <;> simp [gshPrems] at h
    subst h
    exact .argsNil (hps _ (gshHead _ _))
  | argsCons =>
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _ <;> simp [gshPrems] at h
    subst h
    exact .argsCons (hps _ (gshHead _ _)) (hps _ (gshSecond _ _ _))
  | argsEqNil =>
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _, _ | _⟩ <;> simp [gshPrems] at h
    subst h
    exact .argsEqNil (hps _ (gshHead _ _))
  | argsEqCons =>
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      simp [gshPrems] at h
    subst h
    exact .argsEqCons (hps _ (gshHead _ _)) (hps _ (gshSecond _ _ _))

/-- The rule of a derivation node. -/
def gshRuleOf : Deriv → GshRule
  | .teleNil => .teleNil
  | .teleCons _ _ => .teleCons
  | .sortSym _ => .sortSym
  | .var _ => .var
  | .op _ => .op
  | .conv A _ _ => .conv A
  | .refl _ => .refl
  | .symm _ => .symm
  | .trans u _ _ => .trans u
  | .convEq A _ _ => .convEq A
  | .opCong _ => .opCong
  | .ax k σ _ => .ax k σ
  | .sortRefl _ => .sortRefl
  | .sortSymm _ => .sortSymm
  | .sortTrans B _ _ => .sortTrans B
  | .sortCong _ => .sortCong
  | .sortAx k σ _ => .sortAx k σ
  | .argsNil _ => .argsNil
  | .argsCons _ _ => .argsCons
  | .argsEqNil _ => .argsEqNil
  | .argsEqCons _ _ => .argsEqCons

/-- The immediate subderivations of a derivation node, in order. -/
def gshSubs : Deriv → List Deriv
  | .teleNil => []
  | .teleCons a b => [a, b]
  | .sortSym d => [d]
  | .var d => [d]
  | .op d => [d]
  | .conv _ a b => [a, b]
  | .refl d => [d]
  | .symm d => [d]
  | .trans _ a b => [a, b]
  | .convEq _ a b => [a, b]
  | .opCong d => [d]
  | .ax _ _ d => [d]
  | .sortRefl d => [d]
  | .sortSymm d => [d]
  | .sortTrans _ a b => [a, b]
  | .sortCong d => [d]
  | .sortAx _ _ d => [d]
  | .argsNil d => [d]
  | .argsCons a b => [a, b]
  | .argsEqNil d => [d]
  | .argsEqCons a b => [a, b]

theorem gshSubs_size (d : Deriv) : ((gshSubs d).map gxDerivSize).sum + 1 = gxDerivSize d := by
  cases d <;> simp [gshSubs, gxDerivSize] <;> omega

theorem gshLeSum : ∀ (l : List Nat) {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => by simp at h
  | y :: l, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with h | h
    · omega
    · have := gshLeSum l h; omega

theorem gshSubs_length (d : Deriv) : (gshSubs d).length ≤ 2 := by
  cases d <;> simp [gshSubs]

/-- Two lists related entrywise: premises and the subderivations that
derive them. -/
inductive GshF2 (R : Judgement → Deriv → Prop) : List Judgement → List Deriv → Prop where
  | nil : GshF2 R [] []
  | cons {p e ps es} : R p e → GshF2 R ps es → GshF2 R (p :: ps) (e :: es)

theorem GshF2.length_eq {R : Judgement → Deriv → Prop} {ps : List Judgement} {es : List Deriv}
    (h : GshF2 R ps es) : ps.length = es.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **An accepted node is one step of the checker**: its rule's side
conditions hold at the goal, and each subderivation is accepted at the
corresponding premise. -/
theorem gshCheck_node {P : Pres} (d : Deriv) {J : Judgement} (h : check P J d = true) :
    ∃ ps, gshPrems P (gshRuleOf d) J = some ps ∧
      GshF2 (fun p e => check P p e = true) ps (gshSubs d) := by
  cases d with
  | teleNil =>
    rcases J with ⟨Γ, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp [check] at h
    exact ⟨[], rfl, .nil⟩
  | teleCons dA dΔ =>
    rcases J with ⟨Γ, _ | ⟨A, Δ⟩⟩ | _ | _ | _ | _ | _ | _ <;> simp [check] at h
    exact ⟨_, rfl, .cons h.1 (.cons h.2 .nil)⟩
  | sortSym dσ =>
    rcases J with _ | ⟨Γ, ⟨S, σ⟩⟩ | _ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ hS =>
      refine ⟨_, ?_, .cons h .nil⟩
      simp [gshPrems, gshRuleOf, hS]
    · simp at h
  | var dΓ =>
    rcases J with _ | _ | ⟨Γ, _ | _, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · next B hB =>
      simp at h1; subst h1
      refine ⟨_, ?_, .cons h2 .nil⟩
      simp [gshPrems, gshRuleOf, hB]
    · simp at h1
  | op dσ =>
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, σ⟩, A⟩ | _ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ B hf =>
      simp at h; obtain ⟨rfl, h⟩ := h
      refine ⟨_, ?_, .cons h .nil⟩
      simp [gshPrems, gshRuleOf, hf]
    · simp at h
  | conv A dt dAB =>
    rcases J with _ | _ | ⟨Γ, t, B⟩ | _ | _ | _ | _ <;> simp [check] at h
    exact ⟨_, rfl, .cons h.1 (.cons h.2 .nil)⟩
  | refl dt =>
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨_, ?_, .cons h .nil⟩
    simp [gshPrems, gshRuleOf]
  | symm d =>
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    exact ⟨_, rfl, .cons h .nil⟩
  | trans u d1 d2 =>
    rcases J with _ | _ | _ | ⟨Γ, t, v, A⟩ | _ | _ | _ <;> simp [check] at h
    exact ⟨_, rfl, .cons h.1 (.cons h.2 .nil)⟩
  | convEq A d dAB =>
    rcases J with _ | _ | _ | ⟨Γ, t, u, B⟩ | _ | _ | _ <;> simp [check] at h
    exact ⟨_, rfl, .cons h.1 (.cons h.2 .nil)⟩
  | opCong d =>
    rcases J with _ | _ | _ | ⟨Γ, _ | ⟨f, σ⟩, _ | ⟨g, τ⟩, A⟩ | _ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ B hf =>
      simp at h; obtain ⟨rfl, h⟩ := h
      refine ⟨_, ?_, .cons h .nil⟩
      simp [gshPrems, gshRuleOf, hf]
    · simp at h
  | ax k σ dσ =>
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;> simp [check] at h
    split at h
    · next Δ l r B hk =>
      simp at h; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      refine ⟨_, ?_, .cons h .nil⟩
      simp [gshPrems, gshRuleOf, hk]
    · simp at h
  | sortRefl d =>
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨_, ?_, .cons h .nil⟩
    simp [gshPrems, gshRuleOf]
  | sortSymm d =>
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    exact ⟨_, rfl, .cons h .nil⟩
  | sortTrans B d1 d2 =>
    rcases J with _ | _ | _ | _ | ⟨Γ, A, C⟩ | _ | _ <;> simp [check] at h
    exact ⟨_, rfl, .cons h.1 (.cons h.2 .nil)⟩
  | sortCong d =>
    rcases J with _ | _ | _ | _ | ⟨Γ, ⟨S, σ⟩, ⟨S', τ⟩⟩ | _ | _ <;> simp [check] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next Δ hS =>
      refine ⟨_, ?_, .cons h .nil⟩
      simp [gshPrems, gshRuleOf, hS]
    · simp at h
  | sortAx k σ dσ =>
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;> simp [check] at h
    split at h
    · next Δ A' B' hk =>
      simp at h; obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      refine ⟨_, ?_, .cons h .nil⟩
      simp [gshPrems, gshRuleOf, hk]
    · simp at h
  | argsNil dΓ =>
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _⟩ | _ <;> simp [check] at h
    exact ⟨_, rfl, .cons h .nil⟩
  | argsCons d ds =>
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _ <;> simp [check] at h
    exact ⟨_, rfl, .cons h.1 (.cons h.2 .nil)⟩
  | argsEqNil dΓ =>
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _, _ | _⟩ <;> simp [check] at h
    exact ⟨_, rfl, .cons h .nil⟩
  | argsEqCons d ds =>
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      simp [check] at h
    exact ⟨_, rfl, .cons h.1 (.cons h.2 .nil)⟩

/-! ## Shared certificates and their checker -/

/-- Boolean equality of judgements. -/
def gshJEq : Judgement → Judgement → Bool
  | .tele Γ Δ, .tele Γ' Δ' => decide (Γ = Γ') && decide (Δ = Δ')
  | .sort Γ A, .sort Γ' A' => decide (Γ = Γ') && decide (A = A')
  | .tm Γ t A, .tm Γ' t' A' => decide (Γ = Γ') && (decide (t = t') && decide (A = A'))
  | .tmEq Γ t u A, .tmEq Γ' t' u' A' =>
    decide (Γ = Γ') && (decide (t = t') && (decide (u = u') && decide (A = A')))
  | .sortEq Γ A B, .sortEq Γ' A' B' => decide (Γ = Γ') && (decide (A = A') && decide (B = B'))
  | .args Γ σ ts Δ, .args Γ' σ' ts' Δ' =>
    decide (Γ = Γ') && (decide (σ = σ') && (decide (ts = ts') && decide (Δ = Δ')))
  | .argsEq Γ σ ss ts Δ, .argsEq Γ' σ' ss' ts' Δ' =>
    decide (Γ = Γ') && (decide (σ = σ') && (decide (ss = ss') && (decide (ts = ts') &&
      decide (Δ = Δ'))))
  | _, _ => false

theorem gshJEq_iff (a b : Judgement) : gshJEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [gshJEq]

/-- Membership of a judgement in a list, as a Boolean. -/
def gshMem (p : Judgement) (K : List Judgement) : Bool := K.any (gshJEq p)

theorem gshMem_iff {p : Judgement} {K : List Judgement} : gshMem p K = true ↔ p ∈ K := by
  simp only [gshMem, List.any_eq_true, gshJEq_iff]
  constructor
  · rintro ⟨x, hx, e⟩
    subst e
    exact hx
  · intro h
    exact ⟨p, h, rfl⟩

/-- One entry is acceptable after the judgements `K`: the side conditions of
its rule hold and its premises are among `K`. -/
def gshOK (P : Pres) (K : List Judgement) (J : Judgement) (r : GshRule) : Bool :=
  match gshPrems P r J with
  | some ps => ps.all fun p => gshMem p K
  | none => false

theorem gshOK_iff {P : Pres} {K : List Judgement} {J : Judgement} {r : GshRule} :
    gshOK P K J r = true ↔ ∃ ps, gshPrems P r J = some ps ∧ ∀ p ∈ ps, p ∈ K := by
  unfold gshOK
  cases gshPrems P r J with
  | none => simp
  | some ps => simp [List.all_eq_true, gshMem_iff]

/-- **A shared certificate**: lemmas in order, each a judgement with the rule
that derives it from earlier ones. -/
abbrev GshCert := List (Judgement × GshRule)

/-- The judgements a certificate establishes. -/
def gshJs (c : GshCert) : List Judgement := c.map Prod.fst

@[simp] theorem gshJs_nil : gshJs [] = [] := rfl
@[simp] theorem gshJs_cons (J : Judgement) (r : GshRule) (c : GshCert) :
    gshJs ((J, r) :: c) = J :: gshJs c := rfl
@[simp] theorem gshJs_append (c1 c2 : GshCert) : gshJs (c1 ++ c2) = gshJs c1 ++ gshJs c2 :=
  List.map_append
@[simp] theorem gshJs_length (c : GshCert) : (gshJs c).length = c.length := List.length_map _

/-- **The certificate checker**, from the lemmas `K`: each entry in turn must
be acceptable after `K` and the entries before it. -/
def gshCheckFrom (P : Pres) : List Judgement → GshCert → Bool
  | _, [] => true
  | K, (J, r) :: c => gshOK P K J r && gshCheckFrom P (K ++ [J]) c

/-- The certificate checker with no lemmas. -/
def gshCheck (P : Pres) (c : GshCert) : Bool := gshCheckFrom P [] c

theorem gshCheckFrom_append (P : Pres) : ∀ (K : List Judgement) (c1 c2 : GshCert),
    gshCheckFrom P K (c1 ++ c2) = (gshCheckFrom P K c1 && gshCheckFrom P (K ++ gshJs c1) c2)
  | K, [], c2 => by simp [gshCheckFrom]
  | K, (J, r) :: c1, c2 => by
    simp [gshCheckFrom, gshCheckFrom_append P (K ++ [J]) c1 c2, Bool.and_assoc]

theorem gshCheck_append (P : Pres) (c1 c2 : GshCert) :
    gshCheck P (c1 ++ c2) = (gshCheck P c1 && gshCheckFrom P (gshJs c1) c2) := by
  simp [gshCheck, gshCheckFrom_append]

/-- **More lemmas never hurt.** -/
theorem gshCheckFrom_mono (P : Pres) : ∀ (c : GshCert) {K K' : List Judgement},
    (∀ x ∈ K, x ∈ K') → gshCheckFrom P K c = true → gshCheckFrom P K' c = true
  | [], _, _, _, _ => rfl
  | (J, r) :: c, K, K', hK, h => by
    simp only [gshCheckFrom, Bool.and_eq_true] at h ⊢
    obtain ⟨ps, hps, hin⟩ := gshOK_iff.1 h.1
    refine ⟨gshOK_iff.2 ⟨ps, hps, fun p hp => hK p (hin p hp)⟩, gshCheckFrom_mono P c ?_ h.2⟩
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (hK x hx)
    · exact Or.inr hx

/-- **Soundness of the certificate checker**: with derivable lemmas, every
judgement it establishes is derivable. -/
theorem gshCheckFrom_sound {P : Pres} : ∀ (c : GshCert) {K : List Judgement},
    (∀ x ∈ K, Derivable P x) → gshCheckFrom P K c = true → ∀ x ∈ K ++ gshJs c, Derivable P x
  | [], K, hK, _, x, hx => hK x (by simpa using hx)
  | (J, r) :: c, K, hK, h, x, hx => by
    simp only [gshCheckFrom, Bool.and_eq_true] at h
    obtain ⟨ps, hps, hin⟩ := gshOK_iff.1 h.1
    have hJ : Derivable P J := gshPrems_sound r hps (fun p hp => hK p (hin p hp))
    have hK' : ∀ y ∈ K ++ [J], Derivable P y := by
      intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | hy
      · exact hK y hy
      · subst hy; exact hJ
    have hx' : x ∈ K ++ [J] ++ gshJs c := by simpa using hx
    exact gshCheckFrom_sound c hK' h.2 x hx'

/-- **An accepted certificate establishes only derivable judgements.** -/
theorem gshCheck_sound {P : Pres} {c : GshCert} (h : gshCheck P c = true) {J : Judgement}
    (hJ : J ∈ gshJs c) : Derivable P J :=
  gshCheckFrom_sound c (K := []) (fun _ hx => by simp at hx) h J (by simpa using hJ)

/-- Every entry of an accepted certificate is derived, by some rule, from
premises among the lemmas and the certificate's judgements. -/
theorem gshCheckFrom_closed {P : Pres} : ∀ (c : GshCert) {K : List Judgement},
    gshCheckFrom P K c = true →
    ∀ x ∈ gshJs c, ∃ r ps, gshPrems P r x = some ps ∧ ∀ p ∈ ps, p ∈ K ∨ p ∈ gshJs c
  | [], _, _, x, hx => by simp at hx
  | (J, r) :: c, K, h, x, hx => by
    simp only [gshCheckFrom, Bool.and_eq_true] at h
    have ih := gshCheckFrom_closed c h.2
    simp only [gshJs_cons, List.mem_cons] at hx
    rcases hx with hx | hx
    · subst hx
      obtain ⟨ps, hps, hin⟩ := gshOK_iff.1 h.1
      exact ⟨r, ps, hps, fun p hp => Or.inl (hin p hp)⟩
    · obtain ⟨r', ps, hps, hin⟩ := ih x hx
      refine ⟨r', ps, hps, fun p hp => ?_⟩
      rcases hin p hp with h1 | h1
      · simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · subst h1; exact Or.inr (by simp)
      · exact Or.inr (by simp [h1])

/-! ## Completeness: every tree derivation shares -/

/-- Certificates for a list of premises, from accepted subderivations. -/
theorem gshCombine {P : Pres} {s : Nat}
    (ih : ∀ e : Deriv, gxDerivSize e ≤ s → ∀ {p : Judgement}, check P p e = true →
      ∃ c : GshCert, gshCheck P c = true ∧ p ∈ gshJs c ∧ c.length ≤ gxDerivSize e) :
    ∀ {ps : List Judgement} {es : List Deriv}, GshF2 (fun p e => check P p e = true) ps es →
      (∀ e ∈ es, gxDerivSize e ≤ s) →
      ∃ c : GshCert, gshCheck P c = true ∧ (∀ p ∈ ps, p ∈ gshJs c) ∧
        c.length ≤ (es.map gxDerivSize).sum := by
  intro ps es h
  induction h with
  | nil => intro _; exact ⟨[], rfl, fun p hp => by simp at hp, by simp⟩
  | @cons p e ps es hpe _ ihl =>
    intro hs
    obtain ⟨c1, h1, m1, l1⟩ := ih e (hs e (by simp)) hpe
    obtain ⟨c2, h2, m2, l2⟩ := ihl (fun e' he' => hs e' (by simp [he']))
    refine ⟨c1 ++ c2, ?_, ?_, ?_⟩
    · rw [gshCheck_append, h1, Bool.true_and]
      exact gshCheckFrom_mono P c2 (fun x hx => by simp at hx) h2
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with hq | hq
      · subst hq; simp [m1]
      · simp [m2 q hq]
    · simp only [List.length_append, List.map_cons, List.sum_cons]
      omega

theorem gshOfCheck_aux {P : Pres} : ∀ (s : Nat) (d : Deriv), gxDerivSize d ≤ s →
    ∀ {J : Judgement}, check P J d = true →
      ∃ c : GshCert, gshCheck P c = true ∧ J ∈ gshJs c ∧ c.length ≤ gxDerivSize d := by
  intro s
  induction s with
  | zero =>
    intro d hs J _
    have := gshSubs_size d
    exfalso
    omega
  | succ s ih =>
    intro d hs J h
    obtain ⟨ps, hps, hall⟩ := gshCheck_node d h
    have hsz := gshSubs_size d
    have hsub : ∀ e ∈ gshSubs d, gxDerivSize e ≤ s := by
      intro e he
      have : gxDerivSize e ≤ ((gshSubs d).map gxDerivSize).sum :=
        gshLeSum _ (List.mem_map_of_mem he)
      omega
    obtain ⟨c, hc, hm, hl⟩ := gshCombine ih hall hsub
    refine ⟨c ++ [(J, gshRuleOf d)], ?_, by simp, ?_⟩
    · rw [gshCheck_append, hc, Bool.true_and]
      simp only [gshCheckFrom, Bool.and_true]
      exact gshOK_iff.2 ⟨ps, hps, hm⟩
    · simp only [List.length_append, List.length_singleton]
      omega

/-- **Completeness with size**: every accepted tree derivation converts into an
accepted certificate with at most as many entries as the tree has nodes. -/
theorem gshOfCheck {P : Pres} {J : Judgement} {d : Deriv} (h : check P J d = true) :
    ∃ c : GshCert, gshCheck P c = true ∧ J ∈ gshJs c ∧ c.length ≤ gxDerivSize d :=
  gshOfCheck_aux _ d (Nat.le_refl _) h

/-- **Derivability is the existence of an accepted shared certificate.** -/
theorem gsh_derivable_iff {P : Pres} {J : Judgement} :
    Derivable P J ↔ ∃ c : GshCert, gshCheck P c = true ∧ J ∈ gshJs c := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := check_complete h
    obtain ⟨c, hc, hm, _⟩ := gshOfCheck hd
    exact ⟨c, hc, hm⟩
  · rintro ⟨c, hc, hm⟩
    exact gshCheck_sound hc hm

/-! ## Budgeted provability with lemmas -/

/-- **Provable within `k` entries from the lemmas `K`**: some certificate of at
most `k` entries, accepted from `K`, establishes `J`, or `J` is a lemma. -/
def gshProv (P : Pres) (K : List Judgement) (k : Nat) (J : Judgement) : Prop :=
  ∃ c : GshCert, c.length ≤ k ∧ gshCheckFrom P K c = true ∧ J ∈ K ++ gshJs c

theorem gshProv_mono {P : Pres} {K : List Judgement} {k k' : Nat} {J : Judgement}
    (h : gshProv P K k J) (hk : k ≤ k') : gshProv P K k' J :=
  let ⟨c, hl, hc, hm⟩ := h
  ⟨c, Nat.le_trans hl hk, hc, hm⟩

/-- **More lemmas never shrink what is provable within a budget.** -/
theorem gshProv_lemmas_mono {P : Pres} {K K' : List Judgement} {k : Nat} {J : Judgement}
    (hK : ∀ x ∈ K, x ∈ K') (h : gshProv P K k J) : gshProv P K' k J := by
  obtain ⟨c, hl, hc, hm⟩ := h
  refine ⟨c, hl, gshCheckFrom_mono P c hK hc, ?_⟩
  simp only [List.mem_append] at hm ⊢
  rcases hm with hm | hm
  · exact Or.inl (hK _ hm)
  · exact Or.inr hm

/-- **Soundness**: with derivable lemmas, what is provable is derivable. -/
theorem gshProv_sound {P : Pres} {K : List Judgement} {k : Nat} {J : Judgement}
    (hK : ∀ x ∈ K, Derivable P x) (h : gshProv P K k J) : Derivable P J :=
  let ⟨c, _, hc, hm⟩ := h
  gshCheckFrom_sound c hK hc J hm

/-- With no lemmas, provability within `k` is the existence of an accepted
certificate of at most `k` entries. -/
theorem gshProv_nil_iff {P : Pres} {k : Nat} {J : Judgement} :
    gshProv P [] k J ↔ ∃ c : GshCert, c.length ≤ k ∧ gshCheck P c = true ∧ J ∈ gshJs c := by
  simp [gshProv, gshCheck]

/-- **Sharing never costs more than the tree**: an accepted tree derivation
gives provability within its number of nodes. -/
theorem gshProv_of_check {P : Pres} {J : Judgement} {d : Deriv} (h : check P J d = true) :
    gshProv P [] (gxDerivSize d) J := by
  obtain ⟨c, hc, hm, hl⟩ := gshOfCheck h
  exact gshProv_nil_iff.2 ⟨c, hl, hc, hm⟩

/-- **A lemma is paid for once**: proving `J` within `k`, and `J'` within `k'`
from the lemmas and `J`, proves `J'` within `k + k'`. -/
theorem gshProv_cut {P : Pres} {K : List Judgement} {k k' : Nat} {J J' : Judgement}
    (h : gshProv P K k J) (h' : gshProv P (K ++ [J]) k' J') : gshProv P K (k + k') J' := by
  obtain ⟨c, hl, hc, hm⟩ := h
  obtain ⟨c', hl', hc', hm'⟩ := h'
  have hsub : ∀ x ∈ K ++ [J], x ∈ K ++ gshJs c := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact List.mem_append_left _ hx
    · subst hx; exact hm
  refine ⟨c ++ c', by simp; omega, ?_, ?_⟩
  · rw [gshCheckFrom_append, hc, Bool.true_and]
    exact gshCheckFrom_mono P c' hsub hc'
  · simp only [List.mem_append]
    rcases List.mem_append.1 hm' with hm' | hm'
    · rcases List.mem_append.1 (hsub _ hm') with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simp [gshJs_append, h1])
    · exact Or.inr (by simp [gshJs_append, hm'])

end Gat
end TreeCalculus

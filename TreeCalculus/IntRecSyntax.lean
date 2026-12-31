/-
# Kavvos's intensional calculus: syntax, typing, modal substitution

G. A. Kavvos ("Intensionality, intensional recursion, and the Gödel–Löb
axiom", arXiv:1703.01288v2; IfCoLog JLA 2021), in his calculus Intensional
PCF (iPCF), splits a typed λ-calculus with a necessity
modality into two regions. Judgements are `Δ; Γ ⊢ M : A`, with `Δ` the
modal context (variables standing for code) and `Γ` the ordinary one.
`box M` needs `Δ; · ⊢ M`, `let box u ⇐ M in N` binds a modal variable, and
intensional recursion is the rule

  `Δ; z : □A ⊢ M : A   ⟹   Δ; Γ ⊢ fix z in M : A`

with the reduction `fix z in M ⟶ M[box (fix z in M) / z]`: the body is
handed its own code. Read through Curry–Howard, the rule is the Gödel–Löb
axiom `□(□A → A) → □A` (`ircGLTm`), and the reduction is Kleene's second
recursion theorem.

This module fixes the syntax used by the `IntRec*` modules, a fragment of
iPCF without `Nat` and its constants, with products added: de Bruijn
indices for both kinds of variable, the typing rules of the paper's
Figure 1 for `→`, `□`, `fix` (with the conclusion `fix z in M : A` of the
text and of its examples; the figure, as extracted, shows `□A`), plus products, a
lazy conditional at every type (the paper has `⊃_G` at ground types only),
and one intensional constant, equality of code `eqc A : □A → □A → Bool`
(the paper's intensional operations are functions `𝒯₀(A) → 𝒯₀(B)` on
closed terms; equality of code is the intensional constant of
`Tree.Typed`). It also defines renaming and substitution for both kinds of
variable, used for the β laws, and the closed terms that inhabit the
axioms T, K, 4 and GL.

* `IrcTy`, `IrcTm`, **`IrcHas`**      types, terms, the typing judgement `Δ; Γ ⊢ M : A`
* `IrcTm.fixFree`                     the terms without intensional recursion
* `IrcTm.mren`, `IrcTm.msubst`, `ircMInst`   renaming and substitution of modal variables;
                                      `N.msubst (ircMInst M)` is `N[M/u]`
* `IrcTm.oren`, `IrcTm.osubst`, `ircOInst`   the same for ordinary variables;
                                      `M.osubst (ircOInst N)` is `M[N/x]`
* `IrcHas.mren`, `IrcHas.oren`        typing is preserved by renaming
* `ircTTm`, `ircKTm`, `ircFourTm`, **`ircGLTm`**   closed terms of types `□A → A`,
                                      `□(A → B) → □A → □B`, `□A → □□A`, `□(□A → A) → □A`
* `ircT_typed`, `ircK_typed`, `ircFour_typed`, `ircGL_typed`   their typings; only GL uses
                                      `fix`

Not proved here. No theorem about the paper's reduction relation itself
(confluence is the paper's Theorem 9) and no typing lemma for substitution
(only for renaming): the `β` laws are proved in `IntRecCode` and `IntRecEq`
without one. Substitution does not shift the substituted terms past
binders of the other kind of variable where the typing rules make that
unnecessary (modal substitution under `λ`; ordinary substitution under
`box` and `fix`), so it is capture-avoiding only for the terms the typing
rules allow there.
-/
import TreeCalculus.Typed

namespace TreeCalculus

/-- Types: booleans, functions, products, and the code modality. -/
inductive IrcTy where
  | bool : IrcTy
  | arr : IrcTy → IrcTy → IrcTy
  | prod : IrcTy → IrcTy → IrcTy
  | box : IrcTy → IrcTy
  deriving DecidableEq, Repr

/-- Terms. `mv i` is a modal variable (index into `Δ`), `v k` an ordinary one
(index into `Γ`); `lam` binds an ordinary variable, `letbox M N` a modal one
in `N`, and `fix A M` the ordinary variable `z : □A` of `M`. -/
inductive IrcTm where
  | mv : Nat → IrcTm
  | v : Nat → IrcTm
  | lam : IrcTy → IrcTm → IrcTm
  | app : IrcTm → IrcTm → IrcTm
  | pair : IrcTm → IrcTm → IrcTm
  | fst : IrcTm → IrcTm
  | snd : IrcTm → IrcTm
  | tru : IrcTm
  | fls : IrcTm
  | ite : IrcTm → IrcTm → IrcTm → IrcTm
  | box : IrcTm → IrcTm
  | letbox : IrcTm → IrcTm → IrcTm
  | fix : IrcTy → IrcTm → IrcTm
  | eqc : IrcTy → IrcTm
  deriving DecidableEq, Repr

/-- **The typing rules** (`Δ; Γ ⊢ M : A`). `box` empties the ordinary
context; `fix` gives its body exactly one ordinary variable, its own code. -/
inductive IrcHas : List IrcTy → List IrcTy → IrcTm → IrcTy → Prop where
  | mv {Δ Γ : List IrcTy} {i : Nat} {A : IrcTy} : Δ[i]? = some A → IrcHas Δ Γ (.mv i) A
  | v {Δ Γ : List IrcTy} {k : Nat} {A : IrcTy} : Γ[k]? = some A → IrcHas Δ Γ (.v k) A
  | lam {Δ Γ : List IrcTy} {A B : IrcTy} {M : IrcTm} :
      IrcHas Δ (A :: Γ) M B → IrcHas Δ Γ (.lam A M) (.arr A B)
  | app {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm} :
      IrcHas Δ Γ M (.arr A B) → IrcHas Δ Γ N A → IrcHas Δ Γ (.app M N) B
  | pair {Δ Γ : List IrcTy} {A B : IrcTy} {M N : IrcTm} :
      IrcHas Δ Γ M A → IrcHas Δ Γ N B → IrcHas Δ Γ (.pair M N) (.prod A B)
  | fst {Δ Γ : List IrcTy} {A B : IrcTy} {M : IrcTm} :
      IrcHas Δ Γ M (.prod A B) → IrcHas Δ Γ (.fst M) A
  | snd {Δ Γ : List IrcTy} {A B : IrcTy} {M : IrcTm} :
      IrcHas Δ Γ M (.prod A B) → IrcHas Δ Γ (.snd M) B
  | tru {Δ Γ : List IrcTy} : IrcHas Δ Γ .tru .bool
  | fls {Δ Γ : List IrcTy} : IrcHas Δ Γ .fls .bool
  | ite {Δ Γ : List IrcTy} {C : IrcTy} {M N P : IrcTm} :
      IrcHas Δ Γ M .bool → IrcHas Δ Γ N C → IrcHas Δ Γ P C → IrcHas Δ Γ (.ite M N P) C
  | box {Δ Γ : List IrcTy} {A : IrcTy} {M : IrcTm} :
      IrcHas Δ [] M A → IrcHas Δ Γ (.box M) (.box A)
  | letbox {Δ Γ : List IrcTy} {A C : IrcTy} {M N : IrcTm} :
      IrcHas Δ Γ M (.box A) → IrcHas (A :: Δ) Γ N C → IrcHas Δ Γ (.letbox M N) C
  | fix {Δ Γ : List IrcTy} {A : IrcTy} {M : IrcTm} :
      IrcHas Δ [.box A] M A → IrcHas Δ Γ (.fix A M) A
  | eqc {Δ Γ : List IrcTy} {A : IrcTy} :
      IrcHas Δ Γ (.eqc A) (.arr (.box A) (.arr (.box A) .bool))

namespace IrcTm

/-- Terms without intensional recursion. -/
def fixFree : IrcTm → Bool
  | mv _ => true
  | v _ => true
  | lam _ M => M.fixFree
  | app M N => M.fixFree && N.fixFree
  | pair M N => M.fixFree && N.fixFree
  | fst M => M.fixFree
  | snd M => M.fixFree
  | tru => true
  | fls => true
  | ite M N P => M.fixFree && N.fixFree && P.fixFree
  | box M => M.fixFree
  | letbox M N => M.fixFree && N.fixFree
  | fix _ _ => false
  | eqc _ => true

end IrcTm

/-- Lift a renaming of modal variables under a modal binder. -/
def ircLift (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => ξ j + 1

namespace IrcTm

/-- Rename modal variables. -/
def mren (ξ : Nat → Nat) : IrcTm → IrcTm
  | mv i => mv (ξ i)
  | v k => v k
  | lam A M => lam A (M.mren ξ)
  | app M N => app (M.mren ξ) (N.mren ξ)
  | pair M N => pair (M.mren ξ) (N.mren ξ)
  | fst M => fst (M.mren ξ)
  | snd M => snd (M.mren ξ)
  | tru => tru
  | fls => fls
  | ite M N P => ite (M.mren ξ) (N.mren ξ) (P.mren ξ)
  | box M => box (M.mren ξ)
  | letbox M N => letbox (M.mren ξ) (N.mren (ircLift ξ))
  | fix A M => fix A (M.mren ξ)
  | eqc A => eqc A

end IrcTm

/-- Lift a modal substitution under a modal binder. -/
def ircMUp (τ : Nat → IrcTm) : Nat → IrcTm
  | 0 => .mv 0
  | j + 1 => (τ j).mren Nat.succ

namespace IrcTm

/-- Substitute for modal variables. The substituted terms are meant to be
closed in the ordinary context (as `M` in `□`-β, typed `Δ; · ⊢ M`), so they
are not shifted under ordinary binders. -/
def msubst (τ : Nat → IrcTm) : IrcTm → IrcTm
  | mv i => τ i
  | v k => v k
  | lam A M => lam A (M.msubst τ)
  | app M N => app (M.msubst τ) (N.msubst τ)
  | pair M N => pair (M.msubst τ) (N.msubst τ)
  | fst M => fst (M.msubst τ)
  | snd M => snd (M.msubst τ)
  | tru => tru
  | fls => fls
  | ite M N P => ite (M.msubst τ) (N.msubst τ) (P.msubst τ)
  | box M => box (M.msubst τ)
  | letbox M N => letbox (M.msubst τ) (N.msubst (ircMUp τ))
  | fix A M => fix A (M.msubst τ)
  | eqc A => eqc A

end IrcTm

/-- The substitution `[M/u]` for the newest modal variable. -/
def ircMInst (M : IrcTm) : Nat → IrcTm
  | 0 => M
  | j + 1 => .mv j


/-! ## Ordinary renaming and substitution

`box` and `fix` bodies are closed in the ordinary context (the typing rules
give them `Γ = ·` and `Γ = z`), so ordinary renaming and substitution leave
them alone. -/

namespace IrcTm

/-- Rename ordinary variables. -/
def oren (ξ : Nat → Nat) : IrcTm → IrcTm
  | mv i => mv i
  | v k => v (ξ k)
  | lam A M => lam A (M.oren (ircLift ξ))
  | app M N => app (M.oren ξ) (N.oren ξ)
  | pair M N => pair (M.oren ξ) (N.oren ξ)
  | fst M => fst (M.oren ξ)
  | snd M => snd (M.oren ξ)
  | tru => tru
  | fls => fls
  | ite M N P => ite (M.oren ξ) (N.oren ξ) (P.oren ξ)
  | box M => box M
  | letbox M N => letbox (M.oren ξ) (N.oren ξ)
  | fix A M => fix A M
  | eqc A => eqc A

end IrcTm

/-- Lift an ordinary substitution under an ordinary binder. -/
def ircOUp (σ : Nat → IrcTm) : Nat → IrcTm
  | 0 => .v 0
  | k + 1 => (σ k).oren Nat.succ

namespace IrcTm

/-- Substitute for ordinary variables. Under `let box` the substituted
terms are shifted past the new modal variable. -/
def osubst (σ : Nat → IrcTm) : IrcTm → IrcTm
  | mv i => mv i
  | v k => σ k
  | lam A M => lam A (M.osubst (ircOUp σ))
  | app M N => app (M.osubst σ) (N.osubst σ)
  | pair M N => pair (M.osubst σ) (N.osubst σ)
  | fst M => fst (M.osubst σ)
  | snd M => snd (M.osubst σ)
  | tru => tru
  | fls => fls
  | ite M N P => ite (M.osubst σ) (N.osubst σ) (P.osubst σ)
  | box M => box M
  | letbox M N => letbox (M.osubst σ) (N.osubst (fun k => (σ k).mren Nat.succ))
  | fix A M => fix A M
  | eqc A => eqc A

theorem fixFree_mren : ∀ (M : IrcTm) (ξ : Nat → Nat), (M.mren ξ).fixFree = M.fixFree
  | mv _, _ => rfl
  | v _, _ => rfl
  | lam _ M, ξ => by simp [mren, fixFree, fixFree_mren M ξ]
  | app M N, ξ => by simp [mren, fixFree, fixFree_mren M ξ, fixFree_mren N ξ]
  | pair M N, ξ => by simp [mren, fixFree, fixFree_mren M ξ, fixFree_mren N ξ]
  | fst M, ξ => by simp [mren, fixFree, fixFree_mren M ξ]
  | snd M, ξ => by simp [mren, fixFree, fixFree_mren M ξ]
  | tru, _ => rfl
  | fls, _ => rfl
  | ite M N P, ξ => by
    simp [mren, fixFree, fixFree_mren M ξ, fixFree_mren N ξ, fixFree_mren P ξ]
  | box M, ξ => by simp [mren, fixFree, fixFree_mren M ξ]
  | letbox M N, ξ => by simp [mren, fixFree, fixFree_mren M ξ, fixFree_mren N (ircLift ξ)]
  | fix _ _, _ => rfl
  | eqc _, _ => rfl

theorem fixFree_oren : ∀ (M : IrcTm) (ξ : Nat → Nat), (M.oren ξ).fixFree = M.fixFree
  | mv _, _ => rfl
  | v _, _ => rfl
  | lam _ M, ξ => by simp [oren, fixFree, fixFree_oren M (ircLift ξ)]
  | app M N, ξ => by simp [oren, fixFree, fixFree_oren M ξ, fixFree_oren N ξ]
  | pair M N, ξ => by simp [oren, fixFree, fixFree_oren M ξ, fixFree_oren N ξ]
  | fst M, ξ => by simp [oren, fixFree, fixFree_oren M ξ]
  | snd M, ξ => by simp [oren, fixFree, fixFree_oren M ξ]
  | tru, _ => rfl
  | fls, _ => rfl
  | ite M N P, ξ => by
    simp [oren, fixFree, fixFree_oren M ξ, fixFree_oren N ξ, fixFree_oren P ξ]
  | box _, _ => rfl
  | letbox M N, ξ => by simp [oren, fixFree, fixFree_oren M ξ, fixFree_oren N ξ]
  | fix _ _, _ => rfl
  | eqc _, _ => rfl

end IrcTm

/-- The substitution `[N/x]` for the newest ordinary variable. -/
def ircOInst (N : IrcTm) : Nat → IrcTm
  | 0 => N
  | k + 1 => .v k

/-- Typing is preserved by renaming modal variables. -/
theorem IrcHas.mren {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy} (h : IrcHas Δ Γ M A) :
    ∀ {Δ' : List IrcTy} (ξ : Nat → Nat), (∀ i, Δ[i]? = Δ'[ξ i]?) → IrcHas Δ' Γ (M.mren ξ) A := by
  induction h with
  | mv hi => intro Δ' ξ hξ; exact .mv (by rw [← hξ]; exact hi)
  | v hk => intro Δ' ξ hξ; exact .v hk
  | lam _ ih => intro Δ' ξ hξ; exact .lam (ih ξ hξ)
  | app _ _ ih1 ih2 => intro Δ' ξ hξ; exact .app (ih1 ξ hξ) (ih2 ξ hξ)
  | pair _ _ ih1 ih2 => intro Δ' ξ hξ; exact .pair (ih1 ξ hξ) (ih2 ξ hξ)
  | fst _ ih => intro Δ' ξ hξ; exact .fst (ih ξ hξ)
  | snd _ ih => intro Δ' ξ hξ; exact .snd (ih ξ hξ)
  | tru => intro Δ' ξ hξ; exact .tru
  | fls => intro Δ' ξ hξ; exact .fls
  | ite _ _ _ ih1 ih2 ih3 => intro Δ' ξ hξ; exact .ite (ih1 ξ hξ) (ih2 ξ hξ) (ih3 ξ hξ)
  | box _ ih => intro Δ' ξ hξ; exact .box (ih ξ hξ)
  | letbox _ _ ih1 ih2 =>
    intro Δ' ξ hξ
    refine .letbox (ih1 ξ hξ) (ih2 (ircLift ξ) ?_)
    intro i
    cases i with
    | zero => rfl
    | succ j => simpa [ircLift] using hξ j
  | fix _ ih => intro Δ' ξ hξ; exact .fix (ih ξ hξ)
  | eqc => intro Δ' ξ hξ; exact .eqc

/-- Typing is preserved by renaming ordinary variables. -/
theorem IrcHas.oren {Δ Γ : List IrcTy} {M : IrcTm} {A : IrcTy} (h : IrcHas Δ Γ M A) :
    ∀ {Γ' : List IrcTy} (ξ : Nat → Nat), (∀ k, Γ[k]? = Γ'[ξ k]?) → IrcHas Δ Γ' (M.oren ξ) A := by
  induction h with
  | mv hi => intro Γ' ξ hξ; exact .mv hi
  | v hk => intro Γ' ξ hξ; exact .v (by rw [← hξ]; exact hk)
  | lam _ ih =>
    intro Γ' ξ hξ
    refine .lam (ih (ircLift ξ) ?_)
    intro k
    cases k with
    | zero => rfl
    | succ j => simpa [ircLift] using hξ j
  | app _ _ ih1 ih2 => intro Γ' ξ hξ; exact .app (ih1 ξ hξ) (ih2 ξ hξ)
  | pair _ _ ih1 ih2 => intro Γ' ξ hξ; exact .pair (ih1 ξ hξ) (ih2 ξ hξ)
  | fst _ ih => intro Γ' ξ hξ; exact .fst (ih ξ hξ)
  | snd _ ih => intro Γ' ξ hξ; exact .snd (ih ξ hξ)
  | tru => intro Γ' ξ hξ; exact .tru
  | fls => intro Γ' ξ hξ; exact .fls
  | ite _ _ _ ih1 ih2 ih3 => intro Γ' ξ hξ; exact .ite (ih1 ξ hξ) (ih2 ξ hξ) (ih3 ξ hξ)
  | box hM _ => intro Γ' ξ hξ; exact .box hM
  | letbox _ _ ih1 ih2 => intro Γ' ξ hξ; exact .letbox (ih1 ξ hξ) (ih2 ξ hξ)
  | fix hM _ => intro Γ' ξ hξ; exact .fix hM
  | eqc => intro Γ' ξ hξ; exact .eqc

/-! ## The modal axioms as closed terms -/

/-- T: `λx:□A. let box u ⇐ x in u : □A → A`. -/
def ircTTm (A : IrcTy) : IrcTm := .lam (.box A) (.letbox (.v 0) (.mv 0))

/-- K: `λf:□(A → B). λx:□A. let box g ⇐ f in let box y ⇐ x in box (g y)`. -/
def ircKTm (A B : IrcTy) : IrcTm :=
  .lam (.box (.arr A B)) (.lam (.box A)
    (.letbox (.v 1) (.letbox (.v 0) (.box (.app (.mv 1) (.mv 0))))))

/-- 4: `λx:□A. let box u ⇐ x in box (box u)`. -/
def ircFourTm (A : IrcTy) : IrcTm := .lam (.box A) (.letbox (.v 0) (.box (.box (.mv 0))))

/-- **GL**: `λf:□(□A → A). let box g ⇐ f in box (fix z in g z)`. -/
def ircGLTm (A : IrcTy) : IrcTm :=
  .lam (.box (.arr (.box A) A)) (.letbox (.v 0) (.box (.fix A (.app (.mv 0) (.v 0)))))

theorem ircT_typed (A : IrcTy) : IrcHas [] [] (ircTTm A) (.arr (.box A) A) :=
  .lam (.letbox (.v rfl) (.mv rfl))

theorem ircK_typed (A B : IrcTy) :
    IrcHas [] [] (ircKTm A B) (.arr (.box (.arr A B)) (.arr (.box A) (.box B))) :=
  .lam (.lam (.letbox (.v rfl) (.letbox (.v rfl) (.box (.app (.mv rfl) (.mv rfl))))))

theorem ircFour_typed (A : IrcTy) : IrcHas [] [] (ircFourTm A) (.arr (.box A) (.box (.box A))) :=
  .lam (.letbox (.v rfl) (.box (.box (.mv rfl))))

theorem ircGL_typed (A : IrcTy) :
    IrcHas [] [] (ircGLTm A) (.arr (.box (.arr (.box A) A)) (.box A)) :=
  .lam (.letbox (.v rfl) (.box (.fix (.app (.mv rfl) (.v rfl)))))

theorem ircT_fixFree (A : IrcTy) : (ircTTm A).fixFree = true := rfl
theorem ircK_fixFree (A B : IrcTy) : (ircKTm A B).fixFree = true := rfl
theorem ircFour_fixFree (A : IrcTy) : (ircFourTm A).fixFree = true := rfl

end TreeCalculus

/-
# Kavvos's calculus compiled to trees: codes are compiled programs

The interpretation of `IntRecSyntax`'s calculus in tree calculus. A term
`Δ; Γ ⊢ M` becomes a tree `ircC δ M` once its modal variables are given
trees `δ`: the program that, applied to an environment for `Γ` (nested
forks, newest variable on the right), computes the value of `M`. The
compilation is to combinators (S, K and triage written as trees), so it is
a tree with holes, `ircTmpl M : IrcT`, filled by `δ`.

**Codes.** A modal variable compiles to its hole: its code is pasted into
the program literally. `box M` compiles to `K (ircC δ M)`: its value is the
compiled program of `M` itself, a tree that runs `M` on whatever
environment it is given (for a typed `M` the environment is irrelevant, as
`Γ` is empty). `let box u ⇐ M in N` runs `M`, takes the code `c` it
returns, and runs the program of `N` with `c` pasted in for `u`; the pasting
is done at run time by a tree `build t` that, applied to `c`, builds
`plug (c :: δ) t` (`ircBuild_eval`). Because pasting is literal,
compilation commutes with modal substitution on the nose
(`ircTmpl_msubst`), and

  **the `□`-β law holds exactly**: `let box u ⇐ box M in N` and `N[M/u]`
  run to the same tree, at every type, typed or not (`ircBetaBox_exact`).

**Intensional recursion is Kleene's second recursion theorem.** `fix z in M`
compiles to the fixed point (`Tree.fixOf`) of the map `t ↦ (λγ. M with
z := t)`. Its value on an environment is exactly the value of `M` with `z`
bound to the program `ircC δ (fix z in M)`, which is also exactly the value
of `box (fix z in M)` (`ircFix_unfold`, `ircBox_eval`): the unfolding
`fix z in M ⟶ M[box (fix z in M)/z]` holds with `z` bound to the code
itself, and costs strictly fewer steps (`ircFix_unfoldC`). A program that
inspects its own code is literally handed that code.

**The negation fixed point diverges.** For `Mneg := if (let box u ⇐ z in u)
then false else true`, `fix z in Mneg : Bool` never returns, on any
environment (`ircFixNeg_diverges`): a run would contain a strictly cheaper
run of itself with the same result.

* `IrcT`, `IrcT.plug`, `IrcT.subst`, `IrcT.ofTree`   trees with holes
* `ircBuild`, **`ircBuild_eval`**     the run-time paster
* **`ircBuild_subst`**                pasting commutes with substitution (the reason
                                      `ircBuild` makes constant subtrees constants)
* `ircTmpl`, `ircC`                   the compiler
* `ircTmpl_mren`, **`ircTmpl_msubst`**   compilation commutes with modal renaming and
                                      substitution, exactly
* **`ircBetaBox_exact`**              `Eval (ircC δ (let box u ⇐ box M in N)) γ r ↔
                                      Eval (ircC δ (N[M/u])) γ r`
* `ircBetaLam_sem`                    `→`-β in the semantic form: the redex runs `M` on the
                                      environment extended by the value of `N`
* **`ircFix_unfold`**, `ircFix_unfoldC`, `ircBox_eval`   the unfolding of intensional
                                      recursion, exactly, and with its cost
* **`ircFixNeg_diverges`**            the fixed point of code-level negation never returns
* evaluation lemmas for every construct (`ircC_app`, `ircLam_eval`, `ircClo_apply`, …)

Not proved here. No typing is used: these are facts about the compiled
programs. The `→`-β law holds here only in the semantic form
`ircBetaLam_sem`: a closure captures its whole environment, so `M[N/x]` and
the redex need not return the same tree; `IntRecEq` proves the syntactic law
up to the equality of the type. The unfolding of `fix` is likewise exact for
`M` run with `z` bound to the code (`ircFix_unfold`), not stated with
syntactic substitution `M[box (fix z in M)/z]`. The programs evaluate call
by value (an application runs its argument first), whereas Kavvos's
calculus is call by name; nothing here relates the two strategies. That the
compiled programs inhabit the types is `IntRecPer` (without `fix`) and
`IntRecStep` (with it).
-/
import TreeCalculus.IntRecSyntax
import TreeCalculus.Guarded

namespace TreeCalculus

open Tree

/-! ## Trees with holes -/

/-- A tree with numbered holes. -/
inductive IrcT where
  | lf : IrcT
  | st : IrcT → IrcT
  | fk : IrcT → IrcT → IrcT
  | hole : Nat → IrcT
  deriving DecidableEq, Repr

namespace IrcT

/-- Fill the holes. -/
def plug (δ : Nat → Tree) : IrcT → Tree
  | lf => .leaf
  | st t => .stem (plug δ t)
  | fk t u => .fork (plug δ t) (plug δ u)
  | hole i => δ i

/-- A tree as a template without holes. -/
def ofTree : Tree → IrcT
  | .leaf => lf
  | .stem t => st (ofTree t)
  | .fork t u => fk (ofTree t) (ofTree u)

theorem plug_ofTree (δ : Nat → Tree) : ∀ t : Tree, plug δ (ofTree t) = t
  | .leaf => rfl
  | .stem t => by simp [ofTree, plug, plug_ofTree δ t]
  | .fork t u => by simp [ofTree, plug, plug_ofTree δ t, plug_ofTree δ u]

/-- Substitute templates for holes. -/
def subst (σ : Nat → IrcT) : IrcT → IrcT
  | lf => lf
  | st t => st (subst σ t)
  | fk t u => fk (subst σ t) (subst σ u)
  | hole i => σ i

theorem subst_ofTree (σ : Nat → IrcT) : ∀ t : Tree, subst σ (ofTree t) = ofTree t
  | .leaf => rfl
  | .stem t => by simp [ofTree, subst, subst_ofTree σ t]
  | .fork t u => by simp [ofTree, subst, subst_ofTree σ t, subst_ofTree σ u]

theorem plug_subst (δ : Nat → Tree) (σ : Nat → IrcT) :
    ∀ t : IrcT, plug δ (subst σ t) = plug (fun i => plug δ (σ i)) t
  | lf => rfl
  | st t => by simp [subst, plug, plug_subst δ σ t]
  | fk t u => by simp [subst, plug, plug_subst δ σ t, plug_subst δ σ u]
  | hole i => rfl

/-- Does hole `0` occur? -/
def hasZ : IrcT → Bool
  | lf => false
  | st t => hasZ t
  | fk t u => hasZ t || hasZ u
  | hole 0 => true
  | hole (_ + 1) => false

/-- Renumber holes `j + 1` to `j` (for templates without hole `0`). -/
def lower : IrcT → IrcT
  | lf => lf
  | st t => st (lower t)
  | fk t u => fk (lower t) (lower u)
  | hole 0 => hole 0
  | hole (j + 1) => hole j

/-- Shift every hole up by one. -/
def shift (t : IrcT) : IrcT := subst (fun i => hole (i + 1)) t

end IrcT

/-- `K t` as a template. -/
def ircK (t : IrcT) : IrcT := .fk .lf t
/-- `S t u` as a template: applied to `x`, it runs `(t x) (u x)`. -/
def ircS (t u : IrcT) : IrcT := .fk (.st t) u

/-- The environment `c :: δ`. -/
def ircCons (c : Tree) (δ : Nat → Tree) : Nat → Tree
  | 0 => c
  | j + 1 => δ j

/-- **The run-time paster.** Applied to `c`, the tree `plug δ (ircBuild t)`
builds `plug (c :: δ) t` (`ircBuild_eval`). Subtrees without hole `0` are
built as constants. -/
def ircBuild : IrcT → IrcT
  | .lf => ircK .lf
  | .st t => if t.hasZ then ircS (ircK .lf) (ircBuild t) else ircK (IrcT.lower (.st t))
  | .fk t u =>
    if t.hasZ || u.hasZ then ircS (ircS (ircK .lf) (ircBuild t)) (ircBuild u)
    else ircK (IrcT.lower (.fk t u))
  | .hole 0 => IrcT.ofTree idT
  | .hole (j + 1) => ircK (.hole j)

theorem ircBuild_noZ : ∀ {t : IrcT}, t.hasZ = false → ircBuild t = ircK t.lower
  | .lf, _ => rfl
  | .st t, h => by simp [IrcT.hasZ] at h; simp [ircBuild, h]
  | .fk t u, h => by simp [IrcT.hasZ] at h; simp [ircBuild, h.1, h.2]
  | .hole (_ + 1), _ => rfl

theorem ircPlug_lower (δ : Nat → Tree) (c : Tree) :
    ∀ {t : IrcT}, t.hasZ = false → t.lower.plug δ = t.plug (ircCons c δ)
  | .lf, _ => rfl
  | .st t, h => by
    simp [IrcT.hasZ] at h
    simp [IrcT.lower, IrcT.plug, ircPlug_lower δ c h]
  | .fk t u, h => by
    simp [IrcT.hasZ] at h
    simp [IrcT.lower, IrcT.plug, ircPlug_lower δ c h.1, ircPlug_lower δ c h.2]
  | .hole (_ + 1), _ => rfl

/-- **The paster builds the filled template.** -/
theorem ircBuild_eval (δ : Nat → Tree) (c : Tree) :
    ∀ t : IrcT, Eval ((ircBuild t).plug δ) c (t.plug (ircCons c δ)) := by
  intro t
  cases h : t.hasZ with
  | false =>
    rw [ircBuild_noZ h, ← ircPlug_lower δ c h]
    exact Eval.k _ _
  | true =>
    induction t with
    | lf => simp [IrcT.hasZ] at h
    | st t ih =>
      simp [IrcT.hasZ] at h
      simp only [ircBuild, h, ↓reduceIte, ircS, ircK, IrcT.plug]
      have ih' : Eval ((ircBuild t).plug δ) c (t.plug (ircCons c δ)) := by
        cases h' : t.hasZ with
        | false => simp [h'] at h
        | true => exact ih h'
      exact Eval.s (Eval.k _ _) ih' (Eval.leaf _)
    | fk t u iht ihu =>
      have et : Eval ((ircBuild t).plug δ) c (t.plug (ircCons c δ)) := by
        cases h' : t.hasZ with
        | false =>
          rw [ircBuild_noZ h', ← ircPlug_lower δ c h']
          exact Eval.k _ _
        | true => exact iht h'
      have eu : Eval ((ircBuild u).plug δ) c (u.plug (ircCons c δ)) := by
        cases h' : u.hasZ with
        | false =>
          rw [ircBuild_noZ h', ← ircPlug_lower δ c h']
          exact Eval.k _ _
        | true => exact ihu h'
      simp only [IrcT.hasZ] at h
      simp only [ircBuild, h, ↓reduceIte, ircS, ircK, IrcT.plug]
      exact Eval.s (Eval.s (Eval.k _ _) et (Eval.leaf _)) eu (Eval.stem _ _)
    | hole i =>
      cases i with
      | zero =>
        simp only [ircBuild, IrcT.plug_ofTree]
        exact idT_eval c
      | succ j => simp [IrcT.hasZ] at h

/-! ### Pasting commutes with substitution -/

/-- Lift a template substitution under a modal binder. -/
def ircTUp (σ : Nat → IrcT) : Nat → IrcT
  | 0 => .hole 0
  | j + 1 => (σ j).shift

theorem ircHasZ_shift : ∀ s : IrcT, s.shift.hasZ = false
  | .lf => rfl
  | .st s => by simp [IrcT.shift, IrcT.subst, IrcT.hasZ] at *; exact ircHasZ_shift s
  | .fk s u => by
    have h1 := ircHasZ_shift s
    have h2 := ircHasZ_shift u
    simp only [IrcT.shift] at h1 h2
    simp [IrcT.shift, IrcT.subst, IrcT.hasZ, h1, h2]
  | .hole _ => rfl

theorem ircLower_shift : ∀ s : IrcT, s.shift.lower = s
  | .lf => rfl
  | .st s => by
    have h := ircLower_shift s
    simp only [IrcT.shift] at h
    simp [IrcT.shift, IrcT.subst, IrcT.lower, h]
  | .fk s u => by
    have h1 := ircLower_shift s
    have h2 := ircLower_shift u
    simp only [IrcT.shift] at h1 h2
    simp [IrcT.shift, IrcT.subst, IrcT.lower, h1, h2]
  | .hole _ => rfl

theorem ircHasZ_subst (σ : Nat → IrcT) : ∀ t : IrcT, (t.subst (ircTUp σ)).hasZ = t.hasZ
  | .lf => rfl
  | .st t => by simp [IrcT.subst, IrcT.hasZ, ircHasZ_subst σ t]
  | .fk t u => by simp [IrcT.subst, IrcT.hasZ, ircHasZ_subst σ t, ircHasZ_subst σ u]
  | .hole 0 => rfl
  | .hole (j + 1) => by simp [IrcT.subst, ircTUp, IrcT.hasZ, ircHasZ_shift]

theorem ircLower_subst (σ : Nat → IrcT) :
    ∀ {t : IrcT}, t.hasZ = false → (t.subst (ircTUp σ)).lower = t.lower.subst σ
  | .lf, _ => rfl
  | .st t, h => by
    simp [IrcT.hasZ] at h
    simp [IrcT.subst, IrcT.lower, ircLower_subst σ h]
  | .fk t u, h => by
    simp [IrcT.hasZ] at h
    simp [IrcT.subst, IrcT.lower, ircLower_subst σ h.1, ircLower_subst σ h.2]
  | .hole (j + 1), _ => by simp [IrcT.subst, ircTUp, IrcT.lower, ircLower_shift]

/-- **Pasting commutes with substitution**, exactly. -/
theorem ircBuild_subst (σ : Nat → IrcT) :
    ∀ t : IrcT, ircBuild (t.subst (ircTUp σ)) = (ircBuild t).subst σ := by
  intro t
  cases h : t.hasZ with
  | false =>
    have h' : (t.subst (ircTUp σ)).hasZ = false := by rw [ircHasZ_subst]; exact h
    rw [ircBuild_noZ h, ircBuild_noZ h', ircLower_subst σ h]
    rfl
  | true =>
    induction t with
    | lf => simp [IrcT.hasZ] at h
    | st t ih =>
      simp only [IrcT.hasZ] at h
      have h' : (t.subst (ircTUp σ)).hasZ = true := by rw [ircHasZ_subst]; exact h
      simp only [IrcT.subst, ircBuild, h, h', ↓reduceIte, ircS, ircK, ih h]
    | fk t u iht ihu =>
      have et : ircBuild (t.subst (ircTUp σ)) = (ircBuild t).subst σ := by
        cases h1 : t.hasZ with
        | false =>
          have h1' : (t.subst (ircTUp σ)).hasZ = false := by rw [ircHasZ_subst]; exact h1
          rw [ircBuild_noZ h1, ircBuild_noZ h1', ircLower_subst σ h1]; rfl
        | true => exact iht h1
      have eu : ircBuild (u.subst (ircTUp σ)) = (ircBuild u).subst σ := by
        cases h1 : u.hasZ with
        | false =>
          have h1' : (u.subst (ircTUp σ)).hasZ = false := by rw [ircHasZ_subst]; exact h1
          rw [ircBuild_noZ h1, ircBuild_noZ h1', ircLower_subst σ h1]; rfl
        | true => exact ihu h1
      simp only [IrcT.hasZ] at h
      have h' : ((t.subst (ircTUp σ)).hasZ || (u.subst (ircTUp σ)).hasZ) = true := by
        rw [ircHasZ_subst, ircHasZ_subst]; exact h
      simp only [IrcT.subst, ircBuild, h, h', ↓reduceIte, ircS, ircK, et, eu]
    | hole i =>
      cases i with
      | zero => simp [IrcT.subst, ircTUp, ircBuild, IrcT.subst_ofTree]
      | succ j => simp [IrcT.hasZ] at h

/-! ## The compiler -/

/-- Projection of the `k`-th newest variable from an environment
`fork (fork … a₁) a₀`. -/
def ircProj : Nat → Tree
  | 0 => sndT
  | k + 1 => .fork (.stem (.fork .leaf (ircProj k))) fstT

/-- `λ`: applied to an environment `γ`, the closure `ircClo c γ`. -/
def ircLamT (t : IrcT) : IrcT := .fk (.st (ircK (.st (.st (ircK t))))) .lf

/-- The closure of a body `c` in an environment `γ`: applied to `a`, it runs
`c` on `fork γ a`. -/
def ircClo (c γ : Tree) : Tree := .fork (.stem (.fork .leaf c)) (.stem γ)

/-- Triage on a boolean: `ff = △` gives `w`, `tt = △ △` gives `x △`. -/
def ircTriT (w x : IrcT) : IrcT := .fk (.fk w x) .lf

/-- The map `t ↦ (λγ. c (fork △ t))`, as a template in `c`. -/
def ircFixF (t : IrcT) : IrcT :=
  ircS (ircK (.st (.st (ircK t))))
    (IrcT.ofTree (.fork (.stem (.fork .leaf (.stem .leaf))) (.stem .leaf)))

/-- The part of `Tree.omegaOf f` that does not depend on `f`. -/
def ircW0 : Tree := Expr.lam (Expr.ext ρ0 Tree.leaf) (Expr.abs Tree.selfApp)

/-- `Tree.fixOf f` written as a template in `f`. -/
def ircFixT (t : IrcT) : IrcT :=
  ircS (ircS (ircK (ircS (ircK (ircFixF t)) (IrcT.ofTree ircW0)))
    (ircK (ircS (ircK (ircFixF t)) (IrcT.ofTree ircW0)))) (IrcT.ofTree idT)

/-- **The compiler**, as a template whose holes are the modal variables. -/
noncomputable def ircTmpl : IrcTm → IrcT
  | .mv i => .hole i
  | .v k => IrcT.ofTree (ircProj k)
  | .lam _ M => ircLamT (ircTmpl M)
  | .app M N => ircS (ircTmpl M) (ircTmpl N)
  | .pair M N => ircS (ircS (ircK .lf) (ircTmpl M)) (ircTmpl N)
  | .fst M => ircS (ircK (IrcT.ofTree fstT)) (ircTmpl M)
  | .snd M => ircS (ircK (IrcT.ofTree sndT)) (ircTmpl M)
  | .tru => ircK (IrcT.ofTree tt)
  | .fls => ircK (IrcT.ofTree ff)
  | .ite M N P =>
    ircS (ircS (ircK (ircTriT (ircTmpl P) (ircK (ircTmpl N)))) (ircTmpl M)) (IrcT.ofTree idT)
  | .box M => ircK (ircTmpl M)
  | .letbox M N => ircS (ircS (ircK (ircBuild (ircTmpl N))) (ircTmpl M)) (IrcT.ofTree idT)
  | .fix _ M => ircFixT (ircTmpl M)
  | .eqc _ => ircK (IrcT.ofTree eqT)

/-- The program of `M`, with the modal variables filled by `δ`. -/
noncomputable def ircC (δ : Nat → Tree) (M : IrcTm) : Tree := (ircTmpl M).plug δ

/-! ### The programs of the constructs -/

section
variable (δ : Nat → Tree)

theorem ircC_mv (i : Nat) : ircC δ (.mv i) = δ i := rfl
theorem ircC_v (k : Nat) : ircC δ (.v k) = ircProj k := IrcT.plug_ofTree δ _
theorem ircC_lam (A : IrcTy) (M : IrcTm) :
    ircC δ (.lam A M) = .fork (.stem (.fork .leaf (.stem (.stem (.fork .leaf (ircC δ M)))))) .leaf :=
  rfl
theorem ircC_app (M N : IrcTm) : ircC δ (.app M N) = .fork (.stem (ircC δ M)) (ircC δ N) := rfl
theorem ircC_pair (M N : IrcTm) :
    ircC δ (.pair M N) = .fork (.stem (.fork (.stem (.fork .leaf .leaf)) (ircC δ M))) (ircC δ N) :=
  rfl
theorem ircC_fst (M : IrcTm) : ircC δ (.fst M) = .fork (.stem (.fork .leaf fstT)) (ircC δ M) := by
  simp [ircC, ircTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree]
theorem ircC_snd (M : IrcTm) : ircC δ (.snd M) = .fork (.stem (.fork .leaf sndT)) (ircC δ M) := by
  simp [ircC, ircTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree]
theorem ircC_tru : ircC δ .tru = .fork .leaf tt := by
  simp [ircC, ircTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]
theorem ircC_fls : ircC δ .fls = .fork .leaf ff := by
  simp [ircC, ircTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]
theorem ircC_ite (M N P : IrcTm) :
    ircC δ (.ite M N P) = .fork (.stem (.fork (.stem (.fork .leaf
      (.fork (.fork (ircC δ P) (.fork .leaf (ircC δ N))) .leaf))) (ircC δ M))) idT := by
  simp [ircC, ircTmpl, ircS, ircK, ircTriT, IrcT.plug, IrcT.plug_ofTree]
theorem ircC_box (M : IrcTm) : ircC δ (.box M) = .fork .leaf (ircC δ M) := rfl
theorem ircC_letbox (M N : IrcTm) :
    ircC δ (.letbox M N) = .fork (.stem (.fork (.stem (.fork .leaf ((ircBuild (ircTmpl N)).plug δ)))
      (ircC δ M))) idT := by
  simp [ircC, ircTmpl, ircS, ircK, IrcT.plug, IrcT.plug_ofTree]
theorem ircC_eqc (A : IrcTy) : ircC δ (.eqc A) = .fork .leaf eqT := by
  simp [ircC, ircTmpl, ircK, IrcT.plug, IrcT.plug_ofTree]

/-- The tree `t ↦ (λγ. c (fork △ t))`. -/
def ircFixFT (c : Tree) : Tree :=
  .fork (.stem (.fork .leaf (.stem (.stem (.fork .leaf c)))))
    (.fork (.stem (.fork .leaf (.stem .leaf))) (.stem .leaf))

theorem ircC_fix (A : IrcTy) (M : IrcTm) : ircC δ (.fix A M) = fixOf (ircFixFT (ircC δ M)) := by
  simp only [ircC, ircTmpl, ircFixT, ircFixF, ircFixFT, ircS, ircK, IrcT.plug, IrcT.plug_ofTree]
  rfl

end

/-! ### Evaluation of the constructs -/

theorem ircProj_eval_zero (g a : Tree) : Eval (ircProj 0) (.fork g a) a := sndT_eval g a

theorem ircProj_eval_succ {k : Nat} {g a r : Tree} (h : Eval (ircProj k) g r) :
    Eval (ircProj (k + 1)) (.fork g a) r :=
  Eval.s (Eval.k _ _) (fstT_eval g a) h

/-- A `λ` evaluates to its closure. -/
theorem ircLam_eval (δ : Nat → Tree) (A : IrcTy) (M : IrcTm) (γ : Tree) :
    Eval (ircC δ (.lam A M)) γ (ircClo (ircC δ M) γ) :=
  Eval.s (Eval.k _ _) (Eval.leaf _) (Eval.stem _ _)

/-- A closure runs its body on the extended environment. -/
theorem ircClo_apply {c γ a r : Tree} (h : Eval c (.fork γ a) r) : Eval (ircClo c γ) a r :=
  Eval.s (Eval.k _ _) (Eval.stem _ _) h

theorem ircClo_apply_inv {c γ a r : Tree} {m : Nat} (h : EvalC (ircClo c γ) a r m) :
    ∃ m', EvalC c (.fork γ a) r m' ∧ m = m' + 3 := by
  cases h with
  | s h1 h2 h3 =>
    cases h1; cases h2
    exact ⟨_, h3, by omega⟩

/-- `box M` returns the program of `M`: its value is its code. -/
theorem ircBox_eval (δ : Nat → Tree) (M : IrcTm) (γ : Tree) :
    Eval (ircC δ (.box M)) γ (ircC δ M) := Eval.k _ _

theorem ircApp_eval {δ : Nat → Tree} {M N : IrcTm} {γ f a r : Tree}
    (hf : Eval (ircC δ M) γ f) (ha : Eval (ircC δ N) γ a) (h : Eval f a r) :
    Eval (ircC δ (.app M N)) γ r :=
  Eval.s hf ha h

theorem ircPair_eval {δ : Nat → Tree} {M N : IrcTm} {γ a b : Tree}
    (ha : Eval (ircC δ M) γ a) (hb : Eval (ircC δ N) γ b) :
    Eval (ircC δ (.pair M N)) γ (.fork a b) := by
  rw [ircC_pair]
  exact Eval.s (Eval.s (Eval.k _ _) ha (Eval.leaf _)) hb (Eval.stem _ _)

theorem ircFst_eval {δ : Nat → Tree} {M : IrcTm} {γ a b : Tree}
    (h : Eval (ircC δ M) γ (.fork a b)) : Eval (ircC δ (.fst M)) γ a := by
  rw [ircC_fst]
  exact Eval.s (Eval.k _ _) h (fstT_eval a b)

theorem ircSnd_eval {δ : Nat → Tree} {M : IrcTm} {γ a b : Tree}
    (h : Eval (ircC δ M) γ (.fork a b)) : Eval (ircC δ (.snd M)) γ b := by
  rw [ircC_snd]
  exact Eval.s (Eval.k _ _) h (sndT_eval a b)

theorem ircIteT_eval {δ : Nat → Tree} {M N P : IrcTm} {γ r : Tree}
    (hm : Eval (ircC δ M) γ tt) (hn : Eval (ircC δ N) γ r) :
    Eval (ircC δ (.ite M N P)) γ r := by
  rw [ircC_ite]
  exact Eval.s (Eval.s (Eval.k _ _) hm (Eval.tstem (Eval.k _ _))) (idT_eval γ) hn

theorem ircIteF_eval {δ : Nat → Tree} {M N P : IrcTm} {γ r : Tree}
    (hm : Eval (ircC δ M) γ ff) (hp : Eval (ircC δ P) γ r) :
    Eval (ircC δ (.ite M N P)) γ r := by
  rw [ircC_ite]
  exact Eval.s (Eval.s (Eval.k _ _) hm (Eval.tleaf _ _ _)) (idT_eval γ) hp

/-- `let box u ⇐ M in N` runs `M` to a code `c` and then `N` with `c` for
`u`. -/
theorem ircLetbox_eval {δ : Nat → Tree} {M N : IrcTm} {γ c r : Tree}
    (hm : Eval (ircC δ M) γ c) (hn : Eval (ircC (ircCons c δ) N) γ r) :
    Eval (ircC δ (.letbox M N)) γ r := by
  rw [ircC_letbox]
  exact Eval.s (Eval.s (Eval.k _ _) hm (ircBuild_eval δ c _)) (idT_eval γ) hn

theorem ircLetbox_eval_iff {δ : Nat → Tree} {M N : IrcTm} {γ r : Tree} :
    Eval (ircC δ (.letbox M N)) γ r ↔
      ∃ c, Eval (ircC δ M) γ c ∧ Eval (ircC (ircCons c δ) N) γ r := by
  constructor
  · intro h
    rw [ircC_letbox] at h
    cases h with
    | s h1 h2 h3 =>
      cases h1 with
      | s k1 k2 k3 =>
        cases k1
        have e1 := k3.det (ircBuild_eval δ _ _)
        have e2 := h2.det (idT_eval γ)
        subst e1 e2
        exact ⟨_, k2, h3⟩
  · rintro ⟨c, hm, hn⟩
    exact ircLetbox_eval hm hn

theorem ircEqc_eval (δ : Nat → Tree) (A : IrcTy) (γ : Tree) : Eval (ircC δ (.eqc A)) γ eqT := by
  rw [ircC_eqc]; exact Eval.k _ _

/-- **`→`-β, semantically.** The redex `(λx. M) N` runs `M` on the
environment extended by the value of `N`. -/
theorem ircBetaLam_sem {δ : Nat → Tree} {A : IrcTy} {M N : IrcTm} {γ r : Tree} :
    Eval (ircC δ (.app (.lam A M) N)) γ r ↔
      ∃ a, Eval (ircC δ N) γ a ∧ Eval (ircC δ M) (.fork γ a) r := by
  constructor
  · intro h
    cases h with
    | s h1 h2 h3 =>
      cases h1.det (ircLam_eval δ A M γ)
      cases h3 with
      | s k1 k2 k3 =>
        cases k1; cases k2
        exact ⟨_, h2, k3⟩
  · rintro ⟨a, ha, h⟩
    exact ircApp_eval (ircLam_eval δ A M γ) ha (ircClo_apply h)

/-! ## Compilation commutes with modal substitution -/

theorem ircSubst_lamT (σ : Nat → IrcT) (t : IrcT) :
    (ircLamT t).subst σ = ircLamT (t.subst σ) := rfl

theorem ircSubst_fixT (σ : Nat → IrcT) (t : IrcT) :
    (ircFixT t).subst σ = ircFixT (t.subst σ) := by
  simp [ircFixT, ircFixF, ircS, ircK, IrcT.subst, IrcT.subst_ofTree]

theorem ircTUp_hole (ξ : Nat → Nat) :
    ircTUp (fun i => IrcT.hole (ξ i)) = fun i => IrcT.hole (ircLift ξ i) := by
  funext i
  cases i <;> rfl

theorem ircTmpl_mren : ∀ (M : IrcTm) (ξ : Nat → Nat),
    ircTmpl (M.mren ξ) = (ircTmpl M).subst (fun i => .hole (ξ i))
  | .mv i, ξ => rfl
  | .v k, ξ => by simp [IrcTm.mren, ircTmpl, IrcT.subst_ofTree]
  | .lam A M, ξ => by simp [IrcTm.mren, ircTmpl, ircSubst_lamT, ircTmpl_mren M ξ]
  | .app M N, ξ => by
    simp [IrcTm.mren, ircTmpl, ircS, IrcT.subst, ircTmpl_mren M ξ, ircTmpl_mren N ξ]
  | .pair M N, ξ => by
    simp [IrcTm.mren, ircTmpl, ircS, ircK, IrcT.subst, ircTmpl_mren M ξ, ircTmpl_mren N ξ]
  | .fst M, ξ => by
    simp [IrcTm.mren, ircTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, ircTmpl_mren M ξ]
  | .snd M, ξ => by
    simp [IrcTm.mren, ircTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, ircTmpl_mren M ξ]
  | .tru, ξ => by simp [IrcTm.mren, ircTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .fls, ξ => by simp [IrcTm.mren, ircTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .ite M N P, ξ => by
    simp [IrcTm.mren, ircTmpl, ircS, ircK, ircTriT, IrcT.subst, IrcT.subst_ofTree,
      ircTmpl_mren M ξ, ircTmpl_mren N ξ, ircTmpl_mren P ξ]
  | .box M, ξ => by simp [IrcTm.mren, ircTmpl, ircK, IrcT.subst, ircTmpl_mren M ξ]
  | .letbox M N, ξ => by
    have hN := ircTmpl_mren N (ircLift ξ)
    rw [← ircTUp_hole] at hN
    simp [IrcTm.mren, ircTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree,
      ircTmpl_mren M ξ, hN, ircBuild_subst]
  | .fix A M, ξ => by simp [IrcTm.mren, ircTmpl, ircSubst_fixT, ircTmpl_mren M ξ]
  | .eqc A, ξ => by simp [IrcTm.mren, ircTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]

theorem ircTUp_tmpl (τ : Nat → IrcTm) :
    ircTUp (fun i => ircTmpl (τ i)) = fun i => ircTmpl (ircMUp τ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ j => simp [ircTUp, ircMUp, IrcT.shift, ircTmpl_mren]

/-- **Compilation commutes with modal substitution**, exactly: substituting
a term for a modal variable pastes its program into the hole. -/
theorem ircTmpl_msubst : ∀ (M : IrcTm) (τ : Nat → IrcTm),
    ircTmpl (M.msubst τ) = (ircTmpl M).subst (fun i => ircTmpl (τ i))
  | .mv i, τ => rfl
  | .v k, τ => by simp [IrcTm.msubst, ircTmpl, IrcT.subst_ofTree]
  | .lam A M, τ => by simp [IrcTm.msubst, ircTmpl, ircSubst_lamT, ircTmpl_msubst M τ]
  | .app M N, τ => by
    simp [IrcTm.msubst, ircTmpl, ircS, IrcT.subst, ircTmpl_msubst M τ, ircTmpl_msubst N τ]
  | .pair M N, τ => by
    simp [IrcTm.msubst, ircTmpl, ircS, ircK, IrcT.subst, ircTmpl_msubst M τ, ircTmpl_msubst N τ]
  | .fst M, τ => by
    simp [IrcTm.msubst, ircTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, ircTmpl_msubst M τ]
  | .snd M, τ => by
    simp [IrcTm.msubst, ircTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree, ircTmpl_msubst M τ]
  | .tru, τ => by simp [IrcTm.msubst, ircTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .fls, τ => by simp [IrcTm.msubst, ircTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]
  | .ite M N P, τ => by
    simp [IrcTm.msubst, ircTmpl, ircS, ircK, ircTriT, IrcT.subst, IrcT.subst_ofTree,
      ircTmpl_msubst M τ, ircTmpl_msubst N τ, ircTmpl_msubst P τ]
  | .box M, τ => by simp [IrcTm.msubst, ircTmpl, ircK, IrcT.subst, ircTmpl_msubst M τ]
  | .letbox M N, τ => by
    have hN := ircTmpl_msubst N (ircMUp τ)
    rw [← ircTUp_tmpl] at hN
    simp [IrcTm.msubst, ircTmpl, ircS, ircK, IrcT.subst, IrcT.subst_ofTree,
      ircTmpl_msubst M τ, hN, ircBuild_subst]
  | .fix A M, τ => by simp [IrcTm.msubst, ircTmpl, ircSubst_fixT, ircTmpl_msubst M τ]
  | .eqc A, τ => by simp [IrcTm.msubst, ircTmpl, ircK, IrcT.subst, IrcT.subst_ofTree]

/-- The program of `N[M/u]` is the program of `N` with the program of `M`
pasted in for `u`. -/
theorem ircC_minst (δ : Nat → Tree) (M N : IrcTm) :
    ircC δ (N.msubst (ircMInst M)) = ircC (ircCons (ircC δ M) δ) N := by
  simp only [ircC, ircTmpl_msubst, IrcT.plug_subst]
  congr 1
  funext i
  cases i <;> rfl

/-- **The `□`-β law, exactly.** `let box u ⇐ box M in N` and `N[M/u]` run to
the same results, at every type and on every environment. -/
theorem ircBetaBox_exact (δ : Nat → Tree) (M N : IrcTm) (γ r : Tree) :
    Eval (ircC δ (.letbox (.box M) N)) γ r ↔ Eval (ircC δ (N.msubst (ircMInst M))) γ r := by
  rw [ircC_minst, ircLetbox_eval_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    cases (ircBox_eval δ M γ).det hc
    exact h
  · intro h
    exact ⟨_, ircBox_eval δ M γ, h⟩

/-! ## Intensional recursion is the second recursion theorem -/

theorem ircFixFT_eval (c t : Tree) :
    Eval (ircFixFT c) t (.fork (.stem (.fork .leaf c)) (.fork .leaf (.fork .leaf t))) :=
  Eval.s (Eval.k _ _) (Eval.s (Eval.k _ _) (Eval.stem _ _) (Eval.stem _ _)) (Eval.stem _ _)

theorem ircInner_iff {c t γ r : Tree} :
    Eval (.fork (.stem (.fork .leaf c)) (.fork .leaf (.fork .leaf t))) γ r ↔
      Eval c (.fork .leaf t) r := by
  constructor
  · intro h
    cases h with
    | s h1 h2 h3 => cases h1; cases h2; exact h3
  · intro h
    exact Eval.s (Eval.k _ _) (Eval.k _ _) h

/-- **The unfolding of intensional recursion, exactly.** The program of
`fix z in M` computes what `M` computes with `z` bound to that very program,
which is the value of `box (fix z in M)` (`ircBox_eval`). -/
theorem ircFix_unfold {δ : Nat → Tree} {A : IrcTy} {M : IrcTm} {γ r : Tree} :
    Eval (ircC δ (.fix A M)) γ r ↔ Eval (ircC δ M) (.fork .leaf (ircC δ (.fix A M))) r := by
  rw [ircC_fix]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.cost
    obtain ⟨fx, m', hfx, hev, _⟩ := fixT_unfold hm
    cases hfx.det (ircFixFT_eval _ _)
    exact ircInner_iff.mp hev.eval
  · intro h
    exact fixT_fold (ircFixFT_eval _ _) (ircInner_iff.mpr h)

/-- **The unfolding with its cost**: a run of `fix z in M` contains a strictly
cheaper run of `M` with `z` bound to the program of `fix z in M`. -/
theorem ircFix_unfoldC {δ : Nat → Tree} {A : IrcTy} {M : IrcTm} {γ r : Tree} {m : Nat}
    (h : EvalC (ircC δ (.fix A M)) γ r m) :
    ∃ m', EvalC (ircC δ M) (.fork .leaf (ircC δ (.fix A M))) r m' ∧ m' < m := by
  rw [ircC_fix] at h ⊢
  obtain ⟨fx, m', hfx, hev, hlt⟩ := fixT_unfold h
  cases hfx.det (ircFixFT_eval _ _)
  cases hev with
  | s h1 h2 h3 =>
    cases h1; cases h2
    exact ⟨_, h3, by omega⟩

/-! ## The fixed point of negation -/

/-- `if (let box u ⇐ z in u) then false else true`, in the context `z : □Bool`. -/
def ircNegTm : IrcTm := .ite (.letbox (.v 0) (.mv 0)) .fls .tru

theorem ircNeg_typed : IrcHas [] [.box .bool] ircNegTm .bool :=
  .ite (.letbox (.v rfl) (.mv rfl)) .fls .tru

/-- A run of `Mneg` on the environment `[z := T]` contains a strictly cheaper
run of `T` on that same environment. -/
theorem ircNeg_inner {δ : Nat → Tree} {T r : Tree} {m : Nat}
    (h : EvalC (ircC δ ircNegTm) (.fork .leaf T) r m) :
    ∃ b k, EvalC T (.fork .leaf T) b k ∧ k < m := by
  simp only [ircNegTm] at h
  rw [ircC_ite] at h
  cases h with
  | s h1 h2 h3 =>
    cases h1 with
    | s k1 k2 k3 =>
      rw [ircC_letbox] at k2
      cases k2 with
      | s j1 j2 j3 =>
        cases j1 with
        | s i1 i2 i3 =>
          cases i1
          rw [ircC_v] at i2
          have eT := i2.eval.det (ircProj_eval_zero _ _)
          subst eT
          have e1 := i3.eval.det (ircBuild_eval δ _ (ircTmpl (.mv 0)))
          subst e1
          have e2 := j2.eval.det (idT_eval _)
          subst e2
          exact ⟨_, _, j3, by omega⟩

/-- **The fixed point of code-level negation never returns**, on any
environment: `fix z in (if (let box u ⇐ z in u) then false else true)`. -/
theorem ircFixNeg_diverges (δ : Nat → Tree) (γ r : Tree) :
    ¬ Eval (ircC δ (.fix .bool ircNegTm)) γ r := by
  intro h
  have key : ∀ n k b, k ≤ n →
      EvalC (ircC δ (.fix .bool ircNegTm)) (.fork .leaf (ircC δ (.fix .bool ircNegTm))) b k →
        False := by
    intro n
    induction n with
    | zero => intro k b hk hb; have := hb.pos; omega
    | succ n ih =>
      intro k b hk hb
      obtain ⟨m', hm', hlt⟩ := ircFix_unfoldC hb
      obtain ⟨b', k', hk', hlt'⟩ := ircNeg_inner hm'
      exact ih k' b' (by omega) hk'
  obtain ⟨m, hm⟩ := h.cost
  obtain ⟨m', hm', _⟩ := ircFix_unfoldC hm
  obtain ⟨b, k, hk, _⟩ := ircNeg_inner hm'
  exact key k k b (Nat.le_refl k) hk

end TreeCalculus

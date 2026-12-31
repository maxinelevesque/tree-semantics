/-
# Forming dependent types on a hypothesis, forging, and the eliminator branch

disp checks `c : Pi Guard A B` by forming the codomain `B h` on a hypothesis
`h` and checking `c h` against it. The value side runs on the walker that
`WalkModel` and the symbolic machine (`SymMachine`, `SymSearch`) model. The
codomain is formed by a second walker, `form` (`walk_open`, kernel.disp:469),
which decides `tree_eq` natively (`native_teq`) and answers `is_neutral`
truthfully (`honest_is_neutral`). So a codomain that compares `h` is formed
at whatever the stand-in compares as. `Pi Guard Nat ({n} => Eq Bool (tree_eq n zero) false)`
is then accepted with `{n} => refl`, though it is false at `zero` (row B of
docs/out/for-disp/kernel-soundness-note.md). The stand-ins are also ordinary
trees that user code can write out (row C). And the walker's eliminator branch
passes the eliminator head where the fixed point is meant (row D). None of
these was statable on the earlier models, which had no dependent types, no
provenance and no eliminators. This module adds the three.

Types are trees in a small universe: `False`, `Tree`, and `Eq a b` with
`refl = △`. A family `B` is a program that computes a type from the argument,
and `PiHolds A B c` says that `c : Π (x : A). B x` holds at every member, as
partial correctness. The native former runs the family on the tree that
stands for the hypothesis. The symbolic former runs the family and the body
together on a symbol, by the symbolic machine and its splitting search. There
`tree_eq h zero` is a triage that needs `h`, so the search splits `h` there.
`tree_eq` with a hypothesis operand is also modelled as an operation, in a
three-valued form and in disp's native two-valued form.

* `TyMem`, `PiHolds`, `pairT`, `eqFam`, `isZeroT`   types as trees, the dependent function
                                    type, families, and `tree_eq · zero` as a program
* `NativeAccepts`, `nativePi`, `native_body_sound`   the native former: the codomain formed on
                                    the hypothesis's encoding, the body checked soundly against it
* `rowB_native`                     **row B: the native former accepts
                                    `Π n. Eq Bool (tree_eq n zero) false` and
                                    `Π n. if (tree_eq n zero) { False } else { Tree }`, both false
                                    at `zero`**
* `native_unsound`                  **the native former is unsound whatever the encoding**: for
                                    every tree standing for a `Nat` hypothesis, a family at which
                                    it accepts a claim false at `zero` or `1`
* `symPi`, `symPi_sound`, `symPi_total`, `symPi_refuted`   **the symbolic former is sound**: a
                                    `Π` claim it proves holds at every member (totally, if no
                                    call was made), and a refutation is a ground counterexample
* `rowB_symbolic`, `rowB_needs`     the symbolic former refutes both row-B claims at `zero`; the
                                    family needs `h` where it compares it
* `depFam`, `dep_symbolic`, `dep_holds`   a true dependent claim,
                                    `Π n. if (tree_eq n zero) { Tree } else { Eq Bool (tree_eq n zero) false }`,
                                    proved by splitting, on naturals and on all trees
* `Tri`, `teqV`, `teqV_sound`       **`tree_eq` with a hypothesis operand, three-valued, is
                                    sound**: what it decides holds at every typed filling
* `teqV_hyp`, `teqV_split`          a `Nat` hypothesis against a natural is undecided; after the
                                    split, `tree_eq h zero` is decided on each branch
* `teqN`, `teqN_unsound`            **disp's native two-valued `tree_eq` is unsound for every
                                    encoding**: some natural compares the other way
* `Held`, `rowB'_native`, `no_neutrality_reader`   row B′: the honest `is_neutral` answers
                                    `true` on the stand-in and `false` on every member; a program
                                    run on a symbol that answers a known tree answers it wherever it
                                    finishes on a tree
* `TreeAccepts`, `forge_indistinguishable`, `forge_dilemma`   **row C: when stand-ins are trees,
                                    any judge of trees, provenance checks included, that accepts
                                    the identity at `A → A` accepts `K e`, which, when `e ∉ A`,
                                    is not a member**
* `pendingEnc`, `forgeOp`, `forge_pending`   row C, `Eq Tree (g n) (wait g n)`: a user program
                                    writes out the walker's stand-in for a pending `g h`, and
                                    differs from the real `g n` at every `n`
* `smRun_syms`, `smRun_calls_syms`, `program_syms`   **a run of the symbolic machine never makes
                                    a symbol**: every symbol in where it stops and in the calls
                                    it makes was in its start; a program's are its input's
* `program_ground`, `no_tree_is_a_symbol`, `forge_symbolic`   with no input symbol nothing a
                                    program produces depends on the filling; no tree is a symbol;
                                    the forged `K e` stays `Open` where the identity is proved
* `elimHead`, `elimHead_eval`       disp's eliminator head, `λx. fix e x`: it answers as the fixed
                                    point on every argument
* `WalkerElim`, `FixedElim`, `fixedElim_iff`   the walker's eliminator branch (the step applied
                                    to the head) and the corrected one (applied to the fixed
                                    point); **the corrected branch builds exactly what the real
                                    application builds**
* `elimHead_ne_fixOf`, `lam_env`, `rowD`   **row D: for every step whose partial keeps `self`,
                                    the walker's branch builds a different tree from the real
                                    one**
* `natRecStep`, `natRec_rowD`, `natRec_samples`   a minimal `nat_rec`: its walker partial and
                                    real partial differ as trees at every scrutinee, and agree on
                                    `zero`, `1`, `2` when run

Not proved here. The universe of types is three shapes of tree (`False`,
`Tree`, `Eq a b`), not disp's type codes; nested `Π` in a codomain, `Point`,
`canon` and the equation ledger are not modelled. The native former is disp's
evaluator run on the stand-in, not disp's `walk_open`. Its `tree_eq` with a
hypothesis operand is a triage against `zero` (`isZeroT`, which is
`tree_eq · zero` on every tree), so `rowB_native` covers comparisons against
`zero` and, through `native_unsound`, every encoding. The other row-B
instances (`tree_eq n 1`, `tree_eq n (elim_id n)`, hypotheses of other types)
are not modelled. `hypEnc` is `WalkModel`'s schematic `dispEnc`, not disp's
`make_hyp` tree. The symbolic former runs the family and the body as one
program, `pairT B c`; disp forms the codomain and then judges the body. Its
types are judged only when known, or when the codomain is `Tree`. It splits
the hypothesis by the tables of `Nat`, `Bool` and `Tree`, and a `Π` over an
arrow or quotient code is not split. `Proved` means partial correctness, and totality only
for proofs that made no call. `teqV` is `teq_decide_at` without the ledger
(`eq_congr`) and without probing the members of a finite type (`teq_one`); it
is not complete, and only `tree_eq h zero` is shown decided after one split.
Row B′ is stated over `Held`, not on a walker. `no_neutrality_reader` covers
programs, while disp's `is_neutral` is a primitive. For row C, `TreeAccepts`
runs the program with disp's evaluator on the encoding, not with disp's value
walker; the identity and `K e` answer `e` on every walker, and the judge `J`
sees only the result tree. Disp's `make_hyp` history and `hyp_ok` are not
modelled concretely: any provenance check on the result tree is a `J`.
`smRun_syms` says no symbol is made. It does not say that a value with no
symbol is syntactically `known`, or that no neutral appears. `program_ground`
is independence from the filling of symbols, for fixed answers of calls. Row
D is machine-free. The general theorems use the evaluator without the
K-discard (`Eval`), and the samples use disp's evaluator. The walker's branch
is modelled by evaluation, not by the walker. `elimHead` is `λx. fixT e x`,
not disp's `wait elim_marker` tree. Arity, `Elim` frames, `elim_stuck` and
`Acc` are not modelled. That the walker's partial and the real partial agree
on every argument is checked on three scrutinees with one base and step, not
proved. It needs the step to use `self` only by applying it, and a general
tree may inspect `self`.

Quotient codes `quot base nf` (`SymMachine`) are treated as their base: a
member of a quotient is a member of its base, so `PiHolds (quot b nf) B c` is
`PiHolds b B c`, the family and the body are not required to respect the
quotient's relation, and the theorems stated for every code (`symPi_sound`,
`symPi_total`, `symPi_refuted`, `teqV_sound`, `no_neutrality_reader`,
`forge_dilemma`, `program_syms`) hold at them unchanged. A quotient symbol has
no split table: the symbolic former does not split it, a family that reads its shape
is stuck, and `teqV` never finds one outside its code. `memB_complete` and
`no_tree_is_a_symbol` are about codes with a split table, which excludes
quotients as it excludes arrows.
-/
import TreeCalculus.SymSearch
import TreeCalculus.WalkModel
import TreeCalculus.Guarded

namespace TreeCalculus
namespace Tree
namespace FormWalk
open SymM Expr

/-! ## Types as trees, and dependent function types -/

/-- disp's `true`, `△`. -/
def trueT : Tree := .leaf

/-- disp's `false`, `△ △`. -/
def falseT : Tree := .stem .leaf

/-- Membership in a type given as a tree, in a small universe: `△` is `False`
(no members), a stem `△ u` is `Tree` (every tree is a member), and a fork
`△ a b` is `Eq a b`, whose one member `refl = △` is there when `a` and `b` are
the same tree. -/
def tyMemB : Tree → Tree → Bool
  | .leaf, _ => false
  | .stem _, _ => true
  | .fork a b, v => a == b && v == .leaf

/-- `v` is a member of the type `T`. -/
def TyMem (T v : Tree) : Prop := tyMemB T v = true

instance (T v : Tree) : Decidable (TyMem T v) := inferInstanceAs (Decidable (tyMemB T v = true))

/-- The type `Eq a b`. -/
def eqTy (a b : Tree) : Tree := .fork a b

/-- The type `False`. -/
def falseTy : Tree := .leaf

/-- The type `Tree`. -/
def treeTy : Tree := .stem .leaf

/-- `refl`, the member of `Eq a a`. -/
def reflT : Tree := .leaf

/-- The proof `{_} => refl`, the constant function `△ △ △`. -/
def reflFn : Tree := .fork .leaf reflT

/-- A type every value is a member of (`Tree`). -/
def allTy : Tree → Bool
  | .stem _ => true
  | _ => false

/-- Every tree is a member of `Tree`. -/
theorem tyMem_of_allTy {T : Tree} (h : allTy T = true) (v : Tree) : TyMem T v := by
  cases T <;> simp_all [allTy, TyMem, tyMemB]

/-- **The dependent function type, as partial correctness.** `c : Π (x : A). B x`
holds when, on every member `n` of `A`, wherever disp's evaluator finishes the
family `B` on `n` with a type `T` and the body `c` on `n` with a value `v`, `v`
is a member of `T`. The family is a program that computes a type from the
argument. -/
def PiHolds (A : Code) (B c : Tree) : Prop :=
  ∀ n, A.Mem n → ∀ T v k₁ k₂, EvalDisp B n T k₁ → EvalDisp c n v k₂ → TyMem T v

/-- One failing member refutes a `Π` claim. -/
theorem not_piHolds {A : Code} {B c n T v : Tree} {k₁ k₂ : Nat} (hn : A.Mem n)
    (hB : EvalDisp B n T k₁) (hc : EvalDisp c n v k₂) (hT : ¬ TyMem T v) : ¬ PiHolds A B c :=
  fun h => hT (h n hn T v k₁ k₂ hB hc)

/-! ### Building families -/

/-- `λx. △ (B x) (c x)`, as `S (S (K △) B) c`: the pair of the family's type and
the body's value, run together. -/
def pairT (B c : Tree) : Tree := .fork (.stem (.fork (.stem (.fork .leaf .leaf)) B)) c

/-- The family `λx. Eq (f x) k`. -/
def eqFam (f k : Tree) : Tree := pairT f (.fork .leaf k)

/-- The first branch of `pairT` builds the stem `△ (B x)`. -/
theorem pairT_head {B n T : Tree} (h : EvalD B n T) :
    EvalD (.fork (.stem (.fork .leaf .leaf)) B) n (.stem T) :=
  .s (.k _ _) (fun _ e => by cases e) h (.leaf _)

/-- Running the pair: the family's type and the body's value, side by side. -/
theorem pairT_eval {B c n T v : Tree} (hB : EvalD B n T) (hc : EvalD c n v) :
    EvalD (pairT B c) n (.fork T v) :=
  .s (pairT_head hB) (fun _ e => by cases e) hc (.stem _ _)

/-- The first branch of `pairT` can only build the stem `△ (B x)`. -/
theorem pairT_head_inv {B n R : Tree} (h : EvalD (.fork (.stem (.fork .leaf .leaf)) B) n R) :
    ∃ T, EvalD B n T ∧ R = .stem T := by
  cases h with
  | sk h1 => cases h1
  | s h1 _ h2 h3 =>
    cases h1
    cases h3
    exact ⟨_, h2, rfl⟩

/-- Running the pair runs the family and the body. -/
theorem pairT_inv {B c n R : Tree} (h : EvalD (pairT B c) n R) :
    ∃ T v, EvalD B n T ∧ EvalD c n v ∧ R = .fork T v := by
  cases h with
  | sk h1 =>
    obtain ⟨T, _, e⟩ := pairT_head_inv h1
    cases e
  | s h1 _ h2 h3 =>
    obtain ⟨T, hT, rfl⟩ := pairT_head_inv h1
    cases h3
    exact ⟨T, _, hT, h2, rfl⟩

/-- `λx. Eq (f x) k` on `n` forms `Eq (f n) k`. -/
theorem eqFam_eval {f k n r : Tree} (h : EvalD f n r) : EvalD (eqFam f k) n (eqTy r k) :=
  pairT_eval h (.k _ _)

/-- `{_} => refl` answers `refl`. -/
theorem reflFn_eval (n : Tree) : EvalD reflFn n reflT := .k _ _

/-- disp's `tree_eq n zero`, on every tree: the triage
`△ (△ true (K false)) (K (K false))`, which answers `true` on `△` and `false`
on every stem and fork. -/
def isZeroT : Tree := .fork (.fork trueT (.fork .leaf falseT)) (.fork .leaf (.fork .leaf falseT))

/-- disp's booleans of a test. -/
def boolT (b : Bool) : Tree := if b then trueT else falseT

/-- `isZeroT` is `tree_eq · zero` on every tree. -/
theorem isZeroT_eval (n : Tree) : EvalD isZeroT n (boolT (n == .leaf)) := by
  cases n with
  | leaf => exact .tleaf _ _ _
  | stem u => exact .tstem (.k _ _)
  | fork u v => exact .tfork (.k _ _) (.k _ _)

/-! ## The native former: the codomain formed on the hypothesis's encoding -/

/-- The check of a body against one fixed codomain `T`: a known value must be
a member, and any value is a member of `Tree`. -/
def tyV (T : Tree) : Val → Bool
  | .known v => tyMemB T v
  | _ => allTy T

/-- The check against a fixed codomain is stable. -/
theorem tyV_stable (T : Tree) : Stable (tyV T) (TyMem T) := by
  intro v h σ φ _ _
  cases v with
  | known t => exact h
  | _ => exact tyMem_of_allTy h _

/-- **The native former** (disp's `form` walker, `walk_open` with `native_teq`
and `honest_is_neutral`, kernel.disp:414–469): the codomain is formed by running
the family on the tree `e` that stands for the hypothesis, and the body is then
checked against that one codomain. The body's check here is the proved
symbolic search, so only the formation is in question. -/
def NativeAccepts (fuel depth : Nat) (e : Tree) (A : Code) (B c : Tree) : Prop :=
  ∃ T k b, EvalDisp B e T k ∧ checkClaim (tyV T) fuel depth c A = .proved b

/-- Whether a verdict is `Proved`. -/
def isProved : Verdict → Bool
  | .proved _ => true
  | _ => false

/-- The native former, with fuel. -/
def nativePi (fuel depth : Nat) (e : Tree) (A : Code) (B c : Tree) : Bool :=
  match runDisp fuel B e with
  | some (T, _) => isProved (checkClaim (tyV T) fuel depth c A)
  | none => false

/-- What `nativePi` accepts, `NativeAccepts` accepts. -/
theorem nativePi_accepts {fuel depth : Nat} {e : Tree} {A : Code} {B c : Tree}
    (h : nativePi fuel depth e A B c = true) : NativeAccepts fuel depth e A B c := by
  unfold nativePi at h
  split at h
  · rename_i T k hr
    cases hv : checkClaim (tyV T) fuel depth c A with
    | proved b => exact ⟨T, k, b, runDisp_sound _ _ _ _ _ hr, hv⟩
    | _ => simp [hv, isProved] at h
  · cases h

/-- **The body is checked soundly against the codomain the native former
forms**: on every member `n`, a finishing body answers a member of `B e`. The
fault is the codomain: `B e` is not `B n`. -/
theorem native_body_sound {fuel depth : Nat} {e : Tree} {A : Code} {B c : Tree}
    (h : NativeAccepts fuel depth e A B c) :
    ∃ T k, EvalDisp B e T k ∧ ∀ n, A.Mem n → ∀ v k', EvalDisp c n v k' → TyMem T v := by
  obtain ⟨T, k, b, hB, hc⟩ := h
  exact ⟨T, k, hB, fun n hn v k' hv => checkClaim_proved hc (tyV_stable T) hn hv⟩

/-! ### Row B: a codomain that compares the hypothesis -/

/-- **Row B**, `{n} => Eq Bool (tree_eq n zero) false`. -/
def rowB : Tree := eqFam isZeroT falseT

/-- disp's `{n} => if (tree_eq n zero) { False } else { Tree }`, with the test
and the `if` fused into one triage: `False` on `△`, `Tree` on every stem and
fork. -/
def rowBIf : Tree := .fork (.fork falseTy (.fork .leaf treeTy)) (.fork .leaf (.fork .leaf treeTy))

/-- The tree that stands for hypothesis `0` under `WalkModel`'s schematic
encoding `dispEnc`, `△ (△ △) △`: a fork, as disp's stand-ins are. -/
def hypEnc : Tree := .fork (dispEnc.hole 0).1 (dispEnc.hole 0).2

/-- The stand-in, written out. -/
theorem hypEnc_eq : hypEnc = .fork (.stem .leaf) .leaf := rfl

/-- At `zero`, the row-B family forms `Eq Bool true false`. -/
theorem rowB_zero : EvalD rowB .leaf (eqTy trueT falseT) := eqFam_eval (isZeroT_eval _)

/-- **The native former is unsound: row B.** On the stand-in `hypEnc`, the
native former forms `Eq Bool false false` and accepts `{n} => refl` at
`Π (n : Nat). Eq Bool (tree_eq n zero) false`, and it accepts `{_} => t` at
`Π (n : Nat). if (tree_eq n zero) { False } else { Tree }`. Both claims are
false at `zero`. -/
theorem rowB_native :
    nativePi 20 3 hypEnc .nat rowB reflFn = true ∧ ¬ PiHolds .nat rowB reflFn ∧
    nativePi 20 3 hypEnc .nat rowBIf reflFn = true ∧ ¬ PiHolds .nat rowBIf reflFn := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · obtain ⟨k₁, h₁⟩ := rowB_zero.disp
    obtain ⟨k₂, h₂⟩ := (reflFn_eval .leaf).disp
    exact not_piHolds IsNat.zero h₁ h₂ (by decide)
  · obtain ⟨k₁, h₁⟩ := (EvalD.tleaf falseTy (.fork .leaf treeTy) (.fork .leaf (.fork .leaf treeTy)) :
      EvalD rowBIf .leaf falseTy).disp
    obtain ⟨k₂, h₂⟩ := (reflFn_eval .leaf).disp
    exact not_piHolds IsNat.zero h₁ h₂ (by decide)

/-- **The native former is unsound whatever the hypothesis's encoding.** For
every tree `e` standing for a `Nat` hypothesis there is a family,
`{n} => Eq Bool (tree_eq n zero) k` with `k` the answer at `e`, at which the
native former accepts `{n} => refl`, and the claim is false at `zero` or at
`succ zero`: a two-valued `tree_eq` answers at the encoding, and some member
answers the other way. -/
theorem native_unsound (e : Tree) :
    ∃ k, NativeAccepts 20 3 e .nat (eqFam isZeroT k) reflFn ∧
      ¬ PiHolds .nat (eqFam isZeroT k) reflFn := by
  refine ⟨boolT (e == .leaf), ?_, ?_⟩
  · obtain ⟨K, hK⟩ := (eqFam_eval (k := boolT (e == .leaf)) (isZeroT_eval e)).disp
    refine ⟨_, K, true, hK, ?_⟩
    cases e == .leaf <;> decide
  · cases he : e == .leaf
    · obtain ⟨k₁, h₁⟩ := (eqFam_eval (k := boolT false) (isZeroT_eval .leaf)).disp
      obtain ⟨k₂, h₂⟩ := (reflFn_eval .leaf).disp
      exact not_piHolds IsNat.zero h₁ h₂ (by decide)
    · obtain ⟨k₁, h₁⟩ := (eqFam_eval (k := boolT true) (isZeroT_eval oneD)).disp
      obtain ⟨k₂, h₂⟩ := (reflFn_eval oneD).disp
      exact not_piHolds (IsNat.succ IsNat.zero) h₁ h₂ (by decide)

/-! ## The symbolic former: the codomain formed by the symbolic machine -/

/-- The check on `△ T v`, the codomain paired with the body's value: a known
pair whose value is a member, or a known `Tree` codomain with any value. A
codomain left symbolic is not accepted: the search splits a symbol where the
family needs it, and what stays undecided stays `Open`. -/
def piV : Val → Bool
  | .known (.fork T v) => tyMemB T v
  | .hfork (.known T) _ => allTy T
  | _ => false

/-- What `piV` accepts: a codomain paired with one of its members. -/
def PiP (R : Tree) : Prop := ∃ T v, R = .fork T v ∧ TyMem T v

/-- The pair check is stable: what it accepts is a codomain with a member, at every typed filling. -/
theorem piV_stable : Stable piV PiP := by
  intro v h σ φ _ _
  match v, h with
  | .known (.fork T w), h => exact ⟨T, w, rfl, h⟩
  | .hfork (.known T) w, h => exact ⟨T, inst σ φ w, rfl, tyMem_of_allTy h _⟩

/-- **The symbolic former**: the family and the body run together on a symbol
of the domain, by the symbolic machine and its search (`checkClaim`). The
symbol is not a tree, so the family cannot compare it, read its shape or ask
whether it is neutral; where the family needs it (a `tree_eq` with the
hypothesis as an operand, compiled to a triage), the machine stops with
`Need` and the search splits it by its code's table. -/
def symPi (fuel depth : Nat) (A : Code) (B c : Tree) : Verdict :=
  checkClaim piV fuel depth (pairT B c) A

/-- **The symbolic former is sound.** A `Π` claim it proves holds at every
member of the domain (as partial correctness). -/
theorem symPi_sound {fuel depth : Nat} {A : Code} {B c : Tree} {b : Bool}
    (h : symPi fuel depth A B c = .proved b) : PiHolds A B c := by
  intro n hn T v k₁ k₂ hB hc
  obtain ⟨K, hK⟩ := (pairT_eval hB.evalD hc.evalD).disp
  obtain ⟨T', v', hR, hT⟩ := checkClaim_proved h piV_stable hn hK
  cases hR
  exact hT

/-- **Proved without calls, it is total**: on every member the family and the
body finish, and the body's value is a member of the family's type. -/
theorem symPi_total {fuel depth : Nat} {A : Code} {B c : Tree}
    (h : symPi fuel depth A B c = .proved true) :
    ∀ n, A.Mem n → ∃ T v k₁ k₂, EvalDisp B n T k₁ ∧ EvalDisp c n v k₂ ∧ TyMem T v := by
  intro n hn
  obtain ⟨R, K, hK, T, v, rfl, hT⟩ := checkClaim_total h piV_stable hn
  obtain ⟨T', v', hB, hc, e⟩ := pairT_inv hK.evalD
  cases e
  obtain ⟨k₁, hB'⟩ := hB.disp
  obtain ⟨k₂, hc'⟩ := hc.disp
  exact ⟨T, v, k₁, k₂, hB', hc', hT⟩

/-- **A refutation is a ground counterexample**: a member on which the family
and the body finish and the value is not a member of the type. -/
theorem symPi_refuted {fuel depth : Nat} {A : Code} {B c t : Tree}
    (h : symPi fuel depth A B c = .refuted t) :
    A.Mem t ∧ ∃ T v k₁ k₂, EvalDisp B t T k₁ ∧ EvalDisp c t v k₂ ∧ ¬ TyMem T v := by
  obtain ⟨ht, r, k, hr, hc⟩ := checkClaim_refuted h
  obtain ⟨T, v, hB, hcv, rfl⟩ := pairT_inv hr.evalD
  obtain ⟨k₁, hB'⟩ := hB.disp
  obtain ⟨k₂, hc'⟩ := hcv.disp
  refine ⟨ht, T, v, k₁, k₂, hB', hc', fun hm => ?_⟩
  simp only [piV] at hc
  rw [hm] at hc
  cases hc

/-- **Row B, symbolically.** The symbolic former refutes both row-B claims at
`zero`, where the native former accepted them. -/
theorem rowB_symbolic :
    symPi 30 3 .nat rowB reflFn = .refuted .leaf ∧
    symPi 30 3 .nat rowBIf reflFn = .refuted .leaf := by
  refine ⟨by decide, by decide⟩

/-- The symbol a run stopped for, if it stopped at `Need`. -/
def needsOf : Outcome → Option SymId
  | .need s _ => some s
  | _ => none

/-- **Formation needs the hypothesis where the family compares it.** Run on a
`Nat` symbol, `tree_eq h zero` and the row-B family stop with `Need h`: the
machine neither answers from an encoding nor guesses. -/
theorem rowB_needs :
    needsOf (smRun 30 (.run (.known isZeroT) (.sym .nat 0) [])).out = some (.nat, 0) ∧
    needsOf (smRun 30 (.run (.known rowB) (.sym .nat 0) [])).out = some (.nat, 0) := by
  refine ⟨by decide, by decide⟩

/-- `{b, X, Y} => if b { X } else { Y }` on disp's booleans: the triage
`△ (△ K (K (K I))) △`. -/
def iteT : Tree := .fork (.fork (.stem .leaf) (.fork .leaf (.fork .leaf dispI))) .leaf

/-- A codomain that needs the split:
`{n} => if (tree_eq n zero) { Tree } else { Eq Bool (tree_eq n zero) false }`,
compiled by `Expr.lam`. -/
def depFam : Tree :=
  lam ρ0 (.app (.app (.app (.const iteT) (.app (.const isZeroT) (.var none))) (.const treeTy))
    (.app (.app (.const .leaf) (.app (.const isZeroT) (.var none))) (.const falseT)))

/-- **A true dependent claim, proved by splitting.** `{n} => refl` at
`Π (n : Nat). if (tree_eq n zero) { Tree } else { Eq Bool (tree_eq n zero) false }`:
the family needs `n` at the `tree_eq`, the search splits it into `zero` and
`succ n'`, and each branch is decided. The claim holds on every natural, and
on every tree. -/
theorem dep_symbolic :
    symPi 40 3 .nat depFam reflFn = .proved true ∧
    symPi 40 3 .tree depFam reflFn = .proved true := by
  refine ⟨by decide, by decide⟩

theorem dep_holds (n : Tree) (hn : IsNat n) :
    ∃ T v k₁ k₂, EvalDisp depFam n T k₁ ∧ EvalDisp reflFn n v k₂ ∧ TyMem T v :=
  symPi_total dep_symbolic.1 n hn

/-! ## `tree_eq` with a hypothesis operand, as an operation -/

/-- The answers of a three-valued `tree_eq`. -/
inductive Tri where
  | eq
  | ne
  | undecided
  deriving DecidableEq, Repr

/-- The tree a partly-known value stands for when it has no symbol and no
neutral in it. -/
def ground : Val → Option Tree
  | .known t => some t
  | .hstem a => (ground a).map .stem
  | .hfork a b =>
    match ground a, ground b with
    | some s, some t => some (.fork s t)
    | _, _ => none
  | _ => none

/-- A ground value is its tree, for every filling. -/
theorem ground_inst {σ φ} : ∀ {v : Val} {t : Tree}, ground v = some t → inst σ φ v = t
  | .known _, _, h => by simp [ground] at h; exact h
  | .hstem a, t, h => by
    simp only [ground, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    simp [inst, ground_inst hs]
  | .hfork a b, t, h => by
    simp only [ground] at h
    split at h
    · rename_i s u ha hb
      cases h
      simp [inst, ground_inst ha, ground_inst hb]
    · cases h
  | .sym _ _, _, h => by simp [ground] at h
  | .app _ _, _, h => by simp [ground] at h

/-- The constructor of a shape. -/
def shapeTag : VShape → Nat
  | .leaf => 0
  | .stem _ => 1
  | .fork _ _ => 2

/-- A data symbol against a ground tree that is not a member of its code. -/
def outside : Val → Val → Bool
  | .sym c _, b =>
    match ground b with
    | some t => c.splits && !c.memB t
    | none => false
  | _, _ => false

/-- **`tree_eq` with a hypothesis operand, three-valued**, modelled on disp's
`teq_decide_at` in the `Guard` tier (kernel.disp:391–405) without its equation
ledger and without probing the members of a finite type: equal when the two
values are the same; decided when both are ground; different when a data
symbol meets a ground tree outside its code; undecided otherwise. One rule is
not disp's: values whose known shapes have different constructors are
different. It never looks at what a symbol is filled with. -/
def teqV (a b : Val) : Tri :=
  if a = b then .eq else
  match ground a, ground b with
  | some s, some t => if s = t then .eq else .ne
  | _, _ =>
    match view a, view b with
    | some sa, some sb => if shapeTag sa = shapeTag sb then .undecided else .ne
    | _, _ => if outside a b || outside b a then .ne else .undecided

/-- At a data code, membership as a test is complete. -/
theorem memB_complete {c : Code} (hc : c.splits = true) {t : Tree} (ht : c.Mem t) :
    c.memB t = true := by
  cases c with
  | nat => exact isNatB_iff.2 ht
  | bool =>
    rcases ht with rfl | rfl <;> rfl
  | tree => rfl
  | arr _ _ | quot _ _ => simp [Code.splits] at hc

/-- A data symbol is never a tree outside its code, at a typed filling. -/
theorem outside_sound {σ φ} (hσ : SymM.Typed σ) {a b : Val} (h : outside a b = true) :
    inst σ φ a ≠ inst σ φ b := by
  match a, h with
  | .sym c n, h =>
    simp only [outside] at h
    split at h
    · rename_i t hb
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      intro e
      simp only [inst] at e
      rw [ground_inst hb] at e
      have := memB_complete h.1 (e ▸ hσ c n)
      rw [h.2] at this
      cases this
    · cases h

/-- Values whose shapes have different constructors differ at every filling. -/
theorem tag_ne {σ φ} {a b : Val} {sa sb : VShape} (ha : view a = some sa) (hb : view b = some sb)
    (h : shapeTag sa ≠ shapeTag sb) : inst σ φ a ≠ inst σ φ b := by
  cases sa <;> cases sb <;> simp only [shapeTag] at h <;>
    first
    | exact absurd rfl h
    | (rw [view_leaf ha] <;> first
        | (rw [view_stem hb]; exact Tree.noConfusion)
        | (rw [view_fork hb]; exact Tree.noConfusion))
    | (rw [view_stem ha] <;> first
        | (rw [view_leaf hb]; exact Tree.noConfusion)
        | (rw [view_fork hb]; exact Tree.noConfusion))
    | (rw [view_fork ha] <;> first
        | (rw [view_leaf hb]; exact Tree.noConfusion)
        | (rw [view_stem hb]; exact Tree.noConfusion))

/-- **The three-valued `tree_eq` is sound**: whatever it decides holds for
every typed filling of the symbols and every answer of the neutrals. -/
theorem teqV_sound {σ φ} (hσ : SymM.Typed σ) (a b : Val) :
    (teqV a b = .eq → inst σ φ a = inst σ φ b) ∧ (teqV a b = .ne → inst σ φ a ≠ inst σ φ b) := by
  unfold teqV
  split
  · rename_i e
    subst e
    exact ⟨fun _ => rfl, (fun h => by cases h)⟩
  · split
    · rename_i s t ha hb
      rw [ground_inst ha, ground_inst hb]
      split
      · rename_i e
        exact ⟨fun _ => e, (fun h => by cases h)⟩
      · rename_i e
        exact ⟨(fun h => by cases h), fun _ => e⟩
    · split
      · rename_i sa sb ha hb
        split
        · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        · rename_i e
          exact ⟨(fun h => by cases h), fun _ => tag_ne ha hb e⟩
      · split
        · rename_i h
          refine ⟨(fun h' => by cases h'), fun _ => ?_⟩
          rcases Bool.or_eq_true_iff.1 h with h | h
          · exact outside_sound hσ h
          · exact fun e => outside_sound hσ h e.symm
        · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- **A `Nat` hypothesis against a natural is undecided**: the three-valued
`tree_eq` does not answer where the members disagree. -/
theorem teqV_hyp {k : Nat} {t : Tree} (ht : IsNat t) : teqV (.sym .nat k) (.known t) = .undecided := by
  have hb : isNatB t = true := isNatB_iff.2 ht
  simp [teqV, ground, view, outside, Code.splits, Code.memB, hb]

/-- **Splitting decides it.** After the split of the hypothesis into `zero` and
`succ n'`, `tree_eq h zero` is equal on the first branch and different on the
second; a ground tree outside the code is different at once. -/
theorem teqV_split :
    teqV (.known .leaf) (.known .leaf) = .eq ∧
    teqV (.hfork (.known .leaf) (.sym .nat 1)) (.known .leaf) = .ne ∧
    teqV (.sym .nat 0) (.known (.stem .leaf)) = .ne := by
  refine ⟨by decide, by decide, by decide⟩

/-- **disp's native `tree_eq` on the form side** (`native_teq`): the form walker
holds the tree `e` that stands for the hypothesis, and compares it. Two-valued. -/
def teqN (e t : Tree) : Bool := e == t

/-- **The native, two-valued `tree_eq` is unsound, whatever the encoding.** For
every tree `e` standing for a `Nat` hypothesis and every natural `t`, some
natural `n` compares with `t` the other way from `e`. -/
theorem teqN_unsound (e : Tree) {t : Tree} (ht : IsNat t) :
    ∃ n, IsNat n ∧ teqN e t ≠ (n == t) := by
  by_cases he : e = t
  · subst he
    by_cases h0 : e = .leaf
    · subst h0
      exact ⟨oneD, IsNat.succ IsNat.zero, by decide⟩
    · exact ⟨.leaf, IsNat.zero, by simp [teqN, Ne.symm h0]⟩
  · exact ⟨t, ht, by simp [teqN, he]⟩

/-! ### Row B′: the neutrality reader -/

/-- What the `form` walker holds for the bound variable: a stand-in (its
encoding), or, at a member, the member itself. -/
inductive Held where
  | standIn (e : Tree)
  | value (t : Tree)

/-- An abstract neutrality reader, modelled on disp's `honest_is_neutral` on
the form side: it answers truthfully about what is held, `true` on a
stand-in and `false` on every value. (disp's own `is_neutral` is a tree
predicate, `has_sig hyp_sig`; this abstracts it to the distinction between a
neutral stand-in and non-neutral members.) -/
def isNeutralHonest : Held → Bool
  | .standIn _ => true
  | .value _ => false

/-- **Row B′, abstractly.** With the abstract neutrality reader, the codomain
`Eq Bool (is_neutral n) true` formed on the stand-in is inhabited by `refl`,
and formed at any member it is not. So a former that checks `{n} => refl`
against the codomain formed on the stand-in would accept a claim false at every
member; the checking judgement itself is not formalized here. -/
theorem rowB'_native (e : Tree) :
    TyMem (eqTy (boolT (isNeutralHonest (.standIn e))) trueT) reflT ∧
    ∀ n, ¬ TyMem (eqTy (boolT (isNeutralHonest (.value n))) trueT) reflT :=
  ⟨rfl, fun _ => by simp only [isNeutralHonest]; decide⟩

/-- **The symbolic machine has no neutrality reader.** If a program, run on a
symbol, finishes with a known tree `r`, then on every tree `t` (every member of
every code) where disp's evaluator finishes, it answers `r` too, calls or no
calls. So no program answers one way on the hypothesis and the other way on the
members. -/
theorem no_neutrality_reader {fuel k : Nat} {P r : Tree} {c : Code} {n : Nat} {cs : List SymM.SCall}
    (h : smRun fuel (.run (.known P) (.sym c n) []) = ⟨.live (.done (.known r)), k, cs⟩)
    (t : Tree) {R : Tree} {K : Nat} (hE : EvalDisp P t R K) : R = r :=
  (smRun_evalDisp_truthful (σ := fun _ _ => t) h dispAns_truthful hE).1

/-! ## Forging (row C) -/

/-! ### Stand-ins that are trees can be forged -/

/-- A checker that sees trees: it runs the program on the tree `e` that stands
for the hypothesis and judges the result by `J`. `J` is arbitrary: a type's
recognizer, a signature test, a provenance check such as `hyp_ok`
(kernel.disp:870–896), or any combination. -/
def TreeAccepts (J : Tree → Bool) (e P : Tree) : Prop :=
  ∃ r k, EvalDisp P e r k ∧ J r = true

/-- The constant function `K e`. -/
def constT (e : Tree) : Tree := .fork .leaf e

/-- **A forged stand-in is indistinguishable.** The identity and the constant
function `K e` both answer `e` on `e`, so every judge of trees accepts one iff
it accepts the other. -/
theorem forge_indistinguishable (J : Tree → Bool) (e : Tree) :
    TreeAccepts J e dispI ↔ TreeAccepts J e (constT e) := by
  constructor
  · rintro ⟨r, k, h, hJ⟩
    obtain ⟨rfl, -⟩ := h.det (dispI_eval e)
    exact ⟨r, 1, .k _ _, hJ⟩
  · rintro ⟨r, k, h, hJ⟩
    obtain ⟨rfl, -⟩ := h.det (.k e e)
    exact ⟨r, 1, dispI_eval _, hJ⟩

/-- **The dilemma of stand-ins that are trees.** Let `e`, standing for a
hypothesis of code `A`, not be a member of `A` (the schematic stand-in
`hypEnc` is not a natural, `hypEnc_not_nat`). A checker of trees that accepts the
identity at `A → A`, which is a member, accepts `K e` too, which is not: its
value on every member is `e`. -/
theorem forge_dilemma (J : Tree → Bool) {A : Code} {e : Tree} (he : ¬ A.Mem e)
    (hI : TreeAccepts J e dispI) :
    TreeAccepts J e (constT e) ∧ Code.Mem (.arr A A) dispI ∧ ¬ Code.Mem (.arr A A) (constT e) :=
  ⟨(forge_indistinguishable J e).1 hI, dispI_mem A,
    fun h => he (h A.dflt (Code.mem_dflt A) e 1 (.k _ _))⟩

/-- The stand-in `hypEnc` is not a natural. -/
theorem hypEnc_not_nat : ¬ IsNat hypEnc := by
  intro h
  have := isNatB_iff.2 h
  simp [hypEnc, dispEnc, natTree, isNatB] at this

/-- The walker's stand-in for a pending operation `g` on an argument whose tree
is `a`, as `WalkModel`'s schematic `dispEnc` encodes it: `△ (△ g) (△ △ a)`. -/
def pendingEnc (g a : Tree) : Tree := .fork (.stem g) (.fork .leaf a)

/-- `pendingEnc` is `WalkModel`'s `encT dispEnc` of a pending operation on a tree. -/
theorem pendingEnc_dispEnc (g a : Tree) :
    (STree.encT dispEnc (.op g (STree.ofTree a)) : STree Nat Tree) =
      STree.ofTree (pendingEnc g a) := rfl

/-- A user program that writes the stand-in out, `{n} => wait g n` in the
model: `S (K (△ (△ g))) (△ △)`, which on `n` builds `△ (△ g) (△ △ n)`. -/
def forgeOp (g : Tree) : Tree := .fork (.stem (.fork .leaf (.stem (.stem g)))) (.stem .leaf)

/-- `forgeOp g` writes out the stand-in of `g n` on every `n`. -/
theorem forgeOp_eval (g n : Tree) : EvalD (forgeOp g) n (pendingEnc g n) :=
  .s (.k _ _) (fun _ e => by cases e) (.stem _ _) (.stem _ _)

/-- **Row C, `Eq Tree (g n) (wait g n)`, in the model.** Take the pending
operation `K` as a stub for disp's `tree_eq`, and assume (as disp's walker
does, but not derived here from a walker run) that the pending `K h` is held
as the schematic stand-in `pendingEnc K e`. The user program `forgeOp K` builds
that same tree, so a comparison of trees would say they are equal; at every
`n`, the real `K n` and `forgeOp K n` are different trees. No checker
judgement connecting the two is formalized. -/
theorem forge_pending (e : Tree) :
    (∃ k, EvalDisp (forgeOp (.stem .leaf)) e (pendingEnc (.stem .leaf) e) k) ∧
    ∀ n r₁ r₂, EvalD (.stem .leaf) n r₁ → EvalD (forgeOp (.stem .leaf)) n r₂ → r₁ ≠ r₂ := by
  refine ⟨(forgeOp_eval _ e).disp, fun n r₁ r₂ h₁ h₂ => ?_⟩
  rw [h₁.det (.stem _ _), h₂.det (forgeOp_eval _ n)]
  simp [pendingEnc]

/-! ### Symbols cannot be forged -/

section Syms
variable {ρ : SymId → SymId}

/-- A list fixed by `map f` is pointwise fixed. -/
theorem map_eq_self {α : Type} {f : α → α} : ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, _, hx => absurd hx List.not_mem_nil
  | a :: l, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact map_eq_self h.2 x hx

/-- Renaming renames the symbols of a value, in place. -/
theorem syms_renameV : ∀ v : Val, (renameV ρ v).syms = v.syms.map ρ
  | .known _ => rfl
  | .sym c n => by simp [renameV, Val.syms]
  | .hstem a => by simp [renameV, Val.syms, syms_renameV a]
  | .hfork a b => by simp [renameV, Val.syms, syms_renameV a, syms_renameV b]
  | .app f a => by simp [renameV, Val.syms, syms_renameV f, syms_renameV a]
  | .nk f => by simp [renameV, Val.syms, syms_renameV f]

/-- Renaming renames the symbols of a frame, in place. -/
theorem syms_renameF (fr : SFrame) : (renameF ρ fr).syms = fr.syms.map ρ := by
  cases fr <;> simp [renameF, SFrame.syms, syms_renameV]

/-- Renaming renames the symbols of a stack, in place. -/
theorem stSyms_rename : ∀ st : List SFrame, stSyms (st.map (renameF ρ)) = (stSyms st).map ρ
  | [] => rfl
  | fr :: rest => by simp [stSyms, syms_renameF, stSyms_rename rest]

/-- Renaming renames the symbols of a state, in place. -/
theorem syms_renameM (m : SMachine) : (renameM ρ m).syms = m.syms.map ρ := by
  cases m <;> simp [renameM, SMachine.syms, syms_renameV, stSyms_rename]

/-- A renaming that fixes a value's symbols fixes the value. -/
theorem renameV_fix : ∀ v : Val, (∀ s ∈ v.syms, ρ s = s) → renameV ρ v = v
  | .known _, _ => rfl
  | .sym c n, h => by
    have := h (c, n) (by simp [Val.syms])
    simp [renameV, this]
  | .hstem a, h => by simp only [renameV]; rw [renameV_fix a h]
  | .hfork a b, h => by
    simp only [renameV]
    rw [renameV_fix a fun s hs => h s (List.mem_append_left _ hs),
      renameV_fix b fun s hs => h s (List.mem_append_right _ hs)]
  | .app f a, h => by
    simp only [renameV]
    rw [renameV_fix f fun s hs => h s (List.mem_append_left _ hs),
      renameV_fix a fun s hs => h s (List.mem_append_right _ hs)]
  | .nk f, h => by simp only [renameV]; rw [renameV_fix f h]

/-- A renaming that fixes a frame's symbols fixes the frame. -/
theorem renameF_fix (fr : SFrame) (h : ∀ s ∈ fr.syms, ρ s = s) : renameF ρ fr = fr := by
  cases fr with
  | to a => simp only [renameF]; rw [renameV_fix a h]
  | res f => simp only [renameF]; rw [renameV_fix f h]
  | s b x =>
    simp only [renameF]
    rw [renameV_fix b fun s hs => h s (List.mem_append_left _ hs),
      renameV_fix x fun s hs => h s (List.mem_append_right _ hs)]

/-- A renaming that fixes a stack's symbols fixes the stack. -/
theorem stack_fix : ∀ st : List SFrame, (∀ s ∈ stSyms st, ρ s = s) → st.map (renameF ρ) = st
  | [], _ => rfl
  | fr :: rest, h => by
    simp only [List.map_cons]
    rw [renameF_fix fr fun s hs => h s (List.mem_append_left _ hs),
      stack_fix rest fun s hs => h s (List.mem_append_right _ hs)]

/-- A renaming that fixes a state's symbols fixes the state. -/
theorem renameM_fix (m : SMachine) (h : ∀ s ∈ m.syms, ρ s = s) : renameM ρ m = m := by
  cases m with
  | done v => simp only [renameM]; rw [renameV_fix v h]
  | run f x st =>
    simp only [SMachine.syms, List.mem_append] at h
    simp only [renameM]
    rw [renameV_fix f fun s hs => h s (.inl (.inl hs)), renameV_fix x fun s hs => h s (.inl (.inr hs)),
      stack_fix st fun s hs => h s (.inr hs)]
  | ret v st =>
    simp only [SMachine.syms, List.mem_append] at h
    simp only [renameM]
    rw [renameV_fix v fun s hs => h s (.inl hs), stack_fix st fun s hs => h s (.inr hs)]

/-- The state an outcome holds, renamed. -/
theorem renameO_machine (o : Outcome) : (renameO ρ o).machine = renameM ρ o.machine := by
  cases o <;> rfl

end Syms

/-- Rename one symbol to a fresh name of the same code. -/
def bump (s : SymId) (t : SymId) : SymId := if t = s then (s.1, s.2 + 1) else t

/-- `bump` keeps every code, so arrows stay arrows and codes with a split table
keep one. -/
theorem bump_safe (s : SymId) : ArrowSafe (bump s) := by
  intro t
  unfold bump
  split
  · rename_i e; subst e; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- `bump s` moves `s`. -/
theorem bump_moves (s : SymId) : bump s s ≠ s := by
  simp only [bump, ↓reduceIte]
  intro e
  have := congrArg Prod.snd e
  simp at this

/-- A run commutes with renaming a symbol that is not in its start. -/
theorem smRun_bump {n : Nat} {m : SMachine} {s : SymId} (hs : s ∉ m.syms) :
    smRun n m = renameR (bump s) (smRun n m) := by
  have hfix : renameM (bump s) m = m := renameM_fix m fun t ht => by
    unfold bump
    split
    · rename_i e
      subst e
      exact absurd ht hs
    · rfl
  have := smRun_rename (bump_safe s) n m
  rw [hfix] at this
  exact this

/-- **A run never makes a symbol.** Every symbol in the state a run stops at was
in the state it started from. -/
theorem smRun_syms (n : Nat) (m : SMachine) : ∀ s ∈ (smRun n m).out.machine.syms, s ∈ m.syms := by
  intro s hs
  refine Classical.byContradiction fun hm => ?_
  have h := smRun_bump (n := n) hm
  have e : (smRun n m).out.machine = renameM (bump s) (smRun n m).out.machine := by
    have := congrArg (fun r : SRun => r.out.machine) h
    simpa only [renameR, renameO_machine] using this
  have e2 := congrArg SMachine.syms e
  rw [syms_renameM] at e2
  exact bump_moves s (map_eq_self e2.symm s hs)

/-- **Nor does it call one it was not given.** Every symbol in the calls a run
makes was in its start. -/
theorem smRun_calls_syms (n : Nat) (m : SMachine) :
    ∀ c ∈ (smRun n m).calls, ∀ s ∈ c.fn.syms ++ c.arg.syms, s ∈ m.syms := by
  intro c hc s hs
  refine Classical.byContradiction fun hm => ?_
  have h := smRun_bump (n := n) hm
  have e : (smRun n m).calls = (smRun n m).calls.map (renameC (bump s)) := by
    have := congrArg SRun.calls h
    simpa only [renameR] using this
  have hc' := map_eq_self e.symm c hc
  simp only [renameC] at hc'
  have e1 := congrArg (fun c : SymM.SCall => c.fn.syms ++ c.arg.syms) hc'
  simp only [syms_renameV, ← List.map_append] at e1
  exact bump_moves s (map_eq_self e1 s hs)

/-- **A program cannot forge a symbol.** Run a known program `P` on an input
`x`: every symbol anywhere in the state the run stops at, and in every call
it makes, is a symbol of `x`. A program is a tree, and a symbol is not one. -/
theorem program_syms (n : Nat) (P : Tree) (x : Val) :
    (∀ s ∈ (smRun n (.run (.known P) x [])).out.machine.syms, s ∈ x.syms) ∧
    ∀ c ∈ (smRun n (.run (.known P) x [])).calls, ∀ s ∈ c.fn.syms ++ c.arg.syms, s ∈ x.syms := by
  have hm : ∀ s, s ∈ (SMachine.run (.known P) x []).syms → s ∈ x.syms := by
    intro s hs; simpa [SMachine.syms, Val.syms, stSyms] using hs
  exact ⟨fun s hs => hm s (smRun_syms n _ s hs), fun c hc s hs => hm s (smRun_calls_syms n _ c hc s hs)⟩

/-- So with no input symbol, nothing a program produces depends on the
filling: every value it stops at is the same tree for every filling. -/
theorem program_ground {n : Nat} {P : Tree} {x : Val} (hx : x.syms = [])
    (σ σ' : Code → Nat → Tree) (φ : Tree → Tree → Tree × Nat) :
    instM σ φ (smRun n (.run (.known P) x [])).out.machine =
      instM σ' φ (smRun n (.run (.known P) x [])).out.machine :=
  instM_congr _ fun s hs => by
    have := (program_syms n P x).1 s hs
    rw [hx] at this
    cases this

/-- **No tree is a symbol.** For every tree `t` and every symbol of a data code,
some typed filling makes them differ: a symbol stands for every member, a tree
for one. -/
theorem no_tree_is_a_symbol {c : Code} (hc : c.splits = true) (k : Nat) (t : Tree)
    (φ : Tree → Tree → Tree × Nat) :
    ∃ σ, SymM.Typed σ ∧ inst σ φ (.known t) ≠ inst σ φ (.sym c k) := by
  have two : ∃ a b, c.Mem a ∧ c.Mem b ∧ a ≠ b := by
    cases c with
    | nat => exact ⟨.leaf, oneD, IsNat.zero, IsNat.succ IsNat.zero, by decide⟩
    | bool => exact ⟨.leaf, .stem .leaf, .inl rfl, .inr rfl, by decide⟩
    | tree => exact ⟨.leaf, .stem .leaf, trivial, trivial, by decide⟩
    | arr _ _ | quot _ _ => simp [Code.splits] at hc
  obtain ⟨a, b, ha, hb, hab⟩ := two
  by_cases e : t = a
  · subst e
    refine ⟨upd (fun c' _ => c'.dflt) (c, k) b, typed_upd (fun c' _ => Code.mem_dflt c') hb, ?_⟩
    simp [inst, upd, hab]
  · refine ⟨upd (fun c' _ => c'.dflt) (c, k) a, typed_upd (fun c' _ => Code.mem_dflt c') ha, ?_⟩
    simp [inst, upd, e]

/-- **Row C, symbolically.** The forged `K e` on a `Nat` symbol answers the
known tree `e`, which is not a natural, so the claim stays `Open`, while the
identity passes the symbol through and is proved. -/
theorem forge_symbolic :
    checkClaim natV 30 3 (constT hypEnc) .nat = .open_ (.rejected (.known hypEnc)) ∧
    checkClaim natV 30 3 dispI .nat = .proved true := by
  refine ⟨by decide, by decide⟩

/-! ## The eliminator branch (row D) -/

/-- disp's eliminator head for the step `e`: `elim_marker` partially applied
to its payload, which on an argument computes `(fix e) arg` (kernel.disp:337),
here `λx. fixT e x`. -/
def elimHead (e : Tree) : Tree :=
  lam (ext ρ0 e) (.app (.app (.const fixT) (.var (some none))) (.var none))

/-- **The head behaves as the fixed point**: on every argument it answers what
`fix e` answers. -/
theorem elimHead_eval {e x r : Tree} : Eval (elimHead e) x r ↔ Eval (fixOf e) x r := by
  constructor
  · intro h
    have h' := lam_spec_conv h
    cases h' with
    | app h1 h2 h3 =>
      cases h2
      cases h1 with
      | app h4 h5 h6 =>
        cases h4; cases h5
        rw [h6.det (fixT_eval e)] at h3
        exact h3
  · intro h
    exact lam_spec (.app (.app (.const _) (.var _) (fixT_eval e)) (.var _) h)

/-- **The walker's eliminator branch**, `self (self (elim_raw f) f) x`
(kernel.disp:454): the step `e` applied to the head `f` itself, then to `x`. -/
def WalkerElim (e x r : Tree) : Prop := ∃ p, Eval e (elimHead e) p ∧ Eval p x r

/-- The corrected branch: the step applied to its fixed point, then to `x`. -/
def FixedElim (e x r : Tree) : Prop := ∃ p, Eval e (fixOf e) p ∧ Eval p x r

/-- **The corrected branch agrees with the real application, as trees**: it
builds exactly what applying the head builds. -/
theorem fixedElim_iff {e x r : Tree} : FixedElim e x r ↔ Eval (elimHead e) x r := by
  constructor
  · rintro ⟨p, hp, hr⟩
    exact elimHead_eval.2 (fixT_fold hp hr)
  · intro h
    obtain ⟨m, hm⟩ := (elimHead_eval.1 h).cost
    obtain ⟨fx, m', hf, hc, _⟩ := fixT_unfold hm
    exact ⟨fx, hf, hc.eval⟩

/-- The head is never the fixed point: `fixOf e` holds `ω = omegaOf e` where
the head holds `e`, and `ω` contains `e` properly. -/
theorem elimHead_ne_fixOf (e : Tree) : elimHead e ≠ fixOf e := by
  intro h
  simp only [elimHead, fixOf, selfApp, lam, ext, fork.injEq, stem.injEq] at h
  have e1 := h.1.2.2
  have := congrArg sizeOf e1
  simp only [omegaOf, omegaBody, lam, ext] at this
  simp at this
  omega

/-- The variable `y` occurs in the expression. -/
def mentions {V : Type} [DecidableEq V] (y : V) : Expr V → Bool
  | .var z => decide (z = y)
  | .const _ => false
  | .app p q => mentions y p || mentions y q

/-- A closure determines the values of the variables its body mentions. -/
theorem lam_env {V : Type} [DecidableEq V] {ρ ρ' : V → Tree} {y : V} :
    ∀ {b : Expr (Option V)}, mentions (some y) b = true → lam ρ b = lam ρ' b → ρ y = ρ' y
  | .var none, h, _ => by simp [mentions] at h
  | .var (some z), h, e => by
    simp only [mentions, decide_eq_true_eq, Option.some.injEq] at h
    subst h
    simpa [lam] using e
  | .const _, h, _ => by simp [mentions] at h
  | .app p q, h, e => by
    simp only [lam, fork.injEq, stem.injEq] at e
    simp only [mentions, Bool.or_eq_true] at h
    rcases h with h | h
    · exact lam_env h e.1
    · exact lam_env h e.2

/-- A step `λself. λx. b`, where `b` is the body still waiting for one more
argument, applied to `self` and then `x`, builds the closure of `b` with
`self` and `x` in its environment. -/
theorem step_partial (b : Expr (Option (Option (Option Empty)))) (s x : Tree) :
    ∃ p, Eval (lam ρ0 (abs (abs b))) s p ∧ Eval p x (lam (ext (ext ρ0 s) x) b) :=
  ⟨_, lam_spec (lam_ev (ext ρ0 s) (abs b)), lam_spec (lam_ev (ext (ext ρ0 s) x) b)⟩

/-- **Row D.** For a step `e = λself. λx. b` whose partial application keeps
`self` (`b` mentions it), the walker's branch builds, at every `x`, the
closure with the head `elimHead e` inside, while the real application, and the
corrected branch, build the closure with the fixed point inside. The two are
different trees, so a comparison of trees tells them apart; the heads they
hold answer the same on every argument (`elimHead_eval`). -/
theorem rowD (b : Expr (Option (Option (Option Empty)))) (hb : mentions (some (some none)) b = true)
    (x : Tree) :
    let e := lam ρ0 (abs (abs b))
    WalkerElim e x (lam (ext (ext ρ0 (elimHead e)) x) b) ∧
    FixedElim e x (lam (ext (ext ρ0 (fixOf e)) x) b) ∧
    Eval (elimHead e) x (lam (ext (ext ρ0 (fixOf e)) x) b) ∧
    lam (ext (ext ρ0 (elimHead e)) x) b ≠ lam (ext (ext ρ0 (fixOf e)) x) b := by
  intro e
  have hF := step_partial b (fixOf e) x
  refine ⟨step_partial b (elimHead e) x, hF, fixedElim_iff.1 hF, fun h => ?_⟩
  exact elimHead_ne_fixOf e (lam_env (y := some none) hb h)

/-! ### A minimal `nat_rec` -/

/-- The arm for `succ n'`, `s n' (self n' z s)`, under the binders `self`, `n`,
`z`, `s`, `u`, `n'` (innermost last). -/
def natRecArm : Expr (Option (Option (Option (Option (Option (Option Empty)))))) :=
  .app (.app (.var (some (some none))) (.var none))
    (.app (.app (.app (.var (some (some (some (some (some none)))))) (.var none))
      (.var (some (some (some none))))) (.var (some (some none))))

/-- The body of a minimal `nat_rec`, under the binders `self`, `n`, `z`, `s`:
`triage z (λu. △ u) (λu n'. s n' (self n' z s)) n`. -/
def natRecBody : Expr (Option (Option (Option (Option Empty)))) :=
  .app (.app (.app (.const .leaf) (.app (.app (.const .leaf) (.var (some none))) (.const .leaf)))
    (abs (abs natRecArm))) (.var (some (some none)))

/-- **A minimal `nat_rec`**: the step `{self, n, z, s} => …`, whose fixed point
`fixOf natRecStep` is the eliminator, as disp's `nat_rec` is `fix` of its
`Nat.elim` step. -/
def natRecStep : Tree := lam ρ0 (abs (abs (abs natRecBody)))

/-- **Row D for `nat_rec`.** At every scrutinee `x`, the walker's partial
eliminator `nat_rec x` (waiting for `z` and `s`) holds the head where the real
one holds the fixed point, so the two are different trees. -/
theorem natRec_rowD (x : Tree) :
    WalkerElim natRecStep x (lam (ext (ext ρ0 (elimHead natRecStep)) x) (abs natRecBody)) ∧
    Eval (elimHead natRecStep) x (lam (ext (ext ρ0 (fixOf natRecStep)) x) (abs natRecBody)) ∧
    lam (ext (ext ρ0 (elimHead natRecStep)) x) (abs natRecBody) ≠
      lam (ext (ext ρ0 (fixOf natRecStep)) x) (abs natRecBody) := by
  have h := rowD (abs natRecBody) (by decide) x
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- The arm `{_, ih} => succ ih`, `K (△ △)`: with it and `zero`, `nat_rec`
copies its scrutinee. -/
def succArm : Tree := .fork .leaf (.stem .leaf)

/-- Apply a tree to two arguments with disp's evaluator. -/
def apply2 (fuel : Nat) (f a b : Tree) : Option Tree :=
  match runDisp fuel f a with
  | some (q, _) => (runDisp fuel q b).map Prod.fst
  | none => none

/-- The walker's partial `nat_rec x`, with the head inside. -/
def walkerPartial (x : Tree) : Tree := lam (ext (ext ρ0 (elimHead natRecStep)) x) (abs natRecBody)

/-- The real partial `nat_rec x`, with the fixed point inside. -/
def realPartial (x : Tree) : Tree := lam (ext (ext ρ0 (fixOf natRecStep)) x) (abs natRecBody)

/-- **The two partials behave alike, on samples.** On `zero`, `1` and `2`,
disp's evaluator applies the head to the scrutinee and builds the real partial
(as `natRec_rowD` says), and both partials, given `zero` and `succArm`, answer
the scrutinee: the recursion runs through the head as it runs through the
fixed point. Checked by evaluation at these three scrutinees only. -/
theorem natRec_samples :
    [Tree.leaf, oneD, twoD].all (fun x =>
      (runDisp 3000 (elimHead natRecStep) x).map Prod.fst == some (realPartial x) &&
      apply2 3000 (walkerPartial x) .leaf succArm == some x &&
      apply2 3000 (realPartial x) .leaf succArm == some x) = true := by
  decide

end FormWalk
end Tree
end TreeCalculus

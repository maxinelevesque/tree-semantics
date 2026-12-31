/-
# The GAT checker as a runnable tree

`GatTree` gets its checker trees `gtCheckT` and `gtPresT` from `fo_exact`,
whose fixed point comes from `second_recursion` through `Classical.choose`, so
Lean cannot run them. Here the fixed point is written down. The proof of
`second_recursion` obtains two closures with `abs_value`; both are `lam`
closures, so `fxFix f = λv. ω ω v` with `ω = λy. f (λv. y y v)` is an explicit
tree with the same property (`fxFix_spec`). With it, `fxCompile P` is a
computable tree that maps `num f` to the closure `fxEntry P f` of function `f`,
and `fxEntry P f` computes exactly that function for every well-formed program
(`fxCompile_exact`): `fo_exact`'s specification, met by a definition
(`fxCompile_spec`).

The checker trees are then definitions: `gxCheckT = fxEntry gtProg 5` (the
checker `gtChkF`) and `gxPresT = fxEntry gtProg 30` (the presentation checker
`gtPresF`), with the exactness theorems of `GatTree` (`gxCheckT_tt`,
`derivable_iff_gxCheckT`, `wf_iff_gxPresT`, …). They behave exactly as
`gtCheckT` and `gtPresT` on every input (`gxCheckT_beh`, `gxPresT_beh`).

**Running them.** `fxRun n a b` is an abstract machine for `Eval` with an
explicit continuation stack (so a long run needs no deep recursion) and fuel
`n`; it returns the result together with the number of rule applications.
It is sound and complete for the cost semantics `EvalC` (`fxRun_sound`,
`fxRun_complete`: fuel `3k + 1` suffices for a run of cost `k`), so the count
it reports is the exact cost. A verdict of the machine on a code is the
checker's verdict (`gxRun_check`), and the machine reaches it on every code
(`gxRun_total`). The kernel runs the tree on two small inputs
(`gxRun_teleNil`, `gxRun_wrong`, by `decide +kernel`), which gives acceptance
and rejection with exact costs and no appeal to `check`
(`gxCheckT_teleNil_cost`, `gxCheckT_wrong_cost`). `GatRunDemo` runs the
trees with `#eval`.

**Measurements** (not bounds). The tree `gxCheckT` has 777,984 nodes
(`gxPresT` 737,566; the program table `gxProgT` 736,577; counted as trees,
shared subtrees counted each time). Costs measured with `fxRun` (tree steps,
the `EvalC` cost) and with the first-order interpreter `fxFO` (FO steps, the
number of nodes of the `Run` derivation), in `GatRunDemo`; times are for the
Lean interpreter (`#eval` during `lake build`, on Modal):

| input                          | verdict | derivation nodes | input nodes | FO steps   | tree steps    | time    |
|--------------------------------|---------|------------------|-------------|------------|---------------|---------|
| `⊢ [] tele` (`teleNil`, Mon)   | tt      | 1                | 173         | 28         | 3,659         | 3 ms    |
| left unit for `e x = e` (Mon)  | ff      | 14               | 332         | 375        | 43,864        | 28 ms   |
| `x ⊢ x x : M` (Mon, `tmD`)     | tt      | 21               | 366         | 1,514      | 170,626       | 0.1 s   |
| `x ⊢ (x x) x : M`              | tt      | 36               | 513         | 2,659      | 299,534       | 0.2 s   |
| `x ⊢ e (x e) = x` (`unitBoth`) | tt      | 46               | 679         | 4,209      | 475,193       | 0.3 s   |
| `(x e) y = x y` (`unitMid`)    | tt      | 62               | 753         | 4,661      | 525,292       | 0.3 s   |
| product of 5 factors           | tt      | 66               | 807         | 4,949      | 557,350       | 0.3 s   |
| `x (y z) = (x y) z` (symm)     | tt      | 125              | 1,227       | 9,022      | 1,014,047     | 0.6 s   |
| product of 9 factors           | tt      | 126              | 1,395       | 9,529      | 1,072,982     | 0.7 s   |
| product of 17 factors          | tt      | 246              | 2,571       | 18,689     | 2,104,246     | 1.2 s   |
| product of 33 factors          | tt      | 486              | 4,923       | 37,009     | 4,166,774     | 2.6 s   |
| `Γf ⊢ lhs : Hom a b` (Cat)     | tt      | 796              | 6,811       | 53,905     | 6,061,052     | 3.7 s   |
| `id ∘ (id ∘ f) = f` (`idId`)   | tt      | 861              | 7,423       | 59,999     | 6,744,804     | 4.2 s   |
| monoids, `autoPres`            | tt      | 485              | 3,958       | 32,687     | 3,676,470     | 2.3 s   |
| categories, `autoPres`         | tt      | 108,880          | 825,072     | 6,964,097  | 782,997,529   | 474 s   |
| CwF fragment, `CwF.dss`        | tt      | 278,265          | 2,136,054   | 18,165,068 | 2,043,706,749 | 1,225 s |
| CwF fragment, `autoPres`       | ff      | 236,309          | 1,810,087   | 9,584,185  | not run       |         |

Over these inputs a tree step costs about 0.6 µs in the interpreter, there are
112 to 131 tree steps per FO step (the price of compiling: environments are
fork-lists, a variable lookup walks them, and every call goes through the
fixed point and the dispatch `sel`, linear in the function's index), and the
cost grows about linearly in the size of the derivation on the family of
products (about 8,600 tree steps per derivation node, up to 33 factors). The
presentations are expensive because `autoPres` writes derivations as trees, with the
context derivation repeated at every node: the derivations of the theory of
categories have 108,880 nodes.

* `fxFix`, **`fxFix_spec`**         the second recursion theorem with an explicit fixed point
* `fxCompile`, `fxEntry`, **`fxCompile_exact`**, `fxCompile_spec`
                                  **`Eval (fxCompile P) (num f) (fxEntry P f) ∧
                                  ∀ a r, Run P [a] body r ↔ Eval (fxEntry P f) a r`**, for `WFP P`
                                  and `P[f]? = some body`
* `fxMach`, `fxRun`, **`fxRun_sound`**, **`fxRun_complete`**, `fxRun_iff`
                                  **`fxRun n a b = some (r, k) → EvalC a b r k`**, and
                                  `EvalC a b r k → 3k + 1 ≤ n → fxRun n a b = some (r, k)`
* `fxFO`, `fxFO_sound`            a step-counting interpreter for first-order programs
* `gxProgT`, `gxCheckT`, `gxPresT`  the trees, as definitions
* **`gxCheckT_tt`**, `gxCheckT_ff`, `gxCheckT_spec`, `gxCheckT_total`, **`derivable_iff_gxCheckT`**
                                  **`Eval gxCheckT (gtEnc P J d) tt ↔ check P J d = true`**
* `gxPresT_tt`, `gxPresT_ff`, `gxPresT_spec`, **`wf_iff_gxPresT`**  the same for presentations
* `gxCheckT_beh`, `gxPresT_beh`   the same behaviour as `gtCheckT`, `gtPresT`
* **`gxRun_check`**, `gxRun_total`, `gxRunPres_check`, `gxRunPres_total`
                                  a run of the machine gives the checker's verdict, and some run
                                  does
* **`gxRun_teleNil`**, **`gxRun_wrong`**, `gxCheckT_teleNil_cost`, `gxCheckT_wrong_cost`
                                  the kernel runs the tree: acceptance in exactly 3,659 steps,
                                  rejection of a misapplied axiom in exactly 43,864, and
                                  `gxRun_wrong_check` reads `check … = false` off that run
* `gxCheckT_idId`, `gxCheckT_unitMid`, `gxCheckT_wrong`  examples through exactness
* `gxDerivSize`                   derivation size, for the measurements

Not proved here. No bound on the cost of evaluation: the table is
measurements on examples, not a theorem about all derivations, and the cost
in general is not shown to be polynomial in the size of the derivation or of
its code. (`GatCost`, `GatCostSim` and `GatCostFO` later bound it: below by
the height of the derivation, exactly by the weighted first-order run, and
above by the sizes of the goals at the nodes.) The machine's fuel is a number of transitions, not a budget
expressed inside tree calculus. The kernel runs the tree only on the two small
inputs (a kernel run of `unitMid`, 525,292 steps, did not finish in twenty
minutes); the larger examples are checked by `#eval` (the Lean interpreter, not
the kernel) and, as theorems, through the exactness theorems and the kernel's
evaluation of `check`. As in `GatTree`, nothing is said about trees that are
not codes. The trees were not optimized: `ω` occurs twice in the fixed point,
and dispatch is linear in the function index.
-/
import TreeCalculus.GatTree

namespace TreeCalculus
namespace Tree
open Expr

/-! ## The recursion theorem without choice

`second_recursion` builds its fixed point from two closures obtained with
`abs_value`; the closures are `lam`, so the fixed point can be written down. -/

/-- The body of the self-application `x v = ω ω v`. -/
def fxInner : Expr (Option (Option Empty)) :=
  .app (.app (.var (some none)) (.var (some none))) (.var none)

/-- `ω = λy. f (λv. y y v)`. -/
def fxOmega (f : Tree) : Tree := lam ρ0 (.app (.const f) (abs fxInner))

/-- **The fixed point**, `λv. ω ω v`: it behaves like `f` applied to itself. -/
def fxFix (f : Tree) : Tree := lam (ext ρ0 (fxOmega f)) fxInner

/-- **Second recursion theorem, with an explicit fixed point.** -/
theorem fxFix_spec (f : Tree) :
    ∀ fx, Eval f (fxFix f) fx → ∀ v r, Eval (fxFix f) v r ↔ Eval fx v r := by
  intro fx hfx v r
  have hω : Ev ρ0 (abs (.app (.const f) (abs fxInner))) (fxOmega f) := lam_ev ρ0 _
  have hx : Ev (ext ρ0 (fxOmega f)) (abs fxInner) (fxFix f) := lam_ev _ fxInner
  have hωω : Eval (fxOmega f) (fxOmega f) fx := abs_spec hω (Ev.app (.const f) hx hfx)
  constructor
  · intro h
    have h0 : Eval (lam (ext ρ0 (fxOmega f)) fxInner) v r := h
    have h' : Ev (ext (ext ρ0 (fxOmega f)) v)
        (.app (.app (.var (some none)) (.var (some none))) (.var none)) r :=
      lam_spec_conv h0
    cases h' with
    | app h1 h2 h3 =>
      cases h2
      cases h1 with
      | app h4 h5 h6 =>
        cases h4; cases h5
        have e := h6.det hωω
        subst e
        exact h3
  · intro h
    have h' : Ev (ext (ext ρ0 (fxOmega f)) v)
        (.app (.app (.var (some none)) (.var (some none))) (.var none)) r :=
      Ev.app (Ev.app (Ev.var (some none)) (Ev.var (some none)) hωω) (Ev.var none) h
    exact lam_spec (e := fxInner) h'

/-! ## A computable compiler for first-order programs -/

/-- The function table before tying the knot: given `self` and an index `f`,
the closure of body `f` over `self`. -/
def fxFE (P : List FO) : Expr (Option (Option Empty)) :=
  .app (.app (.const (sel P)) (.var none)) (.var (some none))

/-- **The compiled program**: the fixed point of the function table. Applied to
`num f` it yields the closure of function `f`. -/
def fxCompile (P : List FO) : Tree := fxFix (lam ρ0 (abs (fxFE P)))

/-- **The entry point for function `f`**: the closure of its body over the
compiled program (a missing index gives the closure of `leaf`). -/
def fxEntry (P : List FO) (f : Nat) : Tree :=
  lam (ext ρ0 (fxCompile P)) (.app (.const (comp ((P[f]?).getD .leaf))) bodyArg)

theorem fxEntry_eq {P : List FO} {f : Nat} {body : FO} (h : P[f]? = some body) :
    fxEntry P f = lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg) := by
  simp [fxEntry, h]

/-- The table of the compiled program: index `f` gives the entry of `f`. -/
theorem fxCompile_table (P : List FO) {f : Nat} {body : FO} (hf : P[f]? = some body) :
    Eval (fxCompile P) (num f) (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) := by
  have hFx : Eval (lam ρ0 (abs (fxFE P))) (fxFix (lam ρ0 (abs (fxFE P))))
      (lam (ext ρ0 (fxFix (lam ρ0 (abs (fxFE P))))) (fxFE P)) := lam_spec (lam_ev _ _)
  have key : Eval (lam (ext ρ0 (fxFix (lam ρ0 (abs (fxFE P))))) (fxFE P)) (num f)
      (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) := by
    have hb : Eval (bodyT body) (fxFix (lam ρ0 (abs (fxFE P))))
        (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) := by
      rw [bodyT_eq]
      exact lam_spec (lam_ev _ _)
    have hE : Ev (ext (ext ρ0 (fxFix (lam ρ0 (abs (fxFE P))))) (num f))
        (.app (.app (.const (sel P)) (.var none)) (.var (some none)))
        (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) :=
      Ev.app (Ev.app (.const _) (Ev.var none) (sel_spec P f body hf)) (Ev.var (some none)) hb
    exact lam_spec (e := fxFE P) hE
  exact (fxFix_spec _ _ hFx _ _).mpr key

/-- **Exact compilation, computably.** For a well-formed program, the compiled
tree maps `num f` to `fxEntry P f`, and `fxEntry P f` computes exactly
function `f`. -/
theorem fxCompile_exact (P : List FO) (hWF : WFP P) {f : Nat} {body : FO}
    (hf : P[f]? = some body) :
    Eval (fxCompile P) (num f) (fxEntry P f) ∧ ∀ a r, Run P [a] body r ↔ Eval (fxEntry P f) a r := by
  rw [fxEntry_eq hf]
  have table : ∀ (f : Nat) (body : FO), P[f]? = some body →
      Eval (fxCompile P) (num f) (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) :=
    fun _ _ hf => fxCompile_table P hf
  have closure_spec : ∀ (body : FO) (a r : Tree),
      Eval (comp body) (fork (fxCompile P) (fork a leaf)) r →
      Eval (lam (ext ρ0 (fxCompile P)) (.app (.const (comp body)) bodyArg)) a r :=
    fun body a r h => lam_spec (Ev.app (.const _) (bodyArg_ev _ a) h)
  refine ⟨table f body hf, fun a r => ⟨fun hrun => ?_, fun hev => ?_⟩⟩
  · exact closure_spec body a r
      (comp_sound (fun f' b' hf' => ⟨_, table f' b' hf', closure_spec b'⟩) hrun)
  · obtain ⟨n, hn⟩ := hev.cost
    obtain ⟨m, hev', _⟩ := lam_cost_conv hn
    cases hev' with
    | app q1 q2 q3 =>
      cases q1
      have e3 := q2.ev.det (bodyArg_ev _ _)
      subst e3
      exact comp_exact hWF table _ body [a] r (hWF f body hf) q3

/-- `fo_exact`'s specification, met by the computable `fxCompile`. -/
theorem fxCompile_spec (P : List FO) (hWF : WFP P) :
    ∀ (f : Nat) (body : FO), P[f]? = some body →
      ∃ C, Eval (fxCompile P) (num f) C ∧ ∀ a r, Run P [a] body r ↔ Eval C a r :=
  fun _ _ hf => ⟨_, fxCompile_exact P hWF hf⟩

/-! ## A machine for `Eval`, with a step count

An abstract machine with an explicit continuation stack, so that running it
needs no deep recursion. It counts rule applications exactly as `EvalC`
does. -/

/-- A pending piece of work. `s1 y z`: having `x z`, compute `y z`;
`s2 xz`: having `y z`, apply `xz` to it; `tf v`: having `y u`, apply it to `v`. -/
inductive FxFrame where
  | s1 (y z : Tree)
  | s2 (xz : Tree)
  | tf (v : Tree)

/-- The machine either applies a tree to a tree or returns a value. -/
inductive FxSt where
  | ev (a b : Tree)
  | ret (r : Tree)

/-- **The machine**, with fuel (machine transitions), a continuation stack and a
step counter. -/
def fxMach : Nat → FxSt → List FxFrame → Nat → Option (Tree × Nat)
  | 0, _, _, _ => none
  | n + 1, .ev leaf z, K, c => fxMach n (.ret (stem z)) K (c + 1)
  | n + 1, .ev (stem u) z, K, c => fxMach n (.ret (fork u z)) K (c + 1)
  | n + 1, .ev (fork leaf y) _, K, c => fxMach n (.ret y) K (c + 1)
  | n + 1, .ev (fork (stem x) y) z, K, c => fxMach n (.ev x z) (.s1 y z :: K) (c + 1)
  | n + 1, .ev (fork (fork w _) _) leaf, K, c => fxMach n (.ret w) K (c + 1)
  | n + 1, .ev (fork (fork _ x) _) (stem u), K, c => fxMach n (.ev x u) K (c + 1)
  | n + 1, .ev (fork (fork _ _) y) (fork u v), K, c => fxMach n (.ev y u) (.tf v :: K) (c + 1)
  | _ + 1, .ret r, [], c => some (r, c)
  | n + 1, .ret r, .s1 y z :: K, c => fxMach n (.ev y z) (.s2 r :: K) c
  | n + 1, .ret r, .s2 xz :: K, c => fxMach n (.ev xz r) K c
  | n + 1, .ret r, .tf v :: K, c => fxMach n (.ev r v) K c

/-- **Run a tree on a tree**: the result and the number of rule applications. -/
def fxRun (n : Nat) (a b : Tree) : Option (Tree × Nat) := fxMach n (.ev a b) [] 0

/-- What a stack does to a value: `FxK K r out m` says that plugging `r` into
`K` yields `out` with `m` further rule applications. -/
inductive FxK : List FxFrame → Tree → Tree → Nat → Prop where
  | nil (r : Tree) : FxK [] r r 0
  | s1 {y z xz yz r out : Tree} {K : List FxFrame} {n2 n3 m : Nat} :
      EvalC y z yz n2 → EvalC xz yz r n3 → FxK K r out m → FxK (.s1 y z :: K) xz out (n2 + n3 + m)
  | s2 {xz yz r out : Tree} {K : List FxFrame} {n3 m : Nat} :
      EvalC xz yz r n3 → FxK K r out m → FxK (.s2 xz :: K) yz out (n3 + m)
  | tf {v yu r out : Tree} {K : List FxFrame} {n m : Nat} :
      EvalC yu v r n → FxK K r out m → FxK (.tf v :: K) yu out (n + m)

/-- What a machine state does. -/
inductive FxSem : FxSt → List FxFrame → Tree → Nat → Prop where
  | ev {a b r out : Tree} {K : List FxFrame} {k m : Nat} :
      EvalC a b r k → FxK K r out m → FxSem (.ev a b) K out (k + m)
  | ret {r out : Tree} {K : List FxFrame} {m : Nat} : FxK K r out m → FxSem (.ret r) K out m

theorem fxMach_sound : ∀ (n : Nat) (st : FxSt) (K : List FxFrame) (c : Nat) (out : Tree)
    (c' : Nat), fxMach n st K c = some (out, c') → ∃ m, FxSem st K out m ∧ c' = c + m := by
  intro n
  induction n with
  | zero => intro st K c out c' h; simp [fxMach] at h
  | succ n ih =>
    intro st K c out c' h
    match st, K with
    | .ev leaf z, K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ret hK => exact ⟨_, FxSem.ev (EvalC.leaf z) hK, by omega⟩
    | .ev (stem u) z, K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ret hK => exact ⟨_, FxSem.ev (EvalC.stem u z) hK, by omega⟩
    | .ev (fork leaf y) z, K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ret hK => exact ⟨_, FxSem.ev (EvalC.k y z) hK, by omega⟩
    | .ev (fork (stem x) y) z, K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ev h1 hK =>
        cases hK with
        | s1 h2 h3 hK' => exact ⟨_, FxSem.ev (EvalC.s h1 h2 h3) hK', by omega⟩
    | .ev (fork (fork w x) y) leaf, K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ret hK => exact ⟨_, FxSem.ev (EvalC.tleaf w x y) hK, by omega⟩
    | .ev (fork (fork w x) y) (stem u), K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ev h1 hK => exact ⟨_, FxSem.ev (EvalC.tstem (w := w) (y := y) h1) hK, by omega⟩
    | .ev (fork (fork w x) y) (fork u v), K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ev h1 hK =>
        cases hK with
        | tf h2 hK' => exact ⟨_, FxSem.ev (EvalC.tfork (w := w) (x := x) h1 h2) hK', by omega⟩
    | .ret r, [] =>
      simp only [fxMach, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, FxSem.ret (FxK.nil r), by omega⟩
    | .ret r, .s1 y z :: K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ev h1 hK =>
        cases hK with
        | s2 h3 hK' => exact ⟨_, FxSem.ret (FxK.s1 h1 h3 hK'), by omega⟩
    | .ret r, .s2 xz :: K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ev h1 hK => exact ⟨_, FxSem.ret (FxK.s2 h1 hK), by omega⟩
    | .ret r, .tf v :: K =>
      simp only [fxMach] at h
      obtain ⟨m, hm, hc⟩ := ih _ _ _ _ _ h
      cases hm with
      | ev h1 hK => exact ⟨_, FxSem.ret (FxK.tf h1 hK), by omega⟩

/-- **The machine is sound**, and its count is the cost of `EvalC`. -/
theorem fxRun_sound {n : Nat} {a b r : Tree} {k : Nat} (h : fxRun n a b = some (r, k)) :
    EvalC a b r k := by
  obtain ⟨m, hm, hc⟩ := fxMach_sound n _ _ _ _ _ h
  cases hm with
  | ev h1 hK =>
    cases hK with
    | nil => exact h1.cast (by omega)

theorem fxMach_complete {a b r : Tree} {k : Nat} (h : EvalC a b r k) :
    ∀ (K : List FxFrame) (c N : Nat) (res : Option (Tree × Nat)),
      (∀ n, N ≤ n → fxMach n (.ret r) K (c + k) = res) →
      ∀ n, N + 3 * k ≤ n → fxMach n (.ev a b) K c = res := by
  induction h with
  | leaf z =>
    intro K c N res hK n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [fxMach]
    exact hK m (by omega)
  | stem u z =>
    intro K c N res hK n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [fxMach]
    exact hK m (by omega)
  | k y z =>
    intro K c N res hK n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [fxMach]
    exact hK m (by omega)
  | tleaf w x y =>
    intro K c N res hK n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [fxMach]
    exact hK m (by omega)
  | @s x y z xz yz r n1 n2 n3 _ _ _ ih1 ih2 ih3 =>
    intro K c N res hK n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [fxMach]
    refine ih1 (.s1 y z :: K) (c + 1) (N + 3 * n3 + 3 * n2 + 2) res ?_ m (by omega)
    intro p hp
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [fxMach]
    refine ih2 (.s2 xz :: K) (c + 1 + n1) (N + 3 * n3 + 1) res ?_ p (by omega)
    intro q hq
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [fxMach]
    refine ih3 K (c + 1 + n1 + n2) N res ?_ q (by omega)
    intro t ht
    have := hK t ht
    rwa [show c + 1 + n1 + n2 + n3 = c + (n1 + n2 + n3 + 1) by omega]
  | @tstem w x y u r n0 _ ih =>
    intro K c N res hK n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [fxMach]
    refine ih K (c + 1) N res ?_ m (by omega)
    intro t ht
    have := hK t ht
    rwa [show c + 1 + n0 = c + (n0 + 1) by omega]
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    intro K c N res hK n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [fxMach]
    refine ih1 (.tf v :: K) (c + 1) (N + 3 * n2 + 1) res ?_ m (by omega)
    intro p hp
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [fxMach]
    refine ih2 K (c + 1 + n1) N res ?_ p (by omega)
    intro t ht
    have := hK t ht
    rwa [show c + 1 + n1 + n2 = c + (n1 + n2 + 1) by omega]

/-- **The machine is complete**: with fuel `3k + 1` it finds a run of cost `k`. -/
theorem fxRun_complete {a b r : Tree} {k : Nat} (h : EvalC a b r k) {n : Nat}
    (hn : 3 * k + 1 ≤ n) : fxRun n a b = some (r, k) := by
  refine fxMach_complete h [] 0 1 (some (r, k)) ?_ n (by omega)
  intro t ht
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp [fxMach]

/-- **The machine decides `Eval`, given enough fuel.** -/
theorem fxRun_iff {a b r : Tree} : Eval a b r ↔ ∃ n k, fxRun n a b = some (r, k) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.cost
    exact ⟨3 * k + 1, k, fxRun_complete hk (Nat.le_refl _)⟩
  · rintro ⟨n, k, h⟩
    exact (fxRun_sound h).eval

/-! ## A step-counting interpreter for first-order programs

For measurements: the number of nodes of the `Run` derivation. -/

/-- Run a first-order program, with fuel (depth), counting `Run` nodes. -/
def fxFO (P : List FO) : Nat → List Tree → FO → Option (Tree × Nat)
  | 0, _, _ => none
  | _ + 1, env, .var i =>
    match env[i]? with
    | some t => some (t, 1)
    | none => none
  | _ + 1, _, .leaf => some (.leaf, 1)
  | n + 1, env, .stem e =>
    match fxFO P n env e with
    | some (t, k) => some (.stem t, k + 1)
    | none => none
  | n + 1, env, .fork e1 e2 =>
    match fxFO P n env e1 with
    | some (t1, k1) =>
      match fxFO P n env e2 with
      | some (t2, k2) => some (.fork t1 t2, k1 + k2 + 1)
      | none => none
    | none => none
  | n + 1, env, .case e e0 e1 e2 =>
    match fxFO P n env e with
    | some (.leaf, k) =>
      match fxFO P n env e0 with
      | some (r, k') => some (r, k + k' + 1)
      | none => none
    | some (.stem u, k) =>
      match fxFO P n (u :: env) e1 with
      | some (r, k') => some (r, k + k' + 1)
      | none => none
    | some (.fork u v, k) =>
      match fxFO P n (v :: u :: env) e2 with
      | some (r, k') => some (r, k + k' + 1)
      | none => none
    | none => none
  | n + 1, env, .call f e =>
    match fxFO P n env e with
    | some (a, k) =>
      match P[f]? with
      | some body =>
        match fxFO P n [a] body with
        | some (r, k') => some (r, k + k' + 1)
        | none => none
      | none => none
    | none => none

theorem fxFO_sound (P : List FO) : ∀ (n : Nat) (env : List Tree) (e : FO) (r : Tree) (k : Nat),
    fxFO P n env e = some (r, k) → Run P env e r := by
  intro n
  induction n with
  | zero => intro env e r k h; simp [fxFO] at h
  | succ n ih =>
    intro env e r k h
    cases e with
    | var i =>
      simp only [fxFO] at h
      cases hi : env[i]? with
      | none => simp [hi] at h
      | some t =>
        simp only [hi, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact Run.var hi
    | leaf =>
      simp only [fxFO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact Run.leaf
    | stem e =>
      simp only [fxFO] at h
      cases h1 : fxFO P n env e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t, k1⟩ := p
        simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact Run.stem (ih _ _ _ _ h1)
    | fork e1 e2 =>
      simp only [fxFO] at h
      cases h1 : fxFO P n env e1 with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t1, k1⟩ := p
        cases h2 : fxFO P n env e2 with
        | none => simp [h1, h2] at h
        | some q =>
          obtain ⟨t2, k2⟩ := q
          simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact Run.fork (ih _ _ _ _ h1) (ih _ _ _ _ h2)
    | case e e0 e1 e2 =>
      simp only [fxFO] at h
      cases h1 : fxFO P n env e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨t, k1⟩ := p
        cases t with
        | leaf =>
          cases h2 : fxFO P n env e0 with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r', k2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact Run.caseLeaf (ih _ _ _ _ h1) (ih _ _ _ _ h2)
        | stem u =>
          cases h2 : fxFO P n (u :: env) e1 with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r', k2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact Run.caseStem (ih _ _ _ _ h1) (ih _ _ _ _ h2)
        | fork u v =>
          cases h2 : fxFO P n (v :: u :: env) e2 with
          | none => simp [h1, h2] at h
          | some q =>
            obtain ⟨r', k2⟩ := q
            simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact Run.caseFork (ih _ _ _ _ h1) (ih _ _ _ _ h2)
    | call f e =>
      simp only [fxFO] at h
      cases h1 : fxFO P n env e with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨a, k1⟩ := p
        cases hP : P[f]? with
        | none => simp [h1, hP] at h
        | some body =>
          cases h2 : fxFO P n [a] body with
          | none => simp [h1, hP, h2] at h
          | some q =>
            obtain ⟨r', k2⟩ := q
            simp only [h1, hP, h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact Run.call (ih _ _ _ _ h1) hP (ih _ _ _ _ h2)

end Tree

namespace Gat
open Examples

/-! ## The runnable checker trees -/

/-- The compiled checker program: index `f` gives the closure of function `f`
of `gtProg`. -/
def gxProgT : Tree := Tree.fxCompile gtProg

/-- **The GAT checker as a runnable tree** (function 5 of `gtProg`, `gtChkF`). -/
def gxCheckT : Tree := Tree.fxEntry gtProg 5

/-- **The presentation checker as a runnable tree** (function 30, `gtPresF`). -/
def gxPresT : Tree := Tree.fxEntry gtProg 30

theorem gxProgT_check : Tree.Eval gxProgT (Tree.num 5) gxCheckT :=
  (Tree.fxCompile_exact gtProg gtProg_wf (f := 5) (body := gtChkF) rfl).1

theorem gxProgT_pres : Tree.Eval gxProgT (Tree.num 30) gxPresT :=
  (Tree.fxCompile_exact gtProg gtProg_wf (f := 30) (body := gtPresF) rfl).1

theorem gxCheckT_run (a r : Tree) : Tree.Run gtProg [a] gtChkF r ↔ Tree.Eval gxCheckT a r :=
  (Tree.fxCompile_exact gtProg gtProg_wf (f := 5) (body := gtChkF) rfl).2 a r

theorem gxPresT_run (a r : Tree) : Tree.Run gtProg [a] gtPresF r ↔ Tree.Eval gxPresT a r :=
  (Tree.fxCompile_exact gtProg gtProg_wf (f := 30) (body := gtPresF) rfl).2 a r

/-- The runnable tree behaves exactly as `gtCheckT`, on every input. -/
theorem gxCheckT_beh (a r : Tree) : Tree.Eval gxCheckT a r ↔ Tree.Eval gtCheckT a r :=
  (gxCheckT_run a r).symm.trans (gtCheckT_run a r)

theorem gxPresT_beh (a r : Tree) : Tree.Eval gxPresT a r ↔ Tree.Eval gtPresT a r :=
  (gxPresT_run a r).symm.trans (gtPresT_run a r)

theorem gxCheckT_spec (P : Pres) (J : Judgement) (d : Deriv) (r : Tree) :
    Tree.Eval gxCheckT (gtEnc P J d) r ↔ r = gtBool (check P J d) :=
  (gxCheckT_run _ _).symm.trans (gtChk_run_iff P J d r)

theorem gxCheckT_tt {P : Pres} {J : Judgement} {d : Deriv} :
    Tree.Eval gxCheckT (gtEnc P J d) Tree.tt ↔ check P J d = true := by
  rw [gxCheckT_spec]
  cases check P J d <;> simp [gtBool, Tree.tt]

theorem gxCheckT_ff {P : Pres} {J : Judgement} {d : Deriv} :
    Tree.Eval gxCheckT (gtEnc P J d) Tree.ff ↔ check P J d = false := by
  rw [gxCheckT_spec]
  cases check P J d <;> simp [gtBool, Tree.ff]

theorem gxCheckT_total (P : Pres) (J : Judgement) (d : Deriv) :
    Tree.Eval gxCheckT (gtEnc P J d) (gtBool (check P J d)) :=
  (gxCheckT_spec P J d _).2 rfl

theorem gxCheckT_sound {P : Pres} {J : Judgement} {d : Deriv}
    (h : Tree.Eval gxCheckT (gtEnc P J d) Tree.tt) : Derivable P J :=
  check_sound d (gxCheckT_tt.1 h)

theorem gxCheckT_complete {P : Pres} {J : Judgement} (h : Derivable P J) :
    ∃ d, Tree.Eval gxCheckT (gtEnc P J d) Tree.tt :=
  let ⟨d, hd⟩ := check_complete h
  ⟨d, gxCheckT_tt.2 hd⟩

/-- **One runnable tree checks derivations of every GAT.** -/
theorem derivable_iff_gxCheckT {P : Pres} {J : Judgement} :
    Derivable P J ↔ ∃ d, Tree.Eval gxCheckT (gtEnc P J d) Tree.tt :=
  ⟨gxCheckT_complete, fun ⟨_, h⟩ => gxCheckT_sound h⟩

theorem gxPresT_spec (P : Pres) (dss : List (List Deriv)) (r : Tree) :
    Tree.Eval gxPresT (gtEncPres P dss) r ↔ r = gtBool (checkPres P dss) :=
  (gxPresT_run _ _).symm.trans (gtPres_run_iff P dss r)

theorem gxPresT_tt {P : Pres} {dss : List (List Deriv)} :
    Tree.Eval gxPresT (gtEncPres P dss) Tree.tt ↔ checkPres P dss = true := by
  rw [gxPresT_spec]
  cases checkPres P dss <;> simp [gtBool, Tree.tt]

theorem gxPresT_ff {P : Pres} {dss : List (List Deriv)} :
    Tree.Eval gxPresT (gtEncPres P dss) Tree.ff ↔ checkPres P dss = false := by
  rw [gxPresT_spec]
  cases checkPres P dss <;> simp [gtBool, Tree.ff]

theorem gxPresT_total (P : Pres) (dss : List (List Deriv)) :
    Tree.Eval gxPresT (gtEncPres P dss) (gtBool (checkPres P dss)) :=
  (gxPresT_spec P dss _).2 rfl

theorem gxPresT_sound {P : Pres} {dss : List (List Deriv)}
    (h : Tree.Eval gxPresT (gtEncPres P dss) Tree.tt) : P.WF :=
  checkPres_sound (gxPresT_tt.1 h)

theorem gxPresT_complete {P : Pres} (h : P.WF) :
    ∃ dss, Tree.Eval gxPresT (gtEncPres P dss) Tree.tt :=
  let ⟨dss, hd⟩ := checkPres_complete h
  ⟨dss, gxPresT_tt.2 hd⟩

/-- **One runnable tree checks presentations of every GAT.** -/
theorem wf_iff_gxPresT {P : Pres} : P.WF ↔ ∃ dss, Tree.Eval gxPresT (gtEncPres P dss) Tree.tt :=
  ⟨gxPresT_complete, fun ⟨_, h⟩ => gxPresT_sound h⟩

/-! ## Running the trees -/

/-- **A run of the machine is a verdict of the checker.** -/
theorem gxRun_check {n k : Nat} {P : Pres} {J : Judgement} {d : Deriv} {r : Tree}
    (h : Tree.fxRun n gxCheckT (gtEnc P J d) = some (r, k)) : r = gtBool (check P J d) :=
  (gxCheckT_spec P J d r).1 (Tree.fxRun_sound h).eval

/-- **The machine always reaches the verdict**: every code has a cost `k`, and
fuel `3k + 1` suffices. -/
theorem gxRun_total (P : Pres) (J : Judgement) (d : Deriv) :
    ∃ k, ∀ n, 3 * k + 1 ≤ n →
      Tree.fxRun n gxCheckT (gtEnc P J d) = some (gtBool (check P J d), k) :=
  let ⟨k, hk⟩ := (gxCheckT_total P J d).cost
  ⟨k, fun _ hn => Tree.fxRun_complete hk hn⟩

theorem gxRunPres_check {n k : Nat} {P : Pres} {dss : List (List Deriv)} {r : Tree}
    (h : Tree.fxRun n gxPresT (gtEncPres P dss) = some (r, k)) : r = gtBool (checkPres P dss) :=
  (gxPresT_spec P dss r).1 (Tree.fxRun_sound h).eval

theorem gxRunPres_total (P : Pres) (dss : List (List Deriv)) :
    ∃ k, ∀ n, 3 * k + 1 ≤ n →
      Tree.fxRun n gxPresT (gtEncPres P dss) = some (gtBool (checkPres P dss), k) :=
  let ⟨k, hk⟩ := (gxPresT_total P dss).cost
  ⟨k, fun _ hn => Tree.fxRun_complete hk hn⟩

/-! ## Non-vacuity, through the exactness theorems -/

theorem gxCheckT_idId :
    Tree.Eval gxCheckT (gtEnc Cat.pres (.tmEq Cat.Γf Cat.lhs (v 2) (Cat.Hom (v 0) (v 1))) Cat.idId)
      Tree.tt :=
  gxCheckT_tt.2 Cat.idId_check

theorem gxCheckT_unitMid :
    Tree.Eval gxCheckT
      (gtEnc Mon.pres
        (.tmEq [Mon.M, Mon.M] (Mon.mul (Mon.mul (v 0) Mon.e) (v 1)) (Mon.mul (v 0) (v 1)) Mon.M)
        Mon.unitMid) Tree.tt :=
  gxCheckT_tt.2 Mon.unitMid_check

theorem gxCheckT_wrong :
    Tree.Eval gxCheckT
      (gtEnc Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M)
        (axD Mon.pres [Mon.M] 3 [v 0]))
      Tree.ff :=
  gxCheckT_ff.2 Mon.wrong_rejected

/-! ## The kernel runs the tree

Two small inputs, evaluated by the kernel through the machine: no appeal to
`check`, and the cost is exact (`EvalC` is deterministic). -/

/-- **The kernel runs the checker tree and it accepts**: `⊢ [] tele` in the
theory of monoids, in 3,659 steps. -/
theorem gxRun_teleNil :
    Tree.fxRun 11000 gxCheckT (gtEnc Mon.pres (.tele [] []) .teleNil) = some (Tree.tt, 3659) := by
  decide +kernel

/-- **The kernel runs the checker tree and it rejects** the left unit law
offered for `e x = e`, in 43,864 steps. -/
theorem gxRun_wrong :
    Tree.fxRun 131600 gxCheckT
      (gtEnc Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M) (axD Mon.pres [Mon.M] 3 [v 0]))
      = some (Tree.ff, 43864) := by
  decide +kernel

theorem gxCheckT_teleNil_cost :
    Tree.EvalC gxCheckT (gtEnc Mon.pres (.tele [] []) .teleNil) Tree.tt 3659 :=
  Tree.fxRun_sound gxRun_teleNil

theorem gxCheckT_wrong_cost :
    Tree.EvalC gxCheckT
      (gtEnc Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M) (axD Mon.pres [Mon.M] 3 [v 0]))
      Tree.ff 43864 :=
  Tree.fxRun_sound gxRun_wrong

/-- The verdict read off the run, then transported to `check`. -/
theorem gxRun_wrong_check :
    check Mon.pres (.tmEq [Mon.M] (Mon.mul Mon.e (v 0)) Mon.e Mon.M) (axD Mon.pres [Mon.M] 3 [v 0])
      = false :=
  gxCheckT_ff.1 gxCheckT_wrong_cost.eval

/-! ## Sizes, for measurements -/

/-- The number of rule nodes of a derivation. -/
def gxDerivSize : Deriv → Nat
  | .teleNil => 1
  | .teleCons a b => gxDerivSize a + gxDerivSize b + 1
  | .sortSym d => gxDerivSize d + 1
  | .var d => gxDerivSize d + 1
  | .op d => gxDerivSize d + 1
  | .conv _ a b => gxDerivSize a + gxDerivSize b + 1
  | .refl d => gxDerivSize d + 1
  | .symm d => gxDerivSize d + 1
  | .trans _ a b => gxDerivSize a + gxDerivSize b + 1
  | .convEq _ a b => gxDerivSize a + gxDerivSize b + 1
  | .opCong d => gxDerivSize d + 1
  | .ax _ _ d => gxDerivSize d + 1
  | .sortRefl d => gxDerivSize d + 1
  | .sortSymm d => gxDerivSize d + 1
  | .sortTrans _ a b => gxDerivSize a + gxDerivSize b + 1
  | .sortCong d => gxDerivSize d + 1
  | .sortAx _ _ d => gxDerivSize d + 1
  | .argsNil d => gxDerivSize d + 1
  | .argsCons a b => gxDerivSize a + gxDerivSize b + 1
  | .argsEqNil d => gxDerivSize d + 1
  | .argsEqCons a b => gxDerivSize a + gxDerivSize b + 1

end Gat
end TreeCalculus

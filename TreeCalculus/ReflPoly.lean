/-
# Polynomial time with code inspection: a tiered discipline for tree programs

Tree programs inspect code by triage, and `Tree.Complexity` shows that triage
makes no copies. `Tree.CopyTyped` turns this into a type system whose programs
make a bounded number of copies, and so run in linear time, but it has no
recursion; `Tree.CopyIter` adds iteration and gets linear time, not polynomial
time. This module gives a discipline with **recursion on trees** whose typed
programs run in polynomial time, as trees, under the cost semantics
`Tree.EvalC`, while inspecting their arguments (which are code) freely.

**The language** is the first-order language `Tree.FO` of `Programs`
(variables, leaf, stem, fork, `case` = triage, and calls), whose programs
compile to trees by `fxEntry` with an exactly known cost (`GatCostSim`: each
first-order step costs between 1 and `W` tree steps, `W` read off the program).
A function takes one tree `fork n s`: `n` is its *normal* argument, `s` its
*safe* argument (Bellantoni–Cook). A program is a list of definitions
(`RptDef`), each either

* `plain B`: the body `B` is an expression over the variables `[s, n, fork n s]`
  that calls only earlier functions, or
* `fold g0 g1 g2 ms ml mr`: **structural recursion on the tree `x` of the normal
  argument `n = fork x p`**, threading the safe argument through the traversal:

      f(leaf, p; s)     = g0(n; s)
      f(stem u, p; s)   = g1(n; f(u, ms p; s))
      f(fork u v, p; s) = g2(n; f(v, mr p; f(u, ml p; s)))

  where the parameter `p` may descend into a child (`RptMode`: keep it, or take
  its first or second child), which is what code equality needs.

**Typing** is a function, `rptAn`, which computes for every expression a
polynomial bound on its first-order steps, a polynomial bound on the size of
its value, and a vector of coefficients for the safe variables: the value has
size at most `sz(N) + Σ cᵢ |sᵢ|`, `N` bounding the sizes of normal variables.
The tiers are read off the coefficients: an expression is normal when all its
coefficients are zero, and only normal expressions may be passed as the normal
argument of a call, or bind normal variables when inspected by `case`. Safe
values may be inspected by `case` freely (triage is cheap) but cannot drive a
recursion. The recursion rule `fold` asks that the three steps have
coefficient at most `1` on their safe argument: each step's result has safe
coefficient at most one, with a normal-dependent additive size allowance (an
output-size discipline in the spirit of Hofmann's non-size-increasing
programs, with constants allowed; it is not a syntactic ban on copying, and a
step may build and discard copies of the safe value). `rptCheck` checks a whole program and
returns a signature (`RptSig`: step polynomial, size polynomial, safe
coefficient) for each function.

**Why this form.** `Tree.CopyTyped`'s realizability pays for copies, and a run
with `k` copies is bounded by `2^k`; a recursion copies its step's code at
every level, so copy potentials give exponential bounds once recursion is
added, and `Tree.CopyIter`'s volume potentials stop at linear time. Here the
realizability counts first-order steps directly, with size potentials that are
polynomial in the normal arguments and linear (with coefficients) in the safe
ones; `GatCostSim`'s exact simulation then turns first-order steps into tree
steps with a constant factor. This is the quantitative realizability argument
of `Typed.sound` (in the manner of Dal Lago and Hofmann, *Realizability models
and implicit complexity*, 2011), with a different resource, for a different
(first-order) language. The recursion is affine in its recursive results on
purpose: ramified recurrence on trees in which a step may use a recursive
result twice is polynomial only when values are shared (Dal Lago, Martini and
Zorzi, *General ramified recurrence is sound for polynomial time*, 2010), and
`EvalC` has no sharing. The threaded safe argument with coefficient at most
`1` is the non-size-increasing discipline of Hofmann's LFPL (2003) on trees,
combined with Bellantoni–Cook's normal/safe split (1992) and Leivant's
ramified recurrence (1995); the diagonal is the time-hierarchy argument (as in
Jones, *Constant time factors do matter*, 1993). What is new here, as far as
the literature check for this round found, is only that the programs so
checked inspect code (trees are programs) and are themselves tree programs
with a proved tree-step bound.

* `RptPoly`, `RptPoly.ev`, `RptPoly.ev_mono`, `RptPoly.deg`, `RptPoly.coef`,
  **`RptPoly.ev_le`**              polynomials with natural coefficients:
                                  `p.ev N ≤ p.coef * (N + 1) ^ p.deg`
* `RptK`, `rptWt`, `rptEnvOK`, `rptMulC`   tiers of variables, the weight `Σ cᵢ |sᵢ|`,
                                  environments, multiples that vanish at `0`
* `rptAn`                         the analysis (typing) of an expression
* **`rptAn_sound`**                **the fundamental lemma**: an analysed expression runs, in
                                  any environment whose normal entries have size at most
                                  `N`, in at most `st.ev N` first-order steps, with a value
                                  of size at most `sz.ev N + rptWt cs env`
* `RptMode`, `rptFoldBody`, **`rptFold_run`**   the recursion: at most
                                  `(2|x| + 1) · T(|n|)` steps and size at most
                                  `(2|x| + 1) · Z(|n|) + |s|` when the steps have safe
                                  coefficient at most `1`
* `RptDef`, `rptDefSig`, `rptProg`, `rptCheck`, `rptCheck_spec`, **`rptCheck_sound`**
                                  programs: every function of a checked program meets its
                                  signature (`rptFnSem`)
* **`rpt_poly_time`**              **for a checked program, function `f` with signature `σ`,
                                  as the tree `fxEntry (rptProg defs) f`, runs on every
                                  `fork n s` in at most `rptW · σ.st.ev |n| + 18` tree steps
                                  (`EvalC`), with a result of size at most
                                  `σ.sz.ev |n| + σ.c · |s|`**
* `rpt_poly_deg`                  the same with the degree: at most
                                  `rptW · σ.st.coef · (|n| + 1) ^ σ.st.deg + 18`
* `rptCheck_wfp`, `rpt_total`, `rpt_eval_iff`   checked programs are well formed, total,
                                  and their trees compute their first-order functions
* **`rpt_no_universal`**           **diagonal: no checked program whose step polynomial has
                                  degree `d` computes `g(x)` from `(g, x)` for every checked
                                  program `g` of degree at most `d`** (`g` given as its tree,
                                  `x` and the result as in `g(fork x leaf)`); the witness is
                                  `d(n; s) = stem (u(fork n n; leaf))`, of the same degree

A closed program of type `data ⊸ data` in the usual sense is a function `f`
used on `fork x leaf`: by `rpt_poly_deg` it runs in at most
`rptW · coef · (|x| + 1)^deg + 18` tree steps.

The examples are in `Tree.ReflPolyEx` (equality of codes, size, a classifier
and a triage dispatcher, all linear) and `Tree.ReflPolyInterp` (a linear-time
interpreter for the programs that run without copying, which include
CopyTyped's copy-free constants).

Not proved here. Completeness: that every polynomial-time function on trees
(or on binary words coded as trees) has a checked program is not proved.
`ReflPolyComp` now embeds every binary-word homomorphism, a restricted
completeness fragment with a linear bound. The polynomial is an upper bound read off the analysis,
not tight: the analysis sums where a maximum would do, and composes bounds
when a normal value is inspected. The recursion threads the safe argument
through the traversal; recursion whose step combines two separately computed
recursive results (as a tree fold `h(u, v; f u, f v)` would) is not a rule
here, and parameters may only descend (they do not grow), which is what keeps
the normal size bound fixed during a recursion. The analysis is first order:
there are no higher types, no closures as values, and it is not a type system
for CopyTyped's λ-terms; the first-order language is chosen because its
compiled cost is known exactly. The cost model is `EvalC` (strict evaluation
of the compiled tree); `ReflPolyShare` now transports the bound to the
repository's disp and memoized dispatch semantics [disp]. The approach
(safe recursion with tiers, non-size-increasing safe steps, amortized size
potentials) is standard in implicit computational complexity; what is new is
only its transport to tree calculus with triage and its proof through
`GatCostSim`. Whether a sharing evaluator would admit a larger class (a tree
fold that uses both recursive results) remains open. `ReflPolyShareFold`
establishes a restricted sharing invariant for generated binary programs,
without bounding their construction or proving a normal-input complexity claim.
The degree reported is
that of the analysis's polynomial expression (`RptPoly.deg`), an upper bound
on the true degree.
-/
import TreeCalculus.GatCostSim

namespace TreeCalculus
namespace Tree

/-! ## Polynomials with natural coefficients -/

/-- Polynomials in one variable with natural coefficients, as expressions:
constants, the variable, sum, product and composition. -/
inductive RptPoly where
  | c : Nat → RptPoly
  | x : RptPoly
  | add : RptPoly → RptPoly → RptPoly
  | mul : RptPoly → RptPoly → RptPoly
  | comp : RptPoly → RptPoly → RptPoly
  deriving DecidableEq, Repr

namespace RptPoly

/-- Evaluation. `comp p q` is `p ∘ q`. -/
def ev : RptPoly → Nat → Nat
  | c n, _ => n
  | x, N => N
  | add p q, N => p.ev N + q.ev N
  | mul p q, N => p.ev N * q.ev N
  | comp p q, N => p.ev (q.ev N)

/-- The degree. -/
def deg : RptPoly → Nat
  | c _ => 0
  | x => 1
  | add p q => max p.deg q.deg
  | mul p q => p.deg + q.deg
  | comp p q => p.deg * q.deg

/-- A leading coefficient, in the sense of `ev_le`. -/
def coef : RptPoly → Nat
  | c n => n
  | x => 1
  | add p q => p.coef + q.coef
  | mul p q => p.coef * q.coef
  | comp p q => p.coef * (q.coef + 1) ^ p.deg

theorem ev_mono : ∀ (p : RptPoly) {N M : Nat}, N ≤ M → p.ev N ≤ p.ev M
  | c _, _, _, _ => Nat.le_refl _
  | x, _, _, h => h
  | add p q, _, _, h => Nat.add_le_add (ev_mono p h) (ev_mono q h)
  | mul p q, _, _, h => Nat.mul_le_mul (ev_mono p h) (ev_mono q h)
  | comp p q, _, _, h => ev_mono p (ev_mono q h)

theorem one_le_pow (N d : Nat) : 1 ≤ (N + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))

/-- **A polynomial of degree `d` is at most `coef · (N + 1)^d`.** -/
theorem ev_le : ∀ (p : RptPoly) (N : Nat), p.ev N ≤ p.coef * (N + 1) ^ p.deg
  | c n, N => by simp only [ev, coef, deg, Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _
  | x, N => by simp only [ev, coef, deg, Nat.pow_one, Nat.one_mul]; omega
  | add p q, N => by
    have h1 := ev_le p N
    have h2 := ev_le q N
    have a1 : (N + 1) ^ p.deg ≤ (N + 1) ^ (max p.deg q.deg) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have a2 : (N + 1) ^ q.deg ≤ (N + 1) ^ (max p.deg q.deg) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    simp only [ev, coef, deg, Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans h1 (Nat.mul_le_mul_left _ a1))
      (Nat.le_trans h2 (Nat.mul_le_mul_left _ a2))
  | mul p q, N => by
    simp only [ev, coef, deg, Nat.pow_add]
    calc p.ev N * q.ev N ≤ (p.coef * (N + 1) ^ p.deg) * (q.coef * (N + 1) ^ q.deg) :=
          Nat.mul_le_mul (ev_le p N) (ev_le q N)
      _ = p.coef * q.coef * ((N + 1) ^ p.deg * (N + 1) ^ q.deg) := Nat.mul_mul_mul_comm _ _ _ _
  | comp p q, N => by
    simp only [ev, coef, deg]
    have h1 := ev_le p (q.ev N)
    have h2 := ev_le q N
    have h0 := one_le_pow N q.deg
    have h3 : q.ev N + 1 ≤ (q.coef + 1) * (N + 1) ^ q.deg := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc p.ev (q.ev N) ≤ p.coef * (q.ev N + 1) ^ p.deg := h1
      _ ≤ p.coef * ((q.coef + 1) * (N + 1) ^ q.deg) ^ p.deg :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = p.coef * (q.coef + 1) ^ p.deg * (N + 1) ^ (p.deg * q.deg) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.deg p.deg, Nat.mul_assoc]

end RptPoly

/-! ## Tiers, weights and environments -/

/-- The tier of a variable: normal, safe, or not to be used. -/
inductive RptK where
  | nrm : RptK
  | sf : RptK
  | no : RptK
  deriving DecidableEq, Repr

/-- The signature of a function: a bound on its first-order steps and on the
size of its result, in the size of its normal argument, and the coefficient of
its safe argument. -/
structure RptSig where
  st : RptPoly
  sz : RptPoly
  c : Nat
  deriving DecidableEq, Repr

/-- The weight `Σ cᵢ · |envᵢ|`. -/
def rptWt : List Nat → List Tree → Nat
  | c :: cs, t :: ts => c * size t + rptWt cs ts
  | _, _ => 0

/-- Pointwise sum of coefficient vectors (the shorter padded with zeros). -/
def rptVAdd : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: rptVAdd a b

/-- Pointwise maximum. -/
def rptVMax : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => max x y :: rptVMax a b

/-- Scalar multiple. -/
def rptVSmul (k : Nat) (a : List Nat) : List Nat := a.map (k * ·)

/-- The unit vector of variable `i`. -/
def rptUnit : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: rptUnit i

/-- All coefficients are zero. -/
def rptZero : List Nat → Bool
  | [] => true
  | c :: cs => c == 0 && rptZero cs

/-- Drop a zero head (the coefficient of a normal variable bound by `case`). -/
def rptTl : List Nat → Option (List Nat)
  | [] => some []
  | 0 :: c => some c
  | _ :: _ => none

def rptTl2 (c : List Nat) : Option (List Nat) :=
  match rptTl c with
  | some c' => rptTl c'
  | none => none

/-- Head and tail, with `[]` read as zeros. -/
def rptSplit : List Nat → Nat × List Nat
  | [] => (0, [])
  | h :: t => (h, t)

theorem rptWt_nil (env : List Tree) : rptWt [] env = 0 := by cases env <;> rfl

theorem rptWt_nil_r (c : List Nat) : rptWt c [] = 0 := by cases c <;> rfl

theorem rptWt_cons (c : Nat) (cs : List Nat) (t : Tree) (ts : List Tree) :
    rptWt (c :: cs) (t :: ts) = c * size t + rptWt cs ts := rfl

theorem rptWt_add : ∀ (a b : List Nat) (env : List Tree),
    rptWt (rptVAdd a b) env = rptWt a env + rptWt b env
  | [], b, env => by simp [rptVAdd, rptWt_nil]
  | _ :: _, [], env => by simp [rptVAdd, rptWt_nil]
  | _ :: _, _ :: _, [] => rfl
  | x :: a, y :: b, t :: ts => by
    simp only [rptVAdd, rptWt_cons, rptWt_add a b ts, Nat.add_mul]
    omega

theorem rptWt_max_l : ∀ (a b : List Nat) (env : List Tree), rptWt a env ≤ rptWt (rptVMax a b) env
  | [], b, env => by simp [rptWt_nil]
  | _ :: _, [], env => by simp [rptVMax]
  | _ :: _, _ :: _, [] => Nat.le_refl _
  | x :: a, y :: b, t :: ts => by
    simp only [rptVMax, rptWt_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (rptWt_max_l a b ts)

theorem rptWt_max_r : ∀ (a b : List Nat) (env : List Tree), rptWt b env ≤ rptWt (rptVMax a b) env
  | [], b, env => by simp [rptVMax]
  | _ :: _, [], env => by simp [rptWt_nil]
  | _ :: _, _ :: _, [] => Nat.le_refl _
  | x :: a, y :: b, t :: ts => by
    simp only [rptVMax, rptWt_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (rptWt_max_r a b ts)

theorem rptWt_smul (k : Nat) : ∀ (a : List Nat) (env : List Tree),
    rptWt (rptVSmul k a) env = k * rptWt a env
  | [], env => by simp [rptVSmul, rptWt_nil]
  | _ :: _, [] => rfl
  | x :: a, t :: ts => by
    have ih := rptWt_smul k a ts
    simp only [rptVSmul, List.map_cons] at ih ⊢
    rw [rptWt_cons, rptWt_cons, ih, Nat.mul_add, Nat.mul_assoc]

theorem rptWt_unit : ∀ (i : Nat) (env : List Tree) (t : Tree), env[i]? = some t →
    rptWt (rptUnit i) env = size t
  | 0, [], _, h => by simp at h
  | 0, u :: env, t, h => by
    simp at h
    subst h
    simp [rptUnit, rptWt_cons, rptWt_nil]
  | _ + 1, [], _, h => by simp at h
  | i + 1, u :: env, t, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [rptUnit, rptWt_cons, rptWt_unit i env t h]

theorem rptWt_zero : ∀ (a : List Nat) (env : List Tree), rptZero a = true → rptWt a env = 0
  | [], env, _ => rptWt_nil env
  | _ :: _, [], _ => rfl
  | c :: a, t :: ts, h => by
    simp only [rptZero, Bool.and_eq_true, beq_iff_eq] at h
    rw [rptWt_cons, h.1, rptWt_zero a ts h.2]
    simp

theorem rptTl_wt {c c' : List Nat} (h : rptTl c = some c') (u : Tree) (env : List Tree) :
    rptWt c (u :: env) = rptWt c' env := by
  cases c with
  | nil =>
    simp [rptTl] at h
    subst h
    simp [rptWt_nil]
  | cons a t =>
    cases a with
    | zero =>
      simp [rptTl] at h
      subst h
      simp [rptWt_cons]
    | succ a => simp [rptTl] at h

theorem rptTl2_wt {c c' : List Nat} (h : rptTl2 c = some c') (u v : Tree) (env : List Tree) :
    rptWt c (v :: u :: env) = rptWt c' env := by
  unfold rptTl2 at h
  cases h1 : rptTl c with
  | none => simp [h1] at h
  | some c1 =>
    simp only [h1] at h
    rw [rptTl_wt h1, rptTl_wt h]

theorem rptSplit_wt (c : List Nat) (u : Tree) (env : List Tree) :
    rptWt c (u :: env) = (rptSplit c).1 * size u + rptWt (rptSplit c).2 env := by
  cases c with
  | nil => simp [rptSplit, rptWt_nil]
  | cons h t => rfl

/-- An environment for the tiers `Γ` whose normal entries have size at most `N`. -/
def rptEnvOK (Γ : List RptK) (N : Nat) (env : List Tree) : Prop :=
  env.length = Γ.length ∧ ∀ (i : Nat) (t : Tree), Γ[i]? = some RptK.nrm → env[i]? = some t → size t ≤ N

theorem rptEnvOK_nrm {Γ : List RptK} {N N' : Nat} {env : List Tree} {u : Tree}
    (h : rptEnvOK Γ N env) (hN : N ≤ N') (hu : size u ≤ N') :
    rptEnvOK (.nrm :: Γ) N' (u :: env) := by
  refine ⟨by simp [h.1], fun i t hi ht => ?_⟩
  cases i with
  | zero =>
    simp at ht
    subst ht
    exact hu
  | succ i =>
    simp only [List.getElem?_cons_succ] at hi ht
    exact Nat.le_trans (h.2 i t hi ht) hN

theorem rptEnvOK_sf {Γ : List RptK} {N : Nat} {env : List Tree} (u : Tree)
    (h : rptEnvOK Γ N env) : rptEnvOK (.sf :: Γ) N (u :: env) := by
  refine ⟨by simp [h.1], fun i t hi ht => ?_⟩
  cases i with
  | zero => simp at hi
  | succ i =>
    simp only [List.getElem?_cons_succ] at hi ht
    exact h.2 i t hi ht

/-! ## The analysis -/

/-- The bound for normal variables bound by `case` on a normal value of size
at most `ze`: no change when the scrutinee is bounded by `N` itself. -/
def rptNb (ze : RptPoly) : RptPoly := if ze = .x then .x else .add .x ze

theorem rptNb_spec (ze : RptPoly) (N : Nat) :
    N ≤ (rptNb ze).ev N ∧ ze.ev N ≤ (rptNb ze).ev N := by
  unfold rptNb
  split
  · subst_vars; simp [RptPoly.ev]
  · simp [RptPoly.ev]

/-- `k · p`, written as `0` when `k = 0` (so that the degree does not count it). -/
def rptMulC (k : Nat) (p : RptPoly) : RptPoly := if k = 0 then .c 0 else .mul (.c k) p

theorem rptMulC_ev (k : Nat) (p : RptPoly) (N : Nat) : (rptMulC k p).ev N = k * p.ev N := by
  unfold rptMulC
  split
  · subst_vars; simp [RptPoly.ev]
  · rfl

/-- The largest coefficient of the variables bound by a safe `case`. -/
def rptM (c1 c2 : List Nat) : Nat :=
  max (rptSplit c1).1 (max (rptSplit c2).1 (rptSplit (rptSplit c2).2).1)

/-- **The analysis of an expression** in the tiers `Γ`, the earlier functions
having the signatures `σs`: a step bound, a size bound, and the coefficients of
the safe variables. `none` when the expression is outside the discipline. -/
def rptAn (σs : List RptSig) : List RptK → FO → Option (RptPoly × RptPoly × List Nat)
  | Γ, .var i =>
    match Γ[i]? with
    | some .nrm => some (.c 1, .x, [])
    | some .sf => some (.c 1, .c 0, rptUnit i)
    | _ => none
  | _, .leaf => some (.c 1, .c 1, [])
  | Γ, .stem e =>
    match rptAn σs Γ e with
    | some (st, sz, cs) => some (.add st (.c 1), .add sz (.c 1), cs)
    | none => none
  | Γ, .fork a b =>
    match rptAn σs Γ a with
    | none => none
    | some (s1, z1, c1) =>
      match rptAn σs Γ b with
      | none => none
      | some (s2, z2, c2) =>
        some (.add (.add s1 s2) (.c 1), .add (.add z1 z2) (.c 1), rptVAdd c1 c2)
  | Γ, .case e e0 e1 e2 =>
    match rptAn σs Γ e with
    | none => none
    | some (se, ze, ce) =>
      if rptZero ce then
        match rptAn σs Γ e0 with
        | none => none
        | some (s0, z0, c0) =>
        match rptAn σs (.nrm :: Γ) e1 with
        | none => none
        | some (s1, z1, c1) =>
        match rptAn σs (.nrm :: .nrm :: Γ) e2 with
        | none => none
        | some (s2, z2, c2) =>
        match rptTl c1 with
        | none => none
        | some c1' =>
        match rptTl2 c2 with
        | none => none
        | some c2' =>
          some (.add (.add (.add (.add se (.c 1)) s0) (.comp s1 (rptNb ze))) (.comp s2 (rptNb ze)),
            .add (.add z0 (.comp z1 (rptNb ze))) (.comp z2 (rptNb ze)),
            rptVMax c0 (rptVMax c1' c2'))
      else
        match rptAn σs Γ e0 with
        | none => none
        | some (s0, z0, c0) =>
        match rptAn σs (.sf :: Γ) e1 with
        | none => none
        | some (s1, z1, c1) =>
        match rptAn σs (.sf :: .sf :: Γ) e2 with
        | none => none
        | some (s2, z2, c2) =>
          some (.add (.add (.add (.add se (.c 1)) s0) s1) s2,
            .add (.add (.add z0 z1) z2) (rptMulC (rptM c1 c2) ze),
            rptVAdd (rptVMax c0 (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2))
              (rptVSmul (rptM c1 c2) ce))
  | Γ, .call g (.fork en es) =>
    match σs[g]? with
    | none => none
    | some σ =>
    match rptAn σs Γ en with
    | none => none
    | some (sn, zn, cn) =>
    match rptAn σs Γ es with
    | none => none
    | some (ss, zs, cs) =>
      if rptZero cn then
        some (.add (.add (.add sn ss) (.c 2)) (.comp σ.st zn),
          .add (.comp σ.sz zn) (rptMulC σ.c zs), rptVSmul σ.c cs)
      else none
  | _, .call _ _ => none

/-- The meaning of a signature: function `g` of `P` runs on every `fork n s`
within its step bound, with a result within its size bound. -/
def rptFnSem (P : List FO) (g : Nat) (σ : RptSig) : Prop :=
  ∃ body, P[g]? = some body ∧ ∀ n s, ∃ r k w, gcRunC P [fork n s] body r k w ∧
    k ≤ σ.st.ev (size n) ∧ size r ≤ σ.sz.ev (size n) + σ.c * size s

theorem rpt_safe1 {h m a re W : Nat} (h1 : h ≤ m) (h3 : a + 1 = re) (h4 : re ≤ W) :
    h * a ≤ m * W :=
  Nat.mul_le_mul h1 (by omega)

theorem rpt_safe2 {hv hu m a b re W : Nat} (h1 : hv ≤ m) (h2 : hu ≤ m) (h3 : a + b + 1 = re)
    (h4 : re ≤ W) : hv * a + hu * b ≤ m * W :=
  calc hv * a + hu * b ≤ m * a + m * b :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
    _ = m * (a + b) := (Nat.mul_add _ _ _).symm
    _ ≤ m * W := Nat.mul_le_mul_left _ (by omega)

/-- **The fundamental lemma.** If the earlier functions meet their signatures,
an analysed expression runs in every environment whose normal entries have
size at most `N`, within `st.ev N` first-order steps, and its value has size at
most `sz.ev N` plus the weighted sizes of the safe entries. -/
theorem rptAn_sound {P : List FO} {σs : List RptSig}
    (hσ : ∀ g σ, σs[g]? = some σ → rptFnSem P g σ) :
    ∀ (e : FO) (Γ : List RptK) (st sz : RptPoly) (cs : List Nat),
      rptAn σs Γ e = some (st, sz, cs) →
      ∀ N env, rptEnvOK Γ N env → ∃ r k w, gcRunC P env e r k w ∧ k ≤ st.ev N ∧
        size r ≤ sz.ev N + rptWt cs env
  | .var i, Γ, st, sz, cs, h, N, env, hE => by
    simp only [rptAn] at h
    have hi : ∀ kd, Γ[i]? = some kd → ∃ t, env[i]? = some t := by
      intro kd hg
      have hi : i < Γ.length := by
        apply Nat.lt_of_not_le
        intro hc
        rw [List.getElem?_eq_none hc] at hg
        cases hg
      rw [← hE.1] at hi
      exact ⟨env[i], List.getElem?_eq_getElem hi⟩
    cases hg : Γ[i]? with
    | none => simp [hg] at h
    | some kd =>
      obtain ⟨t, ht⟩ := hi kd hg
      cases kd with
      | nrm =>
        simp only [hg, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨t, 1, _, .var ht, by simp [RptPoly.ev],
          by simp [RptPoly.ev, rptWt_nil, hE.2 i t hg ht]⟩
      | sf =>
        simp only [hg, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨t, 1, _, .var ht, by simp [RptPoly.ev], by simp [RptPoly.ev, rptWt_unit i env t ht]⟩
      | no => simp [hg] at h
  | .leaf, Γ, st, sz, cs, h, N, env, hE => by
    simp only [rptAn, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, .leaf, by simp [RptPoly.ev], by simp [RptPoly.ev, size, rptWt_nil]⟩
  | .stem e, Γ, st, sz, cs, h, N, env, hE => by
    cases he : rptAn σs Γ e with
    | none => simp [rptAn, he] at h
    | some v =>
      obtain ⟨st', sz', cs'⟩ := v
      simp only [rptAn, he, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨r, k, w, hr, hk, hs⟩ := rptAn_sound hσ e Γ _ _ _ he N env hE
      exact ⟨_, _, _, .stem hr, by simp only [RptPoly.ev]; omega,
        by simp only [RptPoly.ev, size]; omega⟩
  | .fork a b, Γ, st, sz, cs, h, N, env, hE => by
    cases ha : rptAn σs Γ a with
    | none => simp [rptAn, ha] at h
    | some va =>
      obtain ⟨s1, z1, c1⟩ := va
      cases hb : rptAn σs Γ b with
      | none => simp [rptAn, ha, hb] at h
      | some vb =>
        obtain ⟨s2, z2, c2⟩ := vb
        simp only [rptAn, ha, hb, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨r1, k1, w1, hr1, hk1, hs1⟩ := rptAn_sound hσ a Γ _ _ _ ha N env hE
        obtain ⟨r2, k2, w2, hr2, hk2, hs2⟩ := rptAn_sound hσ b Γ _ _ _ hb N env hE
        refine ⟨_, _, _, .fork hr1 hr2, by simp only [RptPoly.ev]; omega, ?_⟩
        rw [rptWt_add]
        simp only [RptPoly.ev, size]
        omega
  | .case e e0 e1 e2, Γ, st, sz, cs, h, N, env, hE => by
    cases he : rptAn σs Γ e with
    | none => simp [rptAn, he] at h
    | some ve =>
      obtain ⟨se, ze, ce⟩ := ve
      obtain ⟨re, ke, we, hre, hke, hse⟩ := rptAn_sound hσ e Γ _ _ _ he N env hE
      by_cases hz : rptZero ce = true
      · -- a normal scrutinee: the bound variables are normal
        rw [rptWt_zero ce env hz] at hse
        obtain ⟨hNb1, hNb2⟩ := rptNb_spec ze N
        cases h0 : rptAn σs Γ e0 with
        | none => simp [rptAn, he, hz, h0] at h
        | some v0 =>
        obtain ⟨s0, z0, c0⟩ := v0
        cases h1 : rptAn σs (.nrm :: Γ) e1 with
        | none => simp [rptAn, he, hz, h0, h1] at h
        | some v1 =>
        obtain ⟨s1, z1, c1⟩ := v1
        cases h2 : rptAn σs (.nrm :: .nrm :: Γ) e2 with
        | none => simp [rptAn, he, hz, h0, h1, h2] at h
        | some v2 =>
        obtain ⟨s2, z2, c2⟩ := v2
        cases ht1 : rptTl c1 with
        | none => simp [rptAn, he, hz, h0, h1, h2, ht1] at h
        | some c1' =>
        cases ht2 : rptTl2 c2 with
        | none => simp [rptAn, he, hz, h0, h1, h2, ht1, ht2] at h
        | some c2' =>
        simp only [rptAn, he, hz, h0, h1, h2, ht1, ht2, ite_true, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have m1 := rptWt_max_l c0 (rptVMax c1' c2') env
        have m2 := rptWt_max_r c0 (rptVMax c1' c2') env
        have m3 := rptWt_max_l c1' c2' env
        have m4 := rptWt_max_r c1' c2' env
        cases re with
        | leaf =>
          obtain ⟨r, k, w, hr, hk, hs⟩ := rptAn_sound hσ e0 Γ _ _ _ h0 N env hE
          refine ⟨r, _, _, .caseLeaf hre hr, ?_, ?_⟩
          · simp only [RptPoly.ev]; omega
          · simp only [RptPoly.ev]; omega
        | stem u =>
          have hE1 : rptEnvOK (.nrm :: Γ) ((rptNb ze).ev N) (u :: env) :=
            rptEnvOK_nrm hE hNb1 (by simp only [size] at hse; omega)
          obtain ⟨r, k, w, hr, hk, hs⟩ := rptAn_sound hσ e1 _ _ _ _ h1 _ _ hE1
          rw [rptTl_wt ht1] at hs
          refine ⟨r, _, _, .caseStem hre hr, ?_, ?_⟩
          · simp only [RptPoly.ev] at hk ⊢; omega
          · simp only [RptPoly.ev] at hs ⊢; omega
        | fork u v =>
          have hE2 : rptEnvOK (.nrm :: .nrm :: Γ) ((rptNb ze).ev N) (v :: u :: env) :=
            rptEnvOK_nrm (rptEnvOK_nrm hE hNb1 (by simp only [size] at hse; omega))
              (Nat.le_refl _) (by simp only [size] at hse; omega)
          obtain ⟨r, k, w, hr, hk, hs⟩ := rptAn_sound hσ e2 _ _ _ _ h2 _ _ hE2
          rw [rptTl2_wt ht2] at hs
          refine ⟨r, _, _, .caseFork hre hr, ?_, ?_⟩
          · simp only [RptPoly.ev] at hk ⊢; omega
          · simp only [RptPoly.ev] at hs ⊢; omega
      · -- a safe scrutinee: the bound variables are safe
        have hz' : rptZero ce = false := by simpa using hz
        cases h0 : rptAn σs Γ e0 with
        | none => simp [rptAn, he, hz', h0] at h
        | some v0 =>
        obtain ⟨s0, z0, c0⟩ := v0
        cases h1 : rptAn σs (.sf :: Γ) e1 with
        | none => simp [rptAn, he, hz', h0, h1] at h
        | some v1 =>
        obtain ⟨s1, z1, c1⟩ := v1
        cases h2 : rptAn σs (.sf :: .sf :: Γ) e2 with
        | none => simp [rptAn, he, hz', h0, h1, h2] at h
        | some v2 =>
        obtain ⟨s2, z2, c2⟩ := v2
        simp only [rptAn, he, hz', h0, h1, h2, Bool.false_eq_true, ite_false, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hm1 : (rptSplit c1).1 ≤ rptM c1 c2 := Nat.le_max_left _ _
        have hm2 : (rptSplit c2).1 ≤ rptM c1 c2 :=
          Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hm3 : (rptSplit (rptSplit c2).2).1 ≤ rptM c1 c2 :=
          Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        rw [rptWt_add, rptWt_smul]
        have m1 := rptWt_max_l c0 (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2) env
        have m2 := rptWt_max_r c0 (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2) env
        have m3 := rptWt_max_l (rptSplit c1).2 (rptSplit (rptSplit c2).2).2 env
        have m4 := rptWt_max_r (rptSplit c1).2 (rptSplit (rptSplit c2).2).2 env
        have hW : rptM c1 c2 * (ze.ev N + rptWt ce env)
            = rptM c1 c2 * ze.ev N + rptM c1 c2 * rptWt ce env := Nat.mul_add _ _ _
        cases re with
        | leaf =>
          obtain ⟨r, k, w, hr, hk, hs⟩ := rptAn_sound hσ e0 Γ _ _ _ h0 N env hE
          refine ⟨r, _, _, .caseLeaf hre hr, ?_, ?_⟩
          · simp only [RptPoly.ev]; omega
          · simp only [RptPoly.ev, rptMulC_ev]; omega
        | stem u =>
          obtain ⟨r, k, w, hr, hk, hs⟩ := rptAn_sound hσ e1 _ _ _ _ h1 _ _ (rptEnvOK_sf u hE)
          rw [rptSplit_wt] at hs
          have hb := rpt_safe1 (a := size u) hm1 rfl hse
          refine ⟨r, _, _, .caseStem hre hr, ?_, ?_⟩
          · simp only [RptPoly.ev]; omega
          · simp only [RptPoly.ev, rptMulC_ev]; omega
        | fork u v =>
          obtain ⟨r, k, w, hr, hk, hs⟩ :=
            rptAn_sound hσ e2 _ _ _ _ h2 _ _ (rptEnvOK_sf v (rptEnvOK_sf u hE))
          rw [rptSplit_wt, rptSplit_wt] at hs
          have hb := rpt_safe2 (a := size v) (b := size u) hm2 hm3
            (show size v + size u + 1 = size (fork u v) by simp only [size]; omega) hse
          refine ⟨r, _, _, .caseFork hre hr, ?_, ?_⟩
          · simp only [RptPoly.ev]; omega
          · simp only [RptPoly.ev, rptMulC_ev]; omega
  | .call g (.fork en es), Γ, st, sz, cs, h, N, env, hE => by
    cases hg : σs[g]? with
    | none => simp [rptAn, hg] at h
    | some σ =>
    cases hn : rptAn σs Γ en with
    | none => simp [rptAn, hg, hn] at h
    | some vn =>
    obtain ⟨sn, zn, cn⟩ := vn
    cases hs : rptAn σs Γ es with
    | none => simp [rptAn, hg, hn, hs] at h
    | some vs =>
    obtain ⟨ss, zs, cs'⟩ := vs
    by_cases hz : rptZero cn = true
    · simp only [rptAn, hg, hn, hs, hz, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨rn, kn, wn, hrn, hkn, hsn⟩ := rptAn_sound hσ en Γ _ _ _ hn N env hE
      obtain ⟨rs, ks, ws, hrs, hks, hss⟩ := rptAn_sound hσ es Γ _ _ _ hs N env hE
      rw [rptWt_zero cn env hz] at hsn
      obtain ⟨body, hb, hrun⟩ := hσ g σ hg
      obtain ⟨r, k, w, hr, hk, hsz⟩ := hrun rn rs
      have e1 := RptPoly.ev_mono σ.st (Nat.le_trans hsn (Nat.le_of_eq (Nat.add_zero _)))
      have e2 := RptPoly.ev_mono σ.sz (Nat.le_trans hsn (Nat.le_of_eq (Nat.add_zero _)))
      have e3 : σ.c * size rs ≤ σ.c * (zs.ev N + rptWt cs' env) := Nat.mul_le_mul_left _ hss
      rw [Nat.mul_add] at e3
      refine ⟨r, _, _, .call (.fork hrn hrs) hb hr, ?_, ?_⟩
      · simp only [RptPoly.ev]; omega
      · rw [rptWt_smul]; simp only [RptPoly.ev, rptMulC_ev]; omega
    · have hz' : rptZero cn = false := by simpa using hz
      simp [rptAn, hg, hn, hs, hz'] at h
  | .call _ .leaf, _, _, _, _, h, _, _, _ => by simp [rptAn] at h
  | .call _ (.var _), _, _, _, _, h, _, _, _ => by simp [rptAn] at h
  | .call _ (.stem _), _, _, _, _, h, _, _, _ => by simp [rptAn] at h
  | .call _ (.case _ _ _ _), _, _, _, _, h, _, _, _ => by simp [rptAn] at h
  | .call _ (.call _ _), _, _, _, _, h, _, _, _ => by simp [rptAn] at h

/-! ## Recursion on trees -/

/-- How the parameter of a recursion descends into a child: kept, or its first
or second child (`rptProj`). -/
inductive RptMode where
  | keep : RptMode
  | fst : RptMode
  | snd : RptMode
  deriving DecidableEq, Repr

/-- The descent as a first-order expression. -/
def rptDesc : RptMode → FO → FO
  | .keep, e => e
  | .fst, e => .case e .leaf (.var 0) (.var 1)
  | .snd, e => .case e .leaf (.var 0) (.var 0)

/-- The descent on trees: the first child of a stem or fork is its first
subtree, the second child of a fork its second, of a stem its subtree. -/
def rptProj : RptMode → Tree → Tree
  | .keep, t => t
  | .fst, leaf => leaf
  | .fst, stem u => u
  | .fst, fork u _ => u
  | .snd, leaf => leaf
  | .snd, stem u => u
  | .snd, fork _ v => v

theorem rptProj_size (m : RptMode) (t : Tree) : size (rptProj m t) ≤ size t := by
  cases m <;> cases t <;> simp [rptProj, size] <;> omega

theorem rptDesc_run (P : List FO) (m : RptMode) {env : List Tree} {i : Nat} {t : Tree}
    (h : env[i]? = some t) : ∃ k w, gcRunC P env (rptDesc m (.var i)) (rptProj m t) k w ∧ k ≤ 3 := by
  cases m with
  | keep => exact ⟨_, _, .var h, by omega⟩
  | fst =>
    cases t with
    | leaf => exact ⟨_, _, .caseLeaf (.var h) .leaf, by omega⟩
    | stem u => exact ⟨_, _, .caseStem (.var h) (.var rfl), by omega⟩
    | fork u v => exact ⟨_, _, .caseFork (.var h) (.var rfl), by omega⟩
  | snd =>
    cases t with
    | leaf => exact ⟨_, _, .caseLeaf (.var h) .leaf, by omega⟩
    | stem u => exact ⟨_, _, .caseStem (.var h) (.var rfl), by omega⟩
    | fork u v => exact ⟨_, _, .caseFork (.var h) (.var rfl), by omega⟩

/-- **The recursion**, function `f` of the program, on `fork (fork x p) s`:

    f(leaf, p; s) = g0(n; s),  f(stem u, p; s) = g1(n; f(u, ms p; s)),
    f(fork u v, p; s) = g2(n; f(v, mr p; f(u, ml p; s))),

with `n = fork x p`. The environment is `[s, n, a]`, then `[p, x, s, n, a]`. -/
def rptFoldBody (f g0 g1 g2 : Nat) (ms ml mr : RptMode) : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1)
        (.call g0 (.fork (.var 3) (.var 2)))
        (.call g1 (.fork (.var 4)
          (.call f (.fork (.fork (.var 0) (rptDesc ms (.var 1))) (.var 3)))))
        (.call g2 (.fork (.var 5)
          (.call f (.fork (.fork (.var 0) (rptDesc mr (.var 2)))
            (.call f (.fork (.fork (.var 1) (rptDesc ml (.var 2))) (.var 4)))))))))

/-- The steps of one level of the recursion. -/
def rptFoldT (σ0 σ1 σ2 : RptSig) : RptPoly := .add (.add (.add σ0.st σ1.st) σ2.st) (.c 40)

/-- The size added by one level. -/
def rptFoldZ (σ0 σ1 σ2 : RptSig) : RptPoly := .add (.add (.add σ0.sz σ1.sz) σ2.sz) (.c 1)

theorem rpt_ar1 {a t tu K ku : Nat} (hK : K ≤ t) (hu : ku ≤ (2 * a + 1) * tu) (ht : tu ≤ t) :
    K + ku ≤ (2 * (a + 1) + 1) * t := by
  have h1 := Nat.mul_le_mul_left (2 * a + 1) ht
  have e : (2 * (a + 1) + 1) * t = (2 * a + 1) * t + 2 * t := by
    rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 2 by omega, Nat.add_mul]
  omega

theorem rpt_ar2 {a b t tu tv K ku kv : Nat} (hK : K ≤ t) (hu : ku ≤ (2 * a + 1) * tu)
    (hv : kv ≤ (2 * b + 1) * tv) (htu : tu ≤ t) (htv : tv ≤ t) :
    K + ku + kv ≤ (2 * (a + b + 1) + 1) * t := by
  have h1 := Nat.mul_le_mul_left (2 * a + 1) htu
  have h2 := Nat.mul_le_mul_left (2 * b + 1) htv
  have e : (2 * (a + b + 1) + 1) * t = (2 * a + 1) * t + (2 * b + 1) * t + t := by
    rw [show 2 * (a + b + 1) + 1 = (2 * a + 1) + (2 * b + 1) + 1 by omega, Nat.add_mul,
      Nat.add_mul, Nat.one_mul]
  omega

theorem rpt_le_one_mul {c y : Nat} (h : c ≤ 1) : c * y ≤ y :=
  Nat.le_trans (Nat.mul_le_mul_right y h) (by simp)

/-- **The recursion runs within its bound**: at most `(2|x| + 1) · T(|n|)` steps
and a result of size at most `(2|x| + 1) · Z(|n|) + |s|`, when the three steps
meet their signatures with safe coefficient at most `1`. -/
theorem rptFold_run {P : List FO} {f g0 g1 g2 : Nat} {ms ml mr : RptMode} {σ0 σ1 σ2 : RptSig}
    (hf : P[f]? = some (rptFoldBody f g0 g1 g2 ms ml mr))
    (h0 : rptFnSem P g0 σ0) (h1 : rptFnSem P g1 σ1) (h2 : rptFnSem P g2 σ2)
    (c0 : σ0.c ≤ 1) (c1 : σ1.c ≤ 1) (c2 : σ2.c ≤ 1) :
    ∀ x p s, ∃ r k w, gcRunC P [fork (fork x p) s] (rptFoldBody f g0 g1 g2 ms ml mr) r k w ∧
      k ≤ (2 * size x + 1) * (rptFoldT σ0 σ1 σ2).ev (size (fork x p)) ∧
      size r ≤ (2 * size x + 1) * (rptFoldZ σ0 σ1 σ2).ev (size (fork x p)) + size s := by
  obtain ⟨b0, hb0, hr0⟩ := h0
  obtain ⟨b1, hb1, hr1⟩ := h1
  obtain ⟨b2, hb2, hr2⟩ := h2
  intro x
  induction x with
  | leaf =>
    intro p s
    obtain ⟨r, k, w, hr, hk, hs⟩ := hr0 (fork leaf p) s
    refine ⟨r, _, _, .caseFork (.var rfl) (.caseFork (.var rfl) (.caseLeaf (.var rfl)
      (.call (.fork (.var rfl) (.var rfl)) hb0 hr))), ?_, ?_⟩
    · simp only [rptFoldT, RptPoly.ev, size] at hk ⊢; omega
    · have := rpt_le_one_mul (y := size s) c0
      simp only [rptFoldZ, RptPoly.ev, size] at hs ⊢; omega
  | stem u ih =>
    intro p s
    obtain ⟨kd, wd, hd, hkd⟩ := rptDesc_run P ms (env := [u, p, stem u, s, fork (stem u) p,
      fork (fork (stem u) p) s]) (i := 1) rfl
    obtain ⟨ru, ku, wu, hru, hku, hsu⟩ := ih (rptProj ms p) s
    obtain ⟨r, k, w, hr, hk, hs⟩ := hr1 (fork (stem u) p) ru
    refine ⟨r, _, _, .caseFork (.var rfl) (.caseFork (.var rfl) (.caseStem (.var rfl)
      (.call (.fork (.var rfl) (.call (.fork (.fork (.var rfl) hd) (.var rfl)) hf hru)) hb1 hr))),
      ?_, ?_⟩
    · have hp := rptProj_size ms p
      have ht := RptPoly.ev_mono (rptFoldT σ0 σ1 σ2)
        (show size (fork u (rptProj ms p)) ≤ size (fork (stem u) p) by simp only [size]; omega)
      have hK : 30 + kd + k ≤ (rptFoldT σ0 σ1 σ2).ev (size (fork (stem u) p)) := by
        simp only [rptFoldT, RptPoly.ev] at hk ⊢; omega
      have := rpt_ar1 hK hku ht
      rw [show size (stem u) = size u + 1 from rfl]; omega
    · have hp := rptProj_size ms p
      have ht := RptPoly.ev_mono (rptFoldZ σ0 σ1 σ2)
        (show size (fork u (rptProj ms p)) ≤ size (fork (stem u) p) by simp only [size]; omega)
      have hc := rpt_le_one_mul (y := size ru) c1
      have hK : σ1.sz.ev (size (fork (stem u) p)) ≤ (rptFoldZ σ0 σ1 σ2).ev (size (fork (stem u) p)) := by
        simp only [rptFoldZ, RptPoly.ev]; omega
      have hu' : size ru - size s ≤ (2 * size u + 1) * (rptFoldZ σ0 σ1 σ2).ev (size (fork u (rptProj ms p))) := by
        omega
      have := rpt_ar1 hK hu' ht
      rw [show size (stem u) = size u + 1 from rfl]; omega
  | fork u v ihu ihv =>
    intro p s
    obtain ⟨kl, wl, hl, hkl⟩ := rptDesc_run P ml (env := [v, u, p, fork u v, s, fork (fork u v) p,
      fork (fork (fork u v) p) s]) (i := 2) rfl
    obtain ⟨kr, wr, hrr, hkr⟩ := rptDesc_run P mr (env := [v, u, p, fork u v, s, fork (fork u v) p,
      fork (fork (fork u v) p) s]) (i := 2) rfl
    obtain ⟨ru, ku, wu, hru, hku, hsu⟩ := ihu (rptProj ml p) s
    obtain ⟨rv, kv, wv, hrv, hkv, hsv⟩ := ihv (rptProj mr p) ru
    obtain ⟨r, k, w, hr, hk, hs⟩ := hr2 (fork (fork u v) p) rv
    refine ⟨r, _, _, .caseFork (.var rfl) (.caseFork (.var rfl) (.caseFork (.var rfl)
      (.call (.fork (.var rfl) (.call (.fork (.fork (.var rfl) hrr)
        (.call (.fork (.fork (.var rfl) hl) (.var rfl)) hf hru)) hf hrv)) hb2 hr))), ?_, ?_⟩
    · have hpl := rptProj_size ml p
      have hpr := rptProj_size mr p
      have htu := RptPoly.ev_mono (rptFoldT σ0 σ1 σ2)
        (show size (fork u (rptProj ml p)) ≤ size (fork (fork u v) p) by simp only [size]; omega)
      have htv := RptPoly.ev_mono (rptFoldT σ0 σ1 σ2)
        (show size (fork v (rptProj mr p)) ≤ size (fork (fork u v) p) by simp only [size]; omega)
      have hK : 30 + kl + kr + k ≤ (rptFoldT σ0 σ1 σ2).ev (size (fork (fork u v) p)) := by
        simp only [rptFoldT, RptPoly.ev] at hk ⊢; omega
      have := rpt_ar2 hK hku hkv htu htv
      rw [show size (fork u v) = size u + size v + 1 from rfl]; omega
    · have hpl := rptProj_size ml p
      have hpr := rptProj_size mr p
      have htu := RptPoly.ev_mono (rptFoldZ σ0 σ1 σ2)
        (show size (fork u (rptProj ml p)) ≤ size (fork (fork u v) p) by simp only [size]; omega)
      have htv := RptPoly.ev_mono (rptFoldZ σ0 σ1 σ2)
        (show size (fork v (rptProj mr p)) ≤ size (fork (fork u v) p) by simp only [size]; omega)
      have hc := rpt_le_one_mul (y := size rv) c2
      have hK : σ2.sz.ev (size (fork (fork u v) p))
          ≤ (rptFoldZ σ0 σ1 σ2).ev (size (fork (fork u v) p)) := by
        simp only [rptFoldZ, RptPoly.ev]; omega
      have hu' : size ru - size s ≤ (2 * size u + 1) * (rptFoldZ σ0 σ1 σ2).ev (size (fork u (rptProj ml p))) := by
        omega
      have hv' : size rv - size ru ≤ (2 * size v + 1) * (rptFoldZ σ0 σ1 σ2).ev (size (fork v (rptProj mr p))) := by
        omega
      have := rpt_ar2 hK hu' hv' htu htv
      rw [show size (fork u v) = size u + size v + 1 from rfl]; omega

/-! ## Programs -/

/-- A definition: a plain body over `[s, n, fork n s]`, or a recursion. -/
inductive RptDef where
  | plain : FO → RptDef
  | fold : Nat → Nat → Nat → RptMode → RptMode → RptMode → RptDef

/-- The body of definition number `f`. -/
def RptDef.body (f : Nat) : RptDef → FO
  | .plain B => .case (.var 0) .leaf .leaf B
  | .fold g0 g1 g2 ms ml mr => rptFoldBody f g0 g1 g2 ms ml mr

/-- The signature of a definition, given those of the earlier ones. -/
def rptDefSig (σs : List RptSig) : RptDef → Option RptSig
  | .plain B =>
    match rptAn σs [.sf, .nrm, .no] B with
    | some (st, sz, cs) =>
      let h0 := (rptSplit cs).1
      let h1 := (rptSplit (rptSplit cs).2).1
      let h2 := (rptSplit (rptSplit (rptSplit cs).2).2).1
      some ⟨.add st (.c 2), .add sz (rptMulC (h1 + h2) (.add .x (.c 1))), h0 + h2⟩
    | none => none
  | .fold g0 g1 g2 _ _ _ =>
    match σs[g0]?, σs[g1]?, σs[g2]? with
    | some σ0, some σ1, some σ2 =>
      if σ0.c ≤ 1 ∧ σ1.c ≤ 1 ∧ σ2.c ≤ 1 then
        some ⟨.mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldT σ0 σ1 σ2),
          .mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldZ σ0 σ1 σ2), 1⟩
      else none
    | _, _, _ => none

def rptProgAux (i : Nat) : List RptDef → List FO
  | [] => []
  | d :: ds => d.body i :: rptProgAux (i + 1) ds

/-- **The first-order program** of a list of definitions. -/
def rptProg (defs : List RptDef) : List FO := rptProgAux 0 defs

def rptCheckAux (acc : List RptSig) : List RptDef → Option (List RptSig)
  | [] => some acc
  | d :: ds =>
    match rptDefSig acc d with
    | some σ => rptCheckAux (acc ++ [σ]) ds
    | none => none

/-- **The checker**: the signatures of all definitions, each checked against
the earlier ones. -/
def rptCheck (defs : List RptDef) : Option (List RptSig) := rptCheckAux [] defs

theorem rptProgAux_get : ∀ (ds : List RptDef) (i j : Nat),
    (rptProgAux i ds)[j]? = (ds[j]?).map (fun d => d.body (i + j))
  | [], _, _ => rfl
  | d :: ds, i, 0 => by simp [rptProgAux]
  | d :: ds, i, j + 1 => by
    simp only [rptProgAux, List.getElem?_cons_succ, rptProgAux_get ds (i + 1) j]
    congr 2
    funext d
    congr 1
    omega

theorem rptProgAux_length : ∀ (ds : List RptDef) (i : Nat), (rptProgAux i ds).length = ds.length
  | [], _ => rfl
  | _ :: ds, i => by simp [rptProgAux, rptProgAux_length ds]

theorem rptProg_get {defs : List RptDef} {f : Nat} {d : RptDef} (h : defs[f]? = some d) :
    (rptProg defs)[f]? = some (d.body f) := by
  simp [rptProg, rptProgAux_get, h]

theorem rptCheckAux_spec : ∀ (ds : List RptDef) (acc out : List RptSig),
    rptCheckAux acc ds = some out →
    ∃ rest, out = acc ++ rest ∧ rest.length = ds.length ∧
      ∀ j d, ds[j]? = some d → ∃ σ, rest[j]? = some σ ∧ rptDefSig (acc ++ rest.take j) d = some σ
  | [], acc, out, h => by
    simp only [rptCheckAux, Option.some.injEq] at h
    subst h
    exact ⟨[], by simp, rfl, fun j d hd => by simp at hd⟩
  | d :: ds, acc, out, h => by
    cases hd : rptDefSig acc d with
    | none => simp [rptCheckAux, hd] at h
    | some σ =>
      simp only [rptCheckAux, hd] at h
      obtain ⟨rest, e, hl, hj⟩ := rptCheckAux_spec ds (acc ++ [σ]) out h
      refine ⟨σ :: rest, by simp [e], by simp [hl], fun j d' hd' => ?_⟩
      cases j with
      | zero =>
        simp at hd'
        subst hd'
        exact ⟨σ, rfl, by simpa using hd⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hd'
        obtain ⟨σ', h1, h2⟩ := hj j d' hd'
        exact ⟨σ', by simpa using h1, by simpa using h2⟩

theorem rptCheck_spec {defs : List RptDef} {sigs : List RptSig} (h : rptCheck defs = some sigs) :
    sigs.length = defs.length ∧ ∀ j d, defs[j]? = some d →
      ∃ σ, sigs[j]? = some σ ∧ rptDefSig (sigs.take j) d = some σ := by
  obtain ⟨rest, e, hl, hj⟩ := rptCheckAux_spec defs [] sigs h
  simp only [List.nil_append] at e hj
  rw [e]
  exact ⟨hl, hj⟩

theorem rptTake_get {α : Type} : ∀ (l : List α) (n g : Nat) (a : α), (l.take n)[g]? = some a →
    g < n ∧ l[g]? = some a
  | [], n, g, a, h => by simp at h
  | b :: l, 0, g, a, h => by simp at h
  | b :: l, n + 1, 0, a, h => by simpa using h
  | b :: l, n + 1, g + 1, a, h => by
    simp only [List.take_succ_cons, List.getElem?_cons_succ] at h
    have := rptTake_get l n g a h
    exact ⟨by omega, by simpa using this.2⟩

/-- **Every function of a checked program meets its signature.** -/
theorem rptCheck_sound {defs : List RptDef} {sigs : List RptSig} (h : rptCheck defs = some sigs) :
    ∀ f σ, sigs[f]? = some σ → rptFnSem (rptProg defs) f σ := by
  obtain ⟨hl, hj⟩ := rptCheck_spec h
  have main : ∀ M f σ, f < M → sigs[f]? = some σ → rptFnSem (rptProg defs) f σ := by
    intro M
    induction M with
    | zero => intro f σ hf; omega
    | succ M ih =>
      intro f σ hf hσ
      have hfl : f < defs.length := by
        rw [← hl]
        apply Nat.lt_of_not_le
        intro hc
        rw [List.getElem?_eq_none hc] at hσ
        cases hσ
      obtain ⟨d, hd⟩ : ∃ d, defs[f]? = some d := ⟨defs[f], List.getElem?_eq_getElem hfl⟩
      obtain ⟨σ', h1, h2⟩ := hj f d hd
      rw [hσ] at h1
      cases h1
      have hP := rptProg_get hd
      have hlow : ∀ g σg, (sigs.take f)[g]? = some σg → rptFnSem (rptProg defs) g σg := by
        intro g σg hg
        obtain ⟨hgf, hg'⟩ := rptTake_get sigs f g σg hg
        exact ih g σg (by omega) hg'
      cases d with
      | plain B =>
        cases hB : rptAn (sigs.take f) [.sf, .nrm, .no] B with
        | none => simp [rptDefSig, hB] at h2
        | some v =>
          obtain ⟨st, sz, cs⟩ := v
          simp only [rptDefSig, hB, Option.some.injEq] at h2
          subst h2
          refine ⟨_, hP, fun n s => ?_⟩
          have hE : rptEnvOK [.sf, .nrm, .no] (size n) [s, n, fork n s] := by
            refine ⟨rfl, fun i t hi ht => ?_⟩
            rcases i with _ | _ | _ | i
            · simp at hi
            · simp at ht; subst ht; exact Nat.le_refl _
            · simp at hi
            · simp at hi
          obtain ⟨r, k, w, hr, hk, hs⟩ := rptAn_sound hlow B _ _ _ _ hB _ _ hE
          refine ⟨r, _, _, .caseFork (.var rfl) hr, ?_, ?_⟩
          · simp only [RptPoly.ev]; omega
          · rw [rptSplit_wt, rptSplit_wt, rptSplit_wt, rptWt_nil_r] at hs
            simp only [RptPoly.ev, rptMulC_ev, size] at hs ⊢
            have a1 := Nat.mul_add (rptSplit (rptSplit (rptSplit cs).2).2).1 (size n + size s) 1
            have a2 := Nat.mul_add (rptSplit (rptSplit (rptSplit cs).2).2).1 (size n) (size s)
            have a3 := Nat.add_mul (rptSplit (rptSplit cs).2).1
              (rptSplit (rptSplit (rptSplit cs).2).2).1 (size n + 1)
            have a4 := Nat.add_mul (rptSplit cs).1 (rptSplit (rptSplit (rptSplit cs).2).2).1 (size s)
            have a5 := Nat.mul_add (rptSplit (rptSplit cs).2).1 (size n) 1
            have a6 := Nat.mul_add (rptSplit (rptSplit (rptSplit cs).2).2).1 (size n) 1
            simp only [Nat.mul_one] at a1 a5 a6
            omega
      | fold g0 g1 g2 ms ml mr =>
        cases e0 : (sigs.take f)[g0]? with
        | none => simp [rptDefSig, e0] at h2
        | some σ0 =>
        cases e1 : (sigs.take f)[g1]? with
        | none => simp [rptDefSig, e0, e1] at h2
        | some σ1 =>
        cases e2 : (sigs.take f)[g2]? with
        | none => simp [rptDefSig, e0, e1, e2] at h2
        | some σ2 =>
        by_cases hc : σ0.c ≤ 1 ∧ σ1.c ≤ 1 ∧ σ2.c ≤ 1
        · simp only [rptDefSig, e0, e1, e2] at h2
          simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h2
          subst h2
          have hrun := rptFold_run (f := f) (ms := ms) (ml := ml) (mr := mr) hP
            (hlow g0 σ0 e0) (hlow g1 σ1 e1) (hlow g2 σ2 e2) hc.1 hc.2.1 hc.2.2
          refine ⟨_, hP, fun n s => ?_⟩
          simp only [RptDef.body]
          have hT : 40 ≤ (rptFoldT σ0 σ1 σ2).ev (size n) := by simp [rptFoldT, RptPoly.ev]
          have hZ : 1 ≤ (rptFoldZ σ0 σ1 σ2).ev (size n) := by simp [rptFoldZ, RptPoly.ev]
          cases n with
          | leaf =>
            refine ⟨leaf, _, _, .caseFork (.var rfl) (.caseLeaf (.var rfl) .leaf), ?_, ?_⟩
            · simp only [RptPoly.ev, size] at hT ⊢; omega
            · simp only [RptPoly.ev, size] at hZ ⊢
              have := Nat.mul_le_mul_left 3 hZ
              omega
          | stem u =>
            refine ⟨leaf, _, _, .caseFork (.var rfl) (.caseStem (.var rfl) .leaf), ?_, ?_⟩
            · simp only [RptPoly.ev] at hT ⊢
              have := Nat.mul_le_mul_left (2 * size (stem u) + 1) hT
              omega
            · simp only [RptPoly.ev, size] at hZ ⊢
              have := Nat.mul_le_mul_left (2 * (size u + 1) + 1) hZ
              omega
          | fork x p =>
            obtain ⟨r, k, w, hr, hk, hs⟩ := hrun x p s
            refine ⟨r, k, w, hr, ?_, ?_⟩
            · have := Nat.mul_le_mul_right ((rptFoldT σ0 σ1 σ2).ev (size (fork x p)))
                (show 2 * size x + 1 ≤ 2 * size (fork x p) + 1 by simp only [size]; omega)
              simp only [RptPoly.ev]; omega
            · have := Nat.mul_le_mul_right ((rptFoldZ σ0 σ1 σ2).ev (size (fork x p)))
                (show 2 * size x + 1 ≤ 2 * size (fork x p) + 1 by simp only [size]; omega)
              simp only [RptPoly.ev]; omega
        · simp only [rptDefSig, e0, e1, e2] at h2
          simp [hc] at h2
  intro f σ hσ
  exact main (f + 1) f σ (by omega) hσ

/-! ## Polynomial time, as trees -/

/-- The largest variable index of an expression. -/
def rptMaxVar : FO → Nat
  | .var i => i
  | .leaf => 0
  | .stem e => rptMaxVar e
  | .fork a b => max (rptMaxVar a) (rptMaxVar b)
  | .case e e0 e1 e2 => max (max (rptMaxVar e) (rptMaxVar e0)) (max (rptMaxVar e1) (rptMaxVar e2))
  | .call _ e => rptMaxVar e

theorem rptVarsLe : ∀ (e : FO) (V : Nat), rptMaxVar e ≤ V → gcVarsLe V e = true
  | .var i, V, h => by simp [gcVarsLe, rptMaxVar] at h ⊢; omega
  | .leaf, _, _ => rfl
  | .stem e, V, h => by simp only [gcVarsLe]; exact rptVarsLe e V h
  | .fork a b, V, h => by
    simp only [rptMaxVar, Nat.max_le] at h
    simp only [gcVarsLe, Bool.and_eq_true]
    exact ⟨rptVarsLe a V h.1, rptVarsLe b V h.2⟩
  | .case e e0 e1 e2, V, h => by
    simp only [rptMaxVar, Nat.max_le] at h
    simp only [gcVarsLe, Bool.and_eq_true]
    exact ⟨⟨⟨rptVarsLe e V h.1.1, rptVarsLe e0 V h.1.2⟩, rptVarsLe e1 V h.2.1⟩, rptVarsLe e2 V h.2.2⟩
  | .call _ e, V, h => by simp only [gcVarsLe]; exact rptVarsLe e V h

/-- The largest variable index of a program. -/
def rptVmax (P : List FO) : Nat := P.foldr (fun e a => max (rptMaxVar e) a) 0

theorem rptVmax_ge : ∀ (P : List FO) (f : Nat) (e : FO), P[f]? = some e → rptMaxVar e ≤ rptVmax P
  | [], _, _, h => by simp at h
  | e' :: P, 0, e, h => by
    simp at h
    subst h
    simp only [rptVmax, List.foldr_cons]
    exact Nat.le_max_left _ _
  | e' :: P, f + 1, e, h => by
    simp only [List.getElem?_cons_succ] at h
    have := rptVmax_ge P f e h
    simp only [rptVmax, List.foldr_cons] at this ⊢
    exact Nat.le_trans this (Nat.le_max_right _ _)

/-- **The price of a first-order step in tree steps**, for the program `P`:
`425` for a `case`, `14 V + 17` for a variable, `L + 162` for a call. -/
def rptW (P : List FO) : Nat := 604 + 14 * rptVmax P + P.length

/-- **Polynomial time.** Function `f` of a checked program, as the tree
`fxEntry (rptProg defs) f`, runs on every `fork n s` in at most
`rptW · σ.st.ev |n| + 18` tree steps, with a result of size at most
`σ.sz.ev |n| + σ.c · |s|`. -/
theorem rpt_poly_time {defs : List RptDef} {sigs : List RptSig} (h : rptCheck defs = some sigs)
    {f : Nat} {σ : RptSig} (hf : sigs[f]? = some σ) (n s : Tree) :
    ∃ r m, EvalC (fxEntry (rptProg defs) f) (fork n s) r m ∧
      m ≤ rptW (rptProg defs) * σ.st.ev (size n) + 18 ∧
      size r ≤ σ.sz.ev (size n) + σ.c * size s := by
  obtain ⟨body, hb, hrun⟩ := rptCheck_sound h f σ hf
  obtain ⟨r, k, w, hr, hk, hs⟩ := hrun n s
  have hW := gcRunC_le (V := rptVmax (rptProg defs)) (W := rptW (rptProg defs))
    (by unfold rptW; omega) (by unfold rptW; omega) (by unfold rptW; omega)
    (fun f' b' hb' => rptVarsLe b' _ (rptVmax_ge _ f' b' hb')) hr
    (rptVarsLe body _ (rptVmax_ge _ f body hb))
  have hE : EvalC (fxEntry (rptProg defs) f) (fork n s) r (w + 18) := by
    rw [fxEntry_eq hb]
    exact gcEntry (gcSim hr)
  refine ⟨r, w + 18, hE, ?_, hs⟩
  have := Nat.mul_le_mul_left (rptW (rptProg defs)) hk
  omega

/-- **The degree read off the program**: at most
`rptW · coef · (|n| + 1)^deg + 18` tree steps. -/
theorem rpt_poly_deg {defs : List RptDef} {sigs : List RptSig} (h : rptCheck defs = some sigs)
    {f : Nat} {σ : RptSig} (hf : sigs[f]? = some σ) (n s : Tree) :
    ∃ r m, EvalC (fxEntry (rptProg defs) f) (fork n s) r m ∧
      m ≤ rptW (rptProg defs) * σ.st.coef * (size n + 1) ^ σ.st.deg + 18 := by
  obtain ⟨r, m, hE, hm, _⟩ := rpt_poly_time h hf n s
  refine ⟨r, m, hE, ?_⟩
  have := Nat.mul_le_mul_left (rptW (rptProg defs)) (σ.st.ev_le (size n))
  rw [← Nat.mul_assoc] at this
  omega

/-! ## Well-formedness, totality and exactness -/

theorem rptAn_wfe {σs : List RptSig} {L : Nat} (hL : σs.length ≤ L) :
    ∀ (e : FO) (Γ : List RptK) (v : RptPoly × RptPoly × List Nat), rptAn σs Γ e = some v →
      WFE L e Γ.length
  | .var i, Γ, v, h => by
    simp only [rptAn] at h
    simp only [WFE]
    apply Nat.lt_of_not_le
    intro hc
    rw [List.getElem?_eq_none hc] at h
    simp at h
  | .leaf, _, _, _ => trivial
  | .stem e, Γ, v, h => by
    cases he : rptAn σs Γ e with
    | none => simp [rptAn, he] at h
    | some ve => exact rptAn_wfe hL e Γ ve he
  | .fork a b, Γ, v, h => by
    cases ha : rptAn σs Γ a with
    | none => simp [rptAn, ha] at h
    | some va =>
      obtain ⟨s1, z1, c1⟩ := va
      cases hb : rptAn σs Γ b with
      | none => simp [rptAn, ha, hb] at h
      | some vb => exact And.intro (rptAn_wfe hL a Γ _ ha) (rptAn_wfe hL b Γ vb hb)
  | .case e e0 e1 e2, Γ, v, h => by
    cases he : rptAn σs Γ e with
    | none => simp [rptAn, he] at h
    | some ve =>
      obtain ⟨se, ze, ce⟩ := ve
      refine And.intro (rptAn_wfe hL e Γ _ he) ?_
      by_cases hz : rptZero ce = true
      · cases h0 : rptAn σs Γ e0 with
        | none => simp [rptAn, he, hz, h0] at h
        | some v0 =>
        obtain ⟨s0, z0, c0⟩ := v0
        cases h1 : rptAn σs (.nrm :: Γ) e1 with
        | none => simp [rptAn, he, hz, h0, h1] at h
        | some v1 =>
        obtain ⟨s1, z1, c1⟩ := v1
        cases h2 : rptAn σs (.nrm :: .nrm :: Γ) e2 with
        | none => simp [rptAn, he, hz, h0, h1, h2] at h
        | some v2 =>
        exact ⟨rptAn_wfe hL e0 Γ _ h0, rptAn_wfe hL e1 _ _ h1, rptAn_wfe hL e2 _ _ h2⟩
      · have hz' : rptZero ce = false := by simpa using hz
        cases h0 : rptAn σs Γ e0 with
        | none => simp [rptAn, he, hz', h0] at h
        | some v0 =>
        obtain ⟨s0, z0, c0⟩ := v0
        cases h1 : rptAn σs (.sf :: Γ) e1 with
        | none => simp [rptAn, he, hz', h0, h1] at h
        | some v1 =>
        obtain ⟨s1, z1, c1⟩ := v1
        cases h2 : rptAn σs (.sf :: .sf :: Γ) e2 with
        | none => simp [rptAn, he, hz', h0, h1, h2] at h
        | some v2 =>
        exact ⟨rptAn_wfe hL e0 Γ _ h0, rptAn_wfe hL e1 _ _ h1, rptAn_wfe hL e2 _ _ h2⟩
  | .call g (.fork en es), Γ, v, h => by
    cases hg : σs[g]? with
    | none => simp [rptAn, hg] at h
    | some σ =>
    cases hn : rptAn σs Γ en with
    | none => simp [rptAn, hg, hn] at h
    | some vn =>
    obtain ⟨sn, zn, cn⟩ := vn
    cases hs : rptAn σs Γ es with
    | none => simp [rptAn, hg, hn, hs] at h
    | some vs =>
    have hgl : g < σs.length := by
      apply Nat.lt_of_not_le
      intro hc
      rw [List.getElem?_eq_none hc] at hg
      cases hg
    exact And.intro (by omega) (And.intro (rptAn_wfe hL en Γ _ hn) (rptAn_wfe hL es Γ vs hs))
  | .call _ .leaf, _, _, h => by simp [rptAn] at h
  | .call _ (.var _), _, _, h => by simp [rptAn] at h
  | .call _ (.stem _), _, _, h => by simp [rptAn] at h
  | .call _ (.case _ _ _ _), _, _, h => by simp [rptAn] at h
  | .call _ (.call _ _), _, _, h => by simp [rptAn] at h

theorem rptDesc_wfe (L : Nat) (m : RptMode) {i k : Nat} (h : i < k) :
    WFE L (rptDesc m (.var i)) k := by
  cases m <;> simp [rptDesc, WFE] <;> omega

theorem rptTake_lt {α : Type} {l : List α} {f g : Nat} {a : α} (h : (l.take f)[g]? = some a) :
    g < f := (rptTake_get l f g a h).1

/-- **Checked programs are well formed.** -/
theorem rptCheck_wfp {defs : List RptDef} {sigs : List RptSig} (h : rptCheck defs = some sigs) :
    WFP (rptProg defs) := by
  obtain ⟨hl, hj⟩ := rptCheck_spec h
  intro f body hb
  simp only [rptProg, rptProgAux_get, Nat.zero_add] at hb
  cases hd : defs[f]? with
  | none => simp [hd] at hb
  | some d =>
    simp [hd] at hb
    subst hb
    have hfl : f < defs.length := by
      apply Nat.lt_of_not_le
      intro hc
      rw [List.getElem?_eq_none hc] at hd
      cases hd
    have hL : (rptProg defs).length = defs.length := rptProgAux_length defs 0
    obtain ⟨σ, _, h2⟩ := hj f d hd
    have hlen : (sigs.take f).length ≤ (rptProg defs).length := by
      rw [List.length_take, hL]; omega
    cases d with
    | plain B =>
      cases hB : rptAn (sigs.take f) [.sf, .nrm, .no] B with
      | none => simp [rptDefSig, hB] at h2
      | some v =>
        exact (⟨Nat.zero_lt_one, trivial, trivial, rptAn_wfe hlen B _ v hB⟩ :
          WFE _ (.var 0) 1 ∧ WFE _ .leaf 1 ∧ WFE _ .leaf (1 + 1) ∧ WFE _ B (1 + 2))
    | fold g0 g1 g2 ms ml mr =>
      cases e0 : (sigs.take f)[g0]? with
      | none => simp [rptDefSig, e0] at h2
      | some σ0 =>
      cases e1 : (sigs.take f)[g1]? with
      | none => simp [rptDefSig, e0, e1] at h2
      | some σ1 =>
      cases e2 : (sigs.take f)[g2]? with
      | none => simp [rptDefSig, e0, e1, e2] at h2
      | some σ2 =>
      have l0 := rptTake_lt e0
      have l1 := rptTake_lt e1
      have l2 := rptTake_lt e2
      rw [hL]
      simp only [RptDef.body, rptFoldBody, WFE]
      repeat' (first | exact rptDesc_wfe _ _ (by omega) | exact trivial | omega | apply And.intro)

theorem rptRunC_run {P : List FO} {env : List Tree} {e : FO} {r : Tree} {k w : Nat}
    (h : gcRunC P env e r k w) : Run P env e r := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | caseStem _ _ ih ih1 => exact .caseStem ih ih1
  | caseFork _ _ ih ih2 => exact .caseFork ih ih2
  | call _ hP _ ih ihb => exact .call ih hP ihb

/-- **Checked programs are total.** -/
theorem rpt_total {defs : List RptDef} {sigs : List RptSig} (h : rptCheck defs = some sigs)
    {f : Nat} {σ : RptSig} (hf : sigs[f]? = some σ) (n s : Tree) :
    ∃ r, Eval (fxEntry (rptProg defs) f) (fork n s) r := by
  obtain ⟨r, m, hE, _⟩ := rpt_poly_time h hf n s
  exact ⟨r, hE.eval⟩

/-- **The tree of a function computes its first-order function.** -/
theorem rpt_eval_iff {defs : List RptDef} {sigs : List RptSig} (h : rptCheck defs = some sigs)
    {f : Nat} {d : RptDef} (hd : defs[f]? = some d) (a r : Tree) :
    Run (rptProg defs) [a] (d.body f) r ↔ Eval (fxEntry (rptProg defs) f) a r :=
  (fxCompile_exact _ (rptCheck_wfp h) (rptProg_get hd)).2 a r

/-! ## The diagonal: no program interprets its own degree -/

theorem rptRun_append {P Q : List FO} {env : List Tree} {e : FO} {r : Tree}
    (h : Run P env e r) : Run (P ++ Q) env e r := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | caseStem _ _ ih ih1 => exact .caseStem ih ih1
  | caseFork _ _ ih ih2 => exact .caseFork ih ih2
  | @call env f e a body r _ hP _ ih ihb =>
    have hf : f < P.length := by
      apply Nat.lt_of_not_le
      intro hc
      rw [List.getElem?_eq_none hc] at hP
      cases hP
    exact .call ih (by rw [List.getElem?_append_left hf]; exact hP) ihb

theorem rptProgAux_append : ∀ (ds : List RptDef) (d : RptDef) (i : Nat),
    rptProgAux i (ds ++ [d]) = rptProgAux i ds ++ [d.body (i + ds.length)]
  | [], d, i => by simp [rptProgAux]
  | d' :: ds, d, i => by
    simp only [List.cons_append, rptProgAux, rptProgAux_append ds d (i + 1), List.length_cons,
      show i + (ds.length + 1) = i + 1 + ds.length by omega]

theorem rptCheckAux_append : ∀ (ds : List RptDef) (d : RptDef) (acc out : List RptSig) (σ : RptSig),
    rptCheckAux acc ds = some out → rptDefSig out d = some σ →
    rptCheckAux acc (ds ++ [d]) = some (out ++ [σ])
  | [], d, acc, out, σ, h, hd => by
    simp only [rptCheckAux, Option.some.injEq] at h
    subst h
    simp [rptCheckAux, hd]
  | d' :: ds, d, acc, out, σ, h, hd => by
    cases h' : rptDefSig acc d' with
    | none => simp [rptCheckAux, h'] at h
    | some σ' =>
      simp only [rptCheckAux, h'] at h
      simp only [List.cons_append, rptCheckAux, h']
      exact rptCheckAux_append ds d (acc ++ [σ']) out σ h hd

/-- The diagonal program: `d(n; s) = stem (u(fork n n; leaf))`. -/
def rptDiagBody (u : Nat) : FO := .stem (.call u (.fork (.fork (.var 1) (.var 1)) .leaf))

/-- Its step bound. -/
def rptDiagSt (σ : RptSig) : RptPoly :=
  .add (.add (.add (.add (.add (.add (.c 1) (.c 1)) (.c 1)) (.c 1)) (.c 2))
    (.comp σ.st (.add (.add .x .x) (.c 1)))) (.c 1)

theorem rptDiag_an (σs : List RptSig) {u : Nat} {σ : RptSig} (hu : σs[u]? = some σ) :
    rptAn σs [.sf, .nrm, .no] (rptDiagBody u) = some (rptDiagSt σ,
      .add (.add (.comp σ.sz (.add (.add .x .x) (.c 1))) (rptMulC σ.c (.c 1))) (.c 1), []) := by
  simp [rptAn, rptDiagBody, hu, rptVAdd, rptZero, rptVSmul, rptDiagSt]

/-- **No checked program interprets every checked program of its own degree.**
If `u` is a function of a checked program whose step polynomial has degree
`d`, there is a checked program `g` whose step polynomial has degree at most
`d` (it is `u`'s program with the diagonal function added) and an input `x`
such that `u` does not return `g(x)` on `(g, x)`, `g` being given as its tree.
The proof is the diagonal argument: `g(x) = stem (u(x, x))` at `x = g`. -/
theorem rpt_no_universal {defs : List RptDef} {sigs : List RptSig} (h : rptCheck defs = some sigs)
    {u : Nat} {σ : RptSig} (hu : sigs[u]? = some σ) :
    ¬ ∀ (defs' : List RptDef) (sigs' : List RptSig) (g : Nat) (σ' : RptSig),
      rptCheck defs' = some sigs' → sigs'[g]? = some σ' → σ'.st.deg ≤ σ.st.deg →
      ∀ x r, Eval (fxEntry (rptProg defs') g) (fork x leaf) r →
        Eval (fxEntry (rptProg defs) u) (fork (fork (fxEntry (rptProg defs') g) x) leaf) r := by
  intro hU
  obtain ⟨hl, hj⟩ := rptCheck_spec h
  -- the diagonal definition and its signature
  have hA := rptDiag_an sigs hu
  obtain ⟨σD, hσD⟩ : ∃ σD, rptDefSig sigs (.plain (rptDiagBody u)) = some σD := by
    simp [rptDefSig, hA]
  have hdeg : σD.st.deg ≤ σ.st.deg := by
    simp only [rptDefSig, hA, Option.some.injEq] at hσD
    subst hσD
    simp [RptPoly.deg, rptDiagSt]
  obtain ⟨defs', hdefs'⟩ : ∃ d', d' = defs ++ [.plain (rptDiagBody u)] := ⟨_, rfl⟩
  have hc' : rptCheck defs' = some (sigs ++ [σD]) := by
    rw [hdefs']; exact rptCheckAux_append defs _ [] sigs σD h hσD
  have hg : (sigs ++ [σD])[defs.length]? = some σD := by
    rw [← hl]; simp
  obtain ⟨T, hT⟩ : ∃ T, T = fxEntry (rptProg defs') defs.length := ⟨_, rfl⟩
  -- the diagonal program is total
  obtain ⟨r, hr⟩ := rpt_total hc' hg T leaf
  rw [← hT] at hr
  -- so the interpreter returns its value on `(T, T)`
  have hUr := hU defs' (sigs ++ [σD]) defs.length σD hc' hg hdeg T r (by rw [← hT]; exact hr)
  rw [← hT] at hUr
  -- read back as a run of `u`'s body, in the larger program
  have hul : u < defs.length := by
    rw [← hl]
    apply Nat.lt_of_not_le
    intro hc
    rw [List.getElem?_eq_none hc] at hu
    cases hu
  obtain ⟨du, hdu⟩ : ∃ du, defs[u]? = some du := ⟨defs[u], List.getElem?_eq_getElem hul⟩
  have hrun := (rpt_eval_iff h hdu _ _).2 hUr
  have hP' : rptProg defs' = rptProg defs ++ [RptDef.body defs.length (.plain (rptDiagBody u))] := by
    rw [hdefs']
    simp only [rptProg, rptProgAux_append, Nat.zero_add]
  have hrun' : Run (rptProg defs') [fork (fork T T) leaf] (du.body u) r := by
    rw [hP']; exact rptRun_append hrun
  have hdu' : (rptProg defs')[u]? = some (du.body u) := by
    rw [hP', List.getElem?_append_left (by rw [rptProg, rptProgAux_length]; exact hul)]
    exact rptProg_get hdu
  have hD : defs'[defs.length]? = some (.plain (rptDiagBody u)) := by rw [hdefs']; simp
  have hrunD : Run (rptProg defs') [fork T leaf] ((RptDef.plain (rptDiagBody u)).body defs.length)
      (stem r) :=
    .caseFork (.var rfl) (.stem (.call (.fork (.fork (.var rfl) (.var rfl)) .leaf) hdu' hrun'))
  have hE := (rpt_eval_iff hc' hD _ _).1 hrunD
  rw [← hT] at hE
  have e := hr.det hE
  have := congrArg size e
  simp only [size] at this
  omega

end Tree
end TreeCalculus

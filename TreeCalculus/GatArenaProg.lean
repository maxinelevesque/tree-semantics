/-
# The arena's program: equality, a budgeted interpreter, and the bots' dispatcher, with exact weights

The arena (`GatArenaBots`, `GatArenaTable`) puts bots that read, run and prove
in one calculus. Its code-reading and code-running bots share one first-order
program `garProg` (four functions of `Tree.FO`), compiled by `GatRun`'s
compiler; `GatCostSim` turns every counted run of it (`Tree.gcRunC`, whose
weight is what the compiled tree pays) into an exact `EvalC` cost. Here are
the program and its counted runs.

**Function 0, equality** (`garEqF`), on `△ a b`: `tt` if `a = b`, else `ff`,
comparing the right subtrees first and stopping at the first difference.
Its weight is exactly `garEqW a b`, a structural recursion that stops where
the trees first differ (`garEq_run`).

**Function 1, the budgeted interpreter** (`garSimF`), on `△ ⌜n⌝ (△ a c)` with
`⌜n⌝ = Tree.num n` (unary): it runs `a c` by the seven rules of `EvalC`,
spending one unit of fuel per rule and threading the rest. Exactly:

* if `EvalC a c r j` and `j ≤ n`, it answers `△ r ⌜n - j⌝`, with weight
  `N`, `j < N ≤ 4000 j` (`garSim_ok`);
* if every run of `a c` costs more than `n` (or there is none), it answers
  `△`, with weight `N`, `n < N ≤ 4000 (n + 1)` (`garSim_fail`).

So the fuel is an `EvalC` budget: the interpreter succeeds exactly on runs of
cost at most `n`, and its own cost is at least the cost of what it ran (on
success) or of the fuel it burnt (on failure), and at most 4000 times it. It
always halts, whatever `a c` does.

**Function 3, the tag** (`garTagF`): reads the subtree `t` at the position
`△ (△ (△ _ (△ (△ t _)))) _` of its argument (`garTag`), weight at most 1700.

**Function 2, the dispatcher** (`garMainF`), is run by the bots; its runs are
in `GatArenaBots`.

* `garEqF`, `garSimF`, `garMainF`, `garTagF`, `garProg`   the program
* `garMk`, `garMkB`, `garMkLe`, `gar_nav`, `gar_call`   building counted runs
* `garEqW`, **`garEq_run`**   equality, with its exact weight
* `garTag`, `garTag_run`      the tag
* **`garSim_ok`**, `garSim_zero`, **`garSim_fail`**   the interpreter: success within the
                              budget, and failure when every run costs more

Not proved here. The weights are those of this compiler (environments as
fork-lists, linear dispatch); the constant 4000 bounds the weight of one
interpreted rule and is not tight. Nothing here says what the interpreter does
on inputs that are not of the form `△ ⌜n⌝ (△ a c)`.
-/
import TreeCalculus.GatCostSim
import TreeCalculus.GatPrudentBotGames

namespace TreeCalculus
namespace Gat

/-! ## The program -/

/-- Function 0: equality of `a` and `b` on `△ a b`, right subtrees first. -/
def garEqF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) .leaf .leaf)
      (.case (.var 1) .leaf (.call 0 (.fork (.var 1) (.var 0))) .leaf)
      (.case (.var 2) .leaf .leaf
        (.case (.call 0 (.fork (.var 2) (.var 0)))
          .leaf
          (.call 0 (.fork (.var 4) (.var 2)))
          .leaf)))

/-- Function 1: the budgeted interpreter, on `△ ⌜n⌝ (△ a c)`; `△` when the
fuel runs out, `△ r ⌜m⌝` with the fuel `m` left otherwise. -/
def garSimF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.var 1)
          (.fork (.stem (.var 0)) (.var 2))
          (.fork (.fork (.var 0) (.var 1)) (.var 3))
          (.case (.var 1)
            (.fork (.var 0) (.var 4))
            (.case (.call 1 (.fork (.var 5) (.fork (.var 0) (.var 3))))
              .leaf .leaf
              (.case (.call 1 (.fork (.var 0) (.fork (.var 3) (.var 5))))
                .leaf .leaf
                (.call 1 (.fork (.var 0) (.fork (.var 3) (.var 1))))))
            (.case (.var 4)
              (.fork (.var 1) (.var 6))
              (.call 1 (.fork (.var 7) (.fork (.var 1) (.var 0))))
              (.case (.call 1 (.fork (.var 8) (.fork (.var 4) (.var 1))))
                .leaf .leaf
                (.call 1 (.fork (.var 0) (.fork (.var 1) (.var 2)))))))))
      .leaf)

/-- Function 2: the bots' dispatcher, on `△ (△ (△ τ κ) Y) W`, where `W` is the
bot's own self-application part and `κ` its kind: `△` CliqueBot, `△ _`
the similarity bot, `△ d ⌜b⌝` the grounded simulator with budget `b` and
default answer `d` (given when the simulation runs out of fuel). -/
def garMainF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.var 0)
          (.call 0 (.fork (.var 2) (.fork (.stem (.var 4)) (.fork .leaf (.var 4)))))
          (.case (.var 5) .leaf .leaf
            (.case (.stem (.call 3 (.var 5))) .leaf
              (.case (.stem (.fork (.var 2) (.stem (.fork (.var 0) (.var 4))))) .leaf
                (.call 0 (.fork (.var 7) (.fork (.stem (.var 0)) (.fork .leaf (.var 0)))))
                .leaf)
              .leaf))
          (.case (.call 1 (.fork (.var 0) (.fork (.var 4)
              (.fork (.stem (.var 6)) (.fork .leaf (.var 6))))))
            (.var 1)
            .leaf
            (.var 1)))))

/-- Function 3: the tag of a bot of the arena's shape. -/
def garTagF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 0) .leaf
          (.case (.var 0) .leaf .leaf (.var 1))
          .leaf))
      .leaf)

/-- **The arena's program.** -/
def garProg : List Tree.FO := [garEqF, garSimF, garMainF, garTagF]

/-! ## Building counted runs -/

theorem garMk {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree} {k N M : Nat}
    (h : Tree.gcRunC P env e r k N) (hN : N = M) : ∃ k, Tree.gcRunC P env e r k M :=
  ⟨k, hN ▸ h⟩

theorem garMkB {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree} {k N lo hi : Nat}
    (h : Tree.gcRunC P env e r k N) (h1 : lo < N) (h2 : N ≤ hi) :
    ∃ k N, Tree.gcRunC P env e r k N ∧ lo < N ∧ N ≤ hi :=
  ⟨k, N, h, h1, h2⟩

theorem garMkLe {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree} {k N hi : Nat}
    (h : Tree.gcRunC P env e r k N) (h2 : N ≤ hi) :
    ∃ k N, Tree.gcRunC P env e r k N ∧ N ≤ hi :=
  ⟨k, N, h, h2⟩

section
variable {P : List Tree.FO} {env : List Tree} {e e0 e1 e2 body : Tree.FO} {r a u v : Tree}
  {i f k n k' n' kb nb : Nat}

theorem garCVL (hi : env[i]? = some Tree.leaf) (h : Tree.gcRunC P env e0 r k n) :
    Tree.gcRunC P env (.case (.var i) e0 e1 e2) r (1 + k + 1) (14 * i + 17 + n + 26) :=
  Tree.gcRunC.caseLeaf (Tree.gcRunC.var hi) h

theorem garCVS (hi : env[i]? = some (Tree.stem u)) (h : Tree.gcRunC P (u :: env) e1 r k n) :
    Tree.gcRunC P env (.case (.var i) e0 e1 e2) r (1 + k + 1) (14 * i + 17 + n + 130) :=
  Tree.gcRunC.caseStem (Tree.gcRunC.var hi) h

theorem garCVF (hi : env[i]? = some (Tree.fork u v)) (h : Tree.gcRunC P (v :: u :: env) e2 r k n) :
    Tree.gcRunC P env (.case (.var i) e0 e1 e2) r (1 + k + 1) (14 * i + 17 + n + 425) :=
  Tree.gcRunC.caseFork (Tree.gcRunC.var hi) h

theorem garCSS (h : Tree.gcRunC P env e u k n) (hb : Tree.gcRunC P (u :: env) e1 r k' n') :
    Tree.gcRunC P env (.case (.stem e) e0 e1 e2) r (k + 1 + k' + 1) (n + 9 + n' + 130) :=
  Tree.gcRunC.caseStem (Tree.gcRunC.stem h) hb

theorem garCCL (hb : Tree.gcRunC P [a] body Tree.leaf kb nb) (hf : P[f]? = some body)
    (ha : Tree.gcRunC P env e a k n) (h : Tree.gcRunC P env e0 r k' n') :
    Tree.gcRunC P env (.case (.call f e) e0 e1 e2) r (k + kb + 1 + k' + 1)
      (n + nb + f + 163 + n' + 26) :=
  Tree.gcRunC.caseLeaf (Tree.gcRunC.call ha hf hb) h

theorem garCCS (hb : Tree.gcRunC P [a] body (Tree.stem u) kb nb) (hf : P[f]? = some body)
    (ha : Tree.gcRunC P env e a k n) (h : Tree.gcRunC P (u :: env) e1 r k' n') :
    Tree.gcRunC P env (.case (.call f e) e0 e1 e2) r (k + kb + 1 + k' + 1)
      (n + nb + f + 163 + n' + 130) :=
  Tree.gcRunC.caseStem (Tree.gcRunC.call ha hf hb) h

theorem garCCF (hb : Tree.gcRunC P [a] body (Tree.fork u v) kb nb) (hf : P[f]? = some body)
    (ha : Tree.gcRunC P env e a k n) (h : Tree.gcRunC P (v :: u :: env) e2 r k' n') :
    Tree.gcRunC P env (.case (.call f e) e0 e1 e2) r (k + kb + 1 + k' + 1)
      (n + nb + f + 163 + n' + 425) :=
  Tree.gcRunC.caseFork (Tree.gcRunC.call ha hf hb) h

theorem garCSC (hb : Tree.gcRunC P [a] body u kb nb) (hf : P[f]? = some body)
    (ha : Tree.gcRunC P env e a k n) (h : Tree.gcRunC P (u :: env) e1 r k' n') :
    Tree.gcRunC P env (.case (.stem (.call f e)) e0 e1 e2) r (k + kb + 1 + 1 + k' + 1)
      (n + nb + f + 163 + 9 + n' + 130) :=
  Tree.gcRunC.caseStem (Tree.gcRunC.stem (Tree.gcRunC.call ha hf hb)) h

theorem garCC (hb : Tree.gcRunC P [a] body r kb nb) (hf : P[f]? = some body)
    (ha : Tree.gcRunC P env e a k n) :
    Tree.gcRunC P env (.call f e) r (k + kb + 1) (n + nb + f + 163) :=
  Tree.gcRunC.call ha hf hb

end

/-- One step of a counted run: a variable, a constructor, or a `case` on a
variable or on a stem. (`apply`, not `refine`: the counts of the sub-runs are
fixed only when those are built.) -/
syntax "gar_nav" : tactic
macro_rules
  | `(tactic| gar_nav) => `(tactic| first
    | exact Tree.gcRunC.var rfl
    | exact Tree.gcRunC.leaf
    | (apply garCVL; rfl)
    | (apply garCVS; rfl)
    | (apply garCVF; rfl)
    | apply garCSS
    | apply Tree.gcRunC.stem
    | apply Tree.gcRunC.fork)

/-- A call, or a `case` on a call (possibly under a stem), whose body run is `h`. -/
syntax "gar_call " term : tactic
macro_rules
  | `(tactic| gar_call $h) => `(tactic| first
    | (apply garCCL $h; rfl)
    | (apply garCCS $h; rfl)
    | (apply garCCF $h; rfl)
    | (apply garCSC $h; rfl)
    | (apply garCC $h; rfl))

/-! ## Equality -/

/-- The exact weight of the equality test. -/
def garEqW : Tree → Tree → Nat
  | .leaf, .leaf => 552
  | .leaf, .stem _ => 647
  | .leaf, .fork _ _ => 942
  | .stem _, .leaf => 661
  | .stem a, .stem b => 992 + garEqW a b
  | .stem _, .fork _ _ => 1060
  | .fork _ _, .leaf => 970
  | .fork _ _, .stem _ => 1074
  | .fork a1 a2, .fork b1 b2 =>
    if a2 = b2 then 2038 + garEqW a2 b2 + garEqW a1 b1 else 1637 + garEqW a2 b2

/-- **Equality, with its exact weight.** -/
theorem garEq_run : ∀ a b : Tree,
    ∃ k, Tree.gcRunC garProg [.fork a b] garEqF (gtBool (decide (a = b))) k (garEqW a b)
  | .leaf, .leaf => by
    exact garMk
      (by
        repeat gar_nav)
      (by
        rfl)
  | .leaf, .stem _ => by
    exact garMk
      (by
        repeat gar_nav)
      (by
        rfl)
  | .leaf, .fork _ _ => by
    exact garMk
      (by
        repeat gar_nav)
      (by
        rfl)
  | .stem _, .leaf => by
    exact garMk
      (by
        repeat gar_nav)
      (by
        rfl)
  | .stem a, .stem b => by
    obtain ⟨k1, ih⟩ := garEq_run a b
    simp only [Tree.stem.injEq]
    exact garMk
      (by
        repeat gar_nav
        gar_call ih
        repeat gar_nav)
      (by
        simp only [garEqW]; omega)
  | .stem _, .fork _ _ => by
    exact garMk
      (by
        repeat gar_nav)
      (by
        rfl)
  | .fork _ _, .leaf => by
    exact garMk
      (by
        repeat gar_nav)
      (by
        rfl)
  | .fork _ _, .stem _ => by
    exact garMk
      (by
        repeat gar_nav)
      (by
        rfl)
  | .fork a1 a2, .fork b1 b2 => by
    obtain ⟨k2, ih2⟩ := garEq_run a2 b2
    obtain ⟨k1, ih1⟩ := garEq_run a1 b1
    by_cases h2 : a2 = b2
    · subst h2
      have e : decide (Tree.fork a1 a2 = Tree.fork b1 a2) = decide (a1 = b1) := by
        simp only [Tree.fork.injEq, and_true]
      rw [e]
      simp only [decide_true, gtBool] at ih2
      exact garMk
        (by
          repeat gar_nav
          gar_call ih2
          repeat gar_nav
          gar_call ih1
          repeat gar_nav)
        (by
          simp only [garEqW, eq_self, ↓reduceIte]
          omega)
    · have e : decide (Tree.fork a1 a2 = Tree.fork b1 b2) = false := by
        simp only [Tree.fork.injEq, h2, and_false, decide_false]
      rw [e]
      simp only [h2, decide_false, gtBool] at ih2
      exact garMk
        (by
          repeat gar_nav
          gar_call ih2
          repeat gar_nav)
        (by
          simp only [garEqW, h2, ↓reduceIte]
          omega)

/-! ## The tag -/

/-- The tag of a tree of the arena's shape; `△` otherwise. -/
def garTag : Tree → Tree
  | .fork (.stem (.fork _ (.stem (.fork t _)))) _ => t
  | _ => .leaf

theorem garTag_run (Y : Tree) :
    ∃ k N, Tree.gcRunC garProg [Y] garTagF (garTag Y) k N ∧ N ≤ 1700 := by
  rcases Y with _ | _ | ⟨_ | W | _, y2⟩
  · exact garMkLe
      (by
        repeat gar_nav)
      (by
        omega)
  · exact garMkLe
      (by
        repeat gar_nav)
      (by
        omega)
  · exact garMkLe
      (by
        repeat gar_nav)
      (by
        omega)
  · rcases W with _ | _ | ⟨w1, _ | P | _⟩
    · exact garMkLe
        (by
          repeat gar_nav)
        (by
          omega)
    · exact garMkLe
        (by
          repeat gar_nav)
        (by
          omega)
    · exact garMkLe
        (by
          repeat gar_nav)
        (by
          omega)
    · rcases P with _ | _ | ⟨t, κ⟩
      · exact garMkLe
          (by
            repeat gar_nav)
          (by
            omega)
      · exact garMkLe
          (by
            repeat gar_nav)
          (by
            omega)
      · exact garMkLe
          (by
            repeat gar_nav)
          (by
            omega)
    · exact garMkLe
        (by
          repeat gar_nav)
        (by
          omega)
  · exact garMkLe
      (by
        repeat gar_nav)
      (by
        omega)

/-! ## The interpreter -/

/-- **The interpreter succeeds within the budget**: a run of `a c` of cost `j`,
with `m` fuel to spare, is reproduced, and the fuel left is returned; the
interpreter's weight is more than `j` and at most `4000 j`. -/
theorem garSim_ok {a c r : Tree} {j : Nat} (h : Tree.EvalC a c r j) :
    ∀ m, ∃ k N, Tree.gcRunC garProg [.fork (Tree.num (m + j)) (.fork a c)] garSimF
      (.fork r (Tree.num m)) k N ∧ j < N ∧ N ≤ 4000 * j := by
  induction h with
  | leaf z =>
    intro m
    simp only [Tree.num]
    exact garMkB
      (by
        repeat gar_nav)
      (by
        omega)
      (by
        omega)
  | stem u z =>
    intro m
    simp only [Tree.num]
    exact garMkB
      (by
        repeat gar_nav)
      (by
        omega)
      (by
        omega)
  | k y z =>
    intro m
    simp only [Tree.num]
    exact garMkB
      (by
        repeat gar_nav)
      (by
        omega)
      (by
        omega)
  | @s x y z xz yz r n1 n2 n3 _ _ _ ih1 ih2 ih3 =>
    intro m
    obtain ⟨k1, N1, r1, l1, u1⟩ := ih1 (m + n3 + n2)
    obtain ⟨k2, N2, r2, l2, u2⟩ := ih2 (m + n3)
    obtain ⟨k3, N3, r3, l3, u3⟩ := ih3 m
    rw [show m + (n1 + n2 + n3 + 1) = m + n3 + n2 + n1 + 1 by omega]
    simp only [Tree.num]
    exact garMkB
      (by
        repeat gar_nav
        gar_call r1
        repeat gar_nav
        gar_call r2
        repeat gar_nav
        gar_call r3
        repeat gar_nav)
      (by
        omega)
      (by
        omega)
  | tleaf w x y =>
    intro m
    simp only [Tree.num]
    exact garMkB
      (by
        repeat gar_nav)
      (by
        omega)
      (by
        omega)
  | @tstem w x y u r n _ ih =>
    intro m
    obtain ⟨k1, N1, r1, l1, u1⟩ := ih m
    rw [show m + (n + 1) = m + n + 1 by omega]
    simp only [Tree.num]
    exact garMkB
      (by
        repeat gar_nav
        gar_call r1
        repeat gar_nav)
      (by
        omega)
      (by
        omega)
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    intro m
    obtain ⟨k1, N1, r1, l1, u1⟩ := ih1 (m + n2)
    obtain ⟨k2, N2, r2, l2, u2⟩ := ih2 m
    rw [show m + (n1 + n2 + 1) = m + n2 + n1 + 1 by omega]
    simp only [Tree.num]
    exact garMkB
      (by
        repeat gar_nav
        gar_call r1
        repeat gar_nav
        gar_call r2
        repeat gar_nav)
      (by
        omega)
      (by
        omega)

/-- With no fuel the interpreter answers `△`. -/
theorem garSim_zero (a c : Tree) :
    ∃ k N, Tree.gcRunC garProg [.fork (Tree.num 0) (.fork a c)] garSimF .leaf k N ∧
      0 < N ∧ N ≤ 4000 * (0 + 1) := by
  exact garMkB
    (by
      repeat gar_nav)
    (by
      omega)
    (by
      omega)

theorem garSim_failB : ∀ (B n : Nat) (a c : Tree), n ≤ B →
    (∀ r j, Tree.EvalC a c r j → n < j) →
    ∃ k N, Tree.gcRunC garProg [.fork (Tree.num n) (.fork a c)] garSimF .leaf k N ∧
      n < N ∧ N ≤ 4000 * (n + 1)
  | _, 0, a, c, _, _ => garSim_zero a c
  | 0, _ + 1, _, _, hB, _ => absurd hB (by omega)
  | _ + 1, n + 1, .leaf, c, _, hn => absurd (hn _ _ (Tree.EvalC.leaf c)) (by omega)
  | _ + 1, n + 1, .stem u, c, _, hn => absurd (hn _ _ (Tree.EvalC.stem u c)) (by omega)
  | _ + 1, n + 1, .fork .leaf y, c, _, hn => absurd (hn _ _ (Tree.EvalC.k y c)) (by omega)
  | B + 1, n + 1, .fork (.stem x) y, c, hB, hn => by
    simp only [Tree.num]
    by_cases h1 : ∃ xz j1, Tree.EvalC x c xz j1 ∧ j1 ≤ n
    · obtain ⟨xz, j1, e1, hj1⟩ := h1
      obtain ⟨k1, N1, r1, l1, u1⟩ := garSim_ok e1 (n - j1)
      rw [show n - j1 + j1 = n by omega] at r1
      by_cases h2 : ∃ yz j2, Tree.EvalC y c yz j2 ∧ j2 ≤ n - j1
      · obtain ⟨yz, j2, e2, hj2⟩ := h2
        obtain ⟨k2, N2, r2, l2, u2⟩ := garSim_ok e2 (n - j1 - j2)
        rw [show n - j1 - j2 + j2 = n - j1 by omega] at r2
        have h3 : ∀ r j, Tree.EvalC xz yz r j → n - j1 - j2 < j := fun r j e3 =>
          Nat.lt_of_not_le (fun hle => by have := hn r _ (Tree.EvalC.s e1 e2 e3); omega)
        obtain ⟨k3, N3, r3, l3, u3⟩ := garSim_failB B (n - j1 - j2) xz yz (by omega) h3
        exact garMkB
          (by
            repeat gar_nav
            gar_call r1
            repeat gar_nav
            gar_call r2
            repeat gar_nav
            gar_call r3
            repeat gar_nav)
          (by
            omega)
          (by
            omega)
      · have h2' : ∀ r j, Tree.EvalC y c r j → n - j1 < j := fun r j e =>
          Nat.lt_of_not_le (fun hle => h2 ⟨r, j, e, hle⟩)
        obtain ⟨k2, N2, r2, l2, u2⟩ := garSim_failB B (n - j1) y c (by omega) h2'
        exact garMkB
          (by
            repeat gar_nav
            gar_call r1
            repeat gar_nav
            gar_call r2
            repeat gar_nav)
          (by
            omega)
          (by
            omega)
    · have h1' : ∀ r j, Tree.EvalC x c r j → n < j := fun r j e =>
        Nat.lt_of_not_le (fun hle => h1 ⟨r, j, e, hle⟩)
      obtain ⟨k1, N1, r1, l1, u1⟩ := garSim_failB B n x c (by omega) h1'
      exact garMkB
        (by
          repeat gar_nav
          gar_call r1
          repeat gar_nav)
        (by
          omega)
        (by
          omega)
  | _ + 1, n + 1, .fork (.fork w x) y, .leaf, _, hn =>
    absurd (hn _ _ (Tree.EvalC.tleaf w x y)) (by omega)
  | B + 1, n + 1, .fork (.fork w x) y, .stem u, hB, hn => by
    simp only [Tree.num]
    have h1 : ∀ r j, Tree.EvalC x u r j → n < j := fun r j e => by
      have := hn r _ (Tree.EvalC.tstem (w := w) (y := y) e); omega
    obtain ⟨k1, N1, r1, l1, u1⟩ := garSim_failB B n x u (by omega) h1
    exact garMkB
      (by
        repeat gar_nav
        gar_call r1
        repeat gar_nav)
      (by
        omega)
      (by
        omega)
  | B + 1, n + 1, .fork (.fork w x) y, .fork u v, hB, hn => by
    simp only [Tree.num]
    by_cases h1 : ∃ yu j1, Tree.EvalC y u yu j1 ∧ j1 ≤ n
    · obtain ⟨yu, j1, e1, hj1⟩ := h1
      obtain ⟨k1, N1, r1, l1, u1⟩ := garSim_ok e1 (n - j1)
      rw [show n - j1 + j1 = n by omega] at r1
      have h2 : ∀ r j, Tree.EvalC yu v r j → n - j1 < j := fun r j e2 =>
        Nat.lt_of_not_le (fun hle => by
          have := hn r _ (Tree.EvalC.tfork (w := w) (x := x) e1 e2); omega)
      obtain ⟨k2, N2, r2, l2, u2⟩ := garSim_failB B (n - j1) yu v (by omega) h2
      exact garMkB
        (by
          repeat gar_nav
          gar_call r1
          repeat gar_nav
          gar_call r2
          repeat gar_nav)
        (by
          omega)
        (by
          omega)
    · have h1' : ∀ r j, Tree.EvalC y u r j → n < j := fun r j e =>
        Nat.lt_of_not_le (fun hle => h1 ⟨r, j, e, hle⟩)
      obtain ⟨k1, N1, r1, l1, u1⟩ := garSim_failB B n y u (by omega) h1'
      exact garMkB
        (by
          repeat gar_nav
          gar_call r1
          repeat gar_nav)
        (by
          omega)
        (by
          omega)

/-- **The interpreter fails, and burns its budget, when every run costs more**:
if no run of `a c` costs at most `n`, it answers `△`, with weight more than `n`
and at most `4000 (n + 1)`. -/
theorem garSim_fail (n : Nat) (a c : Tree) (h : ∀ r j, Tree.EvalC a c r j → n < j) :
    ∃ k N, Tree.gcRunC garProg [.fork (Tree.num n) (.fork a c)] garSimF .leaf k N ∧
      n < N ∧ N ≤ 4000 * (n + 1) :=
  garSim_failB n n a c (Nat.le_refl n) h

end Gat
end TreeCalculus

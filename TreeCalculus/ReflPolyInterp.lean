/-
# A checked interpreter for the programs that run without copying

`Tree.ReflPoly` checks first-order tree programs for polynomial time while
letting them inspect code. Here a checked program interprets other programs:
`rptInterpT` takes the code of a tree program `t` and an input `x`, and
returns the result of applying `t` to `x` whenever that application runs
without copying, that is without the S rule (`EvalS t x r 0`). This is the
copy-free tier: `Tree.CopyTyped`'s copy-free constants (`Inert`, such as
`Tree.isForkT`) run there on every input (`rptInterp_inert`), and by
`Tree.affine_linear` such a run takes at most `2 (|t| + |x|) + 1` steps. The
interpreter is checked, of degree 1: it runs in linear time, as a tree.

**The machine.** A configuration is `fork (fork f a) stk` (apply `f` to `a`,
then continue with the stack `stk` of pending arguments), `stem r` (done with
`r`), or `leaf` (stuck). `rptStep` performs one rule of tree calculus: leaf,
stem and K return a value, triage on a leaf returns its first branch, triage on
`stem u` continues with `x u`, and triage on `fork u v` continues with `y u`
and pushes `v`. The S rule, the only one that copies, is not performed (the
machine is stuck). No step duplicates anything, so a step is a checked
function with safe coefficient 1, and its iteration is a checked recursion on
a clock (`fold`), the configuration threaded as the safe argument. A
copy-free run of cost `n` (in `EvalC`) is exactly `n` steps of the machine
(`rptMach`).

**The clock.** `rptInterpT` computes its own clock, the numeral of
`|fork (fork t x) (fork t x)| = 2 (|t| + |x| + 1) + 1`, with the size
function of `Tree.ReflPolyEx` (copied into this program), which by
`Tree.affine_linear` is enough.

* `rptRet`, `rptStep`, `rptIter`, **`rptMach`**   the machine: a copy-free run of cost `n`
                                  takes the configuration `fork (fork t x) stk` to
                                  `rptRet r stk` in exactly `n` steps
* `rptStepB`, `rptInDefs`, **`rptIn_check`**   the step as a first-order expression, and the
                                  checked program
* `rptIn_step`, `rptIn_run`       the step and the clocked recursion compute `rptStep` and
                                  `rptIter`
* `rptClockT`, `rptClockT_spec`   the interpreter with an explicit clock `num m`
* `rptInterpT`, **`rptInterpT_spec`**   **`EvalS t x r 0 → Eval rptInterpT (fork (fork t x) s) r`**
* `rptInterp_inert`               every copy-free constant of `Tree.CopyTyped` is interpreted on
                                  every input
* `rptIn_sig`, `rptInW`, **`rptInterpT_poly`**   **linear time**: at most
                                  `724 · 244525 · (|t| + |x| + 2) + 18` tree steps on
                                  `fork (fork t x) s`, on every input

Not proved here. The interpreted tier is copy-free evaluation; programs that
use the S rule are not interpreted (the machine gets stuck and the interpreter
returns a leaf), and no checked program interprets all checked programs
(`rpt_no_universal`). In particular `rptInterpT` is not shown to interpret the
first-order programs of `Tree.ReflPoly` themselves, whose compiled trees copy;
an interpreter for a lower degree of the checked language, rather than for
the copy-free tier, is not given. What the interpreter returns when the
application does not run copy-free is not specified beyond being some tree.
-/
import TreeCalculus.ReflPolyEx
import TreeCalculus.CopyTyped

namespace TreeCalculus
namespace Tree

/-! ## The machine -/

/-- Return the value `r` to the stack: done if it is empty, else apply `r` to
the next pending argument. -/
def rptRet (r stk : Tree) : Tree :=
  match stk with
  | leaf => stem r
  | stem _ => leaf
  | fork v rest => fork (fork r v) rest

/-- One step of the copy-free machine. -/
def rptStep : Tree → Tree
  | leaf => leaf
  | stem r => stem r
  | fork leaf _ => leaf
  | fork (stem _) _ => leaf
  | fork (fork leaf a) stk => rptRet (stem a) stk
  | fork (fork (stem u) a) stk => rptRet (fork u a) stk
  | fork (fork (fork leaf y) _) stk => rptRet y stk
  | fork (fork (fork (stem _) _) _) _ => leaf
  | fork (fork (fork (fork w _) _) leaf) stk => rptRet w stk
  | fork (fork (fork (fork _ x) _) (stem u)) stk => fork (fork x u) stk
  | fork (fork (fork (fork _ _) y) (fork u v)) stk => fork (fork y u) (fork v stk)

/-- `m` steps. -/
def rptIter : Nat → Tree → Tree
  | 0, c => c
  | m + 1, c => rptStep (rptIter m c)

theorem rptIter_add (a b : Nat) (c : Tree) : rptIter (a + b) c = rptIter b (rptIter a c) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show rptStep (rptIter (a + b) c) = rptStep (rptIter b (rptIter a c))
    rw [ih]

theorem rptIter_done (m : Nat) (r : Tree) : rptIter m (stem r) = stem r := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rptIter, ih, rptStep]

/-- **The machine runs copy-free evaluation, one step per rule.** -/
theorem rptMach {a b r : Tree} {k : Nat} (h : EvalS a b r k) : k = 0 →
    ∃ n, EvalC a b r n ∧ ∀ stk, rptIter n (fork (fork a b) stk) = rptRet r stk := by
  induction h with
  | leaf z => intro _; exact ⟨1, .leaf z, fun stk => rfl⟩
  | stem u z => intro _; exact ⟨1, .stem u z, fun stk => rfl⟩
  | k y z => intro _; exact ⟨1, .k y z, fun stk => rfl⟩
  | s _ _ _ => intro hk; omega
  | tleaf w x y => intro _; exact ⟨1, .tleaf w x y, fun stk => rfl⟩
  | @tstem w x y u r n _ ih =>
    intro hk
    obtain ⟨n', hn, hi⟩ := ih hk
    refine ⟨n' + 1, .tstem hn, fun stk => ?_⟩
    rw [Nat.add_comm, rptIter_add]
    exact hi stk
  | @tfork w x y u v yu r n1 n2 _ _ ih1 ih2 =>
    intro hk
    obtain ⟨m1, h1, hi1⟩ := ih1 (by omega)
    obtain ⟨m2, h2, hi2⟩ := ih2 (by omega)
    refine ⟨m1 + m2 + 1, .tfork h1 h2, fun stk => ?_⟩
    rw [show m1 + m2 + 1 = 1 + m1 + m2 by omega, rptIter_add, rptIter_add]
    have e1 : rptIter 1 (fork (fork (fork (fork w x) y) (fork u v)) stk)
        = fork (fork y u) (fork v stk) := rfl
    rw [e1, hi1 (fork v stk)]
    exact hi2 stk

/-! ## The program -/

/-- `RET r` on the stack at variable `j`; `r2` is `r` under the two variables
bound by a fork of the stack. -/
def rptRetE (r r2 : FO) (j : Nat) : FO := .case (.var j) (.stem r) .leaf (.fork (.fork r2 (.var 1)) (.var 0))

/-- The step, over `[c, n, fork n c]`. -/
def rptStepB : FO :=
  .case (.var 0) .leaf (.stem (.var 0))
    (.case (.var 1) .leaf .leaf
      (.case (.var 1)
        (rptRetE (.stem (.var 0)) (.stem (.var 2)) 2)
        (rptRetE (.fork (.var 0) (.var 1)) (.fork (.var 2) (.var 3)) 3)
        (.case (.var 1)
          (rptRetE (.var 0) (.var 2) 4)
          .leaf
          (.case (.var 4)
            (rptRetE (.var 1) (.var 3) 6)
            (.fork (.fork (.var 1) (.var 0)) (.var 7))
            (.fork (.fork (.var 4) (.var 1)) (.fork (.var 0) (.var 8)))))))

/-- The initial configuration `fork p leaf`, over `[s, fork x p, …]`. -/
def rptInitB : FO := .case (.var 1) .leaf .leaf (.fork (.var 0) .leaf)

/-- The clocked interpreter's body: run the clock, read the result off `stem r`. -/
def rptClockB : FO := .case (.call 2 (.fork (.var 1) .leaf)) .leaf (.var 0) .leaf

/-- The self-clocked interpreter's body. -/
def rptInterpB : FO :=
  .call 3 (.fork (.fork (.call 6 (.fork (.fork (.var 1) (.var 1)) .leaf)) (.var 1)) .leaf)

/-- **The program.** -/
def rptInDefs : List RptDef :=
  [ .plain rptInitB,                                         -- 0: initial configuration
    .plain rptStepB,                                         -- 1: one step
    .fold 0 1 1 .keep .keep .keep,                           -- 2: |clock| steps
    .plain rptClockB,                                        -- 3: clocked interpreter
    .plain (.stem (.var 0)),                                 -- 4
    .fold 4 4 4 .keep .keep .keep,                           -- 5
    .plain (.call 5 (.fork (.fork (.var 1) .leaf) .leaf)),   -- 6: size
    .plain rptInterpB ]                                      -- 7: the interpreter

def rptInSigs : List RptSig := (rptCheck rptInDefs).getD []

/-- **The interpreter is checked.** -/
theorem rptIn_check : rptCheck rptInDefs = some rptInSigs := by decide

abbrev rptInP : List FO := rptProg rptInDefs

theorem rptIn_init (x p s : Tree) :
    Run rptInP [fork (fork x p) s] ((RptDef.plain rptInitB).body 0) (fork p leaf) := by
  repeat rpt_step

/-- **The step computes `rptStep`.** -/
theorem rptIn_step (n c : Tree) : Run rptInP [fork n c] ((RptDef.plain rptStepB).body 1) (rptStep c) := by
  rcases c with _ | r | ⟨_ | _ | ⟨_ | u | ⟨_ | _ | ⟨w, x⟩, y⟩, a⟩, stk⟩
  all_goals first
    | (repeat rpt_step); done
    | (cases stk <;> ((repeat rpt_step); done))
    | (cases a <;> cases stk <;> ((repeat rpt_step); done))

/-- **The clocked recursion computes `rptIter`.** -/
theorem rptIn_run : ∀ (m : Nat) (p s : Tree),
    Run rptInP [fork (fork (num m) p) s] (rptFoldBody 2 0 1 1 .keep .keep .keep) (rptIter m (fork p leaf))
  | 0, p, s => by
    have h0 := rptIn_init leaf p s
    repeat rpt_step
  | m + 1, p, s => by
    have ih := rptIn_run m p s
    have h1 := rptIn_step (fork (stem (num m)) p) (rptIter m (fork p leaf))
    repeat rpt_step

theorem rptIn_clock {m : Nat} {p r : Tree} (h : rptIter m (fork p leaf) = stem r) (s : Tree) :
    Run rptInP [fork (fork (num m) p) s] ((RptDef.plain rptClockB).body 3) r := by
  have hf := rptIn_run m p leaf
  rw [h] at hf
  exact .caseFork (.var rfl) (.caseStem (.call (.fork (.var rfl) .leaf) rfl hf) (.var rfl))

theorem rptIn_f4 (n s : Tree) :
    Run rptInP [fork n s] ((RptDef.plain (.stem (.var 0))).body 4) (stem s) := by
  repeat rpt_step

theorem rptIn_f5 : ∀ (x p s : Tree),
    Run rptInP [fork (fork x p) s] (rptFoldBody 5 4 4 4 .keep .keep .keep) (rptStems (size x) s)
  | leaf, p, s => by
    have h0 := rptIn_f4 (fork leaf p) s
    repeat rpt_step
  | stem u, p, s => by
    have ih := rptIn_f5 u p s
    have h0 := rptIn_f4 (fork (stem u) p) (rptStems (size u) s)
    repeat rpt_step
  | fork u v, p, s => by
    have ihu := rptIn_f5 u p s
    have ihv := rptIn_f5 v p (rptStems (size u) s)
    have h0 := rptIn_f4 (fork (fork u v) p) (rptStems (size v) (rptStems (size u) s))
    have e : rptStems (size (fork u v)) s = stem (rptStems (size v) (rptStems (size u) s)) := by
      rw [rptStems_add]; rfl
    rw [e]
    repeat rpt_step

theorem rptIn_f6 (n s : Tree) :
    Run rptInP [fork n s] ((RptDef.plain (.call 5 (.fork (.fork (.var 1) .leaf) .leaf))).body 6)
      (num (size n)) := by
  have h := rptIn_f5 n leaf leaf
  rw [rptStems_num] at h
  repeat rpt_step

/-! ## The trees -/

/-- The interpreter with an explicit clock: on `fork (fork (num m) (fork t x)) s`. -/
def rptClockT : Tree := fxEntry rptInP 3

/-- **The interpreter**: on `fork (fork t x) s`. -/
def rptInterpT : Tree := fxEntry rptInP 7

/-- The clock is enough. -/
theorem rptClock_enough {t x r : Tree} (h : EvalS t x r 0) {m : Nat}
    (hm : 2 * (size t + size x) + 1 ≤ m) : rptIter m (fork (fork t x) leaf) = stem r := by
  obtain ⟨n, hn, hi⟩ := rptMach h rfl
  obtain ⟨n', hn', hle, _⟩ := affine_linear h
  obtain ⟨_, e⟩ := hn.det hn'
  subst e
  rw [show m = n + (m - n) by omega, rptIter_add, hi leaf]
  exact rptIter_done _ _

/-- **The clocked interpreter**: with a clock of at least `2 (|t| + |x|) + 1`,
it returns the result of every copy-free application. -/
theorem rptClockT_spec {t x r : Tree} (h : EvalS t x r 0) {m : Nat}
    (hm : 2 * (size t + size x) + 1 ≤ m) (s : Tree) :
    Eval rptClockT (fork (fork (num m) (fork t x)) s) r :=
  (rpt_eval_iff rptIn_check (f := 3) rfl _ _).1 (rptIn_clock (rptClock_enough h hm) s)

/-- **The interpreter returns the result of every copy-free application.** -/
theorem rptInterpT_spec {t x r : Tree} (h : EvalS t x r 0) (s : Tree) :
    Eval rptInterpT (fork (fork t x) s) r := by
  have hc := rptIn_clock (s := leaf)
    (rptClock_enough h (m := size (fork (fork t x) (fork t x))) (by simp only [size]; omega))
  have h6 := rptIn_f6 (fork (fork t x) (fork t x)) leaf
  have hr : Run rptInP [fork (fork t x) s] ((RptDef.plain rptInterpB).body 7) r :=
    .caseFork (.var rfl) (.call (.fork (.fork (.call (.fork (.fork (.var rfl) (.var rfl)) .leaf) rfl h6)
      (.var rfl)) .leaf) rfl hc)
  exact (rpt_eval_iff rptIn_check (f := 7) rfl _ _).1 hr

/-- **The copy-free tier of `Tree.CopyTyped`** (its `Inert` constants of type
`data ⊸ B`) is interpreted on every input. -/
theorem rptInterp_inert {B : CopyTyped.Ty} {t : Tree} (ht : CopyTyped.Inert (.arr .data B) t)
    (x s : Tree) : ∃ r, EvalS t x r 0 ∧ Eval rptInterpT (fork (fork t x) s) r := by
  obtain ⟨r, hr⟩ := ht.no_copies x
  exact ⟨r, hr, rptInterpT_spec hr s⟩

/-- The signature of the interpreter: degree 1, coefficient 244525; a step costs 724. -/
theorem rptIn_sig : ∃ σ, rptInSigs[7]? = some σ ∧ σ.st.deg = 1 ∧ σ.st.coef = 244525 :=
  ⟨_, rfl, by decide⟩

theorem rptInW : rptW (rptProg rptInDefs) = 724 := by decide

/-- **The interpreter runs in linear time**: on `fork (fork t x) s`, every run
(copy-free or not) takes at most `724 · 244525 · (|t| + |x| + 2) + 18` tree steps. -/
theorem rptInterpT_poly (t x s : Tree) : ∃ r m, EvalC rptInterpT (fork (fork t x) s) r m ∧
    m ≤ 724 * 244525 * (size t + size x + 2) + 18 := by
  obtain ⟨σ, hσ, hd, hc⟩ := rptIn_sig
  obtain ⟨r, m, hE, hm⟩ := rpt_poly_deg rptIn_check hσ (fork t x) s
  rw [hd, hc, rptInW, Nat.pow_one] at hm
  exact ⟨r, m, hE, by simp only [size] at hm; omega⟩

end Tree
end TreeCalculus

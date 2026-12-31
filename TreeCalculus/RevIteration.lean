/-
# Inverting iterating programs inside tree calculus

`RevInversion` inverts one-step rule programs from inside the calculus. One
step cannot do much: each rule moves a bounded part of the input. This module
adds iteration in the form of Abramsky's pattern-matching automata (TCS 347,
2005): states, rules `(q, l) → (q', r)`, an initial and a final state, and a
run that repeats steps from the initial state until it reaches the final one.

**Automata.** An `Auto` has rules `ARule` (`src`, `lhs`, `dst`, `rhs`), an
`init` and a `final` state. A configuration is the tree `fork (num q) v`. The
rules become the one-step rule program `A.flat` on configurations. `A.WF` asks
that `A.flat` is well-formed in the sense of `RevInversion.WF`, that no rule
leaves the final state and that no rule enters the initial state. `Loop A c y`
stops on a final configuration and otherwise takes a step; `A.Den x y` is
`Loop A (fork (num A.init) x) y`. The inverse automaton `A.inv` swaps every
rule and swaps the initial and final states. For `A.WF`,
`A.inv.Den y x ↔ A.Den x y` (`Auto.den_inv`), so `A.Den` is an injective
partial function (`Auto.den_det`, `Auto.den_injective`).

**The trees.** The first-order program of `RevInversion` is extended by a loop
(`progA`); `autoRunT` is its compiled interpreter, `autoSem A` is the closure
of `autoRunT` around `codeA A`, and `Eval (autoSem A) x y ↔ A.Den x y` for every
automaton `A` and all `x`, `y` (`autoSem_spec`): where the loop gets stuck or
runs forever there is no value. `invAutoT` maps `autoSem A` to `autoSem A.inv`
for every `A` (`invAutoT_spec`), so on the fragment
`InA t := ∃ A, A.WF ∧ t = autoSem A` it inverts from inside the calculus
(`reflective_inversion_auto`). `revA` is a well-formed automaton that reverses
every list `fork h t … △` (`revA_den`).

* `Star`, `Star.reverse`          reflexive-transitive closure, reversed along a converse relation
* `ARule`, `Auto`, `Auto.flat`, `Auto.inv`, `Auto.flat_inv`, `Auto.WF`, `Auto.WF.inv`   syntax
* `Loop`, `Auto.Den`, `Loop.det`  the loop and the meaning; it is a partial function
* `loop_iff_star`                 for `A.WF`, the loop is reachability of the final state
* `Auto.den_inv`, `Auto.den_injective`   **for `A.WF`: `A.inv.Den y x ↔ A.Den x y`**
* `revA`, `revA_wf`, `revA_den`   non-vacuity: list reversal, and its inverse
* `progA`, `iter_run`, `specA_iter`, `autoMain_iff`   the loop as a first-order program, exact
* `autoRunT`, `autoSem`, `autoSem_spec`   **`Eval (autoSem A) x y ↔ A.Den x y`, every `A`**
* `invAutoT`, `invAutoT_spec`, `reflective_inversion_auto`   **`Eval invAutoT (autoSem A)
                                  (autoSem A.inv)`, every `A`; on `InA` it inverts**

Not proved here. There is no recognizer tree for `InA` (the conditions are
decidable by the same method as `recT`, but that is not done), and no
composition of automata. That one-step programs cannot reverse lists, and
that automata over trees compute every computable injection (r-Turing
completeness), are expected but not proved. The same caveats as in
`RevInversion` apply: the fragment consists of interpreter closures around
visible codes, and `autoRunT`, `invAutoT` are obtained with
`Classical.choose`.
-/
import TreeCalculus.RevInversion

namespace TreeCalculus
namespace RevInv
open Tree

/-! ## Iteration: reversible pattern-matching automata -/

/-- Reflexive-transitive closure, with steps added at the front. -/
inductive Star (R : Tree → Tree → Prop) : Tree → Tree → Prop where
  | refl (a : Tree) : Star R a a
  | head {a b c : Tree} : R a b → Star R b c → Star R a c

theorem Star.tail {R : Tree → Tree → Prop} {a b c : Tree} (h : Star R a b) (h' : R b c) :
    Star R a c := by
  induction h with
  | refl a => exact .head h' (.refl c)
  | head hab _ ih => exact .head hab (ih h')

theorem Star.reverse {R R' : Tree → Tree → Prop} (hR : ∀ a b, R a b → R' b a) {a b : Tree}
    (h : Star R a b) : Star R' b a := by
  induction h with
  | refl a => exact .refl a
  | head hab _ ih => exact ih.tail (hR _ _ hab)

/-- The numeral `n` as a pattern without variables. -/
def numPat : Nat → Pat
  | 0 => .leaf
  | n + 1 => .stem (numPat n)

theorem inst_numPat (σ : Nat → Tree) : ∀ n : Nat, (numPat n).inst σ = num n
  | 0 => rfl
  | n + 1 => by simp only [numPat, Pat.inst, inst_numPat σ n, num]

theorem vars_numPat : ∀ n : Nat, (numPat n).vars = []
  | 0 => rfl
  | n + 1 => vars_numPat n

theorem build_numPat (env : Env) : ∀ n : Nat, build env (numPat n) = some (num n)
  | 0 => rfl
  | n + 1 => by simp only [numPat, build, build_numPat env n, num]

/-- A rule of an automaton: in state `src`, a configuration matching `lhs`
goes to state `dst` with value `rhs`. -/
structure ARule where
  src : Nat
  lhs : Pat
  dst : Nat
  rhs : Pat

/-- A reversible pattern-matching automaton, in the sense of Abramsky (2005),
over the signature of trees: rules, an initial and a final state. -/
structure Auto where
  rules : List ARule
  init : Nat
  final : Nat

/-- A rule as a rule on configurations `fork (num state) value`. -/
def ARule.flat (r : ARule) : Rule := (.fork (numPat r.src) r.lhs, .fork (numPat r.dst) r.rhs)

/-- The one-step program on configurations. -/
def Auto.flat (A : Auto) : Prog := A.rules.map ARule.flat

def ARule.inv (r : ARule) : ARule := ⟨r.dst, r.rhs, r.src, r.lhs⟩

/-- The inverse automaton: swap every rule, and swap the initial and final states. -/
def Auto.inv (A : Auto) : Auto := ⟨A.rules.map ARule.inv, A.final, A.init⟩

theorem Auto.flat_inv (A : Auto) : A.inv.flat = A.flat.inv := by
  simp [Auto.inv, Auto.flat, Prog.inv, ARule.flat, ARule.inv, List.map_map, Function.comp_def]

theorem Auto.inv_inv (A : Auto) : A.inv.inv = A := by
  obtain ⟨rules, i, f⟩ := A
  simp [Auto.inv, ARule.inv, List.map_map, Function.comp_def]

/-- **Well-formed automata.** The one-step program is well-formed (linear,
biorthogonal), no rule leaves the final state, and no rule enters the initial
state. -/
structure Auto.WF (A : Auto) : Prop where
  flat : RevInv.WF A.flat
  noOut : ∀ r ∈ A.rules, r.src ≠ A.final
  noIn : ∀ r ∈ A.rules, r.dst ≠ A.init

theorem Auto.WF.inv {A : Auto} (h : A.WF) : A.inv.WF where
  flat := by rw [Auto.flat_inv]; exact h.flat.inv
  noOut := by
    intro r hr
    simp only [Auto.inv, List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact h.noIn r' hr'
  noIn := by
    intro r hr
    simp only [Auto.inv, List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact h.noOut r' hr'

/-- One step on configurations. -/
def Auto.Step (A : Auto) (c c' : Tree) : Prop := den A.flat c = some c'

/-- **The loop.** From a configuration: stop in the final state, returning the
value; otherwise take one step and continue. -/
inductive Loop (A : Auto) : Tree → Tree → Prop where
  | fin (v : Tree) : Loop A (.fork (num A.final) v) v
  | step {s : Nat} {v c y : Tree} : s ≠ A.final → den A.flat (.fork (num s) v) = some c →
      Loop A c y → Loop A (.fork (num s) v) y

/-- **The meaning of an automaton**: run the loop from the initial state. -/
def Auto.Den (A : Auto) (x y : Tree) : Prop := Loop A (.fork (num A.init) x) y

theorem Loop.cases' {A : Auto} {c y : Tree} (h : Loop A c y) :
    (c = .fork (num A.final) y) ∨
    (∃ s v c', s ≠ A.final ∧ c = .fork (num s) v ∧ den A.flat c = some c' ∧ Loop A c' y) := by
  cases h with
  | fin v => exact .inl rfl
  | step hs hc h => exact .inr ⟨_, _, _, hs, rfl, hc, h⟩

theorem Loop.det {A : Auto} {c y y' : Tree} (h : Loop A c y) (h' : Loop A c y') : y = y' := by
  induction h generalizing y' with
  | fin v =>
    rcases h'.cases' with e | ⟨s, w, c', hs, e, _, _⟩
    · injection e
    · injection e with e1 _
      exact absurd (num_injective _ _ e1).symm hs
  | @step s v c y hs hc _ ih =>
    rcases h'.cases' with e | ⟨s', w, c', hs', e, hc', h2⟩
    · injection e with e1 _
      exact absurd (num_injective _ _ e1) hs
    · rw [hc] at hc'
      cases hc'
      exact ih h2

/-- A step leaves from an instance of a left side of some rule. -/
theorem step_src {A : Auto} (hA : A.WF) {c c' : Tree} (h : A.Step c c') :
    ∃ r ∈ A.rules, ∃ v, c = .fork (num r.src) v := by
  obtain ⟨rl, hrl, σ, hx, _⟩ := (den_iff hA.flat c c').mp h
  simp only [Auto.flat, List.mem_map] at hrl
  obtain ⟨r, hr, rfl⟩ := hrl
  refine ⟨r, hr, r.lhs.inst σ, ?_⟩
  rw [hx]
  simp only [ARule.flat, Pat.inst, inst_numPat]

theorem loop_iff_star {A : Auto} (hA : A.WF) (c y : Tree) :
    Loop A c y ↔ Star A.Step c (.fork (num A.final) y) := by
  constructor
  · intro h
    induction h with
    | fin v => exact .refl _
    | step _ hc _ ih => exact .head hc ih
  · intro h
    generalize hd : Tree.fork (num A.final) y = d at h
    induction h with
    | refl a => subst hd; exact .fin y
    | head hab _ ih =>
      obtain ⟨r, hr, v, rfl⟩ := step_src hA hab
      have hs : r.src ≠ A.final := hA.noOut r hr
      exact .step hs hab (ih hd)

/-- **The inverse automaton computes the inverse**, for a well-formed automaton. -/
theorem Auto.den_inv {A : Auto} (hA : A.WF) (x y : Tree) : A.inv.Den y x ↔ A.Den x y := by
  have hstep : ∀ c c', A.Step c c' ↔ A.inv.Step c' c := by
    intro c c'
    simp only [Auto.Step, Auto.flat_inv]
    exact (RevInv.den_inv hA.flat c c').symm
  simp only [Auto.Den]
  rw [loop_iff_star hA.inv, loop_iff_star hA]
  constructor
  · intro h
    exact h.reverse (fun a b hab => (hstep b a).mpr hab)
  · intro h
    exact h.reverse (fun a b hab => (hstep a b).mp hab)

/-- Every automaton denotes a partial function; a well-formed one denotes an
injective one (`Auto.den_injective`). -/
theorem Auto.den_det {A : Auto} {x y y' : Tree} (h : A.Den x y) (h' : A.Den x y') : y = y' :=
  Loop.det h h'

theorem Auto.den_injective {A : Auto} (hA : A.WF) {x x' y : Tree}
    (h : A.Den x y) (h' : A.Den x' y) : x = x' :=
  Auto.den_det ((Auto.den_inv hA x y).mpr h) ((Auto.den_inv hA x' y).mpr h')

/-! ### An example: list reversal -/

/-- Reversal of lists `fork h t`, ending in `△`, with an accumulator:
`(0, x) → (1, (x, △))`, `(1, ((h, t), a)) → (1, (t, (h, a)))`, `(1, (△, a)) → (2, a)`. -/
def revA : Auto where
  rules := [⟨0, .var 0, 1, .fork (.var 0) .leaf⟩,
    ⟨1, .fork (.fork (.var 0) (.var 1)) (.var 2), 1, .fork (.var 1) (.fork (.var 0) (.var 2))⟩,
    ⟨1, .fork .leaf (.var 0), 2, .var 0⟩]
  init := 0
  final := 2

theorem revA_wf : revA.WF where
  flat := (wfB_iff _).mp rfl
  noOut := by decide
  noIn := by decide

theorem revA_loop : ∀ (l acc : List Tree),
    Loop revA (.fork (num 1) (.fork (encEnv l) (encEnv acc))) (encEnv (l.reverseAux acc))
  | [], acc => .step (by decide) rfl (.fin _)
  | v :: l, acc => .step (by decide) rfl (revA_loop l (v :: acc))

/-- The automaton reverses every list. -/
theorem revA_den (l : List Tree) : revA.Den (encEnv l) (encEnv l.reverse) :=
  .step (by decide) rfl (revA_loop l [])

/-- And its inverse automaton does too, backwards. -/
example (l : List Tree) : revA.inv.Den (encEnv l.reverse) (encEnv l) :=
  (Auto.den_inv revA_wf _ _).mpr (revA_den l)

/-! ## Automata inside the calculus -/

/-- A step always lands on a configuration with a numeral state. -/
theorem step_config (A : Auto) {c c' : Tree} (h : den A.flat c = some c') :
    ∃ q v, c' = .fork (num q) v := by
  obtain ⟨rules, i, f⟩ := A
  simp only [Auto.flat] at h
  induction rules with
  | nil => simp [den] at h
  | cons r rs ih =>
    simp only [List.map_cons, ARule.flat, den] at h
    cases hm : mtch (.fork (numPat r.src) r.lhs) c [] with
    | none => rw [hm] at h; exact ih h
    | some env =>
      rw [hm] at h
      simp only [build, build_numPat] at h
      cases hb : build env r.rhs with
      | none => rw [hb] at h; cases h
      | some t => rw [hb] at h; cases h; exact ⟨_, _, rfl⟩

/-- An automaton as a tree: initial state, final state, and the code of its
one-step program. -/
def codeA (A : Auto) : Tree := .fork (num A.init) (.fork (num A.final) (code A.flat))

/-- Function 19, the loop. Argument `fork (fork final prog) config`. -/
def iterF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) (.call 6 (.var 0)) (.call 6 (.var 0))
        (.case (.call 2 (.fork (.var 1) (.var 3)))
          (.case (.call 4 (.fork (.var 2) (.var 4)))
            (.call 6 (.var 0))
            (.call 19 (.fork (.var 6) (.var 0)))
            (.call 6 (.var 0)))
          (.var 1)
          .leaf)))

/-- Function 20, running a coded automaton. Argument `fork (codeA A) x`. -/
def autoMainF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.call 19 (.fork (.var 0) (.fork (.var 1) (.var 2)))))

/-- Function 21, inversion of coded automata. -/
def invAutoF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.fork (.var 1) (.fork (.var 3) (.call 7 (.var 0)))))

/-- Function 22, inversion of automaton closures `curryAt M (codeA A)`. -/
def invAutoSemF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf
        (.case (.var 0) .leaf .leaf
          (.case (.var 0) .leaf .leaf
            (.fork (.var 8)
              (.fork (.stem (.fork (.var 3) (.fork (.var 1) (.call 21 (.var 0))))) (.var 5)))))
        .leaf))

/-- The program of `RevInversion`, extended by the four functions above. -/
def progA : List FO := prog ++ [iterF, autoMainF, invAutoF, invAutoSemF]

theorem WFE_mono {L L' : Nat} (h : L ≤ L') : ∀ (e : FO) (k : Nat), WFE L e k → WFE L' e k
  | .var _, _, he => he
  | .leaf, _, _ => trivial
  | .stem e, k, he => WFE_mono h e k he
  | .fork a b, k, he => ⟨WFE_mono h a k he.1, WFE_mono h b k he.2⟩
  | .case e e0 e1 e2, k, he =>
    ⟨WFE_mono h e k he.1, WFE_mono h e0 k he.2.1, WFE_mono h e1 (k + 1) he.2.2.1,
      WFE_mono h e2 (k + 2) he.2.2.2⟩
  | .call _ e, k, he => ⟨Nat.lt_of_lt_of_le he.1 h, WFE_mono h e k he.2⟩

theorem progA_wf : WFP progA := by
  intro f body h
  by_cases hf : f < 19
  · have h' : prog[f]? = some body := by
      rw [← List.getElem?_append_left (l₂ := [iterF, autoMainF, invAutoF, invAutoSemF]) hf]
      exact h
    exact WFE_mono (by decide) body 1 (prog_wf f body h')
  · obtain ⟨k, rfl⟩ : ∃ k, f = 19 + k := ⟨f - 19, by omega⟩
    match k, h with
    | 0, h => cases h; simp [WFE, iterF, progA, prog]
    | 1, h => cases h; simp [WFE, autoMainF, progA, prog]
    | 2, h => cases h; simp [WFE, invAutoF, progA, prog]
    | 3, h => cases h; simp [WFE, invAutoSemF, progA, prog]
    | n + 4, h =>
      rw [show 19 + (n + 4) = n + 23 by omega] at h
      simp [progA, prog] at h

theorem run_mono {P P' : List FO} {env : List Tree} {e : FO} {r : Tree} (h : Run P env e r) :
    Run (P ++ P') env e r := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | caseStem _ _ ih ih1 => exact .caseStem ih ih1
  | caseFork _ _ ih ih2 => exact .caseFork ih ih2
  | call _ hP _ ih ihb =>
    have hlt := (List.getElem?_eq_some_iff.mp hP).1
    exact .call ih (by rw [List.getElem?_append_left hlt]; exact hP) ihb

theorem loopA_no_run {env : List Tree} {e : FO} {r : Tree} (h : Run progA env e r) :
    e ≠ .call 6 (.var 0) := by
  induction h with
  | call _ hP _ _ ihb =>
    intro he
    cases he
    cases hP
    exact ihb rfl
  | _ => intro he; cases he

theorem iter_run {A : Auto} {c y : Tree} (h : Loop A c y) :
    Run progA [.fork (.fork (num A.final) (code A.flat)) c] iterF y := by
  induction h with
  | fin v =>
    have hq := eqN_run (Q := progA) rfl A.final A.final
    simp only [ite_true] at hq
    rv_step; rv_step; rv_step
    exact Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hq) (Run.var rfl)
  | @step s v c y hs hc _ ih =>
    have hq := eqN_run (Q := progA) rfl s A.final
    simp only [hs, ite_false] at hq
    have hd : Run progA [.fork (code A.flat) (.fork (num s) v)] denF (encO (den A.flat (.fork (num s) v))) :=
      run_mono (den_run _ _)
    rw [hc] at hd
    rv_step; rv_step; rv_step
    exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hq)
      (Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hd)
        (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl ih))

/-- The specification used for the converse: what every call returns, and,
for the loop, a run of the automaton. -/
def SpecA (f : Nat) (a r : Tree) : Prop :=
  (∃ body, progA[f]? = some body ∧ Run progA [a] body r) ∧
  (f = 19 → ∀ (A : Auto) (s : Nat) (v : Tree),
    a = .fork (.fork (num A.final) (code A.flat)) (.fork (num s) v) → Loop A (.fork (num s) v) r)

theorem runS_toRun {env : List Tree} {e : FO} {r : Tree} (h : RunS SpecA env e r) :
    Run progA env e r := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ih1 ih2 => exact .fork ih1 ih2
  | caseLeaf _ _ ih ih0 => exact .caseLeaf ih ih0
  | caseStem _ _ ih ih1 => exact .caseStem ih ih1
  | caseFork _ _ ih ih2 => exact .caseFork ih ih2
  | call _ hq ih =>
    obtain ⟨⟨body, hP, hb⟩, _⟩ := hq
    exact .call ih hP hb

/-- The result of a call, read off a run relative to the specification. -/
theorem specA_call {env : List Tree} {f : Nat} {e : FO} {a t : Tree} {body : FO}
    (hP : progA[f]? = some body) (he : RunS SpecA env e a) (hknown : Run progA [a] body t)
    {t' : Tree} (h : RunS SpecA env (.call f e) t') : t' = t := by
  obtain ⟨a', ha', ⟨⟨body', hP', hb⟩, _⟩⟩ := h.call_inv
  have e1 := Run.det (runS_toRun ha') (runS_toRun he)
  subst e1
  rw [hP] at hP'
  cases hP'
  exact Run.det hb hknown

theorem specA_iter (a r : Tree) (h : RunS SpecA [a] iterF r) : ∀ (A : Auto) (s : Nat) (v : Tree),
    a = .fork (.fork (num A.final) (code A.flat)) (.fork (num s) v) → Loop A (.fork (num s) v) r := by
  intro A s v ha
  subst ha
  rcases RunS.case_var_inv h with ⟨h0, _⟩ | ⟨u, h0, _⟩ | ⟨K, c, h0, h1⟩
  · cases h0
  · cases h0
  cases h0
  rcases RunS.case_var_inv h1 with ⟨h0, _⟩ | ⟨u, h0, _⟩ | ⟨nf, pc, h0, h2⟩
  · cases h0
  · cases h0
  cases h0
  rcases RunS.case_var_inv h2 with ⟨h0, _⟩ | ⟨u, h0, _⟩ | ⟨st, vv, h0, h3⟩
  · cases h0
  · cases h0
  cases h0
  have hq := eqN_run (Q := progA) rfl s A.final
  have hargs : RunS SpecA [v, num s, code A.flat, num A.final, .fork (num s) v,
      .fork (num A.final) (code A.flat),
      .fork (.fork (num A.final) (code A.flat)) (.fork (num s) v)]
      (.fork (.var 1) (.var 3)) (.fork (num s) (num A.final)) := .fork (.var rfl) (.var rfl)
  by_cases hs : s = A.final
  · subst hs
    simp only [ite_true] at hq
    cases h3 with
    | caseLeaf hc _ => cases specA_call rfl hargs hq hc
    | caseFork hc _ => cases specA_call rfl hargs hq hc
    | caseStem hc h4 =>
      cases h4 with
      | var hv => cases hv; exact .fin _
  · simp only [hs, ite_false] at hq
    cases h3 with
    | caseStem hc _ => cases specA_call rfl hargs hq hc
    | caseFork hc _ => cases specA_call rfl hargs hq hc
    | caseLeaf _ h4 =>
      have hd : Run progA [.fork (code A.flat) (.fork (num s) v)] denF
          (encO (den A.flat (.fork (num s) v))) := run_mono (den_run _ _)
      have hargs' : RunS SpecA [v, num s, code A.flat, num A.final, .fork (num s) v,
          .fork (num A.final) (code A.flat),
          .fork (.fork (num A.final) (code A.flat)) (.fork (num s) v)]
          (.fork (.var 2) (.var 4)) (.fork (code A.flat) (.fork (num s) v)) :=
        .fork (.var rfl) (.var rfl)
      cases hden : den A.flat (.fork (num s) v) with
      | none =>
        rw [hden] at hd
        cases h4 with
        | caseStem hc _ => cases specA_call rfl hargs' hd hc
        | caseFork hc _ => cases specA_call rfl hargs' hd hc
        | caseLeaf _ h5 =>
          obtain ⟨a', _, ⟨⟨body, hP, hb⟩, _⟩⟩ := h5.call_inv
          cases hP
          exact absurd rfl (loopA_no_run hb)
      | some c' =>
        rw [hden] at hd
        cases h4 with
        | caseLeaf hc _ => cases specA_call rfl hargs' hd hc
        | caseFork hc _ => cases specA_call rfl hargs' hd hc
        | caseStem hc h5 =>
          have e := specA_call rfl hargs' hd hc
          cases e
          obtain ⟨a', ha', ⟨_, hit⟩⟩ := h5.call_inv
          obtain ⟨q, w, rfl⟩ := step_config A hden
          obtain ⟨t1, t2, e1, h6, h7⟩ := ha'.fork_inv
          have e2 := h6.var_inv
          have e3 := h7.var_inv
          cases e2; cases e3
          subst e1
          exact .step hs hden (hit rfl A q w rfl)

theorem specA_holds (f : Nat) (body : FO) (a r : Tree) (hP : progA[f]? = some body)
    (h : RunS SpecA [a] body r) : SpecA f a r := by
  refine ⟨⟨body, hP, runS_toRun h⟩, ?_⟩
  intro hf
  subst hf
  cases hP
  exact specA_iter a r h

/-- **The automaton interpreter is exact**, for every automaton. -/
theorem autoMain_iff (A : Auto) (x y : Tree) :
    Run progA [.fork (codeA A) x] autoMainF y ↔ A.Den x y := by
  constructor
  · intro h
    have hs := Run.toSpec (Q := SpecA) specA_holds h
    rcases RunS.case_var_inv hs with ⟨h0, _⟩ | ⟨u, h0, _⟩ | ⟨ac, x', h0, h1⟩
    · cases h0
    · cases h0
    cases h0
    rcases RunS.case_var_inv h1 with ⟨h0, _⟩ | ⟨u, h0, _⟩ | ⟨ni, K, h0, h2⟩
    · cases h0
    · cases h0
    cases h0
    obtain ⟨a', ha', ⟨_, hit⟩⟩ := h2.call_inv
    obtain ⟨t1, t2, e1, h6, h7⟩ := ha'.fork_inv
    obtain ⟨t3, t4, e2, h8, h9⟩ := h7.fork_inv
    cases h6.var_inv; cases h8.var_inv; cases h9.var_inv
    subst e2; subst e1
    exact hit rfl A A.init x rfl
  · intro h
    rv_step; rv_step
    exact Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) rfl (iter_run h)

theorem invAuto_run (A : Auto) : Run progA [codeA A] invAutoF (codeA A.inv) := by
  have hi : Run progA [code A.flat] invF (code A.inv.flat) := by
    rw [Auto.flat_inv]; exact run_mono (inv_run _)
  rv_step; rv_step
  exact Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.call (Run.var rfl) rfl hi))

theorem invAutoSem_run (M : Tree) (A : Auto) :
    Run progA [curryAt M (codeA A)] invAutoSemF (curryAt M (codeA A.inv)) := by
  rw [curryAt_eq, curryAt_eq]
  rv_step; rv_step; rv_step; rv_step; rv_step
  exact Run.fork (Run.var rfl) (Run.fork (Run.stem (Run.fork (Run.var rfl)
    (Run.fork (Run.var rfl) (Run.call (Run.var rfl) rfl (invAuto_run A))))) (Run.var rfl))

theorem exists_fnA {f : Nat} {body : FO} (h : progA[f]? = some body) :
    ∃ C : Tree, ∀ a r, Run progA [a] body r ↔ Eval C a r := by
  obtain ⟨x, hx⟩ := fo_exact progA progA_wf
  obtain ⟨C, _, hC⟩ := hx f body h
  exact ⟨C, hC⟩

/-- The automaton interpreter, as a tree. -/
noncomputable def autoRunT : Tree := Classical.choose (exists_fnA (f := 20) (body := autoMainF) rfl)

/-- The inverter on automaton program trees, as a tree. -/
noncomputable def invAutoT : Tree :=
  Classical.choose (exists_fnA (f := 22) (body := invAutoSemF) rfl)

/-- **The program tree of an automaton.** -/
noncomputable def autoSem (A : Auto) : Tree := curryAt autoRunT (codeA A)

/-- **Compilation of automata is exact**, for every automaton: `autoSem A x`
yields `y` exactly when the loop of `A` from `x` ends in the final state with
`y`. Where the loop gets stuck or runs forever there is no value. -/
theorem autoSem_spec (A : Auto) (x y : Tree) : Eval (autoSem A) x y ↔ A.Den x y :=
  (curry_beta _ _ _ _).trans
    ((Classical.choose_spec (exists_fnA (f := 20) (body := autoMainF) rfl) _ _).symm.trans
      (autoMain_iff A x y))

theorem invAutoT_spec (A : Auto) : Eval invAutoT (autoSem A) (autoSem A.inv) :=
  (Classical.choose_spec (exists_fnA (f := 22) (body := invAutoSemF) rfl) _ _).mp
    (invAutoSem_run autoRunT A)

/-- The fragment of automaton program trees. -/
def InA (t : Tree) : Prop := ∃ A : Auto, A.WF ∧ t = autoSem A

/-- **Inversion inside the calculus, with iteration.** For every tree `f` in
the automaton fragment, `invAutoT f` has a value `g` in the fragment that
computes the inverse of `f`. -/
theorem reflective_inversion_auto (f : Tree) (hf : InA f) :
    ∃ g, Eval invAutoT f g ∧ InA g ∧ ∀ x y, Eval f x y ↔ Eval g y x := by
  obtain ⟨A, hA, rfl⟩ := hf
  refine ⟨autoSem A.inv, invAutoT_spec A, ⟨A.inv, hA.inv, rfl⟩, fun x y => ?_⟩
  rw [autoSem_spec, autoSem_spec, Auto.den_inv hA]

example : InA (autoSem revA) := ⟨revA, revA_wf, rfl⟩

example (l : List Tree) : Eval (autoSem revA) (encEnv l) (encEnv l.reverse) :=
  (autoSem_spec _ _ _).mpr (revA_den l)

end RevInv
end TreeCalculus

/-
# Inverting programs inside tree calculus

Reversible languages (Janus, RFun, Theseus, Abramsky's biorthogonal
pattern-matching automata) can run programs backwards, some as a facility of
the language (Janus's `uncall`, RFun's inverse calls), and invert their
syntax by a program inverter, usually written in a metalanguage. Tree
calculus is reflective: a program is a tree and other trees can take it
apart. This module asks whether an ordinary tree can transform executable
program trees into executable inverse program trees, and answers yes for one
fragment of interpreter closures.

**The fragment.** A program `P : Prog` is a finite list of rules `l → r` between
patterns over leaf, stem and fork with numbered variables. `WF P` asks that
both sides of every rule are linear (no variable twice), that they have the
same variables, that no two left sides overlap and that no two right sides
overlap (`Pat.Overlap`: some tree is an instance of both). These are
Abramsky's left-linearity and non-ambiguity conditions for an automaton and
its opposite, with one step from the initial to the final state. The meaning
`den P x` fires the first rule whose left side matches `x`; with no match
there is no result. For well-formed programs this is the relational meaning
`Den P` (`den_iff`), the swapped program `P.inv` denotes the inverse partial
function (`den_inv`), so `den P` is injective (`den_injective`), and the
composite `P.comp Q`, built by unifying right sides of `P` with left sides of
`Q`, is well-formed and denotes the composite (`WF.comp`, `den_comp`).

**The trees.** A first-order program `prog` (in the `Tree.FO` language of
`Programs`) interprets coded programs, and `fo_exact` compiles it to trees.
`runT` is the interpreter, `sem P = curryAt runT (code P)` is the program tree
of `P`, and `Eval (sem P) x y ↔ den P x = some y` for every `P`, `x`, `y`
(`sem_spec`): outside the domain `sem P x` has no value. `invT` takes such a
closure apart, swaps the sides of the coded rules, and rebuilds it:
`Eval invT (sem P) (sem P.inv)` for every `P` (`invT_spec`). On the fragment
`InR t := ∃ P, WF P ∧ t = sem P` this gives the target statement
(`reflective_inversion`): for every `f` in the fragment, `invT f` has a value
`g` in the fragment, and `Eval f x y ↔ Eval g y x` for all `x`, `y`. The
fragment is decided by a tree: `recT t` is `△△` on members and `△` on every
other tree (`recT_true`, `recT_false`); it checks the closure's shape, compares
the interpreter part with `runT`, decodes the code and checks the
well-formedness conditions (`wfB_iff`). `compT` composes program trees inside
the calculus (`reflective_composition`).

* `Pat`, `Pat.inst`, `Pat.vars`, `Pat.Linear`, `Pat.Overlap`, `Rule`, `Prog`, `Prog.inv`   syntax
* `WF`, `WF.inv`                  linear, same variables, biorthogonal; closed under inversion
* `Den`, `den`, `den_iff`         relational and first-match meaning agree on `WF` programs
* `den_inv`, `den_injective`      **for `WF P`: `den P.inv y = some x ↔ den P x = some y`**
* `unif`, `unif_eq`, `unif_complete`, `unif_linear`   most general unifiers of linear
                                  patterns with disjoint variables (`Disj`)
* `Prog.comp`, `WF.comp`, `den_comp_rel`, `den_comp`   **for `WF P`, `WF Q`: `P.comp Q` is
                                  well-formed and `den (P.comp Q) x = (den P x).bind (den Q)`**
* `wfB`, `wfB_iff`                a decision procedure for `WF`
* `prog`, `main_run_iff`          the interpreter as a first-order program, exact for every `P`
* `runT`, `sem`, `sem_spec`, `sem_undefined`   **`Eval (sem P) x y ↔ den P x = some y`, every `P`**
* `invCodeT_spec`                 `Eval invCodeT (code P) (code P.inv)`, every `P`
* `invT_spec`, `reflective_inversion`   **`Eval invT (sem P) (sem P.inv)`, every `P`; on the
                                  fragment `InR`, `invT f` is a member computing the inverse of `f`**
* `recT`, `recT_spec`, `recT_true`, `recT_false`   **a tree deciding `InR` on every tree**
* `InR_not_behavioural`           the fragment is not closed under behavioural equivalence
* `compT_spec`, `reflective_composition`   composition of program trees, inside the calculus
* `fragment_summary`              recognizer and inverter together
* `exProg`, `exProg_wf`, `swapProg`, examples   non-vacuity: members, computed values, values
                                  outside the domain, rejected programs

Not proved here. The inverter acts on program trees of the fragment, which
are closures of one fixed interpreter around a visible code; it does not
invert arbitrary trees that compute injections, and by `InR_not_behavioural`
the fragment is a set of codes, not of behaviours. What `invT` does outside
the fragment is not specified (on any closure `curryAt M (code P)` it swaps
the rules, `invSem_run`). The trees `runT`, `invT`, `recT`, `compT` are
particular trees obtained with `Classical.choose` from `fo_exact`; Lean does
not compute them, so the examples go through `sem_spec`. Rule programs here
take one step; iteration is in `RevIteration`. Whether every computable
injection is the meaning of some program in either fragment
(r-Turing completeness in the sense of Axelsen and Glück) is open here.
-/
import TreeCalculus.Kleene

namespace TreeCalculus
namespace RevInv
open Tree

/-! ## Linear patterns and rule programs -/

/-- Patterns over leaf, stem and fork, with variables named by numbers. -/
inductive Pat where
  | var : Nat → Pat
  | leaf : Pat
  | stem : Pat → Pat
  | fork : Pat → Pat → Pat
  deriving DecidableEq, Repr

namespace Pat

/-- Instantiate a pattern with a substitution. -/
def inst (σ : Nat → Tree) : Pat → Tree
  | var n => σ n
  | leaf => .leaf
  | stem p => .stem (inst σ p)
  | fork p q => .fork (inst σ p) (inst σ q)

/-- The variables of a pattern, left to right, with repetitions. -/
def vars : Pat → List Nat
  | var n => [n]
  | leaf => []
  | stem p => vars p
  | fork p q => vars p ++ vars q

/-- A pattern is linear when no variable occurs twice. -/
def Linear (p : Pat) : Prop := (vars p).Nodup

/-- Two patterns overlap when some tree is an instance of both. Variables of
the two patterns are independent (renamed apart), so for linear patterns this
is unifiability. -/
def Overlap (p q : Pat) : Prop := ∃ σ τ : Nat → Tree, inst σ p = inst τ q

theorem inst_congr {σ τ : Nat → Tree} : ∀ (p : Pat), (∀ n ∈ vars p, σ n = τ n) →
    inst σ p = inst τ p
  | var n, h => h n (by simp [vars])
  | leaf, _ => rfl
  | stem p, h => by simp only [inst]; rw [inst_congr p h]
  | fork p q, h => by
    simp only [inst]
    rw [inst_congr p (fun n hn => h n (by simp [vars, hn])),
      inst_congr q (fun n hn => h n (by simp [vars, hn]))]

end Pat

/-- A rule `l → r`. -/
abbrev Rule := Pat × Pat

/-- A program: a finite list of rules. -/
abbrev Prog := List Rule

/-- The inverse program: swap the two sides of every rule. -/
def Prog.inv (P : Prog) : Prog := P.map (fun r => (r.2, r.1))

theorem Prog.inv_inv (P : Prog) : P.inv.inv = P := by
  simp [Prog.inv, List.map_map, Function.comp_def]

/-- **Well-formed (biorthogonal, linear) programs.** Both sides of every rule
are linear and have the same variables; left-hand sides of distinct rules do
not overlap; right-hand sides of distinct rules do not overlap. -/
structure WF (P : Prog) : Prop where
  linear : ∀ r ∈ P, r.1.Linear ∧ r.2.Linear
  sameVars : ∀ r ∈ P, ∀ n, n ∈ r.1.vars ↔ n ∈ r.2.vars
  lefts : P.Pairwise (fun a b => ¬ Pat.Overlap a.1 b.1)
  rights : P.Pairwise (fun a b => ¬ Pat.Overlap a.2 b.2)

theorem WF.inv {P : Prog} (h : WF P) : WF P.inv where
  linear := by
    intro r hr
    simp only [Prog.inv, List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact ⟨(h.linear r' hr').2, (h.linear r' hr').1⟩
  sameVars := by
    intro r hr n
    simp only [Prog.inv, List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact (h.sameVars r' hr' n).symm
  lefts := by
    simp only [Prog.inv, List.pairwise_map]
    exact h.rights
  rights := by
    simp only [Prog.inv, List.pairwise_map]
    exact h.lefts

/-- The relational meaning: `x` is an instance of some left-hand side and `y`
the corresponding instance of its right-hand side. -/
def Den (P : Prog) (x y : Tree) : Prop :=
  ∃ r ∈ P, ∃ σ : Nat → Tree, x = r.1.inst σ ∧ y = r.2.inst σ

theorem den_inv_rel (P : Prog) (x y : Tree) : Den P.inv y x ↔ Den P x y := by
  constructor
  · rintro ⟨r, hr, σ, h1, h2⟩
    simp only [Prog.inv, List.mem_map] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact ⟨r', hr', σ, h2, h1⟩
  · rintro ⟨r, hr, σ, h1, h2⟩
    exact ⟨(r.2, r.1), List.mem_map.mpr ⟨r, hr, rfl⟩, σ, h2, h1⟩

/-! ## The executable meaning: first-match pattern matching -/

/-- Environments: association lists from variable names to trees. -/
abbrev Env := List (Nat × Tree)

/-- Match a pattern against a tree, pushing the bindings onto `acc`. -/
def mtch : Pat → Tree → Env → Option Env
  | .var n, t, acc => some ((n, t) :: acc)
  | .leaf, .leaf, acc => some acc
  | .stem p, .stem u, acc => mtch p u acc
  | .fork p q, .fork u v, acc =>
    match mtch p u acc with
    | some acc' => mtch q v acc'
    | none => none
  | _, _, _ => none

/-- Look a variable up; the first binding wins. -/
def look (n : Nat) : Env → Option Tree
  | [] => none
  | (m, t) :: rest => if n = m then some t else look n rest

/-- Build the instance of a pattern from an environment. -/
def build (env : Env) : Pat → Option Tree
  | .var n => look n env
  | .leaf => some .leaf
  | .stem p =>
    match build env p with
    | some t => some (.stem t)
    | none => none
  | .fork p q =>
    match build env p with
    | some t =>
      match build env q with
      | some s => some (.fork t s)
      | none => none
    | none => none

/-- **The meaning of a program**: the first rule whose left-hand side matches
fires; with no matching rule there is no result. -/
def den : Prog → Tree → Option Tree
  | [], _ => none
  | (l, r) :: P, x =>
    match mtch l x [] with
    | some env => build env r
    | none => den P x

/-- The bindings that matching `p` against `inst σ p` produces. -/
def binds (σ : Nat → Tree) : Pat → Env
  | .var n => [(n, σ n)]
  | .leaf => []
  | .stem p => binds σ p
  | .fork p q => binds σ q ++ binds σ p

theorem mtch_inst (σ : Nat → Tree) : ∀ (p : Pat) (acc : Env),
    mtch p (p.inst σ) acc = some (binds σ p ++ acc)
  | .var n, acc => rfl
  | .leaf, acc => rfl
  | .stem p, acc => mtch_inst σ p acc
  | .fork p q, acc => by
    simp only [Pat.inst, mtch, mtch_inst σ p acc, mtch_inst σ q, binds, List.append_assoc]

theorem binds_congr {σ τ : Nat → Tree} : ∀ (p : Pat), (∀ n ∈ p.vars, σ n = τ n) →
    binds σ p = binds τ p
  | .var n, h => by simp [binds, h n (by simp [Pat.vars])]
  | .leaf, _ => rfl
  | .stem p, h => binds_congr p h
  | .fork p q, h => by
    simp only [binds]
    rw [binds_congr p (fun n hn => h n (by simp [Pat.vars, hn])),
      binds_congr q (fun n hn => h n (by simp [Pat.vars, hn]))]

theorem mtch_sound : ∀ (p : Pat), p.Linear → ∀ (t : Tree) (acc env : Env),
    mtch p t acc = some env → ∃ σ, t = p.inst σ ∧ env = binds σ p ++ acc
  | .var n, _, t, acc, env, h => by
    simp only [mtch, Option.some.injEq] at h
    exact ⟨fun _ => t, rfl, by simp [binds, h]⟩
  | .leaf, _, t, acc, env, h => by
    cases t with
    | leaf => simp only [mtch, Option.some.injEq] at h; exact ⟨fun _ => .leaf, rfl, by simp [binds, h]⟩
    | stem _ => simp [mtch] at h
    | fork _ _ => simp [mtch] at h
  | .stem p, hl, t, acc, env, h => by
    cases t with
    | leaf => simp [mtch] at h
    | stem u =>
      obtain ⟨σ, h1, h2⟩ := mtch_sound p hl u acc env h
      exact ⟨σ, by rw [h1]; rfl, h2⟩
    | fork _ _ => simp [mtch] at h
  | .fork p q, hl, t, acc, env, h => by
    have hl' : (p.vars ++ q.vars).Nodup := hl
    have hp : p.Linear := (List.nodup_append.mp hl').1
    have hq : q.Linear := (List.nodup_append.mp hl').2.1
    have hd : ∀ n ∈ p.vars, n ∉ q.vars := fun n hn hn' =>
      (List.nodup_append.mp hl').2.2 n hn n hn' rfl
    cases t with
    | leaf => simp [mtch] at h
    | stem _ => simp [mtch] at h
    | fork u v =>
      simp only [mtch] at h
      cases h1 : mtch p u acc with
      | none => rw [h1] at h; cases h
      | some acc' =>
        rw [h1] at h
        obtain ⟨σ1, e1, e1'⟩ := mtch_sound p hp u acc acc' h1
        obtain ⟨σ2, e2, e2'⟩ := mtch_sound q hq v acc' env h
        let σ : Nat → Tree := fun n => if n ∈ p.vars then σ1 n else σ2 n
        have a1 : ∀ n ∈ p.vars, σ n = σ1 n := fun n hn => by simp [σ, hn]
        have a2 : ∀ n ∈ q.vars, σ n = σ2 n := fun n hn => by
          have : n ∉ p.vars := fun h' => hd n h' hn
          simp [σ, this]
        refine ⟨σ, ?_, ?_⟩
        · simp only [Pat.inst]
          rw [Pat.inst_congr p a1, Pat.inst_congr q a2, e1, e2]
        · rw [e2', e1']
          simp only [binds, List.append_assoc]
          rw [binds_congr p a1, binds_congr q a2]

theorem look_append_of_not_mem {n : Nat} : ∀ (bs rest : Env), n ∉ bs.map Prod.fst →
    look n (bs ++ rest) = look n rest
  | [], rest, _ => rfl
  | (m, t) :: bs, rest, h => by
    have hm : n ≠ m := fun e => h (by simp [e])
    have hbs : n ∉ bs.map Prod.fst := fun h' => h (by simp at h' ⊢; exact Or.inr h')
    simp only [List.cons_append, look, hm, ite_false]
    exact look_append_of_not_mem bs rest hbs

theorem mem_binds_fst (σ : Nat → Tree) (n : Nat) : ∀ (p : Pat),
    n ∈ (binds σ p).map Prod.fst ↔ n ∈ p.vars
  | .var m => by simp [binds, Pat.vars]
  | .leaf => by simp [binds, Pat.vars]
  | .stem p => mem_binds_fst σ n p
  | .fork p q => by
    have h1 := mem_binds_fst σ n p
    have h2 := mem_binds_fst σ n q
    simp only [binds, Pat.vars, List.map_append, List.mem_append] at h1 h2 ⊢
    rw [h1, h2]
    exact Or.comm

theorem look_binds (σ : Nat → Tree) : ∀ (p : Pat), p.Linear → ∀ n ∈ p.vars, ∀ (rest : Env),
    look n (binds σ p ++ rest) = some (σ n)
  | .var m, _, n, hn, rest => by
    simp only [Pat.vars, List.mem_singleton] at hn
    subst hn
    simp [binds, look]
  | .leaf, _, n, hn, _ => by simp [Pat.vars] at hn
  | .stem p, hl, n, hn, rest => look_binds σ p hl n hn rest
  | .fork p q, hl, n, hn, rest => by
    have hl' : (p.vars ++ q.vars).Nodup := hl
    have hp : p.Linear := (List.nodup_append.mp hl').1
    have hq : q.Linear := (List.nodup_append.mp hl').2.1
    have hd : ∀ n ∈ p.vars, n ∉ q.vars := fun n hn hn' =>
      (List.nodup_append.mp hl').2.2 n hn n hn' rfl
    simp only [binds, List.append_assoc]
    simp only [Pat.vars, List.mem_append] at hn
    by_cases hq' : n ∈ q.vars
    · exact look_binds σ q hq n hq' _
    · have hp' : n ∈ p.vars := hn.resolve_right hq'
      rw [look_append_of_not_mem _ _ (fun h => hq' ((mem_binds_fst σ n q).mp h))]
      exact look_binds σ p hp n hp' rest

theorem build_inst {env : Env} {σ : Nat → Tree} : ∀ (r : Pat),
    (∀ n ∈ r.vars, look n env = some (σ n)) → build env r = some (r.inst σ)
  | .var n, h => h n (by simp [Pat.vars])
  | .leaf, _ => rfl
  | .stem p, h => by simp only [build, build_inst p h, Pat.inst]
  | .fork p q, h => by
    simp only [build, Pat.inst,
      build_inst p (fun n hn => h n (by simp [Pat.vars, hn])),
      build_inst q (fun n hn => h n (by simp [Pat.vars, hn]))]

/-- A rule with a linear left side, whose right side uses only variables of
the left side, fires on every instance of its left side. -/
theorem fire {l r : Pat} (hl : l.Linear) (hv : ∀ n ∈ r.vars, n ∈ l.vars) (σ : Nat → Tree) :
    ∃ env, mtch l (l.inst σ) [] = some env ∧ build env r = some (r.inst σ) := by
  refine ⟨binds σ l ++ [], mtch_inst σ l [], build_inst r ?_⟩
  intro n hn
  exact look_binds σ l hl n (hv n hn) []

/-- **The executable meaning is the relational one**, for well-formed
programs. -/
theorem den_iff {P : Prog} (hP : WF P) (x y : Tree) : den P x = some y ↔ Den P x y := by
  induction P with
  | nil => simp [den, Den]
  | cons rl P ih =>
    obtain ⟨l, r⟩ := rl
    have hP' : WF P :=
      ⟨fun r hr => hP.linear r (List.mem_cons_of_mem _ hr),
       fun r hr => hP.sameVars r (List.mem_cons_of_mem _ hr),
       (List.pairwise_cons.mp hP.lefts).2, (List.pairwise_cons.mp hP.rights).2⟩
    have hl : l.Linear := (hP.linear (l, r) (by simp)).1
    have hv : ∀ n ∈ r.vars, n ∈ l.vars := fun n hn =>
      (hP.sameVars (l, r) (by simp) n).mpr hn
    have hno : ∀ r' ∈ P, ¬ Pat.Overlap l r'.1 := (List.pairwise_cons.mp hP.lefts).1
    constructor
    · intro h
      simp only [den] at h
      cases hm : mtch l x [] with
      | none =>
        rw [hm] at h
        obtain ⟨r', hr', σ, h1, h2⟩ := (ih hP').mp h
        exact ⟨r', List.mem_cons_of_mem _ hr', σ, h1, h2⟩
      | some env =>
        rw [hm] at h
        dsimp only at h
        obtain ⟨σ, hx, he⟩ := mtch_sound l hl x [] env hm
        obtain ⟨env', hm', hb⟩ := fire hl hv σ
        rw [← hx, hm] at hm'
        cases hm'
        rw [hb] at h
        exact ⟨(l, r), by simp, σ, hx, (Option.some.inj h).symm⟩
    · rintro ⟨r', hr', σ, h1, h2⟩
      simp only [den]
      rcases List.mem_cons.mp hr' with e | hr''
      · subst e
        obtain ⟨env, hm, hb⟩ := fire hl hv σ
        rw [h1, hm]
        exact hb.trans (congrArg some h2.symm)
      · cases hm : mtch l x [] with
        | none => exact (ih hP').mpr ⟨r', hr'', σ, h1, h2⟩
        | some env =>
          obtain ⟨τ, hx, _⟩ := mtch_sound l hl x [] env hm
          exact absurd ⟨τ, σ, hx.symm.trans h1⟩ (hno r' hr'')

/-- **The inverse program denotes the inverse partial function**, for a
well-formed program `P`. -/
theorem den_inv {P : Prog} (hP : WF P) (x y : Tree) :
    den P.inv y = some x ↔ den P x = some y := by
  rw [den_iff hP.inv, den_iff hP, den_inv_rel]

/-- **Well-formed programs denote injective partial functions.** -/
theorem den_injective {P : Prog} (hP : WF P) {x x' y : Tree}
    (h : den P x = some y) (h' : den P x' = some y) : x = x' := by
  have e1 := (den_inv hP x y).mpr h
  have e2 := (den_inv hP x' y).mpr h'
  rw [e1] at e2
  exact Option.some.inj e2

/-! ## Composition

Composition of rule programs, by unifying each right side of the first
program with each left side of the second, after renaming the variables of
the first program to even and of the second to odd numbers. -/

namespace Pat

/-- Rename the variables of a pattern. -/
def rename (f : Nat → Nat) : Pat → Pat
  | var n => var (f n)
  | leaf => leaf
  | stem p => stem (rename f p)
  | fork p q => fork (rename f p) (rename f q)

theorem inst_rename (σ : Nat → Tree) (f : Nat → Nat) : ∀ p : Pat,
    inst σ (rename f p) = inst (fun n => σ (f n)) p
  | var _ => rfl
  | leaf => rfl
  | stem p => by simp only [rename, inst, inst_rename σ f p]
  | fork p q => by simp only [rename, inst, inst_rename σ f p, inst_rename σ f q]

theorem vars_rename (f : Nat → Nat) : ∀ p : Pat, vars (rename f p) = (vars p).map f
  | var _ => rfl
  | leaf => rfl
  | stem p => vars_rename f p
  | fork p q => by simp [rename, vars, vars_rename f p, vars_rename f q]

theorem inst_agree : ∀ (p : Pat) {σ τ : Nat → Tree}, inst σ p = inst τ p →
    ∀ n ∈ vars p, σ n = τ n
  | var m, σ, τ, h, n, hn => by
    simp only [vars, List.mem_singleton] at hn
    subst hn
    exact h
  | leaf, _, _, _, n, hn => by simp [vars] at hn
  | stem p, σ, τ, h, n, hn => by
    simp only [inst, Tree.stem.injEq] at h
    exact inst_agree p h n hn
  | fork p q, σ, τ, h, n, hn => by
    simp only [inst, Tree.fork.injEq] at h
    simp only [vars, List.mem_append] at hn
    rcases hn with hn | hn
    · exact inst_agree p h.1 n hn
    · exact inst_agree q h.2 n hn

end Pat

/-- Substitutions of patterns for variables, as association lists. -/
abbrev PEnv := List (Nat × Pat)

def lookP (n : Nat) : PEnv → Option Pat
  | [] => none
  | (m, p) :: rest => if n = m then some p else lookP n rest

theorem lookP_append_some {n : Nat} {p : Pat} : ∀ {s1 : PEnv} (s2 : PEnv),
    lookP n s1 = some p → lookP n (s1 ++ s2) = some p
  | [], _, h => by cases h
  | (m, q) :: rest, s2, h => by
    simp only [lookP, List.cons_append] at h ⊢
    split
    · rename_i e; simp only [e, ite_true] at h; exact h
    · rename_i e; simp only [e, ite_false] at h; exact lookP_append_some s2 h

theorem lookP_append_none {n : Nat} : ∀ {s1 : PEnv} (s2 : PEnv),
    lookP n s1 = none → lookP n (s1 ++ s2) = lookP n s2
  | [], _, _ => rfl
  | (m, q) :: rest, s2, h => by
    simp only [lookP, List.cons_append] at h ⊢
    split
    · rename_i e; simp only [e, ite_true] at h; cases h
    · rename_i e; simp only [e, ite_false] at h; exact lookP_append_none s2 h

/-- Apply a substitution (once, not iterated). -/
def Pat.subst (θ : PEnv) : Pat → Pat
  | .var n =>
    match lookP n θ with
    | some p => p
    | none => .var n
  | .leaf => .leaf
  | .stem p => .stem (subst θ p)
  | .fork p q => .fork (subst θ p) (subst θ q)

theorem subst_var_some {θ : PEnv} {n : Nat} {p : Pat} (h : lookP n θ = some p) :
    Pat.subst θ (.var n) = p := by
  simp only [Pat.subst, h]

theorem subst_var_none {θ : PEnv} {n : Nat} (h : lookP n θ = none) :
    Pat.subst θ (.var n) = .var n := by
  simp only [Pat.subst, h]

theorem subst_single_self {n : Nat} {b : Pat} : Pat.subst [(n, b)] (.var n) = b := by
  simp [Pat.subst, lookP]

theorem subst_congr {θ θ' : PEnv} : ∀ c : Pat, (∀ n ∈ c.vars, lookP n θ = lookP n θ') →
    Pat.subst θ c = Pat.subst θ' c
  | .var n, h => by simp only [Pat.subst, h n (by simp [Pat.vars])]
  | .leaf, _ => rfl
  | .stem p, h => by simp only [Pat.subst, subst_congr p h]
  | .fork p q, h => by
    simp only [Pat.subst,
      subst_congr p (fun n hn => h n (by simp [Pat.vars, hn])),
      subst_congr q (fun n hn => h n (by simp [Pat.vars, hn]))]

theorem subst_nil : ∀ c : Pat, Pat.subst [] c = c
  | .var _ => rfl
  | .leaf => rfl
  | .stem p => by simp only [Pat.subst, subst_nil p]
  | .fork p q => by simp only [Pat.subst, subst_nil p, subst_nil q]

theorem inst_subst (ρ : Nat → Tree) (θ : PEnv) : ∀ c : Pat,
    (Pat.subst θ c).inst ρ = c.inst (fun n => (Pat.subst θ (.var n)).inst ρ)
  | .var _ => rfl
  | .leaf => rfl
  | .stem p => by simp only [Pat.subst, Pat.inst, inst_subst ρ θ p]
  | .fork p q => by simp only [Pat.subst, Pat.inst, inst_subst ρ θ p, inst_subst ρ θ q]

theorem vars_subst (θ : PEnv) : ∀ c : Pat,
    (Pat.subst θ c).vars = c.vars.flatMap (fun n => (Pat.subst θ (.var n)).vars)
  | .var _ => by simp [Pat.vars]
  | .leaf => rfl
  | .stem p => vars_subst θ p
  | .fork p q => by simp only [Pat.subst, Pat.vars, List.flatMap_append, vars_subst θ p,
      vars_subst θ q]

/-- Unification of two patterns. For linear patterns with no variable in
common it computes a most general unifier (`unif_eq`, `unif_complete`). -/
def unif : Pat → Pat → Option PEnv
  | .var n, b => some [(n, b)]
  | .leaf, .var m => some [(m, .leaf)]
  | .stem a, .var m => some [(m, .stem a)]
  | .fork a a', .var m => some [(m, .fork a a')]
  | .leaf, .leaf => some []
  | .stem a, .stem b => unif a b
  | .fork a a', .fork b b' =>
    match unif a b, unif a' b' with
    | some s1, some s2 => some (s1 ++ s2)
    | _, _ => none
  | _, _ => none

/-- The side condition of unification: both linear, no variable in common. -/
def Disj (a b : Pat) : Prop := (a.vars ++ b.vars).Nodup

theorem split4 {va va' vb vb' : List Nat} (h : (va ++ va' ++ (vb ++ vb')).Nodup) :
    (va ++ vb).Nodup ∧ (va' ++ vb').Nodup ∧ ∀ k, k ∈ va ++ vb → k ∉ va' ++ vb' := by
  have hp : (va ++ va' ++ (vb ++ vb')).Perm ((va ++ vb) ++ (va' ++ vb')) := by
    rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
  have h' := hp.nodup_iff.mp h
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp h'
  exact ⟨h1, h2, fun k hk hk' => h3 k hk k hk' rfl⟩

theorem Disj.fork {a a' b b' : Pat} (h : Disj (.fork a a') (.fork b b')) :
    Disj a b ∧ Disj a' b' ∧ ∀ k, k ∈ a.vars ++ b.vars → k ∉ a'.vars ++ b'.vars :=
  split4 (by simpa [Disj, Pat.vars, List.append_assoc] using h)

theorem unif_dom : ∀ {a b : Pat} {θ : PEnv}, unif a b = some θ →
    ∀ m p, lookP m θ = some p → m ∈ a.vars ++ b.vars ∧ ∀ k ∈ p.vars, k ∈ a.vars ++ b.vars
  | .var n, b, θ, h, m, p, hm => by
    simp only [unif, Option.some.injEq] at h; subst h
    simp only [lookP] at hm
    split at hm
    · rename_i e; cases hm; subst e; exact ⟨by simp [Pat.vars], fun k hk => by simp [hk]⟩
    · cases hm
  | .leaf, .var n, θ, h, m, p, hm
  | .stem _, .var n, θ, h, m, p, hm
  | .fork _ _, .var n, θ, h, m, p, hm => by
    simp only [unif, Option.some.injEq] at h; subst h
    simp only [lookP] at hm
    split at hm
    · rename_i e; cases hm; subst e; exact ⟨by simp [Pat.vars], fun k hk => by simp [hk]⟩
    · cases hm
  | .leaf, .leaf, θ, h, m, p, hm => by
    simp only [unif, Option.some.injEq] at h; subst h; cases hm
  | .stem a, .stem b, θ, h, m, p, hm => unif_dom (a := a) (b := b) h m p hm
  | .fork a a', .fork b b', θ, h, m, p, hm => by
    simp only [unif] at h
    cases h1 : unif a b with
    | none => rw [h1] at h; cases h
    | some s1 =>
      cases h2 : unif a' b' with
      | none => rw [h1, h2] at h; cases h
      | some s2 =>
        rw [h1, h2] at h; cases h
        have sub1 : ∀ k, k ∈ a.vars ++ b.vars → k ∈ (Pat.fork a a').vars ++ (Pat.fork b b').vars :=
          fun k hk => by
            simp only [Pat.vars, List.mem_append] at hk ⊢; rcases hk with hk | hk <;> simp [hk]
        have sub2 : ∀ k, k ∈ a'.vars ++ b'.vars → k ∈ (Pat.fork a a').vars ++ (Pat.fork b b').vars :=
          fun k hk => by
            simp only [Pat.vars, List.mem_append] at hk ⊢; rcases hk with hk | hk <;> simp [hk]
        cases e1 : lookP m s1 with
        | some p1 =>
          rw [lookP_append_some s2 e1] at hm
          obtain ⟨hm1, hk⟩ := unif_dom h1 m p (e1.trans hm)
          exact ⟨sub1 m hm1, fun k hk' => sub1 k (hk k hk')⟩
        | none =>
          rw [lookP_append_none s2 e1] at hm
          obtain ⟨hm1, hk⟩ := unif_dom h2 m p hm
          exact ⟨sub2 m hm1, fun k hk' => sub2 k (hk k hk')⟩
  | .leaf, .stem _, _, h, _, _, _ | .leaf, .fork _ _, _, h, _, _, _
  | .stem _, .leaf, _, h, _, _, _ | .stem _, .fork _ _, _, h, _, _, _
  | .fork _ _, .leaf, _, h, _, _, _ | .fork _ _, .stem _, _, h, _, _, _ => by
    simp [unif] at h

theorem unif_varsub {a b : Pat} {θ : PEnv} (h : unif a b = some θ) :
    ∀ n ∈ a.vars ++ b.vars, ∀ k ∈ (Pat.subst θ (.var n)).vars, k ∈ a.vars ++ b.vars := by
  intro n hn k hk
  cases e : lookP n θ with
  | some p =>
    rw [subst_var_some e] at hk
    exact (unif_dom h n p e).2 k hk
  | none =>
    rw [subst_var_none e] at hk
    simp only [Pat.vars, List.mem_singleton] at hk
    subst hk; exact hn

/-- On the two halves of a fork, the unifier of the fork acts as the unifier
of each half. -/
theorem unif_fork_left {a a' b b' : Pat} {s1 s2 : PEnv} (hd : Disj (.fork a a') (.fork b b'))
    (h2 : unif a' b' = some s2) :
    ∀ n ∈ a.vars ++ b.vars, lookP n (s1 ++ s2) = lookP n s1 := by
  intro n hn
  obtain ⟨_, _, hx⟩ := hd.fork
  cases e : lookP n s1 with
  | some p => exact lookP_append_some s2 e
  | none =>
    rw [lookP_append_none s2 e]
    cases e2 : lookP n s2 with
    | none => rfl
    | some p => exact absurd (unif_dom h2 n p e2).1 (hx n hn)

theorem unif_fork_right {a a' b b' : Pat} {s1 s2 : PEnv} (hd : Disj (.fork a a') (.fork b b'))
    (h1 : unif a b = some s1) :
    ∀ n ∈ a'.vars ++ b'.vars, lookP n (s1 ++ s2) = lookP n s2 := by
  intro n hn
  obtain ⟨_, _, hx⟩ := hd.fork
  cases e : lookP n s1 with
  | some p => exact absurd hn (hx n (unif_dom h1 n p e).1)
  | none => exact lookP_append_none s2 e

/-- **A unifier.** -/
theorem unif_eq : ∀ {a b : Pat} {θ : PEnv}, Disj a b → unif a b = some θ →
    Pat.subst θ a = Pat.subst θ b
  | .var n, b, θ, hd, h => by
    simp only [unif, Option.some.injEq] at h; subst h
    have hn : n ∉ b.vars := fun hn => by
      have := (List.nodup_append.mp hd).2.2 n (by simp [Pat.vars]) n hn; exact this rfl
    rw [subst_single_self, subst_congr (θ' := []) b, subst_nil]
    intro m hm
    have : m ≠ n := fun e => hn (e ▸ hm)
    simp [lookP, this]
  | .leaf, .var m, θ, _, h => by
    simp only [unif, Option.some.injEq] at h; subst h
    rw [subst_single_self]; rfl
  | .stem a, .var m, θ, hd, h | .fork _ a, .var m, θ, hd, h => by
    simp only [unif, Option.some.injEq] at h; subst h
    rw [subst_single_self, subst_congr (θ' := []), subst_nil]
    intro k hk
    have : k ≠ m := fun e => by
      have := (List.nodup_append.mp hd).2.2 k hk m (by simp [Pat.vars]); exact this e
    simp [lookP, this]
  | .leaf, .leaf, θ, _, h => rfl
  | .stem a, .stem b, θ, hd, h => by
    simp only [Pat.subst]
    rw [unif_eq (a := a) (b := b) hd h]
  | .fork a a', .fork b b', θ, hd, h => by
    simp only [unif] at h
    cases h1 : unif a b with
    | none => rw [h1] at h; cases h
    | some s1 =>
      cases h2 : unif a' b' with
      | none => rw [h1, h2] at h; cases h
      | some s2 =>
        rw [h1, h2] at h; cases h
        obtain ⟨d1, d2, _⟩ := hd.fork
        have l := unif_fork_left (s1 := s1) hd h2
        have r := unif_fork_right (s2 := s2) hd h1
        simp only [Pat.subst]
        rw [subst_congr a (fun n hn => l n (by simp [hn])),
          subst_congr b (fun n hn => l n (by simp [hn])),
          subst_congr a' (fun n hn => r n (by simp [hn])),
          subst_congr b' (fun n hn => r n (by simp [hn])),
          unif_eq d1 h1, unif_eq d2 h2]
  | .leaf, .stem _, _, _, h | .leaf, .fork _ _, _, _, h
  | .stem _, .leaf, _, _, h | .stem _, .fork _ _, _, _, h
  | .fork _ _, .leaf, _, _, h | .fork _ _, .stem _, _, _, h => by
    simp [unif] at h

/-- **Most general.** Every common instance factors through the unifier. -/
theorem unif_complete : ∀ {a b : Pat} {σ τ : Nat → Tree}, Disj a b → a.inst σ = b.inst τ →
    ∃ θ, unif a b = some θ ∧ ∃ ρ : Nat → Tree,
      (∀ n ∈ a.vars, σ n = (Pat.subst θ (.var n)).inst ρ) ∧
      (∀ n ∈ b.vars, τ n = (Pat.subst θ (.var n)).inst ρ)
  | .var n, b, σ, τ, hd, h => by
    refine ⟨_, rfl, τ, ?_, ?_⟩
    · intro m hm
      simp only [Pat.vars, List.mem_singleton] at hm; subst hm
      rw [subst_single_self]; exact h
    · intro m hm
      have : m ≠ n := fun e => by
        have := (List.nodup_append.mp hd).2.2 n (by simp [Pat.vars]) m hm; exact this e.symm
      rw [subst_var_none (by simp [lookP, this])]; rfl
  | .leaf, .var m, σ, τ, hd, h | .stem _, .var m, σ, τ, hd, h | .fork _ _, .var m, σ, τ, hd, h => by
    refine ⟨_, rfl, σ, ?_, ?_⟩
    · intro k hk
      have : k ≠ m := fun e => by
        have := (List.nodup_append.mp hd).2.2 k hk m (by simp [Pat.vars]); exact this e
      rw [subst_var_none (by simp [lookP, this])]; rfl
    · intro k hk
      simp only [Pat.vars, List.mem_singleton] at hk; subst hk
      rw [subst_single_self]; exact h.symm
  | .leaf, .leaf, σ, τ, _, _ => ⟨[], rfl, σ, fun n hn => by simp [Pat.vars] at hn,
      fun n hn => by simp [Pat.vars] at hn⟩
  | .stem a, .stem b, σ, τ, hd, h => by
    simp only [Pat.inst, Tree.stem.injEq] at h
    exact unif_complete (a := a) (b := b) hd h
  | .fork a a', .fork b b', σ, τ, hd, h => by
    simp only [Pat.inst, Tree.fork.injEq] at h
    obtain ⟨d1, d2, hx⟩ := hd.fork
    obtain ⟨s1, h1, ρ1, e1a, e1b⟩ := unif_complete d1 h.1
    obtain ⟨s2, h2, ρ2, e2a, e2b⟩ := unif_complete d2 h.2
    have l := unif_fork_left (s1 := s1) hd h2
    have r := unif_fork_right (s2 := s2) hd h1
    let ρ : Nat → Tree := fun k => if k ∈ a.vars ++ b.vars then ρ1 k else ρ2 k
    have hl : ∀ n ∈ a.vars ++ b.vars,
        (Pat.subst (s1 ++ s2) (.var n)).inst ρ = (Pat.subst s1 (.var n)).inst ρ1 := by
      intro n hn
      rw [subst_congr (θ' := s1) (.var n) (fun m hm => by
        simp only [Pat.vars, List.mem_singleton] at hm; subst hm; exact l m hn)]
      exact Pat.inst_congr _ (fun k hk => by
        show (if k ∈ a.vars ++ b.vars then ρ1 k else ρ2 k) = ρ1 k
        simp only [unif_varsub h1 n hn k hk, ite_true])
    have hr : ∀ n ∈ a'.vars ++ b'.vars,
        (Pat.subst (s1 ++ s2) (.var n)).inst ρ = (Pat.subst s2 (.var n)).inst ρ2 := by
      intro n hn
      rw [subst_congr (θ' := s2) (.var n) (fun m hm => by
        simp only [Pat.vars, List.mem_singleton] at hm; subst hm; exact r m hn)]
      exact Pat.inst_congr _ (fun k hk => by
        have hk' := unif_varsub h2 n hn k hk
        show (if k ∈ a.vars ++ b.vars then ρ1 k else ρ2 k) = ρ2 k
        have hn' : k ∉ a.vars ++ b.vars := fun h' => hx k h' hk'
        simp only [hn', ite_false])
    refine ⟨s1 ++ s2, by simp only [unif, h1, h2], ρ, ?_, ?_⟩
    · intro n hn
      simp only [Pat.vars, List.mem_append] at hn
      rcases hn with hn | hn
      · rw [hl n (by simp [hn])]; exact e1a n hn
      · rw [hr n (by simp [hn])]; exact e2a n hn
    · intro n hn
      simp only [Pat.vars, List.mem_append] at hn
      rcases hn with hn | hn
      · rw [hl n (by simp [hn])]; exact e1b n hn
      · rw [hr n (by simp [hn])]; exact e2b n hn
  | .leaf, .stem _, _, _, _, h | .leaf, .fork _ _, _, _, _, h
  | .stem _, .leaf, _, _, _, h | .stem _, .fork _ _, _, _, _, h
  | .fork _ _, .leaf, _, _, _, h | .fork _ _, .stem _, _, _, _, h => by
    simp [Pat.inst] at h

/-- The unified pattern is linear. -/
theorem unif_linear : ∀ {a b : Pat} {θ : PEnv}, Disj a b → unif a b = some θ →
    (Pat.subst θ a).vars.Nodup
  | .var n, b, θ, hd, h => by
    simp only [unif, Option.some.injEq] at h; subst h
    rw [subst_single_self]
    exact (List.nodup_append.mp hd).2.1
  | .leaf, .var m, θ, _, h => by
    simp only [unif, Option.some.injEq] at h; subst h; simp [Pat.subst, Pat.vars]
  | .stem a, .var m, θ, hd, h | .fork _ a, .var m, θ, hd, h => by
    simp only [unif, Option.some.injEq] at h; subst h
    rw [subst_congr (θ' := []), subst_nil]
    · exact (List.nodup_append.mp hd).1
    · intro k hk
      have : k ≠ m := fun e => by
        have := (List.nodup_append.mp hd).2.2 k hk m (by simp [Pat.vars]); exact this e
      simp [lookP, this]
  | .leaf, .leaf, θ, _, h => by simp [Pat.subst, Pat.vars]
  | .stem a, .stem b, θ, hd, h => unif_linear (a := a) (b := b) hd h
  | .fork a a', .fork b b', θ, hd, h => by
    simp only [unif] at h
    cases h1 : unif a b with
    | none => rw [h1] at h; cases h
    | some s1 =>
      cases h2 : unif a' b' with
      | none => rw [h1, h2] at h; cases h
      | some s2 =>
        rw [h1, h2] at h; cases h
        obtain ⟨d1, d2, hx⟩ := hd.fork
        have l := unif_fork_left (s1 := s1) hd h2
        have r := unif_fork_right (s2 := s2) hd h1
        simp only [Pat.subst, Pat.vars]
        rw [subst_congr a (fun n hn => l n (by simp [hn])),
          subst_congr a' (fun n hn => r n (by simp [hn]))]
        refine List.nodup_append.mpr ⟨unif_linear d1 h1, unif_linear d2 h2, ?_⟩
        intro k hk k' hk' e
        subst e
        rw [vars_subst] at hk hk'
        obtain ⟨n, hn, hkn⟩ := List.mem_flatMap.mp hk
        obtain ⟨n', hn', hkn'⟩ := List.mem_flatMap.mp hk'
        exact hx k (unif_varsub h1 n (by simp [hn]) k hkn) (unif_varsub h2 n' (by simp [hn']) k hkn')

/-- Even and odd renamings keep the two programs' variables apart. -/
def ev (n : Nat) : Nat := 2 * n
def od (n : Nat) : Nat := 2 * n + 1

theorem nodup_map_inj {f : Nat → Nat} (hf : ∀ a b, f a = f b → a = b) {l : List Nat}
    (h : l.Nodup) : (l.map f).Nodup := by
  simp only [List.Nodup, List.pairwise_map]
  exact h.imp (fun hne e => hne (hf _ _ e))

theorem disj_ev_od {p q : Pat} (hp : p.Linear) (hq : q.Linear) :
    Disj (p.rename ev) (q.rename od) := by
  simp only [Disj, Pat.vars_rename]
  refine List.nodup_append.mpr ⟨nodup_map_inj (fun a b e => by simp [ev] at e; omega) hp,
    nodup_map_inj (fun a b e => by simp [od] at e; omega) hq, ?_⟩
  intro x hx y hy e
  simp only [List.mem_map] at hx hy
  obtain ⟨a, _, rfl⟩ := hx
  obtain ⟨b, _, rfl⟩ := hy
  simp [ev, od] at e; omega

/-- The composite of two rules, when the right side of the first unifies with
the left side of the second. -/
def compRule (r1 r2 : Rule) : Option Rule :=
  match unif (r1.2.rename ev) (r2.1.rename od) with
  | some θ => some (Pat.subst θ (r1.1.rename ev), Pat.subst θ (r2.2.rename od))
  | none => none

/-- **Composition of programs.** -/
def Prog.comp (P Q : Prog) : Prog := P.flatMap (fun r1 => Q.filterMap (compRule r1))

/-- The conditions on a single rule. -/
def RuleOk (r : Rule) : Prop := (r.1.Linear ∧ r.2.Linear) ∧ ∀ n, n ∈ r.1.vars ↔ n ∈ r.2.vars

theorem compRule_sound {r1 r2 c : Rule} (h1 : RuleOk r1) (h2 : RuleOk r2)
    (hc : compRule r1 r2 = some c) (ρ : Nat → Tree) :
    ∃ σ τ, c.1.inst ρ = r1.1.inst σ ∧ r1.2.inst σ = r2.1.inst τ ∧ c.2.inst ρ = r2.2.inst τ := by
  unfold compRule at hc
  cases hu : unif (r1.2.rename ev) (r2.1.rename od) with
  | none => rw [hu] at hc; cases hc
  | some θ =>
    rw [hu] at hc; cases hc
    have he := unif_eq (disj_ev_od h1.1.2 h2.1.1) hu
    let υ : Nat → Tree := fun n => (Pat.subst θ (.var n)).inst ρ
    refine ⟨fun n => υ (ev n), fun n => υ (od n), ?_, ?_, ?_⟩
    · show (Pat.subst θ (r1.1.rename ev)).inst ρ = _
      rw [inst_subst, Pat.inst_rename]
    · rw [← Pat.inst_rename, ← Pat.inst_rename, ← inst_subst, ← inst_subst, he]
    · show (Pat.subst θ (r2.2.rename od)).inst ρ = _
      rw [inst_subst, Pat.inst_rename]

theorem compRule_complete {r1 r2 : Rule} (h1 : RuleOk r1) (h2 : RuleOk r2)
    {σ τ : Nat → Tree} (h : r1.2.inst σ = r2.1.inst τ) :
    ∃ c, compRule r1 r2 = some c ∧ ∃ ρ, c.1.inst ρ = r1.1.inst σ ∧ c.2.inst ρ = r2.2.inst τ := by
  let υ0 : Nat → Tree := fun n => if n % 2 = 0 then σ (n / 2) else τ (n / 2)
  have eσ : (fun n => υ0 (ev n)) = σ := funext fun n => by
    have e1 : 2 * n % 2 = 0 := by omega
    have e2 : 2 * n / 2 = n := by omega
    simp only [υ0, ev, e1, e2, ite_true]
  have eτ : (fun n => υ0 (od n)) = τ := funext fun n => by
    have e1 : ¬ ((2 * n + 1) % 2 = 0) := by omega
    have e2 : (2 * n + 1) / 2 = n := by omega
    simp only [υ0, od, e1, e2, ite_false]
  have h' : (r1.2.rename ev).inst υ0 = (r2.1.rename od).inst υ0 := by
    rw [Pat.inst_rename, Pat.inst_rename, eσ, eτ]; exact h
  obtain ⟨θ, hu, ρ, ha, hb⟩ := unif_complete (disj_ev_od h1.1.2 h2.1.1) h'
  refine ⟨(Pat.subst θ (r1.1.rename ev), Pat.subst θ (r2.2.rename od)),
    by simp only [compRule, hu], ρ, ?_, ?_⟩
  · show (Pat.subst θ (r1.1.rename ev)).inst ρ = r1.1.inst σ
    rw [inst_subst, ← eσ, ← Pat.inst_rename]
    refine Pat.inst_congr _ (fun n hn => (ha n ?_).symm)
    rw [Pat.vars_rename] at hn ⊢
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
    exact List.mem_map.mpr ⟨k, (h1.2 k).mp hk, rfl⟩
  · show (Pat.subst θ (r2.2.rename od)).inst ρ = r2.2.inst τ
    rw [inst_subst, ← eτ, ← Pat.inst_rename]
    refine Pat.inst_congr _ (fun n hn => (hb n ?_).symm)
    rw [Pat.vars_rename] at hn ⊢
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
    exact List.mem_map.mpr ⟨k, (h2.2 k).mpr hk, rfl⟩

theorem perm_of_ruleOk {r : Rule} (h : RuleOk r) : r.1.vars.Perm r.2.vars :=
  (List.perm_ext_iff_of_nodup h.1.1 h.1.2).mpr h.2

theorem compRule_ok {r1 r2 c : Rule} (h1 : RuleOk r1) (h2 : RuleOk r2)
    (hc : compRule r1 r2 = some c) : RuleOk c := by
  unfold compRule at hc
  cases hu : unif (r1.2.rename ev) (r2.1.rename od) with
  | none => rw [hu] at hc; cases hc
  | some θ =>
    rw [hu] at hc; cases hc
    have hd := disj_ev_od h1.1.2 h2.1.1
    have he := unif_eq hd hu
    have hlin := unif_linear hd hu
    have p1 : (Pat.subst θ (r1.1.rename ev)).vars.Perm (Pat.subst θ (r1.2.rename ev)).vars := by
      rw [vars_subst, vars_subst, Pat.vars_rename, Pat.vars_rename]
      exact ((perm_of_ruleOk h1).map ev).flatMap_right _
    have p2 : (Pat.subst θ (r2.1.rename od)).vars.Perm (Pat.subst θ (r2.2.rename od)).vars := by
      rw [vars_subst, vars_subst, Pat.vars_rename, Pat.vars_rename]
      exact ((perm_of_ruleOk h2).map od).flatMap_right _
    rw [he] at p1 hlin
    have p := p1.trans p2
    exact ⟨⟨p1.nodup_iff.mpr hlin, p2.nodup_iff.mp hlin⟩, fun n => p.mem_iff⟩

theorem ruleOk_of_wf {P : Prog} (h : WF P) {r : Rule} (hr : r ∈ P) : RuleOk r :=
  ⟨h.linear r hr, h.sameVars r hr⟩

/-- **Composition is relational composition**, for well-formed `P` and `Q`. -/
theorem den_comp_rel {P Q : Prog} (hP : WF P) (hQ : WF Q) (x z : Tree) :
    Den (P.comp Q) x z ↔ ∃ y, Den P x y ∧ Den Q y z := by
  constructor
  · rintro ⟨c, hc, ρ, hx, hz⟩
    simp only [Prog.comp, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨r1, hr1, r2, hr2, hc⟩ := hc
    obtain ⟨σ, τ, e1, e2, e3⟩ :=
      compRule_sound (ruleOk_of_wf hP hr1) (ruleOk_of_wf hQ hr2) hc ρ
    exact ⟨r1.2.inst σ, ⟨r1, hr1, σ, hx.trans e1, rfl⟩, ⟨r2, hr2, τ, e2, hz.trans e3⟩⟩
  · rintro ⟨y, ⟨r1, hr1, σ, hx, hy⟩, ⟨r2, hr2, τ, hy', hz⟩⟩
    obtain ⟨c, hc, ρ, e1, e2⟩ :=
      compRule_complete (ruleOk_of_wf hP hr1) (ruleOk_of_wf hQ hr2) (hy.symm.trans hy')
    refine ⟨c, ?_, ρ, hx.trans e1.symm, hz.trans e2.symm⟩
    simp only [Prog.comp, List.mem_flatMap, List.mem_filterMap]
    exact ⟨r1, hr1, r2, hr2, hc⟩

theorem pairwise_of_ne {α : Type} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | [], _, _, _, ha, _, _ => by cases ha
  | c :: l, h, a, b, ha, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact h.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hR _ _ (h.1 a ha')
      · exact pairwise_of_ne hR h.2 ha' hb' hne

theorem overlap_symm {p q : Pat} : Pat.Overlap p q → Pat.Overlap q p :=
  fun ⟨σ, τ, h⟩ => ⟨τ, σ, h.symm⟩

/-- **The fragment is closed under composition**: if `P` and `Q` are
well-formed, so is `P.comp Q`. -/
theorem WF.comp {P Q : Prog} (hP : WF P) (hQ : WF Q) : WF (P.comp Q) := by
  have mem : ∀ c ∈ P.comp Q, ∃ r1 ∈ P, ∃ r2 ∈ Q, compRule r1 r2 = some c := by
    intro c hc
    simp only [Prog.comp, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨r1, hr1, r2, hr2, hc⟩ := hc
    exact ⟨r1, hr1, r2, hr2, hc⟩
  have ok : ∀ c ∈ P.comp Q, RuleOk c := by
    intro c hc
    obtain ⟨r1, hr1, r2, hr2, hc⟩ := mem c hc
    exact compRule_ok (ruleOk_of_wf hP hr1) (ruleOk_of_wf hQ hr2) hc
  refine ⟨fun c hc => (ok c hc).1, fun c hc => (ok c hc).2, ?_, ?_⟩
  · simp only [Prog.comp, List.pairwise_flatMap, List.pairwise_filterMap]
    refine ⟨fun r1 hr1 => ?_, ?_⟩
    · -- same first rule, distinct second rules
      refine List.Pairwise.imp_of_mem ?_ hQ.lefts
      intro r2 r2' hr2 hr2' hno c hc c' hc' ⟨ρ, ρ', hov⟩
      obtain ⟨σ, τ, e1, e2, _⟩ := compRule_sound (ruleOk_of_wf hP hr1) (ruleOk_of_wf hQ hr2) hc ρ
      obtain ⟨σ', τ', e1', e2', _⟩ :=
        compRule_sound (ruleOk_of_wf hP hr1) (ruleOk_of_wf hQ hr2') hc' ρ'
      have hag := Pat.inst_agree r1.1 (e1.symm.trans (hov.trans e1'))
      have hy : r1.2.inst σ = r1.2.inst σ' :=
        Pat.inst_congr _ (fun n hn => hag n ((hP.sameVars r1 hr1 n).mpr hn))
      exact hno ⟨τ, τ', e2.symm.trans (hy.trans e2')⟩
    · -- distinct first rules
      refine List.Pairwise.imp_of_mem ?_ hP.lefts
      intro r1 r1' hr1 hr1' hno c hc c' hc' ⟨ρ, ρ', hov⟩
      obtain ⟨b, hb, hbc⟩ := List.mem_filterMap.mp hc
      obtain ⟨b', hb', hbc'⟩ := List.mem_filterMap.mp hc'
      obtain ⟨σ, _, e1, _, _⟩ := compRule_sound (ruleOk_of_wf hP hr1) (ruleOk_of_wf hQ hb) hbc ρ
      obtain ⟨σ', _, e1', _, _⟩ :=
        compRule_sound (ruleOk_of_wf hP hr1') (ruleOk_of_wf hQ hb') hbc' ρ'
      exact hno ⟨σ, σ', e1.symm.trans (hov.trans e1')⟩
  · simp only [Prog.comp, List.pairwise_flatMap, List.pairwise_filterMap]
    refine ⟨fun r1 hr1 => ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ hQ.rights
      intro r2 r2' hr2 hr2' hno c hc c' hc' ⟨ρ, ρ', hov⟩
      obtain ⟨_, τ, _, _, e3⟩ := compRule_sound (ruleOk_of_wf hP hr1) (ruleOk_of_wf hQ hr2) hc ρ
      obtain ⟨_, τ', _, _, e3'⟩ :=
        compRule_sound (ruleOk_of_wf hP hr1) (ruleOk_of_wf hQ hr2') hc' ρ'
      exact hno ⟨τ, τ', e3.symm.trans (hov.trans e3')⟩
    · refine List.Pairwise.imp_of_mem ?_ hP.rights
      intro r1 r1' hr1 hr1' hno c hc c' hc' ⟨ρ, ρ', hov⟩
      obtain ⟨b, hb, hbc⟩ := List.mem_filterMap.mp hc
      obtain ⟨b', hb', hbc'⟩ := List.mem_filterMap.mp hc'
      obtain ⟨σ, τ, _, e2, e3⟩ := compRule_sound (ruleOk_of_wf hP hr1) (ruleOk_of_wf hQ hb) hbc ρ
      obtain ⟨σ', τ', _, e2', e3'⟩ :=
        compRule_sound (ruleOk_of_wf hP hr1') (ruleOk_of_wf hQ hb') hbc' ρ'
      have hz : b.2.inst τ = b'.2.inst τ' := e3.symm.trans (hov.trans e3')
      by_cases hbb : b = b'
      · subst hbb
        have hag := Pat.inst_agree b.2 hz
        have hy : b.1.inst τ = b.1.inst τ' :=
          Pat.inst_congr _ (fun n hn => hag n ((hQ.sameVars b hb n).mp hn))
        exact hno ⟨σ, σ', e2.trans (hy.trans e2'.symm)⟩
      · exact pairwise_of_ne (fun _ _ h => fun h' => h (overlap_symm h')) hQ.rights hb hb' hbb
          ⟨τ, τ', hz⟩

/-- **The meaning of a composite** is the composite of the meanings, for
well-formed programs. -/
theorem den_comp {P Q : Prog} (hP : WF P) (hQ : WF Q) (x : Tree) :
    den (P.comp Q) x = (den P x).bind (den Q) := by
  cases h : den (P.comp Q) x with
  | some z =>
    obtain ⟨y, h1, h2⟩ := (den_comp_rel hP hQ x z).mp ((den_iff (hP.comp hQ) x z).mp h)
    rw [(den_iff hP x y).mpr h1]
    exact ((den_iff hQ y z).mpr h2).symm
  | none =>
    cases h1 : den P x with
    | none => rfl
    | some y =>
      cases h2 : den Q y with
      | none => exact h2.symm
      | some z =>
        have := (den_iff (hP.comp hQ) x z).mpr
          ((den_comp_rel hP hQ x z).mpr ⟨y, (den_iff hP x y).mp h1, (den_iff hQ y z).mp h2⟩)
        rw [h] at this; cases this

/-! ## Codes, and an interpreter written as a first-order program -/

/-- A pattern as a tree. The four forms have four distinct shapes. -/
def codeP : Pat → Tree
  | .var n => .stem (num n)
  | .leaf => .leaf
  | .stem p => .fork .leaf (codeP p)
  | .fork p q => .fork (.stem (codeP p)) (codeP q)

/-- A rule as a tree. -/
def codeR (r : Rule) : Tree := .fork (codeP r.1) (codeP r.2)

/-- A program as a tree: the list of its coded rules. -/
def code : Prog → Tree
  | [] => .leaf
  | r :: P => .fork (codeR r) (code P)

/-- An environment as a tree. -/
def encE : Env → Tree
  | [] => .leaf
  | (n, t) :: rest => .fork (.fork (num n) t) (encE rest)

/-- An optional tree as a tree: `none` is `△`, `some t` is `△ t`. -/
def encO : Option Tree → Tree
  | none => .leaf
  | some t => .stem t

/-- An optional environment as a tree. -/
def encOE : Option Env → Tree
  | none => .leaf
  | some e => .stem (encE e)

/-- Function 0, matching. Argument `fork pat (fork x acc)`. -/
def matchF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 3)
        (.case (.var 1) (.stem (.var 0)) .leaf .leaf)
        (.stem (.fork (.fork (.var 0) (.var 2)) (.var 1)))
        (.case (.var 1)
          (.case (.var 3) .leaf (.call 0 (.fork (.var 1) (.fork (.var 0) (.var 3)))) .leaf)
          (.case (.var 4) .leaf .leaf
            (.case (.call 0 (.fork (.var 2) (.fork (.var 1) (.var 5))))
              .leaf
              (.call 0 (.fork (.var 4) (.fork (.var 1) (.var 0))))
              .leaf))
          .leaf)))

/-- Function 1, lookup. Argument `fork n env`. -/
def lookF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.call 2 (.fork (.var 5) (.var 1)))
          (.call 1 (.fork (.var 5) (.var 2)))
          (.stem (.var 1))
          .leaf)))

/-- Function 2, equality of numerals. Argument `fork n m`. -/
def eqNF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) .leaf .leaf)
      (.case (.var 1) .leaf (.call 2 (.fork (.var 1) (.var 0))) .leaf)
      .leaf)

/-- Function 3, building an instance. Argument `fork env pat`. -/
def buildF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0)
      (.stem .leaf)
      (.call 1 (.fork (.var 0) (.var 2)))
      (.case (.var 1)
        (.case (.call 3 (.fork (.var 3) (.var 0))) .leaf (.stem (.stem (.var 0))) .leaf)
        (.case (.call 3 (.fork (.var 4) (.var 0)))
          .leaf
          (.case (.call 3 (.fork (.var 5) (.var 2))) .leaf (.stem (.fork (.var 1) (.var 0))) .leaf)
          .leaf)
        .leaf))

/-- Function 4, the meaning as an optional result. Argument `fork prog x`. -/
def denF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.call 0 (.fork (.var 1) (.fork (.var 4) .leaf)))
          (.call 4 (.fork (.var 2) (.var 4)))
          (.call 3 (.fork (.var 0) (.var 1)))
          .leaf)))

/-- Function 6, a loop: it has no run. -/
def loopF : FO := .call 6 (.var 0)

/-- Function 5, the interpreter. Argument `fork prog x`. Where no rule
matches it calls the loop. -/
def mainF : FO := .case (.call 4 (.var 0)) (.call 6 (.var 0)) (.var 0) (.call 6 (.var 0))

/-- Function 7, inversion of codes: swap the sides of every coded rule. -/
def invF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf (.fork (.fork (.var 0) (.var 1)) (.call 7 (.var 2))))

/-- Function 8, inversion of interpreter closures: take the closure
`curryAt M c` apart, invert `c`, and put it back together around the same
`M`. -/
def invSemF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf
        (.case (.var 0) .leaf .leaf
          (.case (.var 0) .leaf .leaf
            (.fork (.var 8)
              (.fork (.stem (.fork (.var 3) (.fork (.var 1) (.call 7 (.var 0))))) (.var 5)))))
        .leaf))


/-! ### Composition as part of the same first-order program -/

/-- Function 9, doubling a numeral. -/
def dblF : FO := .case (.var 0) .leaf (.stem (.stem (.call 9 (.var 0)))) .leaf

/-- Function 10, renaming a coded pattern. Argument `fork tag pat`; tag `△`
renames `n` to `2n`, tag `△△` to `2n + 1`. -/
def renF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0)
      .leaf
      (.case (.var 2) (.stem (.call 9 (.var 0))) (.stem (.stem (.call 9 (.var 1)))) .leaf)
      (.case (.var 1)
        (.fork .leaf (.call 10 (.fork (.var 3) (.var 0))))
        (.fork (.stem (.call 10 (.fork (.var 4) (.var 0)))) (.call 10 (.fork (.var 4) (.var 1))))
        .leaf))

/-- Function 11, substitution. Argument `fork subst pat`. -/
def substF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0)
      .leaf
      (.case (.call 1 (.fork (.var 0) (.var 2))) (.stem (.var 0)) (.var 0) .leaf)
      (.case (.var 1)
        (.fork .leaf (.call 11 (.fork (.var 3) (.var 0))))
        (.fork (.stem (.call 11 (.fork (.var 4) (.var 0)))) (.call 11 (.fork (.var 4) (.var 1))))
        .leaf))

/-- Function 12, unification. Argument `fork pat pat`. -/
def unifF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) (.stem (.fork (.fork (.var 0) .leaf) .leaf)) .leaf)
      (.stem (.fork (.fork (.var 0) (.var 1)) .leaf))
      (.case (.var 2)
        .leaf
        (.stem (.fork (.fork (.var 0) (.var 4)) .leaf))
        (.case (.var 3)
          (.case (.var 1) (.call 12 (.fork (.var 2) (.var 0))) .leaf .leaf)
          (.case (.var 2)
            .leaf
            (.case (.call 12 (.fork (.var 1) (.var 0)))
              .leaf
              (.case (.call 12 (.fork (.var 5) (.var 3))) .leaf
                (.stem (.call 13 (.fork (.var 1) (.var 0)))) .leaf)
              .leaf)
            .leaf)
          .leaf)))

/-- Function 13, appending coded lists. -/
def appendF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.var 0) .leaf (.fork (.var 1) (.call 13 (.fork (.var 0) (.var 2)))))

/-- Function 14, the composite of two coded rules. -/
def compRuleF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.call 12 (.fork (.call 10 (.fork .leaf (.var 2))) (.call 10 (.fork (.stem .leaf) (.var 1)))))
          .leaf
          (.stem (.fork (.call 11 (.fork (.var 0) (.call 10 (.fork .leaf (.var 4)))))
            (.call 11 (.fork (.var 0) (.call 10 (.fork (.stem .leaf) (.var 1)))))))
          .leaf)))

/-- Function 15, one coded rule composed with each rule of a coded program. -/
def compAllF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.call 14 (.fork (.var 3) (.var 1)))
        (.call 15 (.fork (.var 3) (.var 0)))
        (.fork (.var 0) (.call 15 (.fork (.var 4) (.var 1))))
        .leaf))

/-- Function 16, composition of coded programs. -/
def compF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.call 13 (.fork (.call 15 (.fork (.var 1) (.var 2))) (.call 16 (.fork (.var 0) (.var 2))))))

/-- Function 17, the code inside an interpreter closure `curryAt M c`. -/
def extractF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf
        (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.var 0)))
        .leaf))

/-- Function 18, composition of interpreter closures: given `fork F G` with
`F = curryAt M c` and `G = curryAt M' c'`, rebuild `F` around the code of the
composite of `c` and `c'`. -/
def compSemF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 1) .leaf
          (.case (.var 0) .leaf .leaf
            (.case (.var 0) .leaf .leaf
              (.fork (.var 8)
                (.fork (.stem (.fork (.var 3) (.fork (.var 1)
                  (.call 16 (.fork (.var 0) (.call 17 (.var 9)))))))
                  (.var 5)))))
          .leaf)))

/-- The first-order program. -/
def prog : List FO := [matchF, lookF, eqNF, buildF, denF, mainF, loopF, invF, invSemF,
  dblF, renF, substF, unifF, appendF, compRuleF, compAllF, compF, extractF, compSemF]

theorem prog_wf : WFP prog := by
  intro f body h
  match f, h with
  | 0, h => cases h; simp [WFE, matchF, prog]
  | 1, h => cases h; simp [WFE, lookF, prog]
  | 2, h => cases h; simp [WFE, eqNF, prog]
  | 3, h => cases h; simp [WFE, buildF, prog]
  | 4, h => cases h; simp [WFE, denF, prog]
  | 5, h => cases h; simp [WFE, mainF, prog]
  | 6, h => cases h; simp [WFE, loopF, prog]
  | 7, h => cases h; simp [WFE, invF, prog]
  | 8, h => cases h; simp [WFE, invSemF, prog]
  | 9, h => cases h; simp [WFE, dblF, prog]
  | 10, h => cases h; simp [WFE, renF, prog]
  | 11, h => cases h; simp [WFE, substF, prog]
  | 12, h => cases h; simp [WFE, unifF, prog]
  | 13, h => cases h; simp [WFE, appendF, prog]
  | 14, h => cases h; simp [WFE, compRuleF, prog]
  | 15, h => cases h; simp [WFE, compAllF, prog]
  | 16, h => cases h; simp [WFE, compF, prog]
  | 17, h => cases h; simp [WFE, extractF, prog]
  | 18, h => cases h; simp [WFE, compSemF, prog]
  | _ + 19, h => simp [prog] at h

/-- One step of a run whose scrutinee is a variable. -/
syntax "rv_step" : tactic
macro_rules
  | `(tactic| rv_step) => `(tactic| first
    | exact Run.var rfl
    | exact Run.leaf
    | refine Run.caseLeaf (Run.var rfl) ?_
    | refine Run.caseStem (Run.var rfl) ?_
    | refine Run.caseFork (Run.var rfl) ?_
    | refine Run.stem ?_
    | refine Run.fork ?_ ?_)

theorem eqN_run {Q : List FO} (hQ : Q[2]? = some eqNF) : ∀ n m : Nat,
    Run Q [.fork (num n) (num m)] eqNF (if n = m then .stem .leaf else .leaf)
  | 0, 0 => by simp only [ite_true]; repeat rv_step
  | 0, m + 1 => by simp only [show (0 = m + 1) = False from by simp, ite_false]; repeat rv_step
  | n + 1, 0 => by simp only [show (n + 1 = 0) = False from by simp, ite_false]; repeat rv_step
  | n + 1, m + 1 => by
    have ih := eqN_run hQ n m
    simp only [Nat.add_right_cancel_iff]
    rv_step; rv_step; rv_step
    exact Run.call (Run.fork (Run.var rfl) (Run.var rfl)) hQ ih

theorem look_run (n : Nat) : ∀ env : Env, Run prog [.fork (num n) (encE env)] lookF (encO (look n env))
  | [] => by repeat rv_step
  | (m, t) :: rest => by
    have hq := eqN_run (Q := prog) rfl n m
    by_cases h : n = m
    · simp only [h, ite_true] at hq
      simp only [look, h, ite_true, encO]
      rv_step; rv_step; rv_step
      refine Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hq) ?_
      repeat rv_step
    · simp only [h, ite_false] at hq
      simp only [look, h, ite_false]
      rv_step; rv_step; rv_step
      refine Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hq) ?_
      exact Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (look_run n rest)

theorem match_run : ∀ (p : Pat) (x : Tree) (acc : Env),
    Run prog [.fork (codeP p) (.fork x (encE acc))] matchF (encOE (mtch p x acc))
  | .var n, x, acc => by repeat rv_step
  | .leaf, x, acc => by
    cases x <;> (simp only [mtch, encOE]; repeat rv_step)
  | .stem p, x, acc => by
    cases x with
    | stem u =>
      rv_step; rv_step; rv_step; rv_step; rv_step
      exact Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) rfl
        (match_run p u acc)
    | leaf => simp only [mtch, encOE]; repeat rv_step
    | fork _ _ => simp only [mtch, encOE]; repeat rv_step
  | .fork p q, x, acc => by
    cases x with
    | fork u v =>
      have ih := match_run p u acc
      rv_step; rv_step; rv_step; rv_step; rv_step
      cases h : mtch p u acc with
      | none =>
        rw [h] at ih
        simp only [mtch, h, encOE]
        exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl)))
          rfl ih) Run.leaf
      | some acc' =>
        rw [h] at ih
        simp only [mtch, h]
        exact Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl)))
          rfl ih)
          (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) (Run.var rfl))) rfl
            (match_run q v acc'))
    | leaf => simp only [mtch, encOE]; repeat rv_step
    | stem _ => simp only [mtch, encOE]; repeat rv_step

theorem build_run (env : Env) : ∀ r : Pat,
    Run prog [.fork (encE env) (codeP r)] buildF (encO (build env r))
  | .var n => by
    rv_step; rv_step
    exact Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (look_run n env)
  | .leaf => by repeat rv_step
  | .stem p => by
    have ih := build_run env p
    rv_step; rv_step; rv_step
    cases h : build env p with
    | none =>
      rw [h] at ih
      simp only [build, h, encO]
      exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl ih) Run.leaf
    | some t =>
      rw [h] at ih
      simp only [build, h, encO]
      exact Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl ih)
        (Run.stem (Run.stem (Run.var rfl)))
  | .fork p q => by
    have ihp := build_run env p
    have ihq := build_run env q
    rv_step; rv_step; rv_step
    cases h : build env p with
    | none =>
      rw [h] at ihp
      simp only [build, h, encO]
      exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl ihp) Run.leaf
    | some t =>
      rw [h] at ihp
      refine Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl ihp) ?_
      cases h' : build env q with
      | none =>
        rw [h'] at ihq
        simp only [build, h, h', encO]
        exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl ihq) Run.leaf
      | some s =>
        rw [h'] at ihq
        simp only [build, h, h', encO]
        exact Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl ihq)
          (Run.stem (Run.fork (Run.var rfl) (Run.var rfl)))

theorem den_run (x : Tree) : ∀ P : Prog, Run prog [.fork (code P) x] denF (encO (den P x))
  | [] => by repeat rv_step
  | (l, r) :: P => by
    have hm := match_run l x []
    rv_step; rv_step; rv_step
    cases h : mtch l x [] with
    | none =>
      rw [h] at hm
      simp only [den, h]
      exact Run.caseLeaf
        (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) Run.leaf)) rfl hm)
        (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (den_run x P))
    | some env =>
      rw [h] at hm
      simp only [den, h]
      exact Run.caseStem
        (Run.call (Run.fork (Run.var rfl) (Run.fork (Run.var rfl) Run.leaf)) rfl hm)
        (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (build_run env r))

theorem loop_no_run {env : List Tree} {e : FO} {r : Tree} (h : Run prog env e r) :
    e ≠ .call 6 (.var 0) := by
  induction h with
  | call _ hP _ _ ihb =>
    intro he
    cases he
    cases hP
    exact ihb rfl
  | _ => intro he; cases he

/-- **The interpreter is exact**, for every program, well-formed or not. -/
theorem main_run_iff (P : Prog) (x y : Tree) :
    Run prog [.fork (code P) x] mainF y ↔ den P x = some y := by
  have hd : Run prog [.fork (code P) x] (.call 4 (.var 0)) (encO (den P x)) :=
    Run.call (Run.var rfl) rfl (den_run x P)
  constructor
  · intro h
    cases h with
    | caseLeaf h1 h2 => exact absurd rfl (loop_no_run h2)
    | caseStem h1 h2 =>
      have e := Run.det h1 hd
      cases h2 with
      | var hv =>
        cases hv
        cases hden : den P x with
        | none => rw [hden] at e; cases e
        | some y' => rw [hden] at e; cases e; rfl
    | caseFork h1 h2 =>
      have e := Run.det h1 hd
      cases hden : den P x with
      | none => rw [hden] at e; cases e
      | some y' => rw [hden] at e; cases e
  · intro h
    rw [h] at hd
    exact Run.caseStem hd (Run.var rfl)

theorem inv_run : ∀ P : Prog, Run prog [code P] invF (code P.inv)
  | [] => by repeat rv_step
  | (l, r) :: P => by
    rv_step; rv_step
    exact Run.fork (Run.fork (Run.var rfl) (Run.var rfl)) (Run.call (Run.var rfl) rfl (inv_run P))

/-- The shape of the closure `curryAt M c`. -/
theorem curryAt_eq (M c : Tree) : curryAt M c =
    .fork (.stem (.fork .leaf M))
      (.fork (.stem (.fork (.stem (.fork .leaf .leaf)) (.fork .leaf c)))
        (.fork (.stem (.stem .leaf)) .leaf)) := rfl

theorem invSem_run (M : Tree) (P : Prog) :
    Run prog [curryAt M (code P)] invSemF (curryAt M (code P.inv)) := by
  rw [curryAt_eq, curryAt_eq]
  rv_step; rv_step; rv_step; rv_step; rv_step
  exact Run.fork (Run.var rfl) (Run.fork (Run.stem (Run.fork (Run.var rfl)
    (Run.fork (Run.var rfl) (Run.call (Run.var rfl) rfl (inv_run P))))) (Run.var rfl))

/-! ## The trees -/

theorem exists_fn {f : Nat} {body : FO} (h : prog[f]? = some body) :
    ∃ C : Tree, ∀ a r, Run prog [a] body r ↔ Eval C a r := by
  obtain ⟨x, hx⟩ := fo_exact prog prog_wf
  obtain ⟨C, _, hC⟩ := hx f body h
  exact ⟨C, hC⟩

/-- The interpreter, as a tree: applied to `fork (code P) x` it computes `P` on `x`. -/
noncomputable def runT : Tree := Classical.choose (exists_fn (f := 5) (body := mainF) rfl)

theorem runT_spec (a r : Tree) : Run prog [a] mainF r ↔ Eval runT a r :=
  Classical.choose_spec (exists_fn (f := 5) (body := mainF) rfl) a r

/-- The inverter on codes, as a tree. -/
noncomputable def invCodeT : Tree := Classical.choose (exists_fn (f := 7) (body := invF) rfl)

theorem invCodeT_spec' (a r : Tree) : Run prog [a] invF r ↔ Eval invCodeT a r :=
  Classical.choose_spec (exists_fn (f := 7) (body := invF) rfl) a r

/-- The inverter on program trees, as a tree. -/
noncomputable def invT : Tree := Classical.choose (exists_fn (f := 8) (body := invSemF) rfl)

theorem invT_spec' (a r : Tree) : Run prog [a] invSemF r ↔ Eval invT a r :=
  Classical.choose_spec (exists_fn (f := 8) (body := invSemF) rfl) a r

/-- **The program tree of `P`**: the interpreter closed over the code of `P`. -/
noncomputable def sem (P : Prog) : Tree := curryAt runT (code P)

/-- **Compilation is exact**, for every program `P` (no well-formedness
needed): `sem P` applied to `x` yields `y` exactly when `den P x = some y`. -/
theorem sem_spec (P : Prog) (x y : Tree) : Eval (sem P) x y ↔ den P x = some y :=
  (curry_beta _ _ _ _).trans ((runT_spec _ _).symm.trans (main_run_iff P x y))

/-- Outside the domain, `sem P x` has no value. -/
theorem sem_undefined (P : Prog) (x : Tree) (h : den P x = none) (y : Tree) :
    ¬ Eval (sem P) x y := by
  rw [sem_spec, h]
  exact fun h' => nomatch h'

/-- The inverter maps the code of every program to the code of its inverse. -/
theorem invCodeT_spec (P : Prog) : Eval invCodeT (code P) (code P.inv) :=
  (invCodeT_spec' _ _).mp (inv_run P)

/-- The inverter maps the program tree of every program to the program tree of
its inverse. -/
theorem invT_spec (P : Prog) : Eval invT (sem P) (sem P.inv) :=
  (invT_spec' _ _).mp (invSem_run runT P)

/-- The fragment: program trees of well-formed programs. -/
def InR (t : Tree) : Prop := ∃ P, WF P ∧ t = sem P

/-- For a well-formed program, the program tree of the inverse computes the
inverse of the program tree. -/
theorem sem_inv {P : Prog} (hP : WF P) (x y : Tree) :
    Eval (sem P) x y ↔ Eval (sem P.inv) y x := by
  rw [sem_spec, sem_spec, den_inv hP]

/-- Program trees of well-formed programs compute injective partial functions. -/
theorem sem_injective {P : Prog} (hP : WF P) {x x' y : Tree}
    (h : Eval (sem P) x y) (h' : Eval (sem P) x' y) : x = x' :=
  den_injective hP ((sem_spec _ _ _).mp h) ((sem_spec _ _ _).mp h')

/-- **Inversion inside the calculus.** For every tree `f` in the fragment,
the tree `invT` applied to `f` has a value `g`; `g` is in the fragment, and
`g` computes the inverse of `f`: `f x = y` exactly when `g y = x`. Since
evaluation is deterministic, `g` is the only value of `invT f`. -/
theorem reflective_inversion (f : Tree) (hf : InR f) :
    ∃ g, Eval invT f g ∧ InR g ∧ ∀ x y, Eval f x y ↔ Eval g y x := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨sem P.inv, invT_spec P, ⟨P.inv, hP.inv, rfl⟩, sem_inv hP⟩

/-- Inverting twice gives back the same tree. -/
theorem invT_invT (P : Prog) : ∃ g, Eval invT (sem P) g ∧ Eval invT g (sem P) := by
  refine ⟨sem P.inv, invT_spec P, ?_⟩
  have := invT_spec P.inv
  rwa [Prog.inv_inv] at this

/-! ## Deciding well-formedness -/

/-- Membership of a number in a list. -/
def memN (n : Nat) : List Nat → Bool
  | [] => false
  | m :: l => if n = m then true else memN n l

theorem memN_iff (n : Nat) : ∀ l : List Nat, memN n l = true ↔ n ∈ l
  | [] => by simp [memN]
  | m :: l => by
    by_cases h : n = m
    · simp [memN, h]
    · simp [memN, h, memN_iff n l]

/-- Does a list have no repetitions? -/
def nodupN : List Nat → Bool
  | [] => true
  | n :: l => if memN n l then false else nodupN l

theorem nodupN_iff : ∀ l : List Nat, nodupN l = true ↔ l.Nodup
  | [] => by simp [nodupN]
  | n :: l => by
    cases h : memN n l with
    | true =>
      have := (memN_iff n l).mp h
      simp [nodupN, h, this]
    | false =>
      have : n ∉ l := fun h' => by rw [(memN_iff n l).mpr h'] at h; cases h
      simp [nodupN, h, this, nodupN_iff l]

/-- Is every element of the first list in the second? -/
def subN : List Nat → List Nat → Bool
  | [], _ => true
  | n :: l, l2 => if memN n l2 then subN l l2 else false

theorem subN_iff (l2 : List Nat) : ∀ l : List Nat, subN l l2 = true ↔ ∀ n ∈ l, n ∈ l2
  | [] => by simp [subN]
  | n :: l => by
    cases h : memN n l2 with
    | true =>
      have := (memN_iff n l2).mp h
      simp [subN, h, this, subN_iff l2 l]
    | false =>
      have : n ∉ l2 := fun h' => by rw [(memN_iff n l2).mpr h'] at h; cases h
      simp [subN, h, this]

/-- The variables of a pattern pushed onto an accumulator (in reverse order). -/
def varsAcc : Pat → List Nat → List Nat
  | .var n, acc => n :: acc
  | .leaf, acc => acc
  | .stem p, acc => varsAcc p acc
  | .fork p q, acc => varsAcc q (varsAcc p acc)

theorem varsAcc_eq : ∀ (p : Pat) (acc : List Nat), varsAcc p acc = p.vars.reverse ++ acc
  | .var n, acc => by simp [varsAcc, Pat.vars]
  | .leaf, acc => by simp [varsAcc, Pat.vars]
  | .stem p, acc => varsAcc_eq p acc
  | .fork p q, acc => by simp [varsAcc, Pat.vars, varsAcc_eq p, varsAcc_eq q]

/-- Structural compatibility of two patterns. -/
def overlapB : Pat → Pat → Bool
  | .var _, _ => true
  | .leaf, .leaf => true
  | .leaf, .var _ => true
  | .leaf, _ => false
  | .stem _, .var _ => true
  | .stem p, .stem q => overlapB p q
  | .stem _, _ => false
  | .fork _ _, .var _ => true
  | .fork p q, .fork p' q' => overlapB p p' && overlapB q q'
  | .fork _ _, _ => false

theorem overlap_of_overlapB : ∀ (p q : Pat), p.Linear → q.Linear → overlapB p q = true →
    Pat.Overlap p q
  | .var n, q, _, _, _ => ⟨fun _ => q.inst (fun _ => .leaf), fun _ => .leaf, rfl⟩
  | .leaf, .var n, _, _, _ => ⟨fun _ => .leaf, fun _ => .leaf, rfl⟩
  | .stem p, .var n, _, _, _ =>
    ⟨fun _ => .leaf, fun _ => (Pat.stem p).inst (fun _ => .leaf), rfl⟩
  | .fork p q, .var n, _, _, _ =>
    ⟨fun _ => .leaf, fun _ => (Pat.fork p q).inst (fun _ => .leaf), rfl⟩
  | .leaf, .leaf, _, _, _ => ⟨fun _ => .leaf, fun _ => .leaf, rfl⟩
  | .stem p, .stem q, hp, hq, h => by
    obtain ⟨σ, τ, e⟩ := overlap_of_overlapB p q hp hq h
    exact ⟨σ, τ, by simp only [Pat.inst, e]⟩
  | .fork p q, .fork p' q', hl, hl', h => by
    have h1 : (p.vars ++ q.vars).Nodup := hl
    have h2 : (p'.vars ++ q'.vars).Nodup := hl'
    simp only [overlapB, Bool.and_eq_true] at h
    obtain ⟨σ1, τ1, e1⟩ := overlap_of_overlapB p p' (List.nodup_append.mp h1).1
      (List.nodup_append.mp h2).1 h.1
    obtain ⟨σ2, τ2, e2⟩ := overlap_of_overlapB q q' (List.nodup_append.mp h1).2.1
      (List.nodup_append.mp h2).2.1 h.2
    let σ : Nat → Tree := fun n => if n ∈ p.vars then σ1 n else σ2 n
    let τ : Nat → Tree := fun n => if n ∈ p'.vars then τ1 n else τ2 n
    refine ⟨σ, τ, ?_⟩
    simp only [Pat.inst]
    rw [Pat.inst_congr p (σ := σ) (τ := σ1) (fun n hn => by simp [σ, hn]),
      Pat.inst_congr q (σ := σ) (τ := σ2) (fun n hn => by
        have : n ∉ p.vars := fun h' => (List.nodup_append.mp h1).2.2 n h' n hn rfl
        simp [σ, this]),
      Pat.inst_congr p' (σ := τ) (τ := τ1) (fun n hn => by simp [τ, hn]),
      Pat.inst_congr q' (σ := τ) (τ := τ2) (fun n hn => by
        have : n ∉ p'.vars := fun h' => (List.nodup_append.mp h2).2.2 n h' n hn rfl
        simp [τ, this]), e1, e2]
  | .leaf, .stem _, _, _, h => by simp [overlapB] at h
  | .leaf, .fork _ _, _, _, h => by simp [overlapB] at h
  | .stem _, .leaf, _, _, h => by simp [overlapB] at h
  | .stem _, .fork _ _, _, _, h => by simp [overlapB] at h
  | .fork _ _, .leaf, _, _, h => by simp [overlapB] at h
  | .fork _ _, .stem _, _, _, h => by simp [overlapB] at h

theorem overlapB_of_overlap : ∀ (p q : Pat), Pat.Overlap p q → overlapB p q = true
  | .var n, q, _ => by simp [overlapB]
  | .leaf, .var n, _ => rfl
  | .stem p, .var n, _ => rfl
  | .fork p q, .var n, _ => rfl
  | .leaf, .leaf, _ => rfl
  | .stem p, .stem q, ⟨σ, τ, e⟩ => by
    simp only [Pat.inst, Tree.stem.injEq] at e
    exact overlapB_of_overlap p q ⟨σ, τ, e⟩
  | .fork p q, .fork p' q', ⟨σ, τ, e⟩ => by
    simp only [Pat.inst, Tree.fork.injEq] at e
    simp only [overlapB, Bool.and_eq_true]
    exact ⟨overlapB_of_overlap p p' ⟨σ, τ, e.1⟩, overlapB_of_overlap q q' ⟨σ, τ, e.2⟩⟩
  | .leaf, .stem _, ⟨_, _, e⟩ => by cases e
  | .leaf, .fork _ _, ⟨_, _, e⟩ => by cases e
  | .stem _, .leaf, ⟨_, _, e⟩ => by cases e
  | .stem _, .fork _ _, ⟨_, _, e⟩ => by cases e
  | .fork _ _, .leaf, ⟨_, _, e⟩ => by cases e
  | .fork _ _, .stem _, ⟨_, _, e⟩ => by cases e

/-- For linear patterns, overlap is decided by structural compatibility. -/
theorem overlapB_iff {p q : Pat} (hp : p.Linear) (hq : q.Linear) :
    overlapB p q = true ↔ Pat.Overlap p q :=
  ⟨overlap_of_overlapB p q hp hq, overlapB_of_overlap p q⟩

theorem nodup_reverse_iff (l : List Nat) : l.reverse.Nodup ↔ l.Nodup := by
  simp only [List.Nodup, List.pairwise_reverse]
  exact ⟨fun h => h.imp (fun h' e => h' e.symm), fun h => h.imp (fun h' e => h' e.symm)⟩

/-- The conditions on one rule. -/
def ruleOkB (r : Rule) : Bool :=
  nodupN (varsAcc r.1 []) && nodupN (varsAcc r.2 []) &&
    subN (varsAcc r.1 []) (varsAcc r.2 []) && subN (varsAcc r.2 []) (varsAcc r.1 [])

theorem ruleOkB_iff (r : Rule) : ruleOkB r = true ↔
    (r.1.Linear ∧ r.2.Linear) ∧ ∀ n, n ∈ r.1.vars ↔ n ∈ r.2.vars := by
  simp only [ruleOkB, Bool.and_eq_true, nodupN_iff, subN_iff, varsAcc_eq, List.append_nil,
    nodup_reverse_iff, List.mem_reverse, Pat.Linear]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2⟩, fun n => ⟨h3 n, h4 n⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨h1, h2⟩, fun n => (h3 n).mp⟩, fun n => (h3 n).mpr⟩

/-- Every rule satisfies the conditions on one rule. -/
def allOkB : Prog → Bool
  | [] => true
  | r :: P => if ruleOkB r then allOkB P else false

theorem allOkB_iff : ∀ P : Prog, allOkB P = true ↔ ∀ r ∈ P, ruleOkB r = true
  | [] => by simp [allOkB]
  | r :: P => by
    cases h : ruleOkB r <;> simp [allOkB, h, allOkB_iff P]

/-- No overlap between one rule and each rule of a list, on either side. -/
def noOvAll (r : Rule) : Prog → Bool
  | [] => true
  | r' :: P => if overlapB r.1 r'.1 then false else if overlapB r.2 r'.2 then false
      else noOvAll r P

theorem noOvAll_iff (r : Rule) : ∀ P : Prog,
    noOvAll r P = true ↔ ∀ r' ∈ P, overlapB r.1 r'.1 = false ∧ overlapB r.2 r'.2 = false
  | [] => by simp [noOvAll]
  | r' :: P => by
    cases h1 : overlapB r.1 r'.1 <;> cases h2 : overlapB r.2 r'.2 <;>
      simp [noOvAll, h1, h2, noOvAll_iff r P]

/-- Pairwise non-overlap of left sides and of right sides. -/
def pairB : Prog → Bool
  | [] => true
  | r :: P => if noOvAll r P then pairB P else false

theorem pairB_iff : ∀ P : Prog, pairB P = true ↔
    P.Pairwise (fun a b => overlapB a.1 b.1 = false ∧ overlapB a.2 b.2 = false)
  | [] => by simp [pairB]
  | r :: P => by
    rw [List.pairwise_cons, ← noOvAll_iff, ← pairB_iff P]
    cases h : noOvAll r P <;> simp [pairB, h]

/-- **The decision procedure for well-formedness.** -/
def wfB (P : Prog) : Bool := allOkB P && pairB P

theorem wfB_iff (P : Prog) : wfB P = true ↔ WF P := by
  simp only [wfB, Bool.and_eq_true, allOkB_iff, ruleOkB_iff, pairB_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have lin : ∀ r ∈ P, r.1.Linear ∧ r.2.Linear := fun r hr => (h1 r hr).1
    refine ⟨lin, fun r hr => (h1 r hr).2, ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ h2
      intro a b ha hb hab hov
      rw [← overlapB_iff (lin a ha).1 (lin b hb).1] at hov
      rw [hov] at hab; cases hab.1
    · refine List.Pairwise.imp_of_mem ?_ h2
      intro a b ha hb hab hov
      rw [← overlapB_iff (lin a ha).2 (lin b hb).2] at hov
      rw [hov] at hab; cases hab.2
  · intro h
    refine ⟨fun r hr => ⟨h.linear r hr, h.sameVars r hr⟩, ?_⟩
    have hb := List.Pairwise.and h.lefts h.rights
    refine List.Pairwise.imp_of_mem ?_ hb
    intro a b ha hb' hab
    refine ⟨?_, ?_⟩
    · cases e : overlapB a.1 b.1
      · rfl
      · exact absurd ((overlapB_iff (h.linear a ha).1 (h.linear b hb').1).mp e) hab.1
    · cases e : overlapB a.2 b.2
      · rfl
      · exact absurd ((overlapB_iff (h.linear a ha).2 (h.linear b hb').2).mp e) hab.2

instance (P : Prog) : Decidable (WF P) := decidable_of_iff _ (wfB_iff P)

/-! ## A recognizer for the fragment, as a tree -/

/-- Booleans as trees: `true` is `△△`, `false` is `△`. -/
def encB : Bool → Tree
  | true => .stem .leaf
  | false => .leaf

/-- A list of numbers as a tree. -/
def encL : List Nat → Tree
  | [] => .leaf
  | n :: l => .fork (num n) (encL l)

/-- Shapes of codes, on arbitrary trees. -/
def isNumB : Tree → Bool
  | .leaf => true
  | .stem t => isNumB t
  | .fork _ _ => false

def isPatB : Tree → Bool
  | .leaf => true
  | .stem n => isNumB n
  | .fork .leaf b => isPatB b
  | .fork (.stem a) b => if isPatB a then isPatB b else false
  | .fork (.fork _ _) _ => false

def isProgB : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork (.fork l r) rest => if isPatB l then (if isPatB r then isProgB rest else false) else false
  | .fork _ _ => false

theorem isNumB_iff : ∀ t : Tree, isNumB t = true ↔ ∃ n, t = num n
  | .leaf => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  | .stem t => by
    rw [isNumB, isNumB_iff t]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
    · rintro ⟨n, h⟩
      cases n with
      | zero => cases h
      | succ n => injection h with h; exact ⟨n, h⟩
  | .fork _ _ => by
    simp only [isNumB, Bool.false_eq_true, false_iff, not_exists]
    intro n h; cases n <;> cases h

theorem isPatB_iff : ∀ t : Tree, isPatB t = true ↔ ∃ p, t = codeP p
  | .leaf => ⟨fun _ => ⟨.leaf, rfl⟩, fun _ => rfl⟩
  | .stem n => by
    rw [isPatB, isNumB_iff]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨.var k, rfl⟩
    · rintro ⟨p, h⟩
      cases p with
      | var k => injection h with h; exact ⟨k, h⟩
      | _ => cases h
  | .fork .leaf b => by
    rw [isPatB, isPatB_iff b]
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨.stem p, rfl⟩
    · rintro ⟨p, h⟩
      cases p with
      | stem p => injection h with _ h; exact ⟨p, h⟩
      | _ => cases h
  | .fork (.stem a) b => by
    have ha := isPatB_iff a
    have hb := isPatB_iff b
    constructor
    · intro h
      simp only [isPatB] at h
      cases e : isPatB a with
      | false => rw [e] at h; cases h
      | true =>
        rw [e] at h
        obtain ⟨p, rfl⟩ := ha.mp e
        obtain ⟨q, rfl⟩ := hb.mp h
        exact ⟨.fork p q, rfl⟩
    · rintro ⟨p, h⟩
      cases p with
      | fork p q =>
        simp only [codeP, Tree.fork.injEq, Tree.stem.injEq] at h
        simp only [isPatB, ha.mpr ⟨p, h.1⟩, hb.mpr ⟨q, h.2⟩, ite_true]
      | _ => cases h
  | .fork (.fork _ _) _ => by
    simp only [isPatB, Bool.false_eq_true, false_iff, not_exists]
    intro p h; cases p <;> cases h

theorem isProgB_iff : ∀ t : Tree, isProgB t = true ↔ ∃ P, t = code P
  | .leaf => ⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩
  | .stem _ => by
    simp only [isProgB, Bool.false_eq_true, false_iff, not_exists]
    intro P h; cases P <;> cases h
  | .fork (.fork l r) rest => by
    constructor
    · intro h
      simp only [isProgB] at h
      cases el : isPatB l with
      | false => rw [el] at h; cases h
      | true =>
        cases er : isPatB r with
        | false => rw [el, er] at h; cases h
        | true =>
          rw [el, er] at h
          obtain ⟨pl, rfl⟩ := (isPatB_iff l).mp el
          obtain ⟨pr, rfl⟩ := (isPatB_iff r).mp er
          obtain ⟨P, rfl⟩ := (isProgB_iff rest).mp h
          exact ⟨(pl, pr) :: P, rfl⟩
    · rintro ⟨P, h⟩
      cases P with
      | nil => cases h
      | cons rl P =>
        simp only [code, codeR, Tree.fork.injEq] at h
        simp only [isProgB, (isPatB_iff l).mpr ⟨_, h.1.1⟩, (isPatB_iff r).mpr ⟨_, h.1.2⟩,
          (isProgB_iff rest).mpr ⟨_, h.2⟩, ite_true]
  | .fork .leaf _ => by
    simp only [isProgB, Bool.false_eq_true, false_iff, not_exists]
    intro P h; cases P with
    | nil => cases h
    | cons rl P => obtain ⟨l, r⟩ := rl; cases l <;> cases h
  | .fork (.stem _) _ => by
    simp only [isProgB, Bool.false_eq_true, false_iff, not_exists]
    intro P h; cases P with
    | nil => cases h
    | cons rl P => obtain ⟨l, r⟩ := rl; cases l <;> cases h

theorem codeP_injective : ∀ p q : Pat, codeP p = codeP q → p = q
  | .var n, .var m, h => by injection h with h; rw [num_injective n m h]
  | .leaf, .leaf, _ => rfl
  | .stem p, .stem q, h => by injection h with _ h; rw [codeP_injective p q h]
  | .fork p q, .fork p' q', h => by
    simp only [codeP, Tree.fork.injEq, Tree.stem.injEq] at h
    rw [codeP_injective p p' h.1, codeP_injective q q' h.2]
  | .var _, .leaf, h | .var _, .stem _, h | .var _, .fork _ _, h => by cases h
  | .leaf, .var _, h | .leaf, .stem _, h | .leaf, .fork _ _, h => by cases h
  | .stem _, .var _, h | .stem _, .leaf, h => by cases h
  | .stem _, .fork _ _, h => by
    simp only [codeP, Tree.fork.injEq] at h; cases h.1
  | .fork _ _, .var _, h | .fork _ _, .leaf, h => by cases h
  | .fork _ _, .stem _, h => by
    simp only [codeP, Tree.fork.injEq] at h; cases h.1

theorem code_injective : ∀ P P' : Prog, code P = code P' → P = P'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (l, r) :: P, (l', r') :: P', h => by
    simp only [code, codeR, Tree.fork.injEq] at h
    rw [codeP_injective l l' h.1.1, codeP_injective r r' h.1.2, code_injective P P' h.2]

theorem curryAt_inj {M M' c c' : Tree} (h : curryAt M c = curryAt M' c') : c = c' := by
  rw [curryAt_eq, curryAt_eq] at h
  simp only [Tree.fork.injEq, Tree.stem.injEq] at h
  exact h.2.1.2.2

/-- Generic equality of trees. Function 14. -/
def eqTF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) .leaf .leaf)
      (.case (.var 1) .leaf (.call 14 (.fork (.var 1) (.var 0))) .leaf)
      (.case (.var 2) .leaf .leaf
        (.case (.call 14 (.fork (.var 3) (.var 1))) .leaf (.call 14 (.fork (.var 3) (.var 1)))
          .leaf)))

/-- Membership in a coded list of numbers. Function 1. -/
def memF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.call 2 (.fork (.var 3) (.var 1))) (.call 1 (.fork (.var 3) (.var 0)))
        (.stem .leaf) .leaf))

/-- The variables of a coded pattern. Function 3. -/
def varsF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.var 0)
      (.fork (.var 0) (.var 1))
      (.case (.var 1)
        (.call 3 (.fork (.var 0) (.var 2)))
        (.call 3 (.fork (.var 1) (.call 3 (.fork (.var 0) (.var 3)))))
        .leaf))

/-- No repetitions. Function 4. -/
def nodupF : FO :=
  .case (.var 0) (.stem .leaf) .leaf
    (.case (.call 1 (.fork (.var 1) (.var 0))) (.call 4 (.var 0)) .leaf .leaf)

/-- Inclusion of coded lists. Function 5. -/
def subF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.stem .leaf) .leaf
      (.case (.call 1 (.fork (.var 1) (.var 2))) .leaf (.call 5 (.fork (.var 1) (.var 3))) .leaf))

/-- Structural compatibility of coded patterns. Function 6. -/
def overlapF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) (.stem .leaf) .leaf)
      (.stem .leaf)
      (.case (.var 2)
        .leaf
        (.stem .leaf)
        (.case (.var 3)
          (.case (.var 1) (.call 6 (.fork (.var 2) (.var 0))) .leaf .leaf)
          (.case (.var 2)
            .leaf
            (.case (.call 6 (.fork (.var 1) (.var 0))) .leaf (.call 6 (.fork (.var 5) (.var 3)))
              .leaf)
            .leaf)
          .leaf)))

/-- The conditions on one coded rule. Function 7. -/
def ruleOkF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.call 4 (.call 3 (.fork (.var 1) .leaf))) .leaf
      (.case (.call 4 (.call 3 (.fork (.var 1) .leaf))) .leaf
        (.case (.call 5 (.fork (.call 3 (.fork (.var 3) .leaf)) (.call 3 (.fork (.var 2) .leaf))))
          .leaf
          (.call 5 (.fork (.call 3 (.fork (.var 3) .leaf)) (.call 3 (.fork (.var 4) .leaf))))
          .leaf)
        .leaf)
      .leaf)

/-- Every coded rule is fine. Function 8. -/
def allOkF : FO :=
  .case (.var 0) (.stem .leaf) .leaf
    (.case (.call 7 (.var 1)) .leaf (.call 8 (.var 1)) .leaf)

/-- One coded rule against a coded list. Function 9. -/
def noOvAllF : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.stem .leaf) .leaf
      (.case (.var 3) .leaf .leaf
        (.case (.var 3) .leaf .leaf
          (.case (.call 6 (.fork (.var 3) (.var 1)))
            (.case (.call 6 (.fork (.var 2) (.var 0))) (.call 9 (.fork (.var 7) (.var 4))) .leaf .leaf)
            .leaf .leaf))))

/-- Pairwise non-overlap on a coded program. Function 10. -/
def pairF : FO :=
  .case (.var 0) (.stem .leaf) .leaf
    (.case (.call 9 (.fork (.var 1) (.var 0))) .leaf (.call 10 (.var 1)) .leaf)

/-- Shapes. Functions 11, 12, 13. -/
def isNumF : FO := .case (.var 0) (.stem .leaf) (.call 11 (.var 0)) .leaf

def isPatF : FO :=
  .case (.var 0) (.stem .leaf) (.call 11 (.var 0))
    (.case (.var 1)
      (.call 12 (.var 0))
      (.case (.call 12 (.var 0)) .leaf (.call 12 (.var 2)) .leaf)
      .leaf)

def isProgF : FO :=
  .case (.var 0) (.stem .leaf) .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.call 12 (.var 1)) .leaf
        (.case (.call 12 (.var 1)) .leaf (.call 13 (.var 4)) .leaf)
        .leaf))

/-- The expression building `curryAt M e`. -/
def curryE (M : Tree) (e : FO) : FO :=
  .fork (.stem (.fork .leaf (quoteFO M)))
    (.fork (.stem (.fork (.stem (.fork .leaf .leaf)) (.fork .leaf e)))
      (.fork (.stem (.stem .leaf)) .leaf))

/-- Function 0, the recognizer: is the argument `curryAt M c` for the code `c`
of a well-formed program? -/
def recF (M : Tree) : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf
        (.case (.var 0) .leaf .leaf
          (.case (.var 0) .leaf .leaf
            (.case (.call 14 (.fork (.var 9) (curryE M (.var 0))))
              .leaf
              (.case (.call 13 (.var 1)) .leaf
                (.case (.call 8 (.var 2)) .leaf (.call 10 (.var 3)) .leaf)
                .leaf)
              .leaf)))
        .leaf))

/-- The recognizer program, for the interpreter tree `M`. -/
def progR (M : Tree) : List FO :=
  [recF M, memF, eqNF, varsF, nodupF, subF, overlapF, ruleOkF, allOkF, noOvAllF, pairF,
    isNumF, isPatF, isProgF, eqTF]

theorem progR_wf (M : Tree) : WFP (progR M) := by
  intro f body h
  match f, h with
  | 0, h => cases h; simp [WFE, recF, curryE, progR, quoteFO_wf]
  | 1, h => cases h; simp [WFE, memF, progR]
  | 2, h => cases h; simp [WFE, eqNF, progR]
  | 3, h => cases h; simp [WFE, varsF, progR]
  | 4, h => cases h; simp [WFE, nodupF, progR]
  | 5, h => cases h; simp [WFE, subF, progR]
  | 6, h => cases h; simp [WFE, overlapF, progR]
  | 7, h => cases h; simp [WFE, ruleOkF, progR]
  | 8, h => cases h; simp [WFE, allOkF, progR]
  | 9, h => cases h; simp [WFE, noOvAllF, progR]
  | 10, h => cases h; simp [WFE, pairF, progR]
  | 11, h => cases h; simp [WFE, isNumF, progR]
  | 12, h => cases h; simp [WFE, isPatF, progR]
  | 13, h => cases h; simp [WFE, isProgF, progR]
  | 14, h => cases h; simp [WFE, eqTF, progR]
  | _ + 15, h => simp [progR] at h

section Recognizer
variable (M : Tree)

theorem caseB_false {Q : List FO} {env : List Tree} {e e0 e1 e2 : FO} {r : Tree}
    (h : Run Q env e (encB false)) (h0 : Run Q env e0 r) : Run Q env (.case e e0 e1 e2) r :=
  Run.caseLeaf h h0

theorem caseB_true {Q : List FO} {env : List Tree} {e e0 e1 e2 : FO} {r : Tree}
    (h : Run Q env e (encB true)) (h1 : Run Q (.leaf :: env) e1 r) :
    Run Q env (.case e e0 e1 e2) r :=
  Run.caseStem h h1

theorem eqT_run : ∀ a b : Tree, Run (progR M) [.fork a b] eqTF (encB (decide (a = b)))
  | .leaf, .leaf => by repeat rv_step
  | .leaf, .stem _ => by repeat rv_step
  | .leaf, .fork _ _ => by repeat rv_step
  | .stem _, .leaf => by repeat rv_step
  | .stem a, .stem b => by
    simp only [Tree.stem.injEq]
    rv_step; rv_step; rv_step
    exact Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (eqT_run a b)
  | .stem _, .fork _ _ => by repeat rv_step
  | .fork _ _, .leaf => by repeat rv_step
  | .fork _ _, .stem _ => by repeat rv_step
  | .fork a1 a2, .fork b1 b2 => by
    have h1 := eqT_run a1 b1
    rv_step; rv_step; rv_step
    by_cases e : a1 = b1
    · simp only [e, decide_true] at h1
      simp only [e, Tree.fork.injEq, true_and]
      exact caseB_true (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h1)
        (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (eqT_run a2 b2))
    · simp only [e, decide_false] at h1
      simp only [Tree.fork.injEq, e, false_and, decide_false]
      exact caseB_false (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h1) Run.leaf

theorem mem_run (n : Nat) : ∀ l : List Nat,
    Run (progR M) [.fork (num n) (encL l)] memF (encB (memN n l))
  | [] => by repeat rv_step
  | m :: l => by
    have hq := eqN_run (Q := progR M) rfl n m
    rv_step; rv_step
    by_cases h : n = m
    · simp only [h, ite_true] at hq
      simp only [memN, h, ite_true]
      exact Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hq)
        (Run.stem Run.leaf)
    · simp only [h, ite_false] at hq
      simp only [memN, h, ite_false]
      exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hq)
        (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (mem_run n l))

theorem vars_run : ∀ (p : Pat) (acc : List Nat),
    Run (progR M) [.fork (codeP p) (encL acc)] varsF (encL (varsAcc p acc))
  | .var n, acc => by repeat rv_step
  | .leaf, acc => by repeat rv_step
  | .stem p, acc => by
    rv_step; rv_step; rv_step
    exact Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (vars_run p acc)
  | .fork p q, acc => by
    rv_step; rv_step; rv_step
    exact Run.call (Run.fork (Run.var rfl)
      (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (vars_run p acc))) rfl
      (vars_run q (varsAcc p acc))

theorem nodup_run : ∀ l : List Nat, Run (progR M) [encL l] nodupF (encB (nodupN l))
  | [] => by repeat rv_step
  | n :: l => by
    have hm := mem_run M n l
    rv_step
    cases h : memN n l with
    | true =>
      rw [h] at hm
      simp only [nodupN, h, ite_true]
      exact caseB_true (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hm) Run.leaf
    | false =>
      rw [h] at hm
      simp only [nodupN, h]
      exact caseB_false (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hm)
        (Run.call (Run.var rfl) rfl (nodup_run l))

theorem sub_run (l2 : List Nat) : ∀ l : List Nat,
    Run (progR M) [.fork (encL l) (encL l2)] subF (encB (subN l l2))
  | [] => by repeat rv_step
  | n :: l => by
    have hm := mem_run M n l2
    rv_step; rv_step
    cases h : memN n l2 with
    | true =>
      rw [h] at hm
      simp only [subN, h, ite_true]
      exact caseB_true (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hm)
        (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (sub_run l2 l))
    | false =>
      rw [h] at hm
      simp only [subN, h]
      exact caseB_false (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hm) Run.leaf

theorem overlap_run : ∀ p q : Pat,
    Run (progR M) [.fork (codeP p) (codeP q)] overlapF (encB (overlapB p q))
  | .var _, .var _ => by repeat rv_step
  | .var _, .leaf => by repeat rv_step
  | .var _, .stem _ => by repeat rv_step
  | .var _, .fork _ _ => by repeat rv_step
  | .leaf, .var _ => by repeat rv_step
  | .leaf, .leaf => by repeat rv_step
  | .leaf, .stem _ => by repeat rv_step
  | .leaf, .fork _ _ => by repeat rv_step
  | .stem _, .var _ => by repeat rv_step
  | .stem _, .leaf => by repeat rv_step
  | .stem p, .stem q => by
    rv_step; rv_step; rv_step; rv_step; rv_step
    exact Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (overlap_run p q)
  | .stem _, .fork _ _ => by repeat rv_step
  | .fork _ _, .var _ => by repeat rv_step
  | .fork _ _, .leaf => by repeat rv_step
  | .fork _ _, .stem _ => by repeat rv_step
  | .fork p q, .fork p' q' => by
    have h1 := overlap_run p p'
    rv_step; rv_step; rv_step; rv_step; rv_step
    cases e : overlapB p p' with
    | true =>
      rw [e] at h1
      simp only [overlapB, e, Bool.true_and]
      exact caseB_true (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h1)
        (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (overlap_run q q'))
    | false =>
      rw [e] at h1
      simp only [overlapB, e, Bool.false_and]
      exact caseB_false (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h1) Run.leaf

theorem ruleOk_run (l r : Pat) : Run (progR M) [codeR (l, r)] ruleOkF (encB (ruleOkB (l, r))) := by
  have v1 := vars_run M l []
  have v2 := vars_run M r []
  have n1 := nodup_run M (varsAcc l [])
  have n2 := nodup_run M (varsAcc r [])
  have s2 := sub_run M (varsAcc r []) (varsAcc l [])
  have s1 := sub_run M (varsAcc l []) (varsAcc r [])
  have cv : ∀ {env : List Tree} {i : Nat} {p : Pat}, env[i]? = some (codeP p) →
      Run (progR M) env (.call 3 (.fork (.var i) .leaf)) (encL (varsAcc p [])) :=
    fun h => Run.call (Run.fork (Run.var h) Run.leaf) rfl (vars_run M _ [])
  simp only [ruleOkB]
  rv_step
  cases h1 : nodupN (varsAcc l []) with
  | false =>
    rw [h1] at n1
    exact caseB_false (Run.call (cv rfl) rfl n1) Run.leaf
  | true =>
    rw [h1] at n1
    refine caseB_true (Run.call (cv rfl) rfl n1) ?_
    cases h2 : nodupN (varsAcc r []) with
    | false =>
      rw [h2] at n2
      exact caseB_false (Run.call (cv rfl) rfl n2) Run.leaf
    | true =>
      rw [h2] at n2
      refine caseB_true (Run.call (cv rfl) rfl n2) ?_
      cases h3 : subN (varsAcc l []) (varsAcc r []) with
      | false =>
        rw [h3] at s2
        exact caseB_false (Run.call (Run.fork (cv rfl) (cv rfl)) rfl s2) Run.leaf
      | true =>
        rw [h3] at s2
        exact caseB_true (Run.call (Run.fork (cv rfl) (cv rfl)) rfl s2)
          (Run.call (Run.fork (cv rfl) (cv rfl)) rfl s1)

theorem allOk_run : ∀ P : Prog, Run (progR M) [code P] allOkF (encB (allOkB P))
  | [] => by repeat rv_step
  | (l, r) :: P => by
    have h := ruleOk_run M l r
    rv_step
    cases e : ruleOkB (l, r) with
    | false =>
      rw [e] at h
      simp only [allOkB, e]
      exact caseB_false (Run.call (Run.var rfl) rfl h) Run.leaf
    | true =>
      rw [e] at h
      simp only [allOkB, e, ite_true]
      exact caseB_true (Run.call (Run.var rfl) rfl h) (Run.call (Run.var rfl) rfl (allOk_run P))

theorem noOvAll_run (l r : Pat) : ∀ P : Prog,
    Run (progR M) [.fork (codeR (l, r)) (code P)] noOvAllF (encB (noOvAll (l, r) P))
  | [] => by repeat rv_step
  | (l', r') :: P => by
    have h1 := overlap_run M l l'
    have h2 := overlap_run M r r'
    rv_step; rv_step; rv_step; rv_step
    cases e1 : overlapB l l' with
    | true =>
      rw [e1] at h1
      simp only [noOvAll, e1, ite_true]
      exact caseB_true (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h1) Run.leaf
    | false =>
      rw [e1] at h1
      refine caseB_false (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h1) ?_
      cases e2 : overlapB r r' with
      | true =>
        rw [e2] at h2
        simp only [noOvAll, e1, e2, ite_true]
        exact caseB_true (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h2) Run.leaf
      | false =>
        rw [e2] at h2
        simp only [noOvAll, e1, e2]
        exact caseB_false (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h2)
          (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (noOvAll_run l r P))

theorem pair_run : ∀ P : Prog, Run (progR M) [code P] pairF (encB (pairB P))
  | [] => by repeat rv_step
  | (l, r) :: P => by
    have h := noOvAll_run M l r P
    rv_step
    cases e : noOvAll (l, r) P with
    | false =>
      rw [e] at h
      simp only [pairB, e]
      exact caseB_false (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h) Run.leaf
    | true =>
      rw [e] at h
      simp only [pairB, e, ite_true]
      exact caseB_true (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h)
        (Run.call (Run.var rfl) rfl (pair_run P))

theorem isNum_run : ∀ t : Tree, Run (progR M) [t] isNumF (encB (isNumB t))
  | .leaf => by repeat rv_step
  | .stem t => by rv_step; exact Run.call (Run.var rfl) rfl (isNum_run t)
  | .fork _ _ => by repeat rv_step

theorem isPat_run : ∀ t : Tree, Run (progR M) [t] isPatF (encB (isPatB t))
  | .leaf => by repeat rv_step
  | .stem n => by rv_step; exact Run.call (Run.var rfl) rfl (isNum_run M n)
  | .fork .leaf b => by
    rv_step; rv_step; exact Run.call (Run.var rfl) rfl (isPat_run b)
  | .fork (.stem a) b => by
    have ha := isPat_run a
    rv_step; rv_step
    cases e : isPatB a with
    | false =>
      rw [e] at ha
      simp only [isPatB, e]
      exact caseB_false (Run.call (Run.var rfl) rfl ha) Run.leaf
    | true =>
      rw [e] at ha
      simp only [isPatB, e, ite_true]
      exact caseB_true (Run.call (Run.var rfl) rfl ha) (Run.call (Run.var rfl) rfl (isPat_run b))
  | .fork (.fork _ _) _ => by repeat rv_step

theorem isProg_run : ∀ t : Tree, Run (progR M) [t] isProgF (encB (isProgB t))
  | .leaf => by repeat rv_step
  | .stem _ => by repeat rv_step
  | .fork .leaf _ => by repeat rv_step
  | .fork (.stem _) _ => by repeat rv_step
  | .fork (.fork l r) rest => by
    have hl := isPat_run M l
    have hr := isPat_run M r
    rv_step; rv_step
    cases el : isPatB l with
    | false =>
      rw [el] at hl
      simp only [isProgB, el]
      exact caseB_false (Run.call (Run.var rfl) rfl hl) Run.leaf
    | true =>
      rw [el] at hl
      refine caseB_true (Run.call (Run.var rfl) rfl hl) ?_
      cases er : isPatB r with
      | false =>
        rw [er] at hr
        simp only [isProgB, el, er, ite_true]
        exact caseB_false (Run.call (Run.var rfl) rfl hr) Run.leaf
      | true =>
        rw [er] at hr
        simp only [isProgB, el, er, ite_true]
        exact caseB_true (Run.call (Run.var rfl) rfl hr) (Run.call (Run.var rfl) rfl (isProg_run rest))

theorem curryE_run {Q : List FO} {env : List Tree} {e : FO} {c : Tree} (h : Run Q env e c) :
    Run Q env (curryE M e) (curryAt M c) := by
  rw [curryAt_eq]
  exact Run.fork (Run.stem (Run.fork Run.leaf (quoteFO_run _ _ M)))
    (Run.fork (Run.stem (Run.fork (Run.stem (Run.fork Run.leaf Run.leaf)) (Run.fork Run.leaf h)))
      (Run.fork (Run.stem (Run.stem Run.leaf)) Run.leaf))

/-- The recognizer program decides membership of the fragment around `M`. -/
theorem rec_run (t : Tree) : ∃ b, Run (progR M) [t] (recF M) (encB b) ∧
    (b = true ↔ ∃ P, WF P ∧ t = curryAt M (code P)) := by
  have bad : ∀ t, (∀ P, t ≠ curryAt M (code P)) → Run (progR M) [t] (recF M) .leaf →
      ∃ b, Run (progR M) [t] (recF M) (encB b) ∧ (b = true ↔ ∃ P, WF P ∧ t = curryAt M (code P)) :=
    fun t hne hr => ⟨false, hr, by
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      exact fun P _ h => hne P h⟩
  have cP : ∀ {A D1 D21 c B2 : Tree} {P : Prog},
      Tree.fork A (.fork (.stem (.fork D1 (.fork D21 c))) B2) = curryAt M (code P) → c = code P := by
    intro A D1 D21 c B2 P h
    rw [curryAt_eq] at h
    simp only [Tree.fork.injEq, Tree.stem.injEq] at h
    exact h.2.1.2.2
  rcases t with _ | _ | ⟨A, _ | _ | ⟨_ | D | _, B2⟩⟩
  all_goals try (refine bad _ (fun P h => ?_) ?_
                 · rw [curryAt_eq] at h; cases h
                 · repeat rv_step)
  rcases D with _ | _ | ⟨D1, _ | _ | ⟨D21, c⟩⟩
  all_goals try (refine bad _ (fun P h => ?_) ?_
                 · rw [curryAt_eq] at h; cases h
                 · repeat rv_step)
  -- the main shape
  have he := eqT_run M (Tree.fork A (.fork (.stem (.fork D1 (.fork D21 c))) B2)) (curryAt M c)
  by_cases ht : Tree.fork A (.fork (.stem (.fork D1 (.fork D21 c))) B2) = curryAt M c
  · rw [decide_eq_true ht] at he
    have hc1 : Run (progR M) [c, D21, .fork D21 c, D1, .fork D1 (.fork D21 c),
        B2, .stem (.fork D1 (.fork D21 c)), .fork (.stem (.fork D1 (.fork D21 c))) B2, A,
        .fork A (.fork (.stem (.fork D1 (.fork D21 c))) B2)]
        (.call 14 (.fork (.var 9) (curryE M (.var 0)))) (encB true) :=
      Run.call (Run.fork (Run.var rfl) (curryE_run M (Run.var rfl))) rfl he
    have hp := isProg_run M c
    cases ep : isProgB c with
    | false =>
      rw [ep] at hp
      refine ⟨false, ?_, ?_⟩
      · rv_step; rv_step; rv_step; rv_step; rv_step
        exact caseB_true hc1 (caseB_false (Run.call (Run.var rfl) rfl hp) Run.leaf)
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro P _ h
      rw [cP h, (isProgB_iff _).mpr ⟨P, rfl⟩] at ep
      cases ep
    | true =>
      rw [ep] at hp
      obtain ⟨P, rfl⟩ := (isProgB_iff c).mp ep
      have ha := allOk_run M P
      have hq := pair_run M P
      have same : ∀ P', Tree.fork A (.fork (.stem (.fork D1 (.fork D21 (code P)))) B2)
          = curryAt M (code P') → P' = P := fun P' h => (code_injective _ _ (cP h)).symm
      cases ea : allOkB P with
      | false =>
        rw [ea] at ha
        refine ⟨false, ?_, ?_⟩
        · rv_step; rv_step; rv_step; rv_step; rv_step
          exact caseB_true hc1 (caseB_true (Run.call (Run.var rfl) rfl hp)
            (caseB_false (Run.call (Run.var rfl) rfl ha) Run.leaf))
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro P' hw h
        rw [same P' h] at hw
        have := (wfB_iff P).mpr hw
        simp [wfB, ea] at this
      | true =>
        rw [ea] at ha
        refine ⟨pairB P, ?_, ?_⟩
        · rv_step; rv_step; rv_step; rv_step; rv_step
          exact caseB_true hc1 (caseB_true (Run.call (Run.var rfl) rfl hp)
            (caseB_true (Run.call (Run.var rfl) rfl ha) (Run.call (Run.var rfl) rfl hq)))
        constructor
        · intro hpb
          exact ⟨P, (wfB_iff P).mp (by simp [wfB, ea, hpb]), ht⟩
        · rintro ⟨P', hw, h⟩
          rw [same P' h] at hw
          have := (wfB_iff P).mpr hw
          simpa [wfB, ea] using this
  · rw [decide_eq_false ht] at he
    refine ⟨false, ?_, ?_⟩
    · rv_step; rv_step; rv_step; rv_step; rv_step
      exact caseB_false (Run.call (Run.fork (Run.var rfl) (curryE_run M (Run.var rfl))) rfl he)
        Run.leaf
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro P _ h
    have e := cP h
    subst e
    exact ht h

end Recognizer

theorem exists_recT (M : Tree) : ∃ C : Tree, ∀ a r, Run (progR M) [a] (recF M) r ↔ Eval C a r := by
  obtain ⟨x, hx⟩ := fo_exact (progR M) (progR_wf M)
  obtain ⟨C, _, hC⟩ := hx 0 (recF M) rfl
  exact ⟨C, hC⟩

/-- The recognizer of the fragment, as a tree. -/
noncomputable def recT : Tree := Classical.choose (exists_recT runT)

/-- **The fragment is recognized by a tree.** On every tree `t`, `recT t`
evaluates to `△△` (true) or `△` (false), and it is true exactly when `t` is
in the fragment. -/
theorem recT_spec (t : Tree) : ∃ b, Eval recT t (encB b) ∧ (b = true ↔ InR t) := by
  obtain ⟨b, hr, hb⟩ := rec_run runT t
  exact ⟨b, (Classical.choose_spec (exists_recT runT) t _).mp hr, hb⟩

theorem recT_true (t : Tree) : Eval recT t (.stem .leaf) ↔ InR t := by
  obtain ⟨b, hr, hb⟩ := recT_spec t
  constructor
  · intro h
    have e := hr.det h
    cases b with
    | true => exact hb.mp rfl
    | false => cases e
  · intro h
    have := hb.mpr h
    subst this
    exact hr

theorem recT_false (t : Tree) : Eval recT t .leaf ↔ ¬ InR t := by
  obtain ⟨b, hr, hb⟩ := recT_spec t
  constructor
  · intro h hin
    have e := hr.det h
    cases b with
    | true => cases e
    | false => exact absurd (hb.mpr hin) (by simp)
  · intro h
    cases b with
    | true => exact absurd (hb.mp rfl) h
    | false => exact hr

/-- **The fragment is not closed under behavioural equivalence.** Some tree
behaves exactly like a member of the fragment without being one. This is
Rice's theorem (`Tree.rice`) applied to the recognizer `recT`. -/
theorem InR_not_behavioural : ¬ ∀ t s, BehEq t s → (InR t ↔ InR s) := by
  intro hb
  have htot : ∀ t, Eval recT t tt ∨ Eval recT t ff := by
    intro t
    obtain ⟨b, hr, _⟩ := recT_spec t
    cases b
    · exact .inr hr
    · exact .inl hr
  have hext : ∀ t s, BehEq t s → (Eval recT t tt ↔ Eval recT s tt) := by
    intro t s h
    rw [show tt = Tree.stem .leaf from rfl, recT_true, recT_true]
    exact hb t s h
  rcases rice recT htot hext with h | h
  · have := (recT_true .leaf).mp (h .leaf)
    obtain ⟨P, _, e⟩ := this
    rw [sem, curryAt_eq] at e
    cases e
  · have hin : InR (sem []) := ⟨[], (wfB_iff _).mp rfl, rfl⟩
    exact (recT_false _).mp (h _) hin

/-- Program trees determine their programs. -/
theorem sem_injective_prog {P P' : Prog} (h : sem P = sem P') : P = P' :=
  code_injective _ _ (curryAt_inj h)

/-- **Summary.** The fragment is decided by the tree `recT`, and the tree `invT`
maps it into itself, sending each member to a tree that computes its inverse. -/
theorem fragment_summary :
    (∀ t, (Eval recT t (.stem .leaf) ↔ InR t) ∧ (Eval recT t .leaf ↔ ¬ InR t)) ∧
    (∀ f, InR f → ∃ g, Eval invT f g ∧ InR g ∧ ∀ x y, Eval f x y ↔ Eval g y x) :=
  ⟨fun t => ⟨recT_true t, recT_false t⟩, reflective_inversion⟩

/-! ## Composition inside the calculus -/

/-- A substitution as a tree. -/
def encPE (θ : PEnv) : Tree := encE (θ.map fun mp => (mp.1, codeP mp.2))

def encOPE : Option PEnv → Tree
  | none => .leaf
  | some θ => .stem (encPE θ)

def encOR : Option Rule → Tree
  | none => .leaf
  | some r => .stem (codeR r)

theorem code_eq : ∀ P : Prog, code P = encEnv (P.map codeR)
  | [] => rfl
  | r :: P => by simp only [code, List.map_cons, encEnv, code_eq P]

theorem encE_eq : ∀ env : Env, encE env = encEnv (env.map fun nt => .fork (num nt.1) nt.2)
  | [] => rfl
  | (n, t) :: env => by simp only [encE, List.map_cons, encEnv, encE_eq env]

theorem look_map (n : Nat) : ∀ θ : PEnv,
    look n (θ.map fun mp => (mp.1, codeP mp.2)) = (lookP n θ).map codeP
  | [] => rfl
  | (m, p) :: θ => by
    by_cases h : n = m
    · simp [look, lookP, h]
    · simp only [List.map_cons, look, lookP, h, ite_false]; exact look_map n θ

theorem dbl_run : ∀ n : Nat, Run prog [num n] dblF (num (2 * n))
  | 0 => by repeat rv_step
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    rv_step
    exact Run.stem (Run.stem (Run.call (Run.var rfl) rfl (dbl_run n)))

theorem ren_run_ev : ∀ p : Pat, Run prog [.fork .leaf (codeP p)] renF (codeP (p.rename ev))
  | .var n => by
    rv_step; rv_step; rv_step
    exact Run.stem (Run.call (Run.var rfl) rfl (dbl_run n))
  | .leaf => by repeat rv_step
  | .stem p => by
    rv_step; rv_step; rv_step
    exact Run.fork Run.leaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (ren_run_ev p))
  | .fork p q => by
    rv_step; rv_step; rv_step
    exact Run.fork (Run.stem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (ren_run_ev p)))
      (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (ren_run_ev q))

theorem ren_run_od : ∀ p : Pat,
    Run prog [.fork (.stem .leaf) (codeP p)] renF (codeP (p.rename od))
  | .var n => by
    rv_step; rv_step; rv_step
    exact Run.stem (Run.stem (Run.call (Run.var rfl) rfl (dbl_run n)))
  | .leaf => by repeat rv_step
  | .stem p => by
    rv_step; rv_step; rv_step
    exact Run.fork Run.leaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (ren_run_od p))
  | .fork p q => by
    rv_step; rv_step; rv_step
    exact Run.fork (Run.stem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (ren_run_od p)))
      (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (ren_run_od q))

theorem subst_run (θ : PEnv) : ∀ p : Pat,
    Run prog [.fork (encPE θ) (codeP p)] substF (codeP (Pat.subst θ p))
  | .var n => by
    have hl := look_run n (θ.map fun mp => (mp.1, codeP mp.2))
    rw [look_map] at hl
    rv_step; rv_step
    cases e : lookP n θ with
    | none =>
      rw [e] at hl
      rw [subst_var_none e]
      exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hl)
        (Run.stem (Run.var rfl))
    | some q =>
      rw [e] at hl
      rw [subst_var_some e]
      exact Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hl) (Run.var rfl)
  | .leaf => by repeat rv_step
  | .stem p => by
    rv_step; rv_step; rv_step
    exact Run.fork Run.leaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (subst_run θ p))
  | .fork p q => by
    rv_step; rv_step; rv_step
    exact Run.fork (Run.stem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (subst_run θ p)))
      (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (subst_run θ q))

theorem append_run (l2 : List Tree) : ∀ l1 : List Tree,
    Run prog [.fork (encEnv l1) (encEnv l2)] appendF (encEnv (l1 ++ l2))
  | [] => by repeat rv_step
  | v :: l1 => by
    rv_step; rv_step
    exact Run.fork (Run.var rfl) (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (append_run l2 l1))

theorem encPE_append (s1 s2 : PEnv) :
    encPE (s1 ++ s2) = encEnv ((s1.map fun mp => (mp.1, codeP mp.2)).map
      (fun nt => Tree.fork (num nt.1) nt.2) ++
      (s2.map fun mp => (mp.1, codeP mp.2)).map (fun nt => Tree.fork (num nt.1) nt.2)) := by
  simp only [encPE, encE_eq, List.map_append]

theorem unif_run : ∀ a b : Pat, Run prog [.fork (codeP a) (codeP b)] unifF (encOPE (unif a b))
  | .var n, b => by repeat rv_step
  | .leaf, .var m => by repeat rv_step
  | .stem a, .var m => by repeat rv_step
  | .fork a a', .var m => by repeat rv_step
  | .leaf, .leaf => by repeat rv_step
  | .leaf, .stem _ => by repeat rv_step
  | .leaf, .fork _ _ => by repeat rv_step
  | .stem _, .leaf => by repeat rv_step
  | .stem a, .stem b => by
    rv_step; rv_step; rv_step; rv_step; rv_step
    exact Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (unif_run a b)
  | .stem _, .fork _ _ => by repeat rv_step
  | .fork _ _, .leaf => by repeat rv_step
  | .fork _ _, .stem _ => by repeat rv_step
  | .fork a a', .fork b b' => by
    have h1 := unif_run a b
    have h2 := unif_run a' b'
    rv_step; rv_step; rv_step; rv_step; rv_step
    cases e1 : unif a b with
    | none =>
      rw [e1] at h1
      simp only [unif, e1, encOPE]
      exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h1) Run.leaf
    | some s1 =>
      rw [e1] at h1
      refine Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h1) ?_
      cases e2 : unif a' b' with
      | none =>
        rw [e2] at h2
        simp only [unif, e1, e2, encOPE]
        exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h2) Run.leaf
      | some s2 =>
        rw [e2] at h2
        simp only [unif, e1, e2, encOPE]
        refine Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h2) ?_
        refine Run.stem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl ?_)
        rw [encPE_append]
        have := append_run ((s2.map fun mp => (mp.1, codeP mp.2)).map
          (fun nt => Tree.fork (num nt.1) nt.2))
          ((s1.map fun mp => (mp.1, codeP mp.2)).map (fun nt => Tree.fork (num nt.1) nt.2))
        simpa only [encPE, encE_eq] using this

theorem compRule_run (r1 r2 : Rule) :
    Run prog [.fork (codeR r1) (codeR r2)] compRuleF (encOR (compRule r1 r2)) := by
  obtain ⟨l1, q1⟩ := r1
  obtain ⟨l2, q2⟩ := r2
  have hu := unif_run (q1.rename ev) (l2.rename od)
  have cr : ∀ {env : List Tree} {i : Nat} {p : Pat}, env[i]? = some (codeP p) →
      Run prog env (.call 10 (.fork .leaf (.var i))) (codeP (p.rename ev)) :=
    fun h => Run.call (Run.fork Run.leaf (Run.var h)) rfl (ren_run_ev _)
  have cr' : ∀ {env : List Tree} {i : Nat} {p : Pat}, env[i]? = some (codeP p) →
      Run prog env (.call 10 (.fork (.stem .leaf) (.var i))) (codeP (p.rename od)) :=
    fun h => Run.call (Run.fork (Run.stem Run.leaf) (Run.var h)) rfl (ren_run_od _)
  rv_step; rv_step; rv_step
  unfold compRule
  cases e : unif (q1.rename ev) (l2.rename od) with
  | none =>
    rw [e] at hu
    exact Run.caseLeaf (Run.call (Run.fork (cr rfl) (cr' rfl)) rfl hu) Run.leaf
  | some θ =>
    rw [e] at hu
    exact Run.caseStem (Run.call (Run.fork (cr rfl) (cr' rfl)) rfl hu)
      (Run.stem (Run.fork
        (Run.call (Run.fork (Run.var rfl) (cr rfl)) rfl (subst_run θ _))
        (Run.call (Run.fork (Run.var rfl) (cr' rfl)) rfl (subst_run θ _))))

theorem compAll_run (r1 : Rule) : ∀ Q : Prog,
    Run prog [.fork (codeR r1) (code Q)] compAllF (code (Q.filterMap (compRule r1)))
  | [] => by repeat rv_step
  | r2 :: Q => by
    have hc := compRule_run r1 r2
    rv_step; rv_step
    rw [List.filterMap_cons]
    cases e : compRule r1 r2 with
    | none =>
      rw [e] at hc
      exact Run.caseLeaf (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hc)
        (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (compAll_run r1 Q))
    | some c =>
      rw [e] at hc
      exact Run.caseStem (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl hc)
        (Run.fork (Run.var rfl) (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl (compAll_run r1 Q)))

theorem comp_run (Q : Prog) : ∀ P : Prog,
    Run prog [.fork (code P) (code Q)] compF (code (P.comp Q))
  | [] => by repeat rv_step
  | r1 :: P => by
    rv_step; rv_step
    have h1 := compAll_run r1 Q
    have h2 := comp_run Q P
    have ha := append_run ((Prog.comp P Q).map codeR) ((Q.filterMap (compRule r1)).map codeR)
    rw [← List.map_append, ← code_eq, ← code_eq, ← code_eq] at ha
    have e : Prog.comp (r1 :: P) Q = Q.filterMap (compRule r1) ++ Prog.comp P Q := by
      simp [Prog.comp, List.flatMap_cons]
    rw [e]
    exact Run.call (Run.fork (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h1)
      (Run.call (Run.fork (Run.var rfl) (Run.var rfl)) rfl h2)) rfl ha

theorem extract_run (M c : Tree) : Run prog [curryAt M c] extractF c := by
  rw [curryAt_eq]; repeat rv_step

theorem compSem_run (M M' : Tree) (P Q : Prog) :
    Run prog [.fork (curryAt M (code P)) (curryAt M' (code Q))] compSemF
      (curryAt M (code (P.comp Q))) := by
  rw [curryAt_eq M (code (P.comp Q))]
  have hx := extract_run M' (code Q)
  rw [curryAt_eq M (code P)]
  rw [curryAt_eq] at hx
  rv_step; rv_step; rv_step; rv_step; rv_step; rv_step
  exact Run.fork (Run.var rfl) (Run.fork (Run.stem (Run.fork (Run.var rfl) (Run.fork (Run.var rfl)
    (Run.call (Run.fork (Run.var rfl) (Run.call (Run.var rfl) rfl hx)) rfl (comp_run Q P)))))
    (Run.var rfl))

/-- Composition of program trees, as a tree. Its argument is the pair
`fork f g`. -/
noncomputable def compT : Tree := Classical.choose (exists_fn (f := 18) (body := compSemF) rfl)

theorem compT_spec (P Q : Prog) : Eval compT (.fork (sem P) (sem Q)) (sem (P.comp Q)) :=
  (Classical.choose_spec (exists_fn (f := 18) (body := compSemF) rfl) _ _).mp
    (compSem_run runT runT P Q)

/-- **Composition inside the calculus.** For trees `f` and `g` in the
fragment, `compT (fork f g)` has a value `h` in the fragment, and `h` computes
`f` followed by `g`. -/
theorem reflective_composition (f g : Tree) (hf : InR f) (hg : InR g) :
    ∃ h, Eval compT (.fork f g) h ∧ InR h ∧ ∀ x z, Eval h x z ↔ ∃ y, Eval f x y ∧ Eval g y z := by
  obtain ⟨P, hP, rfl⟩ := hf
  obtain ⟨Q, hQ, rfl⟩ := hg
  refine ⟨sem (P.comp Q), compT_spec P Q, ⟨_, hP.comp hQ, rfl⟩, fun x z => ?_⟩
  simp only [sem_spec, den_iff (hP.comp hQ), den_iff hP, den_iff hQ, den_comp_rel hP hQ]

/-! ### An example: the fragment is not empty -/

/-- `△ ↦ △△`, `△x ↦ △(△x)`: an injection defined on leaves and stems. -/
def exProg : Prog := [(.leaf, .stem .leaf), (.stem (.var 0), .stem (.stem (.var 0)))]

theorem exProg_wf : WF exProg := (wfB_iff _).mp rfl

example : InR (sem exProg) := ⟨exProg, exProg_wf, rfl⟩
example : Eval (sem exProg) .leaf (.stem .leaf) := (sem_spec _ _ _).mpr rfl
example : Eval (sem exProg) (.stem .leaf) (.stem (.stem .leaf)) := (sem_spec _ _ _).mpr rfl
example : Eval (sem exProg.inv) (.stem (.stem .leaf)) (.stem .leaf) := (sem_spec _ _ _).mpr rfl
example (y : Tree) : ¬ Eval (sem exProg) (.fork .leaf .leaf) y := sem_undefined _ _ rfl y
example (y : Tree) : ¬ Eval (sem exProg.inv) (.fork .leaf .leaf) y := sem_undefined _ _ rfl y
example : Eval recT (sem exProg) (.stem .leaf) := (recT_true _).mpr ⟨exProg, exProg_wf, rfl⟩

/-- Composition, computed: `exProg` twice adds two stems, and the composite
is well-formed. -/
example : WF (exProg.comp exProg) := (wfB_iff _).mp rfl
example : den (exProg.comp exProg) .leaf = some (.stem (.stem .leaf)) := rfl
example : (exProg.comp exProg).length = 2 := rfl
example : Eval compT (.fork (sem exProg) (sem exProg)) (sem (exProg.comp exProg)) :=
  compT_spec _ _

/-- Swapping the two halves of a fork. -/
def swapProg : Prog := [(.fork (.var 0) (.var 1), .fork (.var 1) (.var 0))]

example : WF swapProg := (wfB_iff _).mp rfl
example : Eval (sem swapProg) (.fork .leaf (.stem .leaf)) (.fork (.stem .leaf) .leaf) :=
  (sem_spec _ _ _).mpr rfl

/-- The check is not vacuous: erasing a variable, a repeated variable, and
overlapping left sides are each rejected. -/
example : ¬ WF [(.fork (.var 0) (.var 1), .var 0)] := fun h => by
  have := (wfB_iff _).mpr h; revert this; decide
example : ¬ WF [(.fork (.var 0) (.var 0), .var 0)] := fun h => by
  have := (wfB_iff _).mpr h; revert this; decide
example : ¬ WF [(.leaf, .leaf), (.var 0, .stem (.var 0))] := fun h => by
  have := (wfB_iff _).mpr h; revert this; decide

/-- A tree outside the fragment, rejected by the recognizer: the program
tree of a program whose left sides overlap. -/
example : Eval recT (sem [(.leaf, .leaf), (.var 0, .stem (.var 0))]) .leaf := by
  rw [recT_false]
  rintro ⟨P, hP, h⟩
  rw [← sem_injective_prog h] at hP
  have := (wfB_iff _).mpr hP
  revert this; decide

end RevInv
end TreeCalculus

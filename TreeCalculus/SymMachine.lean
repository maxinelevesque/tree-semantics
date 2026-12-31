/-
# The symbolic machine: disp's machine over partly-known values

disp's walker represents an unknown by an ordinary tree, a stand-in, and is
unsound wherever an operation can see the stand-in's encoding (`WalkModel`).
The symbolic machine disp's plan proposes for its confirmer (suggested here as
a replacement for the walker) puts the unknowns outside the tree encoding, in the confirmer's partly-known values (`Val`), and runs them on
the paused machine of `lib/machine.disp` (`DispMachine`) with a fourth terminal
state, `Need` (STREAM_TYPES_PLAN, Part 3). This module builds that machine and
proves its run lemma in the shape the plan proposes, with "instantiate the
symbols" as the relation between states, rule by rule and then along the
trace: a conditional, cost-preserving simulation (each symbolic step is matched
by the instance's steps, given answers for the calls it makes), which is exact
lockstep for a live step that counts one dispatch, makes no call and is not
the identity pass (`smStep_lockstep`), and lockstep up to free settling for
every such step (`smStep_lockstep_settle`). It is not proved in
the reverse direction. Known operands dispatch by the tree rules,
half-known ones by their shape. A symbol where a shape is read is needed if
its code has a split table and stuck otherwise, except that a function symbol
at the K-discard test is needed too (the K split, below). A function symbol or
a neutral in function position is called. No rule ever reads what a symbol is
filled with, so the run lemma holds for every filling, typed or not. Types
matter only at a split, where the alternatives have to cover the code.

Calls follow disp's two shortcuts. At the first branch of an S step (the `kc`
test) and at the second (the C fast-path), a callable value is called and
charged `kc` of its cost (`sb`): there the concrete count, but not the answer,
depends on whether the filling is written `△ △ u`. The K-discard is disp's,
not the confirmer's strict S: `lib/machine.disp` keeps the eager backends'
discard, so when the discard test meets a value that is a symbol, or has one
as its head child (`△ h w`), the symbol is needed and split (`SealingK`), and a
neutral there is stuck. The delivery after a dispatch is left pending (`ret`),
and its instance is the concrete delivery. So a `Need` met while delivering is
reported before the next dispatch is counted.

Two rules let function hypotheses through disp's compiled code. disp compiles
`{x} => x` to the triage `△ (△ △ △) △`, which on every tree takes one dispatch
and then only rebuilds its argument (`MReach.ident`). **The identity rule**
passes a value without a shape (a symbol of any code, a neutral) through that
triage at count one, unseen, as the confirmer's `sapply_s` shortcut does; it is
the triage rule, so it needs no split. **The K-discard call**: when the discard
test meets a callable value `v` and the S step's second branch is written
`△ △ u` (as in `S I (K t)`, disp's `{f} => f t`), `v` is called on `u` and
charged `kc`: a filling written `△ △ w` is discarded to `w`, which is its
answer on `u`, at no cost, and any other filling is run on `u` by the C
fast-path. Neutrals left in a state are calls the run made (`smRun_cover`), so
disp's answers on them are known whenever the run's instance finishes; this is
what lets a check accept a call answer (the arrow rule, `SymSearch`).

**The K split** handles a function symbol at the K-discard test whose second
branch is not written `△ △ u`, as in disp's `{f} => f (f t)`, which is
`S I (S I (K t))`. There the concrete count depends on the filling through a
whole sub-run of the second branch, not one call's `kc`, so the symbol is
needed and the search splits it (`Code.alts`) into `△ △ w`, with `w` a symbol
of the codomain (a member written so is a constant function into the codomain),
and `nk f`: the function `f`, known not to be written `△ △ w`. The value
`nk f` has no shape and is called like a function symbol, and every K test on
it says no (`kProbe_nk`). Its instance is `kfree` of `f`'s, which is `f`'s on
the non-K witness `alts_cover` chooses (an arbitrary branch filling may give `f`
a constant function, for which `kfree` differs as a tree and can cost more in a
context; soundness uses exact equality of instances, `split_inst`, and branch
instances are covered backwards by `split_back_alts`), is never written `△ △ w`,
and computes, applied directly, what
`f`'s computes at the same cost (`kfree_eval`). So the decision is carried by
the value, not by an assumption on the filling, and the run lemma still holds
for every filling. The two cases cover every member of the arrow code exactly
once (`split_cover_alts`, `split_unique_alts`); on each branch the run goes on
at one count for all instances of the branch.

**The normalizer clause** is the confirmer's: a declared normalizer (a fixed
list, as the confirmer's `normalizers`; here parity) applied to a value without
a shape is called, leaving the neutral `nf x`, instead of being run. Run on a
symbol, a normalizer needs it, recurses into the smaller symbol the split
leaves, and needs that one, so a search never closes; the neutral is what an
induction hypothesis' partner clause consumes (`SymQuotient`). The clause is a
call, so the run lemma and every other property hold for it as for the other
calls. Codes include the quotients `quot base nf` (the confirmer's `QuotC`),
with their base's members and no split table.

* `Code`, `Val`, `mkStem`, `mkFork`, `view`   codes (`Nat`, `Bool`, `Tree`, arrows,
                                    quotients), partly-known values, the confirmer's canonical
                                    constructors, and the shape a value shows
* `Code.Mem`                        the members of a code; at an arrow `d → c`, the functions
                                    that are partially correct: on every member of `d` on which
                                    disp's evaluator finishes, they answer a member of `c`
* `SFrame`, `SMachine`, `Outcome`, `sDeliver`, `sSettle`, `sDispatch`, `smStep`, `smRun`
                                    the symbolic machine: frames and states with `Val` payloads,
                                    the terminal `Need s m` and `Stuck`, and `m_deliver`,
                                    `m_settle`, `m_step`, `m_advance` over values
* `idBranches`, `sDiscard`          the identity rule's test, and the K-discard call; at a
                                    second branch not written `△ △ u`, the K split of a function
                                    symbol
* `Val.nk`, `kfree`, `kfree_eval`, `isKLit_kfree`, `kfree_of_not`   a function known not to be
                                    written `△ △ w`: its instance is never so written, is the
                                    filling itself when that is not, and **computes what the
                                    filling computes, at the same cost**
* `fixD`, `parityT`, `normalizers`, `nfCall`, `sDispatchR`   a fixed point, parity built with
                                    it, the declared normalizers, and **the normalizer clause**,
                                    tried before the rules of the dispatch (`sDispatchR`)
* `sSettle_settled`                 settling never runs out of fuel
* `inst`, `instM`, `Typed`, `Answers`, `charges`   instances: symbols filled by `σ`, neutrals
                                    answered by `φ`; typed fillings; what disp charges for calls
* `Sim`, `smStep_sim`               **the run lemma, per rule**: for every filling, the instance
                                    takes exactly the symbolic dispatches plus the calls' charges
                                    to reach the instance of the next state; when disp's evaluator
                                    finishes there, the calls are answered (the identity pass, the
                                    K-discard call and the K split included: `MReach.ident`,
                                    `sim_call_discard`, `sDiscard_sim`)
* `sDiscard_ksplit`, `kProbe_nk`, `sDeliver_nk`   **the K split, per rule**: a function symbol at
                                    the K-discard test with a second branch not written `△ △ u` is
                                    needed, counting nothing; on `nk f` the test is decided and the
                                    delivery goes to the C fast-path, as the instance's does
* `smStep_lockstep`, `smStep_lockstep_settle`   **lockstep**: a counted step that makes no call
                                    and is not the identity pass (`idStep`) is exactly `m_step`
                                    of every instance; with the identity pass, exactly up to free
                                    settling
* `smRun_sim`, `smRun_sound`, `smRun_uniform`   **the run lemma along the trace**; with no
                                    calls, every instance has the symbolic count
* `smRun_evalDisp`, `smRun_evalDisp_truthful`, `smRun_evalDisp_uniform`   against `EvalDisp`:
                                    a run to `Done v` is disp's evaluation of every instance to
                                    the instance of `v`, at the symbolic count plus the charges,
                                    given answers for its calls (a call may diverge, and then
                                    no answers exist), or whenever disp's evaluator finishes
                                    with its own answers, or with no calls at all
* `smStep_need`, `smRun_need`       a `Need` names a symbol of the state whose code has
                                    alternatives (`Code.alts`: a split table, or the K split)
                                    or is an arrow code (`Code.hasAlts`)
* `substM`, `instM_subst`, `Code.table`   resumption: substituting in every register and frame
                                    is instantiating; the split tables `zero | succ n'`,
                                    `true | false`, `△ | △ u | △ u w`
* `table_cover`, `table_disjoint`, `split_cover`, `split_unique`, `split_inst`, `split_back`
                                    **each typed instance of a needing state is an instance of
                                    exactly one branch, and each typed instance of a branch is one
                                    of the original**
* `Code.dflt`, `Code.alts`, `alts_cover`, `alts_disjoint`, `split_cover_alts`, `split_unique_alts`,
  `split_back_alts`, `ksplit_cases`   **the K split**: at an arrow code the alternatives are
                                    `△ △ w | nk f`; they cover every typed member (a member written
                                    `△ △ w` has `w` in the codomain, every code having a member)
                                    and are disjoint for every filling; the same three split
                                    theorems hold for split tables and the K split together; the
                                    two cases are exhaustive and exclusive for every tree
* `Val.nbs`, `Answered`, `smStep_cover`, `smRun_cover`, `smRun_answered`, `answered_subst`
                                    **every neutral a run leaves is one it had or a call it
                                    made**, so it is answered when the start's are and the calls
                                    are; substituting a split alternative keeps that
* `smStep_rename`, `smRun_rename`   **no symbol is read by its encoding**: a step commutes with
                                    every renaming of symbols that keeps arrows arrows and codes
                                    with a table codes with one, so it never compares symbols or
                                    reads a name or a data code

Not proved here. The disp transliteration (docs/out/for-disp/symbolic/) is
checked against these definitions by random comparison, not by proof. The
identity rule recognizes only the identity written as disp compiles it (all
three branches `△`), not other trees that compute the identity; the
confirmer's test is the same. The K-discard call needs the second branch
written `△ △ u`. With any other second branch only a bare function symbol is
split: a call answer there is stuck (a neutral is never split), and so is a
function symbol at the head child of the tested value. The K split happens
only at the K-discard test; a function symbol at a triage, or at the head
child of a head, is still stuck. The identity pass is not lockstep exactly: the concrete step leaves the
rebuilding of the argument to the next free settling. The codes are `Nat`,
`Bool`, `Tree`, arrows and quotients: no `False`, no recognizer run on fuel.
The normalizer clause fires whenever a declared normalizer meets a value
without a shape; the confirmer first runs the normalizer and makes the neutral
only when the run needs that very value or is stuck. So here a normalizer
applied to the root input symbol is a neutral too, where the confirmer splits
the root. The declared normalizers are fixed in this module (parity); a claim
cannot declare its own. There is no token rule: the induction token of `SymInduction` is a function symbol,
called by the rule for function symbols, and its licence is checked where its
answer is judged. Names are numbers, fresh above the state
(`freshK`), not the confirmer's root-and-path names. Arrow membership is
partial correctness, not totality: a function hypothesis may diverge. A
call's argument is not judged at the domain when the call is made, and its
answer is not typed by the machine (the checks judge it, `SymSearch`). A
neutral is never split: inspecting one is `Stuck`. The half of `Sim` that
derives answered calls from termination holds only for disp's own answers
(`Truthful`). The claim that
`Need` sits at an inspected position is proved as occurrence plus a table
(`NeedOK`) and the list of positions in `smStep_need`. That the concrete step
really depends there on the symbol's shape is not proved here (for the head
and the K-discard see `head_reads_encoding` and `kdiscard_inspects`). It is
not proved that a state with no symbols and no neutrals is never stuck.
-/
import TreeCalculus.DispMachine
import TreeCalculus.SealingFn

namespace TreeCalculus
namespace Tree
namespace SymM

/-! ## Codes, values, shapes -/

/-- The codes a symbol can carry: disp's naturals, its booleans, all trees,
arrows (function hypotheses), and quotients `quot base nf` (the confirmer's
`QuotC`): the members of `base`, related when `nf` gives them the same normal
form. -/
inductive Code where
  | nat
  | bool
  | tree
  | arr (a b : Code)
  | quot (base : Code) (nf : Tree)
  deriving DecidableEq, Repr

/-- The trees of a code. disp's `true` is `△`, `false` is `△ △`. A member of an
arrow code `d → c` is a function that is partially correct: on every member of
`d` on which disp's evaluator finishes, it answers a member of `c`. Nothing asks
a function hypothesis to be total; a function that never finishes is a member
of every arrow code. This is the guarantee a `Proved` claim gives
(`SymSearch.checkClaim_mem`), so a proved function is a member and can be
supplied for a function hypothesis. A quotient has its base's members; its
relation is `Code.Rel` (`SymInduction`). -/
def Code.Mem : Code → Tree → Prop
  | .nat, t => IsNat t
  | .bool, t => t = .leaf ∨ t = .stem .leaf
  | .tree, _ => True
  | .arr d c, f => ∀ x, d.Mem x → ∀ r k, EvalDisp f x r k → c.Mem r
  | .quot b _, t => b.Mem t

/-- A code with a split table: every code but an arrow or a quotient (the
confirmer's negative formers). -/
def Code.splits : Code → Bool
  | .arr _ _ => false
  | .quot _ _ => false
  | _ => true

/-- A symbol: its code and its name. -/
abbrev SymId := Code × Nat

/-- Partly-known values (the confirmer's `Val`): a known tree, a symbol, a
stem or fork with a partly-known child, the neutral answer `app f a` of
applying a function symbol, or such an answer, to `a`, or `nk f`: the function
`f`, known not to be written `△ △ w` (the second case of the K split of a
function symbol, `Code.alts`). Its instance is `kfree` of `f`'s, which is `f`'s
when `f`'s is not written `△ △ w` (`kfree_of_not`), as on the witness the split
chooses, is never written `△ △ w`
(`isKLit_kfree`), and computes what `f`'s computes, at the same cost
(`kfree_eval`). -/
inductive Val where
  | known (t : Tree)
  | sym (c : Code) (n : Nat)
  | hstem (a : Val)
  | hfork (a b : Val)
  | app (f a : Val)
  | nk (f : Val)
  deriving DecidableEq, Repr

/-- `mk_stem`: a fully known part collapses back to a known tree. -/
def mkStem : Val → Val
  | .known t => .known (.stem t)
  | a => .hstem a

/-- `mk_fork`: a fully known pair collapses back to a known tree. -/
def mkFork : Val → Val → Val
  | .known a, .known b => .known (.fork a b)
  | a, b => .hfork a b

/-- The shape of a value, when it is known. -/
inductive VShape where
  | leaf
  | stem (a : Val)
  | fork (a b : Val)
  deriving DecidableEq, Repr

/-- The shape of a value: known trees and half-known values have one; a symbol
or a neutral has none. -/
def view : Val → Option VShape
  | .known .leaf => some .leaf
  | .known (.stem t) => some (.stem (.known t))
  | .known (.fork a b) => some (.fork (.known a) (.known b))
  | .hstem a => some (.stem a)
  | .hfork a b => some (.fork a b)
  | .sym _ _ => none
  | .app _ _ => none
  | .nk _ => none

/-- Why a run stops without an answer. -/
inductive Why where
  | opaque (v : Val)
  | fuel
  | depth
  | rejected (v : Val)
  deriving DecidableEq, Repr

/-- What blocks a shape test on a value without a shape: a symbol with a split
table is needed; anything else (an arrow symbol, a neutral) is opaque. -/
inductive Blk where
  | need (s : SymId)
  | stuck (w : Why)
  deriving DecidableEq, Repr

/-- The block on a value without a shape. -/
def block : Val → Blk
  | .sym c n => if c.splits then .need (c, n) else .stuck (.opaque (.sym c n))
  | v => .stuck (.opaque v)

/-- The answer of `k_shaped` on a partly-known value. -/
inductive Probe where
  | yes (w : Val)
  | no
  | blk (b : Blk)

/-- Whether a value is `nk f`, a function known not to be written `△ △ w`. -/
def Val.isNK : Val → Bool
  | .nk _ => true
  | _ => false

/-- `k_shaped`: is the value `△ △ w`? It reads the value's shape and its head
child's shape, and nothing else; a value `nk f` is known not to be. -/
def kProbe (v : Val) : Probe :=
  match view v with
  | some (.fork a w) =>
    match view a with
    | some .leaf => .yes w
    | some _ => .no
    | none => .blk (block a)
  | some _ => .no
  | none => if v.isNK then .no else .blk (block v)

/-- The branches of the identity triage `△ (△ △ △) △`, as disp compiles
`{x} => x`: all three are `△`, so on every tree it rebuilds its argument (the
confirmer's `sapply_s` test, `on_leaf`, `on_stem`, `on_fork` all `known t`). -/
def idBranches (a1 a2 b : Val) : Bool :=
  a1 == .known .leaf && a2 == .known .leaf && b == .known .leaf

/-- A value that may be called: a function symbol, a neutral, or a function
known not to be written `△ △ w`. -/
def callable : Val → Bool
  | .sym (.arr _ _) _ => true
  | .app _ _ => true
  | .nk _ => true
  | _ => false

/-- Arrow codes. -/
def Code.isArr : Code → Bool
  | .arr _ _ => true
  | _ => false

/-- A code whose symbols the search can split (`Code.alts`): a code with a
split table, or an arrow code (split at the K-discard test into `△ △ w` and
`nk f`). -/
def Code.hasAlts (c : Code) : Bool := c.splits || c.isArr

/-! ## The symbolic machine -/

/-- Frames with partly-known payloads. -/
inductive SFrame where
  | to (arg : Val)
  | res (func : Val)
  | s (b x : Val)
  deriving DecidableEq, Repr

/-- Symbolic states: finished, an application pending, or a value to be
delivered through the stack (the concrete machine delivers eagerly; here the
delivery after a dispatch waits for the next step's settling, and its instance
is the concrete state, `instM`). -/
inductive SMachine where
  | done (v : Val)
  | run (f x : Val) (st : List SFrame)
  | ret (v : Val) (st : List SFrame)
  deriving DecidableEq, Repr

/-- A call of a callable value made by a run, and whether it is made as a
branch of an S step written in a K-literal-testing position (`sb`), where disp
charges `kc` of its cost. -/
structure SCall where
  fn : Val
  arg : Val
  sb : Bool
  deriving DecidableEq, Repr

/-- How a step ends: live, or at the terminal `Need s m` (a symbol with a split
table at a shape position; resume from `m` after substituting), or `Stuck`. -/
inductive Outcome where
  | live (m : SMachine)
  | need (s : SymId) (m : SMachine)
  | stuck (w : Why) (m : SMachine)
  deriving DecidableEq, Repr

/-- The state an outcome holds. -/
def Outcome.machine : Outcome → SMachine
  | .live m => m
  | .need _ m => m
  | .stuck _ m => m

/-- The outcome of a block, holding the state to resume from. -/
def Outcome.ofBlk : Blk → SMachine → Outcome
  | .need s, m => .need s m
  | .stuck w, m => .stuck w m

theorem Outcome.ofBlk_machine (b : Blk) (m : SMachine) : (Outcome.ofBlk b m).machine = m := by
  cases b <;> rfl

/-- The S tail after `k_shaped v` said no: the C fast-path test on `b`. A
callable `b` is called (`sb`): its answer is read off when it is written
`△ △ u` and run otherwise, and the two agree. -/
def sTail (v b x : Val) (rest : List SFrame) (back : SMachine) : Outcome × List SCall :=
  match kProbe b with
  | .yes u => (.live (.run v u rest), [])
  | .no => (.live (.run b x (.res v :: rest)), [])
  | .blk bl =>
    if callable b then (.live (.run v (.app b x) rest), [⟨b, x, true⟩])
    else (.ofBlk bl back, [])

/-- The K-discard test on a value without a shape. A callable value `v` met
with a second branch written `△ △ u` is called on `u` (`sb`): a filling
written `△ △ w` is discarded to `w`, which is its answer on `u`, at no cost
(`kc`); any other filling is run on `u` by the C fast-path. **The K split**: a
function symbol met with any other second branch is needed, and the search
splits it into `△ △ w` and `nk f` (`Code.alts`), on each of which the test is
decided. Otherwise the block stands. -/
def sDiscard (v b : Val) (rest : List SFrame) (bl : Blk) (back : SMachine) :
    Outcome × List SCall :=
  match kProbe b with
  | .yes u => if callable v then (.live (.ret (.app v u) rest), [⟨v, u, true⟩]) else (.ofBlk bl back, [])
  | _ =>
    match v with
    | .sym c n => if c.isArr then (.need (c, n) back, []) else (.ofBlk bl back, [])
    | _ => (.ofBlk bl back, [])

/-- `m_deliver` over partly-known values. The K-discard test `k_shaped v` is
kept: a value that is a needed symbol or has one at its head is a `Need`; a
callable value is called when the second branch is `△ △ u` (`sDiscard`). -/
def sDeliver : Val → List SFrame → Outcome × List SCall
  | v, [] => (.live (.done v), [])
  | v, .to arg :: rest => (.live (.run v arg rest), [])
  | v, .res func :: rest => (.live (.run func v rest), [])
  | v, .s b x :: rest =>
    match kProbe v with
    | .yes w => sDeliver w rest
    | .no => sTail v b x rest (.ret v (.s b x :: rest))
    | .blk bl => sDiscard v b rest bl (.ret v (.s b x :: rest))
termination_by structural _ st => st

/-- `m_settle` over partly-known values, with fuel: deliver a pending value,
build at a leaf or stem head, until a fork head, a head without a shape, or
`Done`. -/
def sSettleF : Nat → SMachine → Outcome × List SCall
  | 0, m => (.live m, [])
  | _ + 1, .done v => (.live (.done v), [])
  | n + 1, .ret v st =>
    match sDeliver v st with
    | (.live m', cs) => ((sSettleF n m').1, cs ++ (sSettleF n m').2)
    | r => r
  | n + 1, .run f x st =>
    match view f with
    | some .leaf => sSettleF n (.ret (mkStem x) st)
    | some (.stem u) => sSettleF n (.ret (mkFork u x) st)
    | _ => (.live (.run f x st), [])

/-- The weight of a symbolic frame. -/
def SFrame.w : SFrame → Nat
  | .s _ _ => 4
  | _ => 2

/-- The weight of a symbolic stack. -/
def sStackW : List SFrame → Nat
  | [] => 0
  | fr :: rest => fr.w + sStackW rest

/-- The weight of a symbolic state, the settling fuel. -/
def SMachine.weight : SMachine → Nat
  | .done _ => 0
  | .run _ _ st => sStackW st + 2
  | .ret _ st => sStackW st + 1

/-- `m_settle` over partly-known values. -/
def sSettle (m : SMachine) : Outcome × List SCall := sSettleF (m.weight + 1) m

/-- What one step does: how it ends, how many dispatches it counted, and the
calls it made. -/
structure SRun where
  out : Outcome
  steps : Nat
  calls : List SCall
  deriving DecidableEq, Repr

/-! ### Declared normalizers

A quotient's normalizer is a recursive function. Run on a symbol it needs the
symbol, and on each split it recurses into the smaller symbol and needs that
one, so the search never closes. The confirmer's normalizer clause stops it: a
declared normalizer applied to a value it cannot inspect answers the neutral
`nf x`, a call, which an induction hypothesis can consume
(`SymInduction.relV`). The declared normalizers are a fixed list, as the
confirmer's `normalizers`: here parity, built with the fixed point `fixD`. -/

/-- `{x} => x` as `Expr.lam` compiles it: `△ (△ (△ △)) △`, an S step whose
first branch builds `△ △ x`, which disp's K-discard reads off. -/
def idL : Tree := .fork (.stem (.stem .leaf)) .leaf

/-- The fixed point of `step` around a self-application `w w`:
`S (S (K step) (S (K w) (K w))) I`. On `x` it runs `step (w w)` and applies the
result to `x`. -/
def fixW (step w : Tree) : Tree :=
  .fork (.stem (.fork (.stem (.fork .leaf step)) (.fork (.stem (.fork .leaf w)) (.fork .leaf w)))) idL

/-- An expression that builds the fork of its two parts. -/
def bF {V : Type} (a b : Expr V) : Expr V := .app (.app (.const .leaf) a) b

/-- An expression that builds the stem of its part. -/
def bS {V : Type} (a : Expr V) : Expr V := .app (.const .leaf) a

/-- `λw. fixW step w`, built from `w`. -/
def omegaBodyD (step : Tree) : Expr (Option Empty) :=
  bF (bS (bF (bS (.const (.fork .leaf step)))
    (bF (bS (bF (.const .leaf) (.var none))) (bF (.const .leaf) (.var none))))) (.const idL)

/-- `ω`, compiled by `Expr.lam`. -/
def omegaD (step : Tree) : Tree := Expr.lam ρ0 (omegaBodyD step)

/-- **The fixed point** of `step`: `fixW step ω`, which `ω ω` evaluates to
(`SymInduction.fixD_unfolds`). -/
def fixD (step : Tree) : Tree := fixW step (omegaD step)

/-- The step of parity: `p 0 = 0`, `p 1 = 1`, `p (n + 2) = p n`, as two nested
triages, the recursive call in head position. -/
def parityStep : Tree :=
  Expr.lam ρ0 (bF (.const (.fork .leaf .leaf)) (bF (.const .leaf)
    (bF (.const (.fork (.fork .leaf .leaf) .leaf)) (bF (.const .leaf) (.var none)))))

/-- Parity, the normalizer of the quotient `Nat / 2`. -/
def parityT : Tree := fixD parityStep

/-- The declared normalizers (the confirmer's `normalizers`). -/
def normalizers : List Tree := [parityT]

/-- **The normalizer clause**: a declared normalizer is applied to a value
without a shape (a symbol or a neutral). -/
def nfCall (f x : Val) : Bool :=
  match f with
  | .known t => (view x).isNone && normalizers.contains t
  | _ => false

/-- The rules of the dispatch of `m_step` over partly-known values, on a settled state. A
triage on an argument without a shape needs or is stuck on the argument,
except the identity (`idBranches`), which passes it through, counted as the
one dispatch it is for every filling (`MReach.ident`). -/
def sDispatchR (f x : Val) (st : List SFrame) : SRun :=
  let here := SMachine.run f x st
  match view f with
  | none =>
    if callable f then ⟨.live (.ret (.app f x) st), 0, [⟨f, x, false⟩]⟩
    else ⟨.ofBlk (block f) here, 0, []⟩
  | some (.fork a b) =>
    match view a with
    | none => ⟨.ofBlk (block a) here, 0, []⟩
    | some .leaf => ⟨.live (.ret b st), 1, []⟩
    | some (.stem c) =>
      match kProbe c with
      | .yes v => ⟨.live (.ret v (.s b x :: st)), 1, []⟩
      | .no => ⟨.live (.run c x (.s b x :: st)), 1, []⟩
      | .blk bl =>
        if callable c then ⟨.live (.ret (.app c x) (.s b x :: st)), 1, [⟨c, x, true⟩]⟩
        else ⟨.ofBlk bl here, 0, []⟩
    | some (.fork a1 a2) =>
      match view x with
      | some .leaf => ⟨.live (.ret a1 st), 1, []⟩
      | some (.stem u) => ⟨.live (.run a2 u st), 1, []⟩
      | some (.fork u v) => ⟨.live (.run b u (.to v :: st)), 1, []⟩
      | none =>
        if idBranches a1 a2 b then ⟨.live (.ret x st), 1, []⟩
        else ⟨.ofBlk (block x) here, 0, []⟩
  | some _ => ⟨.live here, 0, []⟩

/-- The dispatch of `m_step` over partly-known values, on a settled state: the
normalizer clause (`nfCall`, a call), then the rules (`sDispatchR`). -/
def sDispatch (f x : Val) (st : List SFrame) : SRun :=
  if nfCall f x then ⟨.live (.ret (.app f x) st), 0, [⟨f, x, false⟩]⟩ else sDispatchR f x st

/-- `m_step` over partly-known values: settle, then one dispatch. -/
def smStep (m : SMachine) : SRun :=
  match sSettle m with
  | (.live (.run f x st), cs) =>
    let d := sDispatch f x st
    ⟨d.out, d.steps, cs ++ d.calls⟩
  | (o, cs) => ⟨o, 0, cs⟩

/-- At most `n` symbolic steps, stopping at `Done`, `Need` or `Stuck`. -/
def smRun : Nat → SMachine → SRun
  | 0, m => ⟨.live m, 0, []⟩
  | _ + 1, .done v => ⟨.live (.done v), 0, []⟩
  | n + 1, m =>
    let r := smStep m
    match r.out with
    | .live m' => ⟨(smRun n m').out, r.steps + (smRun n m').steps, r.calls ++ (smRun n m').calls⟩
    | o => ⟨o, r.steps, r.calls⟩

/-! ### Settling has fuel enough -/

/-- A settled symbolic state: finished, or an application whose head is a fork
or has no shape. -/
def SMachine.Settled : SMachine → Prop
  | .done _ => True
  | .run f _ _ => ∀ a, view f ≠ some .leaf ∧ view f ≠ some (.stem a)
  | .ret _ _ => False

theorem sTail_weight {v b x : Val} {rest : List SFrame} {back m' : SMachine} {cs : List SCall}
    (h : sTail v b x rest back = (.live m', cs)) : m'.weight < sStackW rest + 5 := by
  unfold sTail at h
  split at h
  · cases h; simp [SMachine.weight]
  · cases h; simp [SMachine.weight, sStackW, SFrame.w]; omega
  · split at h
    · cases h; simp [SMachine.weight]
    · cases bl : ‹Blk› <;> simp [bl, Outcome.ofBlk] at h

theorem sDiscard_weight {v b : Val} {rest : List SFrame} {bl : Blk} {back m' : SMachine}
    (h : (sDiscard v b rest bl back).1 = .live m') : m'.weight < sStackW rest + 5 := by
  unfold sDiscard at h
  split at h
  · split at h
    · simp only [Outcome.live.injEq] at h; subst h; simp [SMachine.weight]
    · cases bl <;> simp [Outcome.ofBlk] at h
  · split at h
    · split at h <;> first | cases h | (cases bl <;> simp [Outcome.ofBlk] at h)
    · cases bl <;> simp [Outcome.ofBlk] at h

theorem sDeliver_weight : ∀ (st : List SFrame) (v : Val) {m' : SMachine},
    (sDeliver v st).1 = .live m' → m'.weight < sStackW st + 1
  | [], _, _, h => by simp only [sDeliver, Outcome.live.injEq] at h; subst h; simp [SMachine.weight]
  | .to _ :: _, _, _, h => by
    simp only [sDeliver, Outcome.live.injEq] at h; subst h; simp [SMachine.weight, sStackW, SFrame.w]; omega
  | .res _ :: _, _, _, h => by
    simp only [sDeliver, Outcome.live.injEq] at h; subst h; simp [SMachine.weight, sStackW, SFrame.w]; omega
  | .s b x :: rest, v, m', h => by
    simp only [sDeliver] at h
    simp only [sStackW, SFrame.w]
    split at h
    · have := sDeliver_weight rest _ h; omega
    · rcases e : sTail v b x rest (.ret v (.s b x :: rest)) with ⟨o, cs⟩
      rw [e] at h
      simp only at h
      subst h
      have := sTail_weight e; omega
    · have := sDiscard_weight h; omega

/-- **The settling fuel suffices**: `sSettle` never stops at a pending
delivery or at a leaf or stem head. -/
theorem sSettleF_settled : ∀ (n : Nat) (m : SMachine), m.weight < n → ∀ {m'},
    (sSettleF n m).1 = .live m' → m'.Settled
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, .done _, _, _, h => by simp only [sSettleF, Outcome.live.injEq] at h; subst h; trivial
  | n + 1, .ret v st, hw, m', h => by
    simp only [sSettleF] at h
    rcases e : sDeliver v st with ⟨o, cs⟩
    rw [e] at h
    cases o with
    | live m'' =>
      have := sDeliver_weight st v (by rw [e])
      simp only [SMachine.weight] at hw
      exact sSettleF_settled n m'' (by omega) h
    | need s m'' => simp at h
    | stuck w m'' => simp at h
  | n + 1, .run f x st, hw, m', h => by
    simp only [sSettleF] at h
    simp only [SMachine.weight] at hw
    split at h
    · exact sSettleF_settled n _ (by simp [SMachine.weight]; omega) h
    · exact sSettleF_settled n _ (by simp [SMachine.weight]; omega) h
    · rename_i hl hs
      simp only [Outcome.live.injEq] at h
      subst h
      exact fun a => ⟨hl, hs a⟩

theorem sSettle_settled (m : SMachine) {m' : SMachine} (h : (sSettle m).1 = .live m') : m'.Settled :=
  sSettleF_settled _ m (Nat.lt_succ_self _) h

/-! ## Instantiation -/

/-- A function's shape, made not `△ △ w`: a tree written `△ △ w` becomes
`△ (△ (△ △ (△ △ w))) △`, which answers `w` on every argument at count one, as
`△ △ w` does (`kfree_eval`); any other tree is kept. -/
def kfree : Tree → Tree
  | .fork .leaf w => .fork (.stem (.fork .leaf (.fork .leaf w))) .leaf
  | t => t

theorem isKLit_kfree (t : Tree) : isKLit (kfree t) = false := by
  match t with
  | .leaf | .stem _ | .fork (.stem _) _ | .fork (.fork _ _) _ => rfl
  | .fork .leaf _ => rfl

/-- `kfree` keeps a tree not written `△ △ w`. -/
theorem kfree_of_not {t : Tree} (h : isKLit t = false) : kfree t = t := by
  match t, h with
  | .leaf, _ | .stem _, _ | .fork (.stem _) _, _ | .fork (.fork _ _) _, _ => rfl

/-- **`kfree t` computes what `t` computes, at the same cost.** -/
theorem kfree_eval (t x r : Tree) (k : Nat) : EvalDisp (kfree t) x r k ↔ EvalDisp t x r k := by
  match t with
  | .leaf | .stem _ | .fork (.stem _) _ | .fork (.fork _ _) _ => exact Iff.rfl
  | .fork .leaf w =>
    have h1 : EvalDisp (kfree (.fork .leaf w)) x w 1 := .sk (n := 1) (.k (.fork .leaf w) x)
    constructor
    · intro h; obtain ⟨e1, e2⟩ := h.det h1; rw [e1, e2]; exact .k w x
    · intro h; obtain ⟨e1, e2⟩ := h.det (.k w x); rw [e1, e2]; exact h1

section Inst
variable (σ : Code → Nat → Tree) (φ : Tree → Tree → Tree × Nat)

/-- A value's instance: symbols by `σ`, neutrals by the answers `φ`. -/
def inst : Val → Tree
  | .known t => t
  | .sym c n => σ c n
  | .hstem a => .stem (inst a)
  | .hfork a b => .fork (inst a) (inst b)
  | .app f a => (φ (inst f) (inst a)).1
  | .nk f => kfree (inst f)

/-- A frame's instance. -/
def instF : SFrame → MFrame
  | .to a => .to (inst σ φ a)
  | .res f => .res (inst σ φ f)
  | .s b x => .s (inst σ φ b) (inst σ φ x)

/-- A stack's instance. -/
def instSt (st : List SFrame) : List MFrame := st.map (instF σ φ)

/-- A state's instance. A pending delivery is the concrete delivery. -/
def instM : SMachine → Machine
  | .done v => .done (inst σ φ v)
  | .run f x st => .run (inst σ φ f) (inst σ φ x) (instSt σ φ st)
  | .ret v st => mDeliver (inst σ φ v) (instSt σ φ st)

/-- The concrete function and argument of a call. -/
def SCall.F (c : SCall) : Tree := inst σ φ c.fn
def SCall.X (c : SCall) : Tree := inst σ φ c.arg

/-- `φ` gives disp's answer and cost on every call in `cs`. -/
def Answers (cs : List SCall) : Prop :=
  ∀ c ∈ cs, EvalDisp (c.F σ φ) (c.X σ φ) (φ (c.F σ φ) (c.X σ φ)).1 (φ (c.F σ φ) (c.X σ φ)).2

/-- What disp charges for a call: its cost, or `kc` of it in a K-literal-testing
position. -/
def charge (c : SCall) : Nat :=
  if c.sb then kc (c.F σ φ) (φ (c.F σ φ) (c.X σ φ)).2 else (φ (c.F σ φ) (c.X σ φ)).2

/-- What disp charges for a list of calls. -/
def charges (cs : List SCall) : Nat := (cs.map (charge σ φ)).sum

/-- Typed fillings: every symbol is filled by a member of its code. -/
def Typed : Prop := ∀ (c : Code) (n : Nat), c.Mem (σ c n)

end Inst

theorem charges_nil (σ φ) : charges σ φ [] = 0 := rfl

theorem charges_append (σ φ) (cs ds : List SCall) :
    charges σ φ (cs ++ ds) = charges σ φ cs + charges σ φ ds := by
  simp [charges, List.sum_append]

theorem charges_single (σ φ) (c : SCall) : charges σ φ [c] = charge σ φ c := by
  simp [charges]

theorem answers_append {σ φ} {cs ds : List SCall} :
    Answers σ φ (cs ++ ds) ↔ Answers σ φ cs ∧ Answers σ φ ds := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc), fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem answers_nil (σ φ) : Answers σ φ [] := fun _ h => absurd h (List.not_mem_nil)

theorem answers_single {σ φ} {c : SCall} :
    Answers σ φ [c] ↔ EvalDisp (c.F σ φ) (c.X σ φ) (φ (c.F σ φ) (c.X σ φ)).1 (φ (c.F σ φ) (c.X σ φ)).2 := by
  constructor
  · intro h; exact h c (List.mem_singleton_self _)
  · intro h c' hc'; rw [List.mem_singleton.1 hc']; exact h

/-! ### The instance commutes with the value constructors -/

section
variable {σ : Code → Nat → Tree} {φ : Tree → Tree → Tree × Nat}

theorem inst_mkStem (a : Val) : inst σ φ (mkStem a) = .stem (inst σ φ a) := by
  cases a <;> rfl

theorem inst_mkFork (a b : Val) : inst σ φ (mkFork a b) = .fork (inst σ φ a) (inst σ φ b) := by
  cases a <;> cases b <;> rfl

theorem view_leaf {v : Val} (h : view v = some .leaf) : inst σ φ v = .leaf := by
  cases v with
  | known t => cases t <;> simp_all [view, inst]
  | _ => simp_all [view]

theorem view_stem {v a : Val} (h : view v = some (.stem a)) : inst σ φ v = .stem (inst σ φ a) := by
  cases v with
  | known t => cases t <;> simp_all [view, inst] <;> (subst h; rfl)
  | hstem b => simp only [view, Option.some.injEq, VShape.stem.injEq] at h; subst h; rfl
  | _ => simp_all [view]

theorem view_fork {v a b : Val} (h : view v = some (.fork a b)) :
    inst σ φ v = .fork (inst σ φ a) (inst σ φ b) := by
  cases v with
  | known t =>
    cases t <;> simp only [view, Option.some.injEq, VShape.fork.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | hfork c d => simp only [view, Option.some.injEq, VShape.fork.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | _ => simp_all [view]

theorem kProbe_yes {v w : Val} (h : kProbe v = .yes w) : inst σ φ v = .fork .leaf (inst σ φ w) := by
  cases hv : view v with
  | none => simp only [kProbe, hv] at h; split at h <;> cases h
  | some s =>
    cases s with
    | leaf => simp [kProbe, hv] at h
    | stem a => simp [kProbe, hv] at h
    | fork a w' =>
      rw [view_fork hv]
      cases ha : view a with
      | none => simp [kProbe, hv, ha] at h
      | some s' =>
        cases s' with
        | leaf =>
          simp only [kProbe, hv, ha, Probe.yes.injEq] at h
          rw [view_leaf ha, h]
        | stem c => simp [kProbe, hv, ha] at h
        | fork c d => simp [kProbe, hv, ha] at h

theorem kProbe_no {v : Val} (h : kProbe v = .no) : isKLit (inst σ φ v) = false := by
  cases hv : view v with
  | none =>
    simp only [kProbe, hv] at h
    split at h
    · rename_i hn
      cases v <;> simp only [Val.isNK, Bool.false_eq_true] at hn
      exact isKLit_kfree _
    · cases h
  | some s =>
    cases s with
    | leaf => rw [view_leaf hv]; rfl
    | stem a => rw [view_stem hv]; rfl
    | fork a w =>
      rw [view_fork hv]
      cases ha : view a with
      | none => simp [kProbe, hv, ha] at h
      | some s' =>
        cases s' with
        | leaf => simp [kProbe, hv, ha] at h
        | stem c => rw [view_stem ha]; rfl
        | fork c d => rw [view_fork ha]; rfl

end

/-! ## The run lemma, per rule -/

/-- A machine finishes. -/
def Terminates (M : Machine) : Prop := ∃ N R, mSettle (mAdvance M N) = .done R

theorem MReach.terminates {M M' : Machine} {n : Nat} (h : MReach M n M') (hT : Terminates M) :
    Terminates M' := by
  obtain ⟨N, R, hN⟩ := hT
  exact ⟨N - n, R, (h.done_of hN).2⟩

/-- **The conditional, cost-preserving simulation.** `Sim m d cs m'`: for every filling `σ` and answers
`φ`, if `φ` answers the calls `cs`, the instance of `m` reaches the instance of
`m'` in exactly `d` steps plus what disp charges for the calls, and is not
finished before; and if `φ` is disp's (`Truthful`) and the instance of `m`
finishes, then `φ` answers the calls. No typing of `σ` is asked: no rule reads
a symbol's filling. -/
def Sim (m : SMachine) (d : Nat) (cs : List SCall) (m' : SMachine) : Prop :=
  ∀ σ φ, (Answers σ φ cs → MReach (instM σ φ m) (d + charges σ φ cs) (instM σ φ m')) ∧
    (Truthful φ → Terminates (instM σ φ m) → Answers σ φ cs)

theorem Sim.refl (m : SMachine) : Sim m 0 [] m :=
  fun _ _ => ⟨fun _ => MReach.refl _, fun _ _ => answers_nil _ _⟩

theorem Sim.of_settle {m m' : SMachine}
    (h : ∀ σ φ, mSettle (instM σ φ m) = mSettle (instM σ φ m')) : Sim m 0 [] m' :=
  fun σ φ => ⟨fun _ => MReach.of_settle (h σ φ), fun _ _ => answers_nil _ _⟩

theorem Sim.of_eq {m m' : SMachine} (h : ∀ σ φ, instM σ φ m = instM σ φ m') : Sim m 0 [] m' :=
  .of_settle fun σ φ => by rw [h]

theorem Sim.one {m m' : SMachine} (h : ∀ σ φ, MReach (instM σ φ m) 1 (instM σ φ m')) :
    Sim m 1 [] m' :=
  fun σ φ => ⟨fun _ => h σ φ, fun _ _ => answers_nil _ _⟩

theorem Sim.trans {m m' m'' : SMachine} {a b : Nat} {cs ds : List SCall}
    (h1 : Sim m a cs m') (h2 : Sim m' b ds m'') : Sim m (a + b) (cs ++ ds) m'' := by
  intro σ φ
  obtain ⟨h1a, h1b⟩ := h1 σ φ
  obtain ⟨h2a, h2b⟩ := h2 σ φ
  refine ⟨fun hA => ?_, fun hT hM => ?_⟩
  · obtain ⟨hA1, hA2⟩ := answers_append.1 hA
    have := (h1a hA1).trans (h2a hA2)
    rw [charges_append]
    exact this.cast (by omega)
  · have hA1 := h1b hT hM
    exact answers_append.2 ⟨hA1, h2b hT (MReach.terminates (h1a hA1) hM)⟩

theorem Sim.cast {m m' : SMachine} {a b : Nat} {cs : List SCall} (h : Sim m a cs m') (e : a = b) :
    Sim m b cs m' := e ▸ h

theorem Sim.cast_calls {m m' : SMachine} {a : Nat} {cs ds : List SCall} (h : Sim m a cs m')
    (e : cs = ds) : Sim m a ds m' := e ▸ h

/-! ### Calls -/

theorem terminates_run {F X : Tree} {st : List MFrame} (h : Terminates (.run F X st)) :
    ∃ r k, EvalDisp F X r k := by
  obtain ⟨N, R, hN⟩ := h
  obtain ⟨r, k, h, _⟩ := reach_back N F X st R hN
  exact ⟨r, k, h⟩

theorem terminates_sfirst {C B X : Tree} {st : List MFrame}
    (h : Terminates (.run (.fork (.stem C) B) X st)) : ∃ r k, EvalDisp C X r k := by
  rcases isKLit_cases C with hc | ⟨v, rfl⟩
  · have hr := MReach.fork (.stem C) B X st
    rw [dispatch_nkc hc] at hr
    exact terminates_run (MReach.terminates hr h)
  · exact ⟨v, 1, .k v X⟩

theorem reach_ssecond {V B X r : Tree} {n : Nat} (hV : isKLit V = false) (h : EvalDisp B X r n)
    (st : List MFrame) : MReach (mDeliver V (.s B X :: st)) (kc B n) (.run V r st) := by
  rcases isKLit_cases B with hb | ⟨u, rfl⟩
  · rw [deliver_s_bnk hV hb, kc_of_false hb]
    exact h.reach (.res V :: st)
  · cases h
    rw [deliver_s_bk hV]
    exact MReach.refl _

theorem terminates_ssecond {V B X : Tree} {st : List MFrame} (hV : isKLit V = false)
    (h : Terminates (mDeliver V (.s B X :: st))) : ∃ r k, EvalDisp B X r k := by
  rcases isKLit_cases B with hb | ⟨u, rfl⟩
  · rw [deliver_s_bnk hV hb] at h
    exact terminates_run h
  · exact ⟨u, 1, .k u X⟩

theorem answers_of {σ φ} {c : SCall} (hT : Truthful φ) (h : ∃ r k, EvalDisp (c.F σ φ) (c.X σ φ) r k) :
    Answers σ φ [c] := by
  obtain ⟨r, k, h⟩ := h
  exact answers_single.2 (hT.answer h)

/-- A call of a callable head. -/
theorem sim_call (f x : Val) (st : List SFrame) :
    Sim (.run f x st) 0 [⟨f, x, false⟩] (.ret (.app f x) st) := by
  intro σ φ
  refine ⟨fun hA => ?_, fun hT hM => answers_of hT (terminates_run hM)⟩
  have h := answers_single.1 hA
  have := h.reach (instSt σ φ st)
  rw [charges_single]
  simpa [charge, SCall.F, SCall.X, instM, inst] using this

/-- A call of a callable first branch of an S step. -/
theorem sim_call_first {f a b c : Val} (x : Val) (st : List SFrame)
    (hf : view f = some (.fork a b)) (ha : view a = some (.stem c)) :
    Sim (.run f x st) 1 [⟨c, x, true⟩] (.ret (.app c x) (.s b x :: st)) := by
  intro σ φ
  have e : instM σ φ (.run f x st) = .run (.fork (.stem (inst σ φ c)) (inst σ φ b)) (inst σ φ x) (instSt σ φ st) := by
    simp only [instM, view_fork hf, view_stem ha]
  refine ⟨fun hA => ?_, fun hT hM => answers_of hT (terminates_sfirst (e ▸ hM))⟩
  have h := answers_single.1 hA
  have := reach_s_first h h.reach (instSt σ φ st) (b := inst σ φ b)
  rw [e, charges_single]
  simp only [charge, SCall.F, SCall.X, ite_true] at this ⊢
  exact this.cast (by omega)

/-- A call of a callable second branch, at the C fast-path test. -/
theorem sim_call_second {v b : Val} (x : Val) (rest : List SFrame) (hv : kProbe v = .no) :
    Sim (.ret v (.s b x :: rest)) 0 [⟨b, x, true⟩] (.run v (.app b x) rest) := by
  intro σ φ
  have hV := kProbe_no (σ := σ) (φ := φ) hv
  refine ⟨fun hA => ?_, fun hT hM => answers_of hT (terminates_ssecond hV hM)⟩
  have h := answers_single.1 hA
  have := reach_ssecond hV h (instSt σ φ rest)
  rw [charges_single]
  simpa [charge, SCall.F, SCall.X, instM, instSt, instF, inst] using this

/-- A call of a callable value at the K-discard test, the second branch written
`△ △ u`: a filling written `△ △ w` is discarded to `w`, which is its answer on
`u`, at no cost; any other filling is run on `u` (the C fast-path), at its
cost. Either way the charge is `kc` of the call's cost. -/
theorem sim_call_discard {v b u : Val} (x : Val) (rest : List SFrame) (hb : kProbe b = .yes u) :
    Sim (.ret v (.s b x :: rest)) 0 [⟨v, u, true⟩] (.ret (.app v u) rest) := by
  intro σ φ
  have e : instM σ φ (.ret v (.s b x :: rest)) =
      mDeliver (inst σ φ v) (.s (.fork .leaf (inst σ φ u)) (inst σ φ x) :: instSt σ φ rest) := by
    simp only [instM, instSt, List.map_cons, instF, kProbe_yes hb]
  have e' : instM σ φ (.ret (.app v u) rest) =
      mDeliver (φ (inst σ φ v) (inst σ φ u)).1 (instSt σ φ rest) := rfl
  rw [e, e']
  refine ⟨fun hA => ?_, fun hT hM => answers_of hT ?_⟩
  · have h := answers_single.1 hA
    simp only [SCall.F, SCall.X] at h
    rw [charges_single]
    simp only [charge, SCall.F, SCall.X, ite_true, Nat.zero_add]
    rcases isKLit_cases (inst σ φ v) with hv | ⟨w, hw⟩
    · rw [kc_of_false hv, deliver_s_bk hv]
      exact h.reach _
    · rw [hw] at h ⊢
      obtain ⟨e1, _⟩ := h.det (.k w (inst σ φ u))
      rw [e1, deliver_s_k]
      exact MReach.refl _
  · simp only [SCall.F, SCall.X]
    rcases isKLit_cases (inst σ φ v) with hv | ⟨w, hw⟩
    · rw [deliver_s_bk hv] at hM
      exact terminates_run hM
    · rw [hw]; exact ⟨w, 1, .k w _⟩

/-! ### Delivery, settling, dispatch -/

theorem sDiscard_sim {v b : Val} (x : Val) (rest : List SFrame) (bl : Blk) :
    Sim (.ret v (.s b x :: rest)) 0 (sDiscard v b rest bl (.ret v (.s b x :: rest))).2
      (sDiscard v b rest bl (.ret v (.s b x :: rest))).1.machine := by
  unfold sDiscard
  split
  · rename_i u hb
    split
    · exact sim_call_discard x rest hb
    · rw [Outcome.ofBlk_machine]; exact .refl _
  · split
    · split
      · exact .refl _
      · rw [Outcome.ofBlk_machine]; exact .refl _
    · rw [Outcome.ofBlk_machine]; exact .refl _

/-- `nk f` is known not to be written `△ △ w`: the K-discard test, the `kc`
test and the C fast-path test on it are decided, and its instance is never
written `△ △ w`, for every filling (`kProbe_no`). -/
theorem kProbe_nk (f : Val) : kProbe (.nk f) = .no := rfl

/-- **The K split, per rule.** A function symbol met at the K-discard test with
a second branch not written `△ △ u` is needed, with no count and no call, and
the instance stands where it is (`sDiscard_sim`: the run lemma's case is
`Sim.refl`). -/
theorem sDiscard_ksplit {d c : Code} {n : Nat} {b : Val} (rest : List SFrame) (bl : Blk)
    (back : SMachine) (hb : ∀ u, kProbe b ≠ .yes u) :
    sDiscard (.sym (.arr d c) n) b rest bl back = (.need (.arr d c, n) back, []) := by
  unfold sDiscard
  cases h : kProbe b with
  | yes u => exact absurd h (hb u)
  | no => rfl
  | blk _ => rfl

/-- **On the second branch of the split the test is decided**: `nk f`
delivered into an S frame goes to the C fast-path test, as the instance does,
since its instance is not written `△ △ w` (`sTail_sim`). -/
theorem sDeliver_nk (f b x : Val) (rest : List SFrame) :
    sDeliver (.nk f) (.s b x :: rest) = sTail (.nk f) b x rest (.ret (.nk f) (.s b x :: rest)) := by
  simp only [sDeliver, kProbe_nk]

theorem sTail_sim {v b : Val} (x : Val) (rest : List SFrame) (hv : kProbe v = .no) :
    Sim (.ret v (.s b x :: rest)) 0 (sTail v b x rest (.ret v (.s b x :: rest))).2
      (sTail v b x rest (.ret v (.s b x :: rest))).1.machine := by
  unfold sTail
  split
  · rename_i u hb
    refine .of_eq fun σ φ => ?_
    simp only [instM, instSt, List.map_cons, instF, Outcome.machine]
    rw [kProbe_yes hb, deliver_s_bk (kProbe_no hv)]
  · rename_i hb
    refine .of_eq fun σ φ => ?_
    simp only [instM, instSt, List.map_cons, instF, Outcome.machine]
    rw [deliver_s_bnk (kProbe_no hv) (kProbe_no hb)]
  · rename_i bl hb
    split
    · exact sim_call_second x rest hv
    · rw [Outcome.ofBlk_machine]; exact .refl _

theorem sDeliver_sim : ∀ (st : List SFrame) (v : Val),
    Sim (.ret v st) 0 (sDeliver v st).2 (sDeliver v st).1.machine
  | [], v => .of_eq fun _ _ => rfl
  | .to _ :: _, v => .of_eq fun _ _ => rfl
  | .res _ :: _, v => .of_eq fun _ _ => rfl
  | .s b x :: rest, v => by
    simp only [sDeliver]
    split
    · rename_i w hv
      have h0 : Sim (.ret v (.s b x :: rest)) 0 [] (.ret w rest) := .of_eq fun σ φ => by
        simp only [instM, instSt, List.map_cons, instF]
        rw [kProbe_yes hv]
        rfl
      exact (h0.trans (sDeliver_sim rest w)).cast_calls (by simp)
    · rename_i hv
      exact sTail_sim x rest hv
    · exact sDiscard_sim x rest _

theorem sSettleF_sim : ∀ (n : Nat) (m : SMachine), Sim m 0 (sSettleF n m).2 (sSettleF n m).1.machine
  | 0, m => .refl m
  | _ + 1, .done v => .refl _
  | n + 1, .ret v st => by
    have h1 := sDeliver_sim st v
    simp only [sSettleF]
    rcases e : sDeliver v st with ⟨o, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact h1.trans (sSettleF_sim n m')
    | need s m' => exact h1
    | stuck w m' => exact h1
  | n + 1, .run f x st => by
    simp only [sSettleF]
    split
    · rename_i hf
      have h0 : Sim (.run f x st) 0 [] (.ret (mkStem x) st) := .of_settle fun σ φ => by
        simp only [instM]
        rw [view_leaf hf, mSettle_leaf, inst_mkStem]
      exact (h0.trans (sSettleF_sim n _)).cast_calls (by simp)
    · rename_i u hf
      have h0 : Sim (.run f x st) 0 [] (.ret (mkFork u x) st) := .of_settle fun σ φ => by
        simp only [instM]
        rw [view_stem hf, mSettle_stem, inst_mkFork]
      exact (h0.trans (sSettleF_sim n _)).cast_calls (by simp)
    · exact .refl _

theorem sSettle_sim (m : SMachine) : Sim m 0 (sSettle m).2 (sSettle m).1.machine :=
  sSettleF_sim _ m

theorem sDispatchR_sim (f x : Val) (st : List SFrame) :
    Sim (.run f x st) (sDispatchR f x st).steps (sDispatchR f x st).calls
      (sDispatchR f x st).out.machine := by
  unfold sDispatchR
  split
  · split
    · exact sim_call f x st
    · rw [Outcome.ofBlk_machine]; exact .refl _
  · rename_i a b hf
    split
    · rw [Outcome.ofBlk_machine]; exact .refl _
    · rename_i ha
      refine .one fun σ φ => ?_
      have := MReach.fork (inst σ φ a) (inst σ φ b) (inst σ φ x) (instSt σ φ st)
      simp only [instM, Outcome.machine, view_fork hf, view_leaf ha] at this ⊢
      exact this
    · rename_i c ha
      split
      · rename_i v hc
        refine .one fun σ φ => ?_
        have := MReach.fork (.stem (inst σ φ c)) (inst σ φ b) (inst σ φ x) (instSt σ φ st)
        simp only [instM, instSt, List.map_cons, instF, Outcome.machine, view_fork hf,
          view_stem ha, kProbe_yes hc, dispatch_kc] at this ⊢
        exact this
      · rename_i hc
        refine .one fun σ φ => ?_
        have := MReach.fork (.stem (inst σ φ c)) (inst σ φ b) (inst σ φ x) (instSt σ φ st)
        simp only [instM, instSt, List.map_cons, instF, Outcome.machine, view_fork hf,
          view_stem ha, dispatch_nkc (kProbe_no hc)] at this ⊢
        exact this
      · split
        · exact sim_call_first x st hf ha
        · rw [Outcome.ofBlk_machine]; exact .refl _
    · rename_i a1 a2 ha
      split
      · rename_i hx
        refine .one fun σ φ => ?_
        have := MReach.fork (.fork (inst σ φ a1) (inst σ φ a2)) (inst σ φ b) (inst σ φ x) (instSt σ φ st)
        simp only [instM, Outcome.machine, view_fork hf, view_fork ha, view_leaf hx] at this ⊢
        exact this
      · rename_i u hx
        refine .one fun σ φ => ?_
        have := MReach.fork (.fork (inst σ φ a1) (inst σ φ a2)) (inst σ φ b) (inst σ φ x) (instSt σ φ st)
        simp only [instM, Outcome.machine, view_fork hf, view_fork ha, view_stem hx] at this ⊢
        exact this
      · rename_i u v hx
        refine .one fun σ φ => ?_
        have := MReach.fork (.fork (inst σ φ a1) (inst σ φ a2)) (inst σ φ b) (inst σ φ x) (instSt σ φ st)
        simp only [instM, instSt, List.map_cons, instF, Outcome.machine, view_fork hf, view_fork ha,
          view_fork hx] at this ⊢
        exact this
      · split
        · rename_i _ hid
          refine .one fun σ φ => ?_
          simp only [idBranches, Bool.and_eq_true, beq_iff_eq] at hid
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hid
          have := MReach.ident (inst σ φ x) (instSt σ φ st)
          simp only [instM, Outcome.machine, view_fork hf, view_fork ha, inst] at this ⊢
          exact this
        · rw [Outcome.ofBlk_machine]; exact .refl _
  · exact .refl _

theorem sDispatch_sim (f x : Val) (st : List SFrame) :
    Sim (.run f x st) (sDispatch f x st).steps (sDispatch f x st).calls
      (sDispatch f x st).out.machine := by
  unfold sDispatch
  split
  · exact sim_call f x st
  · exact sDispatchR_sim f x st

/-- **The run lemma, per rule.** One symbolic step, from `m` to the state its
outcome holds, is matched by every instance: the concrete machine takes
exactly the counted dispatches plus what disp charges for the calls. -/
theorem smStep_sim (m : SMachine) :
    Sim m (smStep m).steps (smStep m).calls (smStep m).out.machine := by
  unfold smStep
  have hs := sSettle_sim m
  split
  · rename_i f x st cs e
    rw [e] at hs
    exact (hs.trans (sDispatch_sim f x st)).cast (by simp)
  · rename_i o cs _ e
    rw [e] at hs
    exact hs

/-- **The run lemma along the trace.** -/
theorem smRun_sim : ∀ (n : Nat) (m : SMachine),
    Sim m (smRun n m).steps (smRun n m).calls (smRun n m).out.machine
  | 0, m => .refl m
  | _ + 1, .done v => .refl _
  | n + 1, .run f x st => by
    have h1 := smStep_sim (.run f x st)
    simp only [smRun]
    rcases e : smStep (.run f x st) with ⟨o, d, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact h1.trans (smRun_sim n m')
    | need s m' => exact h1
    | stuck w m' => exact h1
  | n + 1, .ret v st => by
    have h1 := smStep_sim (.ret v st)
    simp only [smRun]
    rcases e : smStep (.ret v st) with ⟨o, d, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact h1.trans (smRun_sim n m')
    | need s m' => exact h1
    | stuck w m' => exact h1

/-! ### Lockstep: a dispatch is the concrete step, exactly -/

/-- The identity pass: the identity triage dispatched on an argument without a
shape. Its count is exact, but the concrete step leaves the rebuilding of the
argument (a leaf or stem head) to the next settling. -/
def idPass (f x : Val) : Bool :=
  match view f with
  | some (.fork a b) =>
    match view a with
    | some (.fork a1 a2) => idBranches a1 a2 b && (view x).isNone
    | _ => false
  | _ => false

/-- Whether a step's dispatch is the identity pass. -/
def idStep (m : SMachine) : Bool :=
  match sSettle m with
  | (.live (.run f x _), _) => idPass f x
  | _ => false

theorem sDispatchR_exact {σ φ} (f x : Val) (st : List SFrame) (h1 : (sDispatchR f x st).steps = 1)
    (h2 : (sDispatchR f x st).calls = []) (hI : idPass f x = false) :
    mDispatch (instM σ φ (.run f x st)) = instM σ φ (sDispatchR f x st).out.machine := by
  revert h1 h2
  unfold sDispatchR
  split
  · split
    · intro h; cases h
    · intro h; cases h
  · rename_i a b hf
    split
    · intro h; cases h
    · rename_i ha
      intro _ _
      simp only [instM, Outcome.machine, view_fork hf, view_leaf ha]
      rfl
    · rename_i c ha
      split
      · rename_i v hc
        intro _ _
        simp only [instM, instSt, List.map_cons, instF, Outcome.machine, view_fork hf,
          view_stem ha, kProbe_yes hc, dispatch_kc]
      · rename_i hc
        intro _ _
        simp only [instM, instSt, List.map_cons, instF, Outcome.machine, view_fork hf,
          view_stem ha, dispatch_nkc (kProbe_no hc)]
      · split
        · intro _ h; cases h
        · intro h; cases h
    · rename_i a1 a2 ha
      split
      · rename_i hx
        intro _ _
        simp only [instM, Outcome.machine, view_fork hf, view_fork ha, view_leaf hx]
        rfl
      · rename_i u hx
        intro _ _
        simp only [instM, Outcome.machine, view_fork hf, view_fork ha, view_stem hx]
        rfl
      · rename_i u v hx
        intro _ _
        simp only [instM, instSt, List.map_cons, instF, Outcome.machine, view_fork hf, view_fork ha,
          view_fork hx]
        rfl
      · rename_i hx
        split
        · rename_i hid
          simp [idPass, hf, ha, hx, hid] at hI
        · intro h; cases h
  · intro h; cases h

theorem sDispatch_exact {σ φ} (f x : Val) (st : List SFrame) (h1 : (sDispatch f x st).steps = 1)
    (h2 : (sDispatch f x st).calls = []) (hI : idPass f x = false) :
    mDispatch (instM σ φ (.run f x st)) = instM σ φ (sDispatch f x st).out.machine := by
  by_cases hc : nfCall f x = true
  · simp [sDispatch, hc] at h1
  · simp only [sDispatch, hc, Bool.false_eq_true, ite_false] at h1 h2 ⊢
    exact sDispatchR_exact f x st h1 h2 hI

/-- **Lockstep.** A symbolic step that counts one dispatch, makes no call and
is not the identity pass is the concrete step of every instance, exactly:
`m_step` of the instance is the instance of the next symbolic state (not only
up to settling). The identity pass is exact up to settling
(`smStep_lockstep_settle`). -/
theorem smStep_lockstep {m m' : SMachine} (h : smStep m = ⟨.live m', 1, []⟩) (hI : idStep m = false)
    (σ φ) : mStep (instM σ φ m) = instM σ φ m' := by
  have hs := sSettle_sim m
  unfold smStep at h
  split at h
  · rename_i f x st cs e
    simp only [SRun.mk.injEq] at h
    obtain ⟨ho, hd, hc⟩ := h
    obtain ⟨hcs, hds⟩ := List.append_eq_nil_iff.1 hc
    subst hcs
    rw [e] at hs
    have hset : mSettle (instM σ φ m) = mSettle (instM σ φ (.run f x st)) := by
      have := ((hs σ φ).1 (answers_nil σ φ)).1
      simpa [mAdvance, charges_nil, Outcome.machine] using this
    have hsett := sSettle_settled m (by rw [e])
    have hI' : idPass f x = false := by simpa [idStep, e] using hI
    have hex := sDispatch_exact (σ := σ) (φ := φ) f x st hd hds hI'
    rw [ho] at hex
    rw [mStep, hset]
    -- the settled head is a fork, so the concrete settle is the identity
    cases hv : view f with
    | none =>
      by_cases hc : nfCall f x = true
      · simp [sDispatch, hc] at hd
      · simp only [sDispatch, hc, Bool.false_eq_true, ite_false] at hd
        simp [sDispatchR, hv] at hd; split at hd <;> cases hd
    | some sh =>
      cases sh with
      | leaf => exact absurd hv ((hsett (.known .leaf)).1)
      | stem a => exact absurd hv ((hsett a).2)
      | fork a b =>
        have : instM σ φ (.run f x st) = .run (.fork (inst σ φ a) (inst σ φ b)) (inst σ φ x) (instSt σ φ st) := by
          simp only [instM, view_fork hv]
        rw [this, mSettle_fork, ← this]
        exact hex
  · simp only [SRun.mk.injEq] at h
    omega

/-- **Lockstep up to settling**, for every live step that counts one dispatch
and makes no call, the identity pass included: `m_step` of the instance and
the instance of the next symbolic state settle to the same state. -/
theorem smStep_lockstep_settle {m m' : SMachine} (h : smStep m = ⟨.live m', 1, []⟩) (σ φ) :
    mSettle (mStep (instM σ φ m)) = mSettle (instM σ φ m') := by
  have hs := ((smStep_sim m) σ φ).1
  rw [h] at hs
  have := (hs (answers_nil σ φ)).1
  simpa [charges_nil, Outcome.machine, mAdvance_succ, mAdvance] using this

/-! ### What the run lemma says -/

/-- **A symbolic run stands for every instance.** If `φ` answers the run's
calls, the instance of the start reaches the instance of where the run stopped
in exactly the symbolic count plus what disp charges for the calls. -/
theorem smRun_sound (n : Nat) (m : SMachine) {σ φ} (hA : Answers σ φ (smRun n m).calls) :
    MReach (instM σ φ m) ((smRun n m).steps + charges σ φ (smRun n m).calls)
      (instM σ φ (smRun n m).out.machine) :=
  ((smRun_sim n m) σ φ).1 hA

/-- **Uniform cost.** A run that makes no calls costs every instance exactly
the symbolic count. -/
theorem smRun_uniform {n : Nat} {m : SMachine} (h : (smRun n m).calls = []) (σ φ) :
    MReach (instM σ φ m) (smRun n m).steps (instM σ φ (smRun n m).out.machine) := by
  have := smRun_sound n m (σ := σ) (φ := φ) (by rw [h]; exact answers_nil _ _)
  rw [h, charges_nil, Nat.add_zero] at this
  exact this

/-- **Against `EvalDisp`.** A symbolic run of `f x` to `Done v` is, for every
instance whose calls `φ` answers, disp's evaluation of the instance to the
instance of `v`, at the symbolic count plus the calls' charges. -/
theorem smRun_evalDisp {n : Nat} {f x v : Val} {k : Nat} {cs : List SCall}
    (h : smRun n (.run f x []) = ⟨.live (.done v), k, cs⟩) {σ φ} (hA : Answers σ φ cs) :
    EvalDisp (inst σ φ f) (inst σ φ x) (inst σ φ v) (k + charges σ φ cs) := by
  have := smRun_sound n (.run f x []) (σ := σ) (φ := φ) (by rw [h]; exact hA)
  rw [h] at this
  exact evalDisp_iff_reach.2 this

/-- With disp's own answers no hypothesis is needed: whenever disp's evaluator
finishes on the instance, its answer and count are the symbolic ones. -/
theorem smRun_evalDisp_truthful {n : Nat} {f x v : Val} {k : Nat} {cs : List SCall}
    (h : smRun n (.run f x []) = ⟨.live (.done v), k, cs⟩) {σ φ} (hT : Truthful φ)
    {R : Tree} {K : Nat} (hE : EvalDisp (inst σ φ f) (inst σ φ x) R K) :
    R = inst σ φ v ∧ K = k + charges σ φ cs := by
  have hS := (smRun_sim n (.run f x [])) σ φ
  rw [h] at hS
  have hM : Terminates (instM σ φ (.run f x [])) := ⟨K, R, (evalDisp_iff_reach.1 hE).1⟩
  exact hE.det (smRun_evalDisp h (hS.2 hT hM))

/-- The count of a call-free run is the same for every instance. -/
theorem smRun_evalDisp_uniform {n : Nat} {f x v : Val} {k : Nat}
    (h : smRun n (.run f x []) = ⟨.live (.done v), k, []⟩) (σ φ) :
    EvalDisp (inst σ φ f) (inst σ φ x) (inst σ φ v) k := by
  simpa [charges_nil] using smRun_evalDisp h (answers_nil σ φ)

/-! ## Need: a symbol at a shape position -/

/-- The symbols of a value. -/
def Val.syms : Val → List SymId
  | .known _ => []
  | .sym c n => [(c, n)]
  | .hstem a => a.syms
  | .hfork a b => a.syms ++ b.syms
  | .app f a => f.syms ++ a.syms
  | .nk f => f.syms

/-- The symbols of a frame. -/
def SFrame.syms : SFrame → List SymId
  | .to a => a.syms
  | .res f => f.syms
  | .s b x => b.syms ++ x.syms

/-- The symbols of a stack. -/
def stSyms : List SFrame → List SymId
  | [] => []
  | fr :: rest => fr.syms ++ stSyms rest

/-- The symbols of a state, in every register and frame. -/
def SMachine.syms : SMachine → List SymId
  | .done v => v.syms
  | .run f x st => f.syms ++ x.syms ++ stSyms st
  | .ret v st => v.syms ++ stSyms st

/-- A needed symbol, as `Need` reports it: it occurs in the state, and its
code has a split table, or is an arrow code (the K split, `Code.alts`). -/
def NeedOK : Outcome → Prop
  | .need s m => s ∈ m.syms ∧ s.1.hasAlts = true
  | _ => True

theorem view_syms_stem {v a : Val} (h : view v = some (.stem a)) : ∀ s ∈ a.syms, s ∈ v.syms := by
  cases v with
  | known t => cases t <;> simp only [view, Option.some.injEq, VShape.stem.injEq, reduceCtorEq] at h <;> subst h <;> simp [Val.syms]
  | hstem b => simp only [view, Option.some.injEq, VShape.stem.injEq] at h; subst h; exact fun _ h => h
  | _ => simp_all [view]

theorem view_syms_fork {v a b : Val} (h : view v = some (.fork a b)) :
    (∀ s ∈ a.syms, s ∈ v.syms) ∧ ∀ s ∈ b.syms, s ∈ v.syms := by
  cases v with
  | known t =>
    cases t <;> simp only [view, Option.some.injEq, VShape.fork.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Val.syms]
  | hfork c d =>
    simp only [view, Option.some.injEq, VShape.fork.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_right _ h⟩
  | _ => simp_all [view]

theorem block_need {v : Val} {s : SymId} (h : block v = .need s) :
    s ∈ v.syms ∧ s.1.splits = true := by
  cases v with
  | sym c n =>
    simp only [block] at h
    split at h
    · cases h; exact ⟨List.mem_singleton_self _, ‹_›⟩
    · cases h
  | _ => simp [block] at h

theorem kProbe_need {v : Val} {s : SymId} (h : kProbe v = .blk (.need s)) :
    s ∈ v.syms ∧ s.1.splits = true := by
  cases hv : view v with
  | none =>
    simp only [kProbe, hv] at h
    split at h
    · cases h
    · simp only [Probe.blk.injEq] at h; exact block_need h
  | some sh =>
    cases sh with
    | leaf => simp [kProbe, hv] at h
    | stem a => simp [kProbe, hv] at h
    | fork a w =>
      cases ha : view a with
      | none =>
        simp only [kProbe, hv, ha, Probe.blk.injEq] at h
        obtain ⟨h1, h2⟩ := block_need h
        exact ⟨(view_syms_fork hv).1 _ h1, h2⟩
      | some sh' => cases sh' <;> simp [kProbe, hv, ha] at h

theorem needOK_ofBlk {b : Blk} {m : SMachine}
    (h : ∀ s, b = .need s → s ∈ m.syms ∧ s.1.splits = true) : NeedOK (.ofBlk b m) := by
  cases b with
  | need s => exact ⟨(h s rfl).1, by simp [Code.hasAlts, (h s rfl).2]⟩
  | stuck _ => trivial

theorem mem_ret_head {v : Val} {st : List SFrame} {s : SymId} (h : s ∈ v.syms) :
    s ∈ (SMachine.ret v st).syms := List.mem_append_left _ h

theorem mem_ret_b {v b x : Val} {st : List SFrame} {s : SymId} (h : s ∈ b.syms) :
    s ∈ (SMachine.ret v (.s b x :: st)).syms := by
  simp [SMachine.syms, stSyms, SFrame.syms, h]

theorem sTail_need (v b x : Val) (rest : List SFrame) :
    NeedOK (sTail v b x rest (.ret v (.s b x :: rest))).1 := by
  unfold sTail
  split
  · trivial
  · trivial
  · rename_i bl hb
    split
    · trivial
    · refine needOK_ofBlk fun s e => ?_
      subst e
      obtain ⟨h1, h2⟩ := kProbe_need hb
      exact ⟨mem_ret_b h1, h2⟩

theorem sDiscard_need (v b x : Val) (rest : List SFrame) (bl : Blk)
    (hbl : ∀ s, bl = .need s → s ∈ (SMachine.ret v (.s b x :: rest)).syms ∧ s.1.splits = true) :
    NeedOK (sDiscard v b rest bl (.ret v (.s b x :: rest))).1 := by
  unfold sDiscard
  split
  · split
    · trivial
    · exact needOK_ofBlk hbl
  · split
    · rename_i c n
      split
      · rename_i hc
        exact ⟨mem_ret_head (by simp [Val.syms]), by simp [Code.hasAlts, hc]⟩
      · exact needOK_ofBlk hbl
    · exact needOK_ofBlk hbl

theorem sDeliver_need : ∀ (st : List SFrame) (v : Val), NeedOK (sDeliver v st).1
  | [], _ => trivial
  | .to _ :: _, _ => trivial
  | .res _ :: _, _ => trivial
  | .s b x :: rest, v => by
    simp only [sDeliver]
    split
    · exact sDeliver_need rest _
    · exact sTail_need v b x rest
    · rename_i bl hv
      refine sDiscard_need v b x rest bl fun s e => ?_
      subst e
      obtain ⟨h1, h2⟩ := kProbe_need hv
      exact ⟨mem_ret_head h1, h2⟩

theorem sSettleF_need : ∀ (n : Nat) (m : SMachine), NeedOK (sSettleF n m).1
  | 0, _ => trivial
  | _ + 1, .done _ => trivial
  | n + 1, .ret v st => by
    have h1 := sDeliver_need st v
    simp only [sSettleF]
    rcases e : sDeliver v st with ⟨o, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact sSettleF_need n m'
    | need s m' => exact h1
    | stuck w m' => trivial
  | n + 1, .run f x st => by
    simp only [sSettleF]
    split
    · exact sSettleF_need n _
    · exact sSettleF_need n _
    · trivial

theorem sDispatchR_need (f x : Val) (st : List SFrame) : NeedOK (sDispatchR f x st).out := by
  have hf' : ∀ s ∈ f.syms, s ∈ (SMachine.run f x st).syms := fun s h => by
    simp [SMachine.syms, h]
  have hx' : ∀ s ∈ x.syms, s ∈ (SMachine.run f x st).syms := fun s h => by
    simp [SMachine.syms, h]
  unfold sDispatchR
  split
  · split
    · trivial
    · refine needOK_ofBlk fun s e => ?_
      obtain ⟨h1, h2⟩ := block_need e
      exact ⟨hf' _ h1, h2⟩
  · rename_i a b hf
    have ha' := (view_syms_fork hf).1
    split
    · refine needOK_ofBlk fun s e => ?_
      obtain ⟨h1, h2⟩ := block_need e
      exact ⟨hf' _ (ha' _ h1), h2⟩
    · trivial
    · rename_i c ha
      split
      · trivial
      · trivial
      · rename_i bl hc
        split
        · trivial
        · refine needOK_ofBlk fun s e => ?_
          subst e
          obtain ⟨h1, h2⟩ := kProbe_need hc
          exact ⟨hf' _ (ha' _ (view_syms_stem ha _ h1)), h2⟩
    · split
      · trivial
      · trivial
      · trivial
      · split
        · trivial
        · refine needOK_ofBlk fun s e => ?_
          obtain ⟨h1, h2⟩ := block_need e
          exact ⟨hx' _ h1, h2⟩
  · trivial

theorem sDispatch_need (f x : Val) (st : List SFrame) : NeedOK (sDispatch f x st).out := by
  unfold sDispatch
  split
  · trivial
  · exact sDispatchR_need f x st

/-- **A `Need` names a symbol of the state with alternatives (`Code.alts`).** The shape
positions are the head (`view f`), the head's left child, the first branch of
an S step and its left child (the `kc` test), the triage argument, and, at
delivery into an S frame, the delivered value and its left child (the
K-discard) and the second branch and its left child (the C fast-path). -/
theorem smStep_need (m : SMachine) : NeedOK (smStep m).out := by
  unfold smStep
  have hs := sSettleF_need (m.weight + 1) m
  split
  · exact sDispatch_need _ _ _
  · rename_i o cs _ e
    unfold sSettle at e
    rw [e] at hs
    exact hs

theorem smRun_need : ∀ (n : Nat) (m : SMachine), NeedOK (smRun n m).out
  | 0, _ => trivial
  | _ + 1, .done _ => trivial
  | n + 1, .run f x st => by
    have h1 := smStep_need (.run f x st)
    simp only [smRun]
    rcases e : smStep (.run f x st) with ⟨o, d, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact smRun_need n m'
    | need s m' => exact h1
    | stuck w m' => trivial
  | n + 1, .ret v st => by
    have h1 := smStep_need (.ret v st)
    simp only [smRun]
    rcases e : smStep (.ret v st) with ⟨o, d, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact smRun_need n m'
    | need s m' => exact h1
    | stuck w m' => trivial

/-! ## Resumption: substituting an alternative everywhere -/

/-- `subst`: replace a symbol by a value, rebuilding canonically. -/
def substV (s : SymId) (alt : Val) : Val → Val
  | .known t => .known t
  | .sym c n => if (c, n) = s then alt else .sym c n
  | .hstem a => mkStem (substV s alt a)
  | .hfork a b => mkFork (substV s alt a) (substV s alt b)
  | .app f a => .app (substV s alt f) (substV s alt a)
  | .nk f => .nk (substV s alt f)

/-- `subst` in a frame. -/
def substF (s : SymId) (alt : Val) : SFrame → SFrame
  | .to a => .to (substV s alt a)
  | .res f => .res (substV s alt f)
  | .s b x => .s (substV s alt b) (substV s alt x)

/-- `subst` in every register and every frame of a state. -/
def substM (s : SymId) (alt : Val) : SMachine → SMachine
  | .done v => .done (substV s alt v)
  | .run f x st => .run (substV s alt f) (substV s alt x) (st.map (substF s alt))
  | .ret v st => .ret (substV s alt v) (st.map (substF s alt))

/-- A filling updated at one symbol. -/
def upd (σ : Code → Nat → Tree) (s : SymId) (t : Tree) : Code → Nat → Tree :=
  fun c n => if (c, n) = s then t else σ c n

section
variable {σ σ' : Code → Nat → Tree} {φ : Tree → Tree → Tree × Nat}

theorem inst_subst (s : SymId) (alt : Val) :
    ∀ v, inst σ φ (substV s alt v) = inst (upd σ s (inst σ φ alt)) φ v
  | .known _ => rfl
  | .sym c n => by
    simp only [substV, inst, upd]
    split <;> rfl
  | .hstem a => by simp only [substV, inst, inst_mkStem, inst_subst s alt a]
  | .hfork a b => by simp only [substV, inst, inst_mkFork, inst_subst s alt a, inst_subst s alt b]
  | .app f a => by simp only [substV, inst, inst_subst s alt f, inst_subst s alt a]
  | .nk f => by simp only [substV, inst, inst_subst s alt f]

theorem instSt_subst (s : SymId) (alt : Val) (st : List SFrame) :
    instSt σ φ (st.map (substF s alt)) = instSt (upd σ s (inst σ φ alt)) φ st := by
  induction st with
  | nil => rfl
  | cons fr rest ih =>
    simp only [instSt, List.map_cons] at ih ⊢
    rw [ih]
    cases fr <;> simp [substF, instF, inst_subst]

/-- Substituting an alternative is instantiating the symbol by its instance. -/
theorem instM_subst (s : SymId) (alt : Val) (m : SMachine) :
    instM σ φ (substM s alt m) = instM (upd σ s (inst σ φ alt)) φ m := by
  cases m <;> simp [substM, instM, inst_subst, instSt_subst]

theorem inst_congr : ∀ (v : Val), (∀ s ∈ v.syms, σ s.1 s.2 = σ' s.1 s.2) → inst σ φ v = inst σ' φ v
  | .known _, _ => rfl
  | .sym c n, h => h (c, n) (List.mem_singleton_self _)
  | .hstem a, h => by simp only [inst]; rw [inst_congr a h]
  | .hfork a b, h => by
    simp only [inst]
    rw [inst_congr a fun s hs => h s (List.mem_append_left _ hs),
      inst_congr b fun s hs => h s (List.mem_append_right _ hs)]
  | .app f a, h => by
    simp only [inst]
    rw [inst_congr f fun s hs => h s (List.mem_append_left _ hs),
      inst_congr a fun s hs => h s (List.mem_append_right _ hs)]
  | .nk f, h => by simp only [inst]; rw [inst_congr f h]

theorem instSt_congr : ∀ (st : List SFrame), (∀ s ∈ stSyms st, σ s.1 s.2 = σ' s.1 s.2) →
    instSt σ φ st = instSt σ' φ st
  | [], _ => rfl
  | fr :: rest, h => by
    have h1 : ∀ s ∈ fr.syms, σ s.1 s.2 = σ' s.1 s.2 := fun s hs => h s (List.mem_append_left _ hs)
    have h2 := instSt_congr rest fun s hs => h s (List.mem_append_right _ hs)
    simp only [instSt, List.map_cons] at h2 ⊢
    rw [h2]
    congr 1
    cases fr with
    | to a => simp only [instF]; rw [inst_congr a h1]
    | res f => simp only [instF]; rw [inst_congr f h1]
    | s b x =>
      simp only [instF]
      rw [inst_congr b fun s hs => h1 s (List.mem_append_left _ hs),
        inst_congr x fun s hs => h1 s (List.mem_append_right _ hs)]

/-- The instance of a state depends only on the filling of its symbols. -/
theorem instM_congr (m : SMachine) (h : ∀ s ∈ m.syms, σ s.1 s.2 = σ' s.1 s.2) :
    instM σ φ m = instM σ' φ m := by
  cases m with
  | done v => simp only [instM]; rw [inst_congr v h]
  | run f x st =>
    simp only [instM]
    simp only [SMachine.syms, List.mem_append] at h
    rw [inst_congr f fun s hs => h s (.inl (.inl hs)), inst_congr x fun s hs => h s (.inl (.inr hs)),
      instSt_congr st fun s hs => h s (.inr hs)]
  | ret v st =>
    simp only [instM]
    simp only [SMachine.syms, List.mem_append] at h
    rw [inst_congr v fun s hs => h s (.inl hs), instSt_congr st fun s hs => h s (.inr hs)]

end

/-! ### Split tables -/

/-- The split table of a code, with fresh names from `k` (the confirmer's
`table`): `Nat`: `zero | succ n'`; `Bool`: `true | false`; `Tree`:
`△ | △ u | △ u w`. An arrow code has none (its symbols are split by `Code.alts`, the K split). -/
def Code.table : Code → Nat → Option (List Val)
  | .nat, k => some [.known .leaf, .hfork (.known .leaf) (.sym .nat k)]
  | .bool, _ => some [.known .leaf, .known (.stem .leaf)]
  | .tree, k => some [.known .leaf, .hstem (.sym .tree k), .hfork (.sym .tree k) (.sym .tree (k + 1))]
  | .arr _ _, _ => none
  | .quot _ _, _ => none

theorem Code.table_some {c : Code} {k : Nat} : c.splits = true → ∃ alts, c.table k = some alts := by
  cases c <;> simp [Code.splits, Code.table]

/-- Every typed instance of an alternative is a member of the code. -/
theorem table_sound {c : Code} {k : Nat} {alts : List Val} (h : c.table k = some alts)
    {alt : Val} (ha : alt ∈ alts) {σ φ} (hσ : Typed σ) : c.Mem (inst σ φ alt) := by
  cases c <;> simp only [Code.table, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  · rcases ha with rfl | rfl
    · exact IsNat.zero
    · exact IsNat.succ (hσ .nat k)
  · rcases ha with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · trivial

theorem upd_same (σ : Code → Nat → Tree) (s : SymId) (t : Tree) : upd σ s t s.1 s.2 = t := by
  simp [upd]

theorem upd_other {σ : Code → Nat → Tree} {s : SymId} {t : Tree} {c : Code} {n : Nat}
    (h : (c, n) ≠ s) : upd σ s t c n = σ c n := by
  simp [upd, h]

theorem typed_upd {σ : Code → Nat → Tree} (hσ : Typed σ) {s : SymId} {t : Tree} (ht : s.1.Mem t) :
    Typed (upd σ s t) := by
  intro c n
  by_cases e : (c, n) = s
  · subst e; rw [upd_same]; exact ht
  · rw [upd_other e]; exact hσ c n

/-- **The table covers its code.** Every member of the code is a typed
instance of an alternative, by a filling that agrees with any given one below
the fresh names. -/
theorem table_cover {c : Code} {k : Nat} {alts : List Val} (h : c.table k = some alts)
    {t : Tree} (ht : c.Mem t) {σ φ} (hσ : Typed σ) :
    ∃ alt ∈ alts, ∃ σ', Typed σ' ∧ (∀ c' n, n < k → σ' c' n = σ c' n) ∧ inst σ' φ alt = t := by
  cases c <;> simp only [Code.table, Option.some.injEq, reduceCtorEq] at h
  · subst h
    cases ht with
    | zero => exact ⟨_, List.mem_cons_self .., σ, hσ, fun _ _ _ => rfl, rfl⟩
    | @succ n hn =>
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), upd σ (.nat, k) n,
        typed_upd hσ hn, fun c' n' hn' => upd_other (by intro e; cases e; omega), ?_⟩
      simp [inst, upd]
  · subst h
    rcases ht with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., σ, hσ, fun _ _ _ => rfl, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), σ, hσ, fun _ _ _ => rfl, rfl⟩
  · subst h
    match t with
    | .leaf => exact ⟨_, List.mem_cons_self .., σ, hσ, fun _ _ _ => rfl, rfl⟩
    | .stem a =>
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), upd σ (.tree, k) a,
        typed_upd hσ (s := (.tree, k)) trivial, fun c' n' hn' => upd_other (by intro e; cases e; omega), ?_⟩
      simp [inst, upd]
    | .fork a b =>
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        upd (upd σ (.tree, k) a) (.tree, k + 1) b,
        typed_upd (s := (.tree, k + 1)) (typed_upd hσ (s := (.tree, k)) trivial) trivial, fun c' n' hn' => ?_, ?_⟩
      · rw [upd_other (by intro e; cases e; omega), upd_other (by intro e; cases e; omega)]
      · simp [inst, upd]

/-- **The alternatives are disjoint.** Two alternatives with a common instance
are the same alternative. -/
theorem table_disjoint {c : Code} {k : Nat} {alts : List Val} (h : c.table k = some alts)
    {a1 a2 : Val} (h1 : a1 ∈ alts) (h2 : a2 ∈ alts) {σ1 σ2 φ}
    (e : inst σ1 φ a1 = inst σ2 φ a2) : a1 = a2 := by
  cases c <;> simp only [Code.table, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | simp [inst] at e
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | rfl | simp [inst] at e
  · rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first | rfl | simp [inst] at e

/-- Fresh names: every symbol of the state is named below `k`. -/
def Fresh (k : Nat) (m : SMachine) : Prop := ∀ s ∈ m.syms, s.2 < k

/-- The least name above every name in the state. -/
def freshK (m : SMachine) : Nat := (m.syms.map Prod.snd).foldr max 0 + 1

theorem le_foldr_max : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max l a h) (Nat.le_max_right _ _)

theorem fresh_freshK (m : SMachine) : Fresh (freshK m) m := by
  intro s hs
  have := le_foldr_max _ _ (List.mem_map_of_mem (f := Prod.snd) hs)
  unfold freshK; omega

/-- `σ'` fills the alternative `alt` of the split of `s` as `σ` fills `s`, and
agrees with `σ` on every other symbol named below `k`. -/
def BranchInst (σ : Code → Nat → Tree) (φ : Tree → Tree → Tree × Nat) (s : SymId) (k : Nat)
    (alt : Val) (σ' : Code → Nat → Tree) : Prop :=
  Typed σ' ∧ inst σ' φ alt = σ s.1 s.2 ∧ ∀ c n, (c, n) ≠ s → n < k → σ' c n = σ c n

/-- **A branch's instance is the original's.** -/
theorem split_inst {σ σ' φ} {s : SymId} {k : Nat} {alt : Val} {m : SMachine} (hk : Fresh k m)
    (h : BranchInst σ φ s k alt σ') : instM σ' φ (substM s alt m) = instM σ φ m := by
  rw [instM_subst, h.2.1]
  refine instM_congr m fun s' hs' => ?_
  by_cases e : (s'.1, s'.2) = s
  · rw [show s' = s from e]; exact upd_same _ _ _
  · rw [upd_other e]; exact h.2.2 _ _ e (hk s' hs')

/-- **Every typed instance of the original is an instance of a branch.** -/
theorem split_cover {σ φ} (hσ : Typed σ) {s : SymId} {k : Nat} {alts : List Val}
    (h : s.1.table k = some alts) : ∃ alt ∈ alts, ∃ σ', BranchInst σ φ s k alt σ' := by
  obtain ⟨alt, ha, σ', hσ', hag, e⟩ := table_cover h (hσ s.1 s.2) hσ (φ := φ)
  exact ⟨alt, ha, σ', hσ', e, fun c n _ hn => hag c n hn⟩

/-- **Of exactly one branch.** -/
theorem split_unique {σ φ} {s : SymId} {k : Nat} {alts : List Val} (h : s.1.table k = some alts)
    {a1 a2 : Val} (h1 : a1 ∈ alts) (h2 : a2 ∈ alts) {σ1 σ2}
    (b1 : BranchInst σ φ s k a1 σ1) (b2 : BranchInst σ φ s k a2 σ2) : a1 = a2 :=
  table_disjoint h h1 h2 (b1.2.1.trans b2.2.1.symm)

/-- **Every typed instance of a branch is an instance of the original.** -/
theorem split_back {σ' φ} (hσ' : Typed σ') {s : SymId} {k : Nat} {alts : List Val}
    (h : s.1.table k = some alts) {alt : Val} (ha : alt ∈ alts) (m : SMachine) :
    ∃ σ, Typed σ ∧ instM σ φ m = instM σ' φ (substM s alt m) :=
  ⟨upd σ' s (inst σ' φ alt), typed_upd hσ' (table_sound h ha hσ'), (instM_subst s alt m).symm⟩

/-! ### The K split of a function symbol -/

/-- A member of every code: `△` for data, a constant function into the
codomain's member for an arrow. -/
def Code.dflt : Code → Tree
  | .arr _ c => .fork .leaf c.dflt
  | .quot b _ => b.dflt
  | _ => .leaf

theorem Code.mem_dflt : ∀ c : Code, c.Mem c.dflt
  | .nat => IsNat.zero
  | .bool => .inl rfl
  | .tree => trivial
  | .arr _ c => fun x _ r _ h => by
    obtain ⟨rfl, _⟩ := h.det (.k c.dflt x)
    exact Code.mem_dflt c
  | .quot b _ => Code.mem_dflt b

/-- **The alternatives of a split**, with fresh names from `k`: a code's split
table, or, at an arrow code `d → c`, **the K split** `△ △ w | nk f`, with `w` a
symbol of the codomain and `f` a function symbol of the same code: the filling
is a constant function into `c`, or it is not written `△ △ w`. The second case
keeps the function opaque, and the K-discard test on it is decided (`kProbe`,
`Val.isNK`). -/
def Code.alts : Code → Nat → Option (List Val)
  | .arr d c, k => some [.hfork (.known .leaf) (.sym c k), .nk (.sym (.arr d c) k)]
  | c, k => c.table k

theorem Code.alts_some {c : Code} {k : Nat} (h : c.hasAlts = true) : ∃ alts, c.alts k = some alts := by
  cases c <;> simp_all [Code.hasAlts, Code.splits, Code.isArr, Code.alts, Code.table]

/-- A split table is a list of alternatives. -/
theorem Code.alts_of_table {c : Code} {k : Nat} {alts : List Val} (h : c.table k = some alts) :
    c.alts k = some alts := by
  cases c <;> simp_all [Code.alts, Code.table]

/-- Off arrow codes the alternatives are the split table. -/
theorem Code.table_of_alts {c : Code} {k : Nat} {alts : List Val} (hc : c.isArr = false)
    (h : c.alts k = some alts) : c.table k = some alts := by
  cases c <;> simp_all [Code.alts, Code.isArr]

/-- Every typed instance of an alternative is a member of the code. -/
theorem alts_sound {c : Code} {k : Nat} {alts : List Val} (h : c.alts k = some alts)
    {alt : Val} (ha : alt ∈ alts) {σ φ} (hσ : Typed σ) : c.Mem (inst σ φ alt) := by
  cases c with
  | arr d c =>
    simp only [Code.alts, Option.some.injEq] at h
    subst h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · intro x _ r j hE
      obtain ⟨rfl, _⟩ := hE.det (.k _ x)
      exact hσ c k
    · intro x hx r j hE
      exact hσ (.arr d c) k x hx r j ((kfree_eval _ _ _ _).1 hE)
  | _ => exact table_sound (Code.table_of_alts rfl h) ha hσ

/-- **The alternatives cover the code**: every member is a typed instance of an
alternative, by a filling that agrees with any given one below the fresh names.
At an arrow code: a member written `△ △ w` has `w` in the codomain (every
domain has a member, `Code.mem_dflt`); any other member is its own `kfree`. -/
theorem alts_cover {c : Code} {k : Nat} {alts : List Val} (h : c.alts k = some alts)
    {t : Tree} (ht : c.Mem t) {σ φ} (hσ : Typed σ) :
    ∃ alt ∈ alts, ∃ σ', Typed σ' ∧ (∀ c' n, n < k → σ' c' n = σ c' n) ∧ inst σ' φ alt = t := by
  cases c with
  | arr d c =>
    simp only [Code.alts, Option.some.injEq] at h
    subst h
    rcases isKLit_cases t with hk | ⟨w, rfl⟩
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), upd σ (.arr d c, k) t,
        typed_upd hσ ht, fun c' n' hn' => upd_other (by intro e; cases e; omega), ?_⟩
      simp [inst, upd, kfree_of_not hk]
    · have hw : c.Mem w := ht d.dflt (Code.mem_dflt d) w 1 (.k w _)
      refine ⟨_, List.mem_cons_self .., upd σ (c, k) w, typed_upd hσ hw,
        fun c' n' hn' => upd_other (by intro e; cases e; omega), ?_⟩
      simp [inst, upd]
  | _ => exact table_cover (Code.table_of_alts rfl h) ht hσ

/-- **The alternatives are disjoint**, for every filling: a constant function
is written `△ △ w`, and `kfree` never is. -/
theorem alts_disjoint {c : Code} {k : Nat} {alts : List Val} (h : c.alts k = some alts)
    {a1 a2 : Val} (h1 : a1 ∈ alts) (h2 : a2 ∈ alts) {σ1 σ2 φ}
    (e : inst σ1 φ a1 = inst σ2 φ a2) : a1 = a2 := by
  cases c with
  | arr d c =>
    simp only [Code.alts, Option.some.injEq] at h
    subst h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · rfl
    · have := congrArg isKLit e
      simp only [inst, isKLit_kfree] at this
      simp [isKLit] at this
    · have := congrArg isKLit e
      simp only [inst, isKLit_kfree] at this
      simp [isKLit] at this
    · rfl
  | _ => exact table_disjoint (Code.table_of_alts rfl h) h1 h2 e

/-- **Every typed instance of a needing state is an instance of a branch**, for
a split table or the K split. -/
theorem split_cover_alts {σ φ} (hσ : Typed σ) {s : SymId} {k : Nat} {alts : List Val}
    (h : s.1.alts k = some alts) : ∃ alt ∈ alts, ∃ σ', BranchInst σ φ s k alt σ' := by
  obtain ⟨alt, ha, σ', hσ', hag, e⟩ := alts_cover h (hσ s.1 s.2) hσ (φ := φ)
  exact ⟨alt, ha, σ', hσ', e, fun c n _ hn => hag c n hn⟩

/-- **Of exactly one branch.** -/
theorem split_unique_alts {σ φ} {s : SymId} {k : Nat} {alts : List Val} (h : s.1.alts k = some alts)
    {a1 a2 : Val} (h1 : a1 ∈ alts) (h2 : a2 ∈ alts) {σ1 σ2}
    (b1 : BranchInst σ φ s k a1 σ1) (b2 : BranchInst σ φ s k a2 σ2) : a1 = a2 :=
  alts_disjoint h h1 h2 (b1.2.1.trans b2.2.1.symm)

/-- **Every typed instance of a branch is an instance of the original.** -/
theorem split_back_alts {σ' φ} (hσ' : Typed σ') {s : SymId} {k : Nat} {alts : List Val}
    (h : s.1.alts k = some alts) {alt : Val} (ha : alt ∈ alts) (m : SMachine) :
    ∃ σ, Typed σ ∧ instM σ φ m = instM σ' φ (substM s alt m) :=
  ⟨upd σ' s (inst σ' φ alt), typed_upd hσ' (alts_sound h ha hσ'), (instM_subst s alt m).symm⟩

/-- **The two cases of the K split are exhaustive and exclusive for every
tree**: a tree is written `△ △ w`, or it is its own `kfree`, and not both. -/
theorem ksplit_cases (t : Tree) :
    ((∃ w, t = .fork .leaf w) ∨ kfree t = t) ∧ ¬ ((∃ w, t = .fork .leaf w) ∧ kfree t = t) := by
  refine ⟨?_, ?_⟩
  · rcases isKLit_cases t with hk | ⟨w, rfl⟩
    · exact .inr (kfree_of_not hk)
    · exact .inl ⟨w, rfl⟩
  · rintro ⟨⟨w, rfl⟩, e⟩
    have := isKLit_kfree (.fork .leaf w)
    rw [e] at this
    cases this

/-! ## Neutrals: every neutral of a run is a call it made -/

/-- The neutrals of a value, as (function, argument) pairs. -/
def Val.nbs : Val → List (Val × Val)
  | .known _ => []
  | .sym _ _ => []
  | .hstem a => a.nbs
  | .hfork a b => a.nbs ++ b.nbs
  | .app f a => (f, a) :: (f.nbs ++ a.nbs)
  | .nk f => f.nbs

/-- The values a state holds, in its registers and frames. -/
def SFrame.vals : SFrame → List Val
  | .to a => [a]
  | .res f => [f]
  | .s b x => [b, x]

/-- The values of a stack. -/
def stVals : List SFrame → List Val
  | [] => []
  | fr :: rest => fr.vals ++ stVals rest

/-- The values of a state. -/
def SMachine.vals : SMachine → List Val
  | .done v => [v]
  | .run f x st => f :: x :: stVals st
  | .ret v st => v :: stVals st

/-- The neutrals of a state, in every register and frame. -/
def SMachine.nbs (m : SMachine) : List (Val × Val) := m.vals.flatMap Val.nbs

/-- The call a neutral stands for. -/
def SCall.pair (c : SCall) : Val × Val := (c.fn, c.arg)

section
variable (σ : Code → Nat → Tree) (φ : Tree → Tree → Tree × Nat)

/-- `φ` gives disp's answer and cost on the call `p`. -/
def AnsP (p : Val × Val) : Prop :=
  EvalDisp (inst σ φ p.1) (inst σ φ p.2) (φ (inst σ φ p.1) (inst σ φ p.2)).1
    (φ (inst σ φ p.1) (inst σ φ p.2)).2

/-- Every neutral of a value is answered by `φ`. -/
def AnsweredV (v : Val) : Prop := ∀ p ∈ v.nbs, AnsP σ φ p

/-- Every neutral of a state is answered by `φ`. -/
def Answered (m : SMachine) : Prop := ∀ p ∈ m.nbs, AnsP σ φ p

end

/-- The neutrals of `m'` are neutrals of `m` or calls in `cs`. -/
def NbCover (m : SMachine) (cs : List SCall) (m' : SMachine) : Prop :=
  ∀ p ∈ m'.nbs, p ∈ m.nbs ∨ p ∈ cs.map SCall.pair

theorem NbCover.refl (m : SMachine) : NbCover m [] m := fun _ h => .inl h

theorem NbCover.trans {m m' m'' : SMachine} {cs ds : List SCall} (h1 : NbCover m cs m')
    (h2 : NbCover m' ds m'') : NbCover m (cs ++ ds) m'' := by
  intro p hp
  rcases h2 p hp with h | h
  · rcases h1 p h with h' | h'
    · exact .inl h'
    · exact .inr (by simp only [List.map_append, List.mem_append]; exact .inl h')
  · exact .inr (by simp only [List.map_append, List.mem_append]; exact .inr h)

theorem NbCover.cast_calls {m m' : SMachine} {cs ds : List SCall} (h : NbCover m cs m')
    (e : cs = ds) : NbCover m ds m' := e ▸ h

theorem mem_nbs {m : SMachine} {p : Val × Val} : p ∈ m.nbs ↔ ∃ v ∈ m.vals, p ∈ v.nbs := by
  simp [SMachine.nbs]

/-- A cover from values: every value of `m'` has its neutrals among those of
values of `m`, or is a call `app c.fn c.arg` over such values. -/
theorem NbCover.of_vals {m m' : SMachine} {cs : List SCall}
    (h : ∀ v ∈ m'.vals, ∀ p ∈ v.nbs, p ∈ m.nbs ∨ p ∈ cs.map SCall.pair) : NbCover m cs m' := by
  intro p hp
  obtain ⟨v, hv, hp⟩ := mem_nbs.1 hp
  exact h v hv p hp

theorem answered_cover {σ φ} {m m' : SMachine} {cs : List SCall} (h : NbCover m cs m')
    (hA : Answered σ φ m) (hC : Answers σ φ cs) : Answered σ φ m' := by
  intro p hp
  rcases h p hp with h' | h'
  · exact hA p h'
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h'
    exact hC c hc

theorem nbs_mkStem (a : Val) : (mkStem a).nbs = a.nbs := by cases a <;> rfl

theorem nbs_mkFork (a b : Val) : (mkFork a b).nbs = a.nbs ++ b.nbs := by
  cases a <;> cases b <;> rfl

theorem view_nbs_stem {v a : Val} (h : view v = some (.stem a)) : ∀ p ∈ a.nbs, p ∈ v.nbs := by
  cases v with
  | known t =>
    cases t <;> simp only [view, Option.some.injEq, VShape.stem.injEq, reduceCtorEq] at h
    subst h; simp [Val.nbs]
  | hstem b => simp only [view, Option.some.injEq, VShape.stem.injEq] at h; subst h; exact fun _ h => h
  | _ => simp_all [view]

theorem view_nbs_fork {v a b : Val} (h : view v = some (.fork a b)) :
    (∀ p ∈ a.nbs, p ∈ v.nbs) ∧ ∀ p ∈ b.nbs, p ∈ v.nbs := by
  cases v with
  | known t =>
    cases t <;> simp only [view, Option.some.injEq, VShape.fork.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Val.nbs]
  | hfork c d =>
    simp only [view, Option.some.injEq, VShape.fork.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_right _ h⟩
  | _ => simp_all [view]

theorem kProbe_yes_nbs {v w : Val} (h : kProbe v = .yes w) : ∀ p ∈ w.nbs, p ∈ v.nbs := by
  cases hv : view v with
  | none => simp only [kProbe, hv] at h; split at h <;> cases h
  | some sh =>
    cases sh with
    | leaf => simp [kProbe, hv] at h
    | stem a => simp [kProbe, hv] at h
    | fork a w' =>
      cases ha : view a with
      | none => simp [kProbe, hv, ha] at h
      | some sh' =>
        cases sh' with
        | leaf =>
          simp only [kProbe, hv, ha, Probe.yes.injEq] at h
          subst h
          exact (view_nbs_fork hv).2
        | stem _ => simp [kProbe, hv, ha] at h
        | fork _ _ => simp [kProbe, hv, ha] at h

/-- A cover by values that are among the old ones, or are subterms of them. -/
theorem NbCover.sub {m m' : SMachine} (h : ∀ v ∈ m'.vals, ∀ p ∈ v.nbs, p ∈ m.nbs) :
    NbCover m [] m' :=
  .of_vals fun v hv p hp => .inl (h v hv p hp)

theorem mem_nbs_of {m : SMachine} {v : Val} (hv : v ∈ m.vals) {p : Val × Val} (hp : p ∈ v.nbs) :
    p ∈ m.nbs :=
  mem_nbs.2 ⟨v, hv, hp⟩

theorem sTail_cover {v b : Val} (x : Val) (rest : List SFrame) :
    NbCover (.ret v (.s b x :: rest)) (sTail v b x rest (.ret v (.s b x :: rest))).2
      (sTail v b x rest (.ret v (.s b x :: rest))).1.machine := by
  have hV : ∀ w, w ∈ [v, b, x] → w ∈ (SMachine.ret v (.s b x :: rest)).vals := by
    intro w hw; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [SMachine.vals, stVals, SFrame.vals]
  have hR : ∀ w ∈ stVals rest, w ∈ (SMachine.ret v (.s b x :: rest)).vals := by
    intro w hw; simp [SMachine.vals, stVals, SFrame.vals, hw]
  unfold sTail
  split
  · rename_i u hb
    refine NbCover.sub fun w hw p hp => ?_
    simp only [Outcome.machine, SMachine.vals, List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · exact mem_nbs_of (hV _ (by simp)) hp
    · exact mem_nbs_of (hV b (by simp)) (kProbe_yes_nbs hb p hp)
    · exact mem_nbs_of (hR _ hw) hp
  · refine NbCover.sub fun w hw p hp => ?_
    simp only [Outcome.machine, SMachine.vals, stVals, SFrame.vals, List.mem_cons, List.cons_append,
      List.nil_append] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact mem_nbs_of (hV _ (by simp)) hp
    · exact mem_nbs_of (hV _ (by simp)) hp
    · exact mem_nbs_of (hV _ (by simp)) hp
    · exact mem_nbs_of (hR _ hw) hp
  · split
    · refine NbCover.of_vals fun w hw p hp => ?_
      simp only [Outcome.machine, SMachine.vals, List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact .inl (mem_nbs_of (hV _ (by simp)) hp)
      · simp only [Val.nbs, List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hp | hp
        · exact .inr (by simp [SCall.pair])
        · exact .inl (mem_nbs_of (hV b (by simp)) hp)
        · exact .inl (mem_nbs_of (hV x (by simp)) hp)
      · exact .inl (mem_nbs_of (hR _ hw) hp)
    · rw [Outcome.ofBlk_machine]; exact .refl _

theorem sDiscard_cover {v b : Val} (x : Val) (rest : List SFrame) (bl : Blk) :
    NbCover (.ret v (.s b x :: rest)) (sDiscard v b rest bl (.ret v (.s b x :: rest))).2
      (sDiscard v b rest bl (.ret v (.s b x :: rest))).1.machine := by
  unfold sDiscard
  split
  · rename_i u hb
    split
    · refine NbCover.of_vals fun w hw p hp => ?_
      simp only [Outcome.machine, SMachine.vals, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp only [Val.nbs, List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hp | hp
        · exact .inr (by simp [SCall.pair])
        · exact .inl (mem_nbs_of (by simp [SMachine.vals]) hp)
        · exact .inl (mem_nbs_of (v := b) (by simp [SMachine.vals, stVals, SFrame.vals])
            (kProbe_yes_nbs hb p hp))
      · exact .inl (mem_nbs_of (by simp [SMachine.vals, stVals, SFrame.vals, hw]) hp)
    · rw [Outcome.ofBlk_machine]; exact .refl _
  · split
    · split
      · exact .refl _
      · rw [Outcome.ofBlk_machine]; exact .refl _
    · rw [Outcome.ofBlk_machine]; exact .refl _

theorem sDeliver_cover : ∀ (st : List SFrame) (v : Val),
    NbCover (.ret v st) (sDeliver v st).2 (sDeliver v st).1.machine
  | [], v => .sub fun w hw p hp => mem_nbs_of (by
      simp only [sDeliver, Outcome.machine, SMachine.vals, List.mem_singleton] at hw
      simp [hw, SMachine.vals]) hp
  | .to a :: rest, v => .sub fun w hw p hp => mem_nbs_of (by
      simp only [sDeliver, Outcome.machine, SMachine.vals, List.mem_cons] at hw
      rcases hw with h | h | h <;> simp [h, SMachine.vals, stVals, SFrame.vals]) hp
  | .res f :: rest, v => .sub fun w hw p hp => mem_nbs_of (by
      simp only [sDeliver, Outcome.machine, SMachine.vals, List.mem_cons] at hw
      rcases hw with h | h | h <;> simp [h, SMachine.vals, stVals, SFrame.vals]) hp
  | .s b x :: rest, v => by
    simp only [sDeliver]
    split
    · rename_i w hv
      have h0 : NbCover (.ret v (.s b x :: rest)) [] (.ret w rest) := .sub fun u hu p hp => by
        simp only [SMachine.vals, List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact mem_nbs_of (by simp [SMachine.vals]) (kProbe_yes_nbs hv p hp)
        · exact mem_nbs_of (by simp [SMachine.vals, stVals, SFrame.vals, hu]) hp
      exact (h0.trans (sDeliver_cover rest w)).cast_calls (by simp)
    · exact sTail_cover x rest
    · exact sDiscard_cover x rest _

/-- The neutrals of `w` are among those of `m`. -/
def VSub (w : Val) (m : SMachine) : Prop := ∀ p ∈ w.nbs, p ∈ m.nbs

theorem vsub_of_mem {w : Val} {m : SMachine} (h : w ∈ m.vals) : VSub w m := fun _ hp => mem_nbs_of h hp

theorem VSub.stem {v a : Val} {m : SMachine} (h : VSub v m) (hv : view v = some (.stem a)) : VSub a m :=
  fun p hp => h p (view_nbs_stem hv p hp)

theorem VSub.forkL {v a b : Val} {m : SMachine} (h : VSub v m) (hv : view v = some (.fork a b)) :
    VSub a m :=
  fun p hp => h p ((view_nbs_fork hv).1 p hp)

theorem VSub.forkR {v a b : Val} {m : SMachine} (h : VSub v m) (hv : view v = some (.fork a b)) :
    VSub b m :=
  fun p hp => h p ((view_nbs_fork hv).2 p hp)

theorem VSub.kyes {v w : Val} {m : SMachine} (h : VSub v m) (hv : kProbe v = .yes w) : VSub w m :=
  fun p hp => h p (kProbe_yes_nbs hv p hp)

theorem NbCover.sub' {m m' : SMachine} (h : ∀ w ∈ m'.vals, VSub w m) : NbCover m [] m' :=
  .sub fun w hw p hp => h w hw p hp

theorem sSettleF_cover : ∀ (n : Nat) (m : SMachine),
    NbCover m (sSettleF n m).2 (sSettleF n m).1.machine
  | 0, m => .refl m
  | _ + 1, .done v => .refl _
  | n + 1, .ret v st => by
    have h1 := sDeliver_cover st v
    simp only [sSettleF]
    rcases e : sDeliver v st with ⟨o, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact h1.trans (sSettleF_cover n m')
    | need s m' => exact h1
    | stuck w m' => exact h1
  | n + 1, .run f x st => by
    have hF : VSub f (.run f x st) := vsub_of_mem (by simp [SMachine.vals])
    have hX : VSub x (.run f x st) := vsub_of_mem (by simp [SMachine.vals])
    have hS : ∀ w ∈ stVals st, VSub w (.run f x st) := fun w hw =>
      vsub_of_mem (by simp [SMachine.vals, hw])
    simp only [sSettleF]
    split
    · rename_i hf
      have h0 : NbCover (.run f x st) [] (.ret (mkStem x) st) := .sub' fun w hw => by
        simp only [SMachine.vals, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact fun p hp => hX p (by rwa [nbs_mkStem] at hp)
        · exact hS w hw
      exact (h0.trans (sSettleF_cover n _)).cast_calls (by simp)
    · rename_i u hf
      have h0 : NbCover (.run f x st) [] (.ret (mkFork u x) st) := .sub' fun w hw => by
        simp only [SMachine.vals, List.mem_cons] at hw
        rcases hw with rfl | hw
        · intro p hp
          rw [nbs_mkFork, List.mem_append] at hp
          rcases hp with hp | hp
          · exact hF.stem hf p hp
          · exact hX p hp
        · exact hS w hw
      exact (h0.trans (sSettleF_cover n _)).cast_calls (by simp)
    · exact .refl _

theorem sSettle_cover (m : SMachine) : NbCover m (sSettle m).2 (sSettle m).1.machine :=
  sSettleF_cover _ m

theorem sDispatchR_cover (f x : Val) (st : List SFrame) :
    NbCover (.run f x st) (sDispatchR f x st).calls (sDispatchR f x st).out.machine := by
  have hF : VSub f (.run f x st) := vsub_of_mem (by simp [SMachine.vals])
  have hX : VSub x (.run f x st) := vsub_of_mem (by simp [SMachine.vals])
  have hS : ∀ w ∈ stVals st, VSub w (.run f x st) := fun w hw =>
    vsub_of_mem (by simp [SMachine.vals, hw])
  unfold sDispatchR
  split
  · split
    · refine NbCover.of_vals fun w hw p hp => ?_
      simp only [Outcome.machine, SMachine.vals, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp only [Val.nbs, List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hp | hp
        · exact .inr (by simp [SCall.pair])
        · exact .inl (hF p hp)
        · exact .inl (hX p hp)
      · exact .inl (hS w hw p hp)
    · rw [Outcome.ofBlk_machine]; exact .refl _
  · rename_i a b hf
    have hA := hF.forkL hf
    have hB := hF.forkR hf
    split
    · rw [Outcome.ofBlk_machine]; exact .refl _
    · refine NbCover.sub' fun w hw => ?_
      simp only [Outcome.machine, SMachine.vals, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hB
      · exact hS w hw
    · rename_i c ha
      have hC := hA.stem ha
      split
      · rename_i v hc
        refine NbCover.sub' fun w hw => ?_
        simp only [Outcome.machine, SMachine.vals, stVals, SFrame.vals, List.mem_cons,
          List.cons_append, List.nil_append] at hw
        rcases hw with rfl | rfl | rfl | hw
        · exact hC.kyes hc
        · exact hB
        · exact hX
        · exact hS w hw
      · refine NbCover.sub' fun w hw => ?_
        simp only [Outcome.machine, SMachine.vals, stVals, SFrame.vals, List.mem_cons,
          List.cons_append, List.nil_append] at hw
        rcases hw with rfl | rfl | rfl | rfl | hw
        · exact hC
        · exact hX
        · exact hB
        · exact hX
        · exact hS w hw
      · split
        · refine NbCover.of_vals fun w hw p hp => ?_
          simp only [Outcome.machine, SMachine.vals, stVals, SFrame.vals, List.mem_cons,
            List.cons_append, List.nil_append] at hw
          rcases hw with rfl | rfl | rfl | hw
          · simp only [Val.nbs, List.mem_cons, List.mem_append] at hp
            rcases hp with rfl | hp | hp
            · exact .inr (by simp [SCall.pair])
            · exact .inl (hC p hp)
            · exact .inl (hX p hp)
          · exact .inl (hB p hp)
          · exact .inl (hX p hp)
          · exact .inl (hS w hw p hp)
        · rw [Outcome.ofBlk_machine]; exact .refl _
    · rename_i a1 a2 ha
      have hA1 := hA.forkL ha
      have hA2 := hA.forkR ha
      split
      · refine NbCover.sub' fun w hw => ?_
        simp only [Outcome.machine, SMachine.vals, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hA1
        · exact hS w hw
      · rename_i u hx
        refine NbCover.sub' fun w hw => ?_
        simp only [Outcome.machine, SMachine.vals, List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · exact hA2
        · exact hX.stem hx
        · exact hS w hw
      · rename_i u v hx
        refine NbCover.sub' fun w hw => ?_
        simp only [Outcome.machine, SMachine.vals, stVals, SFrame.vals, List.mem_cons,
          List.cons_append, List.nil_append] at hw
        rcases hw with rfl | rfl | rfl | hw
        · exact hB
        · exact hX.forkL hx
        · exact hX.forkR hx
        · exact hS w hw
      · split
        · refine NbCover.sub' fun w hw => ?_
          simp only [Outcome.machine, SMachine.vals, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hX
          · exact hS w hw
        · rw [Outcome.ofBlk_machine]; exact .refl _
  · exact .refl _

theorem sDispatch_cover (f x : Val) (st : List SFrame) :
    NbCover (.run f x st) (sDispatch f x st).calls (sDispatch f x st).out.machine := by
  have hF : VSub f (.run f x st) := vsub_of_mem (by simp [SMachine.vals])
  have hX : VSub x (.run f x st) := vsub_of_mem (by simp [SMachine.vals])
  have hS : ∀ w ∈ stVals st, VSub w (.run f x st) := fun w hw =>
    vsub_of_mem (by simp [SMachine.vals, hw])
  unfold sDispatch
  split
  · refine NbCover.of_vals fun w hw p hp => ?_
    simp only [Outcome.machine, SMachine.vals, List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp only [Val.nbs, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · exact .inr (by simp [SCall.pair])
      · exact .inl (hF p hp)
      · exact .inl (hX p hp)
    · exact .inl (hS w hw p hp)
  · exact sDispatchR_cover f x st

/-- **Every neutral a step leaves is an old one or a call it made.** -/
theorem smStep_cover (m : SMachine) : NbCover m (smStep m).calls (smStep m).out.machine := by
  unfold smStep
  have hs := sSettle_cover m
  split
  · rename_i f x st cs e
    rw [e] at hs
    exact hs.trans (sDispatch_cover f x st)
  · rename_i o cs _ e
    rw [e] at hs
    exact hs

/-- And along a run. -/
theorem smRun_cover : ∀ (n : Nat) (m : SMachine),
    NbCover m (smRun n m).calls (smRun n m).out.machine
  | 0, m => .refl m
  | _ + 1, .done v => .refl _
  | n + 1, .run f x st => by
    have h1 := smStep_cover (.run f x st)
    simp only [smRun]
    rcases e : smStep (.run f x st) with ⟨o, d, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact h1.trans (smRun_cover n m')
    | need s m' => exact h1
    | stuck w m' => exact h1
  | n + 1, .ret v st => by
    have h1 := smStep_cover (.ret v st)
    simp only [smRun]
    rcases e : smStep (.ret v st) with ⟨o, d, cs⟩
    rw [e] at h1
    cases o with
    | live m' => exact h1.trans (smRun_cover n m')
    | need s m' => exact h1
    | stuck w m' => exact h1

/-- **The neutrals of a run are answered** when its start's are and `φ`
answers its calls. -/
theorem smRun_answered {σ φ} (n : Nat) {m : SMachine} (hA : Answered σ φ m)
    (hC : Answers σ φ (smRun n m).calls) : Answered σ φ (smRun n m).out.machine :=
  answered_cover (smRun_cover n m) hA hC

/-! ### Neutrals under substitution -/

theorem stVals_subst (s : SymId) (alt : Val) : ∀ st : List SFrame,
    stVals (st.map (substF s alt)) = (stVals st).map (substV s alt)
  | [] => rfl
  | fr :: rest => by
    cases fr <;> simp [stVals, SFrame.vals, substF, stVals_subst s alt rest]

theorem vals_subst (s : SymId) (alt : Val) (m : SMachine) :
    (substM s alt m).vals = m.vals.map (substV s alt) := by
  cases m <;> simp [substM, SMachine.vals, stVals_subst]

theorem nbs_substV {s : SymId} {alt : Val} (halt : alt.nbs = []) : ∀ (v : Val), ∀ p ∈ (substV s alt v).nbs,
    ∃ q ∈ v.nbs, p = (substV s alt q.1, substV s alt q.2)
  | .known _, _, h => by simp [substV, Val.nbs] at h
  | .sym c n, p, h => by
    simp only [substV] at h
    split at h
    · rw [halt] at h; simp at h
    · simp [Val.nbs] at h
  | .hstem a, p, h => by
    simp only [substV, nbs_mkStem] at h
    exact nbs_substV halt a p h
  | .hfork a b, p, h => by
    simp only [substV, nbs_mkFork, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨q, hq, e⟩ := nbs_substV halt a p h
      exact ⟨q, List.mem_append_left _ hq, e⟩
    · obtain ⟨q, hq, e⟩ := nbs_substV halt b p h
      exact ⟨q, List.mem_append_right _ hq, e⟩
  | .app f a, p, h => by
    simp only [substV, Val.nbs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨(f, a), List.mem_cons_self .., rfl⟩
    · obtain ⟨q, hq, e⟩ := nbs_substV halt f p h
      exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ hq), e⟩
    · obtain ⟨q, hq, e⟩ := nbs_substV halt a p h
      exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_right _ hq), e⟩
  | .nk f, p, h => nbs_substV halt f p h

theorem nbs_syms : ∀ (v : Val), ∀ q ∈ v.nbs, (∀ s ∈ q.1.syms, s ∈ v.syms) ∧ ∀ s ∈ q.2.syms, s ∈ v.syms
  | .known _, _, h => by simp [Val.nbs] at h
  | .sym _ _, _, h => by simp [Val.nbs] at h
  | .hstem a, q, h => nbs_syms a q h
  | .hfork a b, q, h => by
    simp only [Val.nbs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := nbs_syms a q h
      exact ⟨fun s hs => List.mem_append_left _ (h1 s hs), fun s hs => List.mem_append_left _ (h2 s hs)⟩
    · obtain ⟨h1, h2⟩ := nbs_syms b q h
      exact ⟨fun s hs => List.mem_append_right _ (h1 s hs), fun s hs => List.mem_append_right _ (h2 s hs)⟩
  | .app f a, q, h => by
    simp only [Val.nbs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨fun s hs => List.mem_append_left _ hs, fun s hs => List.mem_append_right _ hs⟩
    · obtain ⟨h1, h2⟩ := nbs_syms f q h
      exact ⟨fun s hs => List.mem_append_left _ (h1 s hs), fun s hs => List.mem_append_left _ (h2 s hs)⟩
    · obtain ⟨h1, h2⟩ := nbs_syms a q h
      exact ⟨fun s hs => List.mem_append_right _ (h1 s hs), fun s hs => List.mem_append_right _ (h2 s hs)⟩
  | .nk f, q, h => nbs_syms f q h

theorem syms_of_stVals : ∀ {st : List SFrame} {v : Val}, v ∈ stVals st → ∀ s ∈ v.syms, s ∈ stSyms st
  | [], _, h => by simp [stVals] at h
  | fr :: rest, v, h => by
    intro s hs
    simp only [stVals, List.mem_append] at h
    simp only [stSyms, List.mem_append]
    rcases h with h | h
    · left
      cases fr with
      | to a => simp only [SFrame.vals, List.mem_singleton] at h; subst h; exact hs
      | res f => simp only [SFrame.vals, List.mem_singleton] at h; subst h; exact hs
      | s b x =>
        simp only [SFrame.vals, List.mem_cons, List.mem_nil_iff, or_false] at h
        simp only [SFrame.syms, List.mem_append]
        rcases h with rfl | rfl
        · exact .inl hs
        · exact .inr hs
    · exact .inr (syms_of_stVals h s hs)

theorem syms_of_vals {m : SMachine} {v : Val} (h : v ∈ m.vals) : ∀ s ∈ v.syms, s ∈ m.syms := by
  intro s hs
  cases m with
  | done w => simp only [SMachine.vals, List.mem_singleton] at h; subst h; exact hs
  | run f x st =>
    simp only [SMachine.vals, List.mem_cons] at h
    simp only [SMachine.syms, List.mem_append]
    rcases h with rfl | rfl | h
    · exact .inl (.inl hs)
    · exact .inl (.inr hs)
    · exact .inr (syms_of_stVals h s hs)
  | ret w st =>
    simp only [SMachine.vals, List.mem_cons] at h
    simp only [SMachine.syms, List.mem_append]
    rcases h with rfl | h
    · exact .inl hs
    · exact .inr (syms_of_stVals h s hs)

/-- A branch's instance of a value with fresh names is the original's. -/
theorem inst_branch {σ σ' φ} {s : SymId} {k : Nat} {alt v : Val} (hk : ∀ s' ∈ v.syms, s'.2 < k)
    (h : BranchInst σ φ s k alt σ') : inst σ' φ (substV s alt v) = inst σ φ v := by
  rw [inst_subst, h.2.1]
  refine inst_congr v fun s' hs' => ?_
  by_cases e : (s'.1, s'.2) = s
  · rw [show s' = s from e]; exact upd_same _ _ _
  · rw [upd_other e]; exact h.2.2 _ _ e (hk s' hs')

/-- The split alternatives hold no neutral. -/
theorem table_nbs {c : Code} {k : Nat} {alts : List Val} (h : c.table k = some alts) {alt : Val}
    (ha : alt ∈ alts) : alt.nbs = [] := by
  cases c <;> simp only [Code.table, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  · rcases ha with rfl | rfl <;> rfl
  · rcases ha with rfl | rfl <;> rfl
  · rcases ha with rfl | rfl | rfl <;> rfl

/-- The alternatives hold no neutral. -/
theorem alts_nbs {c : Code} {k : Nat} {alts : List Val} (h : c.alts k = some alts) {alt : Val}
    (ha : alt ∈ alts) : alt.nbs = [] := by
  cases c with
  | arr d c =>
    simp only [Code.alts, Option.some.injEq] at h
    subst h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  | _ => exact table_nbs (Code.table_of_alts rfl h) ha

/-- **A branch keeps the neutrals answered**: substituting a split alternative
for a symbol named below the fresh bound keeps every neutral answered. -/
theorem answered_subst {σ σ' φ} {s : SymId} {k : Nat} {alt : Val} {m : SMachine} (hk : Fresh k m)
    (h : BranchInst σ φ s k alt σ') (halt : alt.nbs = []) (hA : Answered σ φ m) :
    Answered σ' φ (substM s alt m) := by
  intro p hp
  obtain ⟨v, hv, hp⟩ := mem_nbs.1 hp
  rw [vals_subst] at hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  obtain ⟨q, hq, rfl⟩ := nbs_substV halt w p hp
  have hS := nbs_syms w q hq
  have e1 := inst_branch (v := q.1) (fun s' hs' => hk s' (syms_of_vals hw s' (hS.1 s' hs'))) h
  have e2 := inst_branch (v := q.2) (fun s' hs' => hk s' (syms_of_vals hw s' (hS.2 s' hs'))) h
  have := hA q (mem_nbs_of hw hq)
  simp only [AnsP] at this ⊢
  rw [e1, e2]
  exact this

/-! ## A symbol is never read by its encoding -/

/-- A renaming of symbols that keeps arrow codes arrows and codes with a split
table codes with one. It may merge symbols, and change `Nat` into `Bool` or
`Tree`, or one quotient into another. -/
def ArrowSafe (ρ : SymId → SymId) : Prop :=
  ∀ s, (ρ s).1.isArr = s.1.isArr ∧ (ρ s).1.splits = s.1.splits

section Rename
variable (ρ : SymId → SymId)

/-- Renaming the symbols of a value. -/
def renameV : Val → Val
  | .known t => .known t
  | .sym c n => .sym (ρ (c, n)).1 (ρ (c, n)).2
  | .hstem a => .hstem (renameV a)
  | .hfork a b => .hfork (renameV a) (renameV b)
  | .app f a => .app (renameV f) (renameV a)
  | .nk f => .nk (renameV f)

def renameS : VShape → VShape
  | .leaf => .leaf
  | .stem a => .stem (renameV ρ a)
  | .fork a b => .fork (renameV ρ a) (renameV ρ b)

def renameW : Why → Why
  | .opaque v => .opaque (renameV ρ v)
  | .rejected v => .rejected (renameV ρ v)
  | w => w

def renameB : Blk → Blk
  | .need s => .need (ρ s)
  | .stuck w => .stuck (renameW ρ w)

def renameP : Probe → Probe
  | .yes w => .yes (renameV ρ w)
  | .no => .no
  | .blk b => .blk (renameB ρ b)

def renameF : SFrame → SFrame
  | .to a => .to (renameV ρ a)
  | .res f => .res (renameV ρ f)
  | .s b x => .s (renameV ρ b) (renameV ρ x)

def renameM : SMachine → SMachine
  | .done v => .done (renameV ρ v)
  | .run f x st => .run (renameV ρ f) (renameV ρ x) (st.map (renameF ρ))
  | .ret v st => .ret (renameV ρ v) (st.map (renameF ρ))

def renameO : Outcome → Outcome
  | .live m => .live (renameM ρ m)
  | .need s m => .need (ρ s) (renameM ρ m)
  | .stuck w m => .stuck (renameW ρ w) (renameM ρ m)

def renameC (c : SCall) : SCall := ⟨renameV ρ c.fn, renameV ρ c.arg, c.sb⟩

def renameR (r : SRun) : SRun := ⟨renameO ρ r.out, r.steps, r.calls.map (renameC ρ)⟩

end Rename

section
variable {ρ : SymId → SymId}

theorem renameV_mkStem (a : Val) : renameV ρ (mkStem a) = mkStem (renameV ρ a) := by
  cases a <;> rfl

theorem renameV_mkFork (a b : Val) : renameV ρ (mkFork a b) = mkFork (renameV ρ a) (renameV ρ b) := by
  cases a <;> cases b <;> rfl

theorem view_rename (v : Val) : view (renameV ρ v) = (view v).map (renameS ρ) := by
  cases v with
  | known t => cases t <;> rfl
  | _ => rfl

theorem block_rename (hρ : ArrowSafe ρ) (v : Val) : block (renameV ρ v) = renameB ρ (block v) := by
  cases v with
  | sym c n =>
    have hs : (ρ (c, n)).1.splits = c.splits := (hρ (c, n)).2
    simp only [renameV, block, hs]
    cases hc : c.splits <;> simp [renameB, renameW, renameV]
  | _ => rfl

theorem callable_rename (hρ : ArrowSafe ρ) (v : Val) : callable (renameV ρ v) = callable v := by
  cases v with
  | sym c n =>
    have h := (hρ (c, n)).1
    have e1 : ∀ c' n', callable (.sym c' n') = c'.isArr := fun c' _ => by cases c' <;> rfl
    simp only [renameV, e1, h]
  | _ => rfl

theorem isNK_rename (v : Val) : (renameV ρ v).isNK = v.isNK := by
  cases v <;> rfl

theorem kProbe_rename (hρ : ArrowSafe ρ) (v : Val) : kProbe (renameV ρ v) = renameP ρ (kProbe v) := by
  unfold kProbe
  rw [view_rename]
  cases hv : view v with
  | none => simp only [Option.map, block_rename hρ, isNK_rename]; split <;> rfl
  | some sh =>
    cases sh with
    | leaf => rfl
    | stem a => rfl
    | fork a w =>
      simp only [Option.map, renameS]
      rw [view_rename]
      cases ha : view a with
      | none => simp [block_rename hρ, renameP]
      | some sh' => cases sh' <;> rfl

theorem renameO_ofBlk (b : Blk) (m : SMachine) :
    renameO ρ (.ofBlk b m) = .ofBlk (renameB ρ b) (renameM ρ m) := by
  cases b <;> rfl

theorem sTail_rename (hρ : ArrowSafe ρ) (v b x : Val) (rest : List SFrame) (back : SMachine) :
    sTail (renameV ρ v) (renameV ρ b) (renameV ρ x) (rest.map (renameF ρ)) (renameM ρ back) =
      (renameO ρ (sTail v b x rest back).1, (sTail v b x rest back).2.map (renameC ρ)) := by
  unfold sTail
  rw [kProbe_rename hρ, callable_rename hρ]
  cases kProbe b with
  | yes u => rfl
  | no => rfl
  | blk bl =>
    simp only [renameP]
    split
    · simp [renameO, renameM, renameC, renameV]
    · simp [renameO_ofBlk]

/-- The K split commutes with renaming: a renaming keeps function symbols
function symbols. -/
theorem sDiscard_rename_fn (hρ : ArrowSafe ρ) (v : Val) {bl : Blk}
    {back : SMachine} :
    (match renameV ρ v with
      | .sym c n => if c.isArr then (Outcome.need (c, n) (renameM ρ back), ([] : List SCall))
        else (.ofBlk (renameB ρ bl) (renameM ρ back), [])
      | _ => (.ofBlk (renameB ρ bl) (renameM ρ back), [])) =
    (renameO ρ (match v with
      | .sym c n => if c.isArr then (Outcome.need (c, n) back, ([] : List SCall))
        else (.ofBlk bl back, [])
      | _ => (.ofBlk bl back, [])).1,
     (match v with
      | .sym c n => if c.isArr then (Outcome.need (c, n) back, ([] : List SCall))
        else (.ofBlk bl back, [])
      | _ => (.ofBlk bl back, [])).2.map (renameC ρ)) := by
  cases v with
  | sym c n =>
    simp only [renameV, (hρ (c, n)).1]
    cases c.isArr
    · simp only [Bool.false_eq_true, ite_false, List.map_nil, renameO_ofBlk]
    · rfl
  | _ => simp [renameV, renameO_ofBlk]

theorem sDiscard_rename (hρ : ArrowSafe ρ) (v b : Val) (rest : List SFrame) (bl : Blk)
    (back : SMachine) :
    sDiscard (renameV ρ v) (renameV ρ b) (rest.map (renameF ρ)) (renameB ρ bl) (renameM ρ back) =
      (renameO ρ (sDiscard v b rest bl back).1, (sDiscard v b rest bl back).2.map (renameC ρ)) := by
  unfold sDiscard
  rw [kProbe_rename hρ, callable_rename hρ]
  cases kProbe b with
  | yes u =>
    simp only [renameP]
    split
    · simp [renameO, renameM, renameC, renameV]
    · simp [renameO_ofBlk]
  | no => exact sDiscard_rename_fn hρ v
  | blk _ => exact sDiscard_rename_fn hρ v

theorem beq_leaf_rename (v : Val) : (renameV ρ v == .known .leaf) = (v == .known .leaf) := by
  cases v with
  | known t => rfl
  | _ => simp only [renameV]; rw [Bool.eq_iff_iff]; simp

theorem idBranches_rename (a1 a2 b : Val) :
    idBranches (renameV ρ a1) (renameV ρ a2) (renameV ρ b) = idBranches a1 a2 b := by
  simp only [idBranches, beq_leaf_rename]

theorem sDeliver_rename (hρ : ArrowSafe ρ) : ∀ (st : List SFrame) (v : Val),
    sDeliver (renameV ρ v) (st.map (renameF ρ)) =
      (renameO ρ (sDeliver v st).1, (sDeliver v st).2.map (renameC ρ))
  | [], _ => rfl
  | .to _ :: _, _ => rfl
  | .res _ :: _, _ => rfl
  | .s b x :: rest, v => by
    simp only [List.map_cons, renameF, sDeliver]
    rw [kProbe_rename hρ]
    cases kProbe v with
    | yes w => exact sDeliver_rename hρ rest w
    | no => exact sTail_rename hρ v b x rest (.ret v (.s b x :: rest))
    | blk bl =>
      have := sDiscard_rename hρ v b rest bl (.ret v (.s b x :: rest))
      simp only [renameM, List.map_cons, renameF] at this
      exact this

theorem sStackW_rename (st : List SFrame) : sStackW (st.map (renameF ρ)) = sStackW st := by
  induction st with
  | nil => rfl
  | cons fr rest ih => cases fr <;> simp [sStackW, SFrame.w, renameF, ih]

theorem weight_rename (m : SMachine) : (renameM ρ m).weight = m.weight := by
  cases m <;> simp [renameM, SMachine.weight, sStackW_rename]

theorem sSettleF_rename (hρ : ArrowSafe ρ) : ∀ (n : Nat) (m : SMachine),
    sSettleF n (renameM ρ m) = (renameO ρ (sSettleF n m).1, (sSettleF n m).2.map (renameC ρ))
  | 0, _ => rfl
  | _ + 1, .done _ => rfl
  | n + 1, .ret v st => by
    simp only [renameM, sSettleF]
    rw [sDeliver_rename hρ]
    rcases sDeliver v st with ⟨o, cs⟩
    cases o with
    | live m' => simp [renameO, sSettleF_rename hρ n m']
    | need s m' => rfl
    | stuck w m' => rfl
  | n + 1, .run f x st => by
    simp only [renameM, sSettleF]
    rw [view_rename]
    cases hf : view f with
    | none => rfl
    | some sh =>
      cases sh with
      | leaf =>
        have := sSettleF_rename hρ n (.ret (mkStem x) st)
        simp only [renameM, renameV_mkStem] at this
        exact this
      | stem u =>
        have := sSettleF_rename hρ n (.ret (mkFork u x) st)
        simp only [renameM, renameV_mkFork] at this
        exact this
      | fork a b => rfl

theorem sDispatchR_rename (hρ : ArrowSafe ρ) (f x : Val) (st : List SFrame) :
    sDispatchR (renameV ρ f) (renameV ρ x) (st.map (renameF ρ)) = renameR ρ (sDispatchR f x st) := by
  unfold sDispatchR
  rw [view_rename]
  cases hf : view f with
  | none =>
    simp only [Option.map, callable_rename hρ, block_rename hρ]
    split
    · simp [renameR, renameO, renameM, renameC, renameV]
    · simp [renameR, renameO_ofBlk, renameM]
  | some sh =>
    cases sh with
    | leaf => rfl
    | stem a => rfl
    | fork a b =>
      simp only [Option.map, renameS]
      rw [view_rename]
      cases ha : view a with
      | none => simp [renameR, renameO_ofBlk, renameM, block_rename hρ]
      | some sh' =>
        cases sh' with
        | leaf => rfl
        | stem c =>
          simp only [Option.map, renameS]
          rw [kProbe_rename hρ, callable_rename hρ]
          cases kProbe c with
          | yes v => rfl
          | no => rfl
          | blk bl =>
            simp only [renameP]
            split
            · simp [renameR, renameO, renameM, renameC, renameV, renameF]
            · simp [renameR, renameO_ofBlk, renameM]
        | fork a1 a2 =>
          simp only [Option.map, renameS]
          rw [view_rename]
          cases hx : view x with
          | none =>
            simp only [Option.map, idBranches_rename]
            cases idBranches a1 a2 b
            · simp [renameR, renameO_ofBlk, renameM, block_rename hρ]
            · simp [renameR, renameO, renameM]
          | some sx => cases sx <;> rfl

theorem nfCall_rename (f x : Val) : nfCall (renameV ρ f) (renameV ρ x) = nfCall f x := by
  cases f <;> simp [nfCall, renameV, view_rename]

theorem sDispatch_rename (hρ : ArrowSafe ρ) (f x : Val) (st : List SFrame) :
    sDispatch (renameV ρ f) (renameV ρ x) (st.map (renameF ρ)) = renameR ρ (sDispatch f x st) := by
  unfold sDispatch
  rw [nfCall_rename]
  split
  · simp [renameR, renameO, renameM, renameC, renameV]
  · exact sDispatchR_rename hρ f x st

/-- **The symbolic machine reads no symbol's encoding.** One step commutes
with every renaming of the symbols that keeps arrow codes arrows, and codes
with a split table codes with one: no rule
compares two symbols, or looks at a symbol's name or data code; a symbol is
only ever asked whether it is a function (then it is called, or needed at the
K-discard test for the K split) or has a table (then it is needed). -/
theorem smStep_rename (hρ : ArrowSafe ρ) (m : SMachine) :
    smStep (renameM ρ m) = renameR ρ (smStep m) := by
  unfold smStep sSettle
  rw [weight_rename, sSettleF_rename hρ]
  rcases sSettleF (m.weight + 1) m with ⟨o, cs⟩
  cases o with
  | live m' =>
    cases m' with
    | run f x st =>
      simp only [renameO, renameM]
      rw [sDispatch_rename hρ]
      simp [renameR]
    | done v => rfl
    | ret v st => rfl
  | need s m' => rfl
  | stuck w m' => rfl

/-- And so does a run. -/
theorem smRun_rename (hρ : ArrowSafe ρ) : ∀ (n : Nat) (m : SMachine),
    smRun n (renameM ρ m) = renameR ρ (smRun n m)
  | 0, _ => rfl
  | _ + 1, .done _ => rfl
  | n + 1, .run f x st => by
    have h := smStep_rename hρ (.run f x st)
    simp only [renameM] at h
    simp only [renameM, smRun, h]
    rcases smStep (.run f x st) with ⟨o, d, cs⟩
    cases o with
    | live m' => simp [renameR, renameO, smRun_rename hρ n m']
    | need s m' => rfl
    | stuck w m' => rfl
  | n + 1, .ret v st => by
    have h := smStep_rename hρ (.ret v st)
    simp only [renameM] at h
    simp only [renameM, smRun, h]
    rcases smStep (.ret v st) with ⟨o, d, cs⟩
    cases o with
    | live m' => simp [renameR, renameO, smRun_rename hρ n m']
    | need s m' => rfl
    | stuck w m' => rfl

end

end SymM
end Tree
end TreeCalculus

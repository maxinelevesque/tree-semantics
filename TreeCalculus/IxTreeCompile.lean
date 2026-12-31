/-
# Compiling tree values and closed applications into eager nets

`Code` is a finite constructor/application circuit. **`compile`** joins an
application cell to the constructor regions for its two tree inputs, with its
result at free port zero. **`compile_wf`** proves all substrate invariants.
`ofTreeLinks` exposes the same producer-region encoding at any base offset and
attachment port. `compileTm` extends compilation to closed application terms;
`EvalTm` states their strict big-step semantics.

Not proved here. Well-formed compilation is not evaluation soundness.
Simulation, absence of garbage after evaluation, and adequacy need local
constructor-region rewriting lemmas.
-/
import TreeCalculus.IxTreeBuild
import TreeCalculus.Algebra

namespace TreeCalculus.Ix.TC

/-- A circuit tree; `app` exposes its result auxiliary port as its output. -/
inductive Code where
  | leaf : Code
  | stem : Code → Code
  | fork : Code → Code → Code
  | app : Code → Code → Code
  deriving DecidableEq, Repr

/-- Cells in preorder, which fixes consecutive base names. -/
def Code.kinds : Code → List Kind
  | .leaf => [.L]
  | .stem u => .S :: u.kinds
  | .fork u v => .F :: (u.kinds ++ v.kinds)
  | .app u v => .A :: (u.kinds ++ v.kinds)

/-- Edges from an external attachment through a circuit. Application inputs
are its principal and argument ports; its output is auxiliary one. -/
def Code.links : Code → Nat → Port → List (Port × Port)
  | .leaf, i, q => [(q, .principal (.base i))]
  | .stem u, i, q =>
    (q, .principal (.base i)) :: u.links (i + 1) (.auxiliary (.base i) 0)
  | .fork u v, i, q =>
    (q, .principal (.base i)) ::
      (u.links (i + 1) (.auxiliary (.base i) 0) ++
       v.links (i + 1 + u.kinds.length) (.auxiliary (.base i) 1))
  | .app u v, i, q =>
    (q, .auxiliary (.base i) 1) ::
      (u.links (i + 1) (.principal (.base i)) ++
       v.links (i + 1 + u.kinds.length) (.auxiliary (.base i) 0))

theorem wireEnds_append (xs ys : List (Port × Port)) :
    wireEnds (xs ++ ys) = wireEnds xs ++ wireEnds ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp [wireEnds, ih]

theorem basePorts_append (ks ls : List Kind) (i : Nat) :
    basePorts (ks ++ ls) i = basePorts ks i ++ basePorts ls (i + ks.length) := by
  induction ks generalizing i with
  | nil => simp [basePorts]
  | cons k ks ih => simp [basePorts, ih, List.append_assoc, Nat.add_comm,
      Nat.add_left_comm]

/-- Each circuit edge list uses its attachment and each cell port exactly once,
up to enumeration order. The attachment is permitted to be an arbitrary port. -/
theorem Code.links_ports (c : Code) (i : Nat) (q : Port) :
    (wireEnds (c.links i q)).Perm (q :: basePorts c.kinds i) := by
  induction c generalizing i q with
  | leaf => simp [Code.links, Code.kinds, wireEnds, basePorts, cellPorts, treeSig]
  | stem u ih =>
    simpa [Code.links, Code.kinds, wireEnds, basePorts, cellPorts, treeSig] using
      (ih (i + 1) (.auxiliary (.base i) 0)).cons (.principal (.base i)) |>.cons q
  | fork u v ihu ihv =>
    have hp := (ihu (i + 1) (.auxiliary (.base i) 0)).append
      (ihv (i + 1 + u.kinds.length) (.auxiliary (.base i) 1))
    have hm :
        (basePorts u.kinds (i + 1) ++
          .auxiliary (.base i) 1 :: basePorts v.kinds (i + 1 + u.kinds.length)).Perm
        (.auxiliary (.base i) 1 ::
          (basePorts u.kinds (i + 1) ++ basePorts v.kinds (i + 1 + u.kinds.length))) :=
      List.perm_middle
    simp only [List.cons_append] at hp
    have hp' := hp.trans (hm.cons (.auxiliary (.base i) 0))
    simpa [Code.links, Code.kinds, wireEnds, wireEnds_append, basePorts, basePorts_append,
      cellPorts, treeSig, List.range_succ, List.append_assoc] using
      hp'.cons (.principal (.base i)) |>.cons q
  | app u v ihu ihv =>
    have hp := (ihu (i + 1) (.principal (.base i))).append
      (ihv (i + 1 + u.kinds.length) (.auxiliary (.base i) 0))
    have hm :
        (basePorts u.kinds (i + 1) ++
          .auxiliary (.base i) 0 :: basePorts v.kinds (i + 1 + u.kinds.length)).Perm
        (.auxiliary (.base i) 0 ::
          (basePorts u.kinds (i + 1) ++ basePorts v.kinds (i + 1 + u.kinds.length))) :=
      List.perm_middle
    simp only [List.cons_append] at hp
    have hp' := hp.trans (hm.cons (.principal (.base i)))
    have reorder (rest : List Port) :
        (.auxiliary (.base i) 1 :: .principal (.base i) ::
          .auxiliary (.base i) 0 :: rest).Perm
        (.principal (.base i) :: .auxiliary (.base i) 0 ::
          .auxiliary (.base i) 1 :: rest) :=
      (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    have hr := (hp'.cons (.auxiliary (.base i) 1)).trans (reorder _)
    simpa [Code.links, Code.kinds, wireEnds, wireEnds_append, basePorts, basePorts_append,
      cellPorts, treeSig, List.range_succ, List.append_assoc] using hr.cons q

/-- A code circuit with precisely one free output, named free zero. -/
def Code.net (c : Code) : Net treeSig := baseNet c.kinds (c.links 0 (.free 0))

/-- The circuit constructor establishes finite support, tidiness, and exact wiring. -/
theorem Code.net_wf (c : Code) : WF c.net :=
  baseNet_wf c.kinds (c.links 0 (.free 0)) (c.links_ports 0 (.free 0))

/-- Producer-only constructor code for a value. -/
def ofTree : Tree → Code
  | .leaf => .leaf
  | .stem u => .stem (ofTree u)
  | .fork u v => .fork (ofTree u) (ofTree v)

/-- A value region's edge list, with base names starting at `i`, attached to `q`. -/
def ofTreeLinks (t : Tree) (i : Nat) (q : Port) : List (Port × Port) :=
  (ofTree t).links i q

/-- Apply tree f to tree x: base zero is A, followed by f and x in preorder. -/
def compile (f x : Tree) : Net treeSig := (Code.app (ofTree f) (ofTree x)).net

/-- Every compiled tree application is a well-formed interaction net. -/
theorem compile_wf (f x : Tree) : WF (compile f x) := Code.net_wf _

/-- Closed terms with tree literals and application. -/
inductive Tm where
  | value : Tree → Tm
  | app : Tm → Tm → Tm
  deriving DecidableEq, Repr

def Tm.code : Tm → Code
  | .value t => ofTree t
  | .app m n => .app m.code n.code

/-- Compile every application eagerly, without suspensions or a forcing driver. -/
def compileTm (m : Tm) : Net treeSig := m.code.net

theorem compileTm_wf (m : Tm) : WF (compileTm m) := Code.net_wf _

/-- Strict big-step semantics: both subterms evaluate before tree application. -/
inductive EvalTm : Tm → Tree → Prop where
  | value (t : Tree) : EvalTm (.value t) t
  | app {m n f x v} : EvalTm m f → EvalTm n x → Tree.Eval f x v → EvalTm (.app m n) v

end TreeCalculus.Ix.TC

/-
# The schema of the claims index

A claim is one takeaway from the development, written for an engineer: what is
true, which Lean declarations establish it, what it touches in disp, and what
it suggests. The list itself is in `ProofIndex/Claims.lean`; `ProofIndex/Export.lean`
writes it, with every cited declaration resolved to its file, line, statement
and axioms, to `index/` at the repository root.

Names in `evidence` are written with double backticks, so this file does not
compile if a cited declaration is renamed or removed.
-/
import Lean

namespace ProofIndex
open Lean

/-- How much of a claim's `statement` the Lean development establishes. The
`inDisp` and `suggestion` fields of a claim are readings, never theorems,
whatever its status. -/
inductive Status where
  /-- Every sentence of the statement is a paraphrase of a named declaration
  in `evidence`. The Lean is right where the paraphrase differs. -/
  | checked
  /-- The named declarations are checked; one step of the statement is
  inference or a standard result, and `caveats` says which. -/
  | partlyChecked
  /-- An argument, not formalized. -/
  | argued
  /-- A target: the statement is what would have to be proved. -/
  | openProblem
  deriving Repr, DecidableEq, Inhabited

def Status.key : Status → String
  | .checked => "checked"
  | .partlyChecked => "partly-checked"
  | .argued => "argued"
  | .openProblem => "open"

/-- The part of disp a claim bears on. -/
inductive Area where
  | checker      -- the kernel / type checker
  | equality     -- `tree_eq`, behavioural equality, `~_T`
  | optimizer    -- rewriting, the e-graph
  | evaluation   -- evaluators and their specification
  | cost         -- budgets and step counts
  | recursion    -- `fix`
  | scheduling   -- parallel reduction from type information
  | interop      -- transpiling other languages into disp
  | foundations  -- what the semantics is, for orientation
  deriving Repr, DecidableEq, Inhabited

def Area.key : Area → String
  | .checker => "checker"
  | .equality => "equality"
  | .optimizer => "optimizer"
  | .evaluation => "evaluation"
  | .cost => "cost"
  | .recursion => "recursion"
  | .scheduling => "scheduling"
  | .interop => "interop"
  | .foundations => "foundations"

structure Claim where
  /-- Stable identifier, `area.slug`. -/
  id : String
  area : Area
  /-- One line, for a table of contents. -/
  title : String
  /-- What is true, in programming-languages terms. -/
  statement : String
  status : Status
  /-- The declarations the statement paraphrases. -/
  evidence : List Name
  /-- What the claim touches in disp, at the commit in `dispCommit`. -/
  inDisp : String := ""
  /-- Paths in the disp repository that `inDisp` cites. -/
  dispFiles : List String := []
  /-- What the claim suggests doing. Always a reading. -/
  suggestion : String := ""
  /-- Where the statement stops, or where it differs from disp. -/
  caveats : String := ""
  /-- Where the claim is discussed at length, as repository paths. -/
  docs : List String := []
  /-- Whether the claim postdates Document A (9 October 2026). -/
  newerThanDocA : Bool := false
  deriving Inhabited

/-- A definition worth a sceptical reading: the theorems are only as good as
the definitions they are about. -/
structure TrustItem where
  decl : Name
  why : String

end ProofIndex

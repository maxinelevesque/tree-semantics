/-
# Actual rejecting-helper costs for the unchanged recursive checker

Every result argument below is arbitrary raw data. The costs cover malformed shape, unequal literal
endpoints, insufficient grades, and noncanonical numeral fields. Arithmetic
is charged even when a preceding test short-circuits.

Not proved here: size-only polynomial bounds, cheap arbitrary old payloads,
proof search, evaluator fuel, allocation or output-byte costs.
-/
import TreeCalculus.GatRefusalPushNative

namespace TreeCalculus
namespace Gat

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 220000

/-- These recurrences follow the helper's actual decoded fields. In particular
reuse's first equality is charged against the SECOND child's lambda field. -/
def grpMPWork : Tree → Tree → Nat
  | .stem (.fork .leaf (.fork _ _)), .stem A => 40*Tree.gcSz A+10000
  | _, _ => 10000

def grpReuseWork (kN p : Tree) : Tree → Tree → Nat
  | .stem _, .stem (.fork .leaf (.fork lam (.fork .leaf (.fork _ _)))) =>
      r15RefReuseWork kN p lam
  | _, _ => 10000

def grpSealWork (kN q : Tree) : Tree → Nat
  | .stem (.fork .leaf (.fork lam (.fork .leaf (.fork _ _)))) =>
      r15RefSealWork kN q lam
  | _ => 10000

def grpTailWork (kN p q : Tree) : Tree → Tree → Nat
  | .stem (.fork .leaf (.fork box psi)), .stem (.fork .leaf (.fork _ lam)) =>
      r15RefTailWork kN p q box psi lam
  | _, _ => 10000

theorem grpUnwrap_cost (x : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram [x] r15RefUnwrapF (r15RefUnwrap x) 1000 := by
  cases x with
  | leaf => exact .weaken (.caseLeaf (.var rfl) .leaf) (by decide)
  | fork a b => exact .weaken (.caseFork (.var rfl) .leaf) (by decide)
  | stem y =>
    cases y with
    | leaf => exact .weaken (.caseStem (.var rfl) (.caseLeaf (.var rfl) .leaf)) (by decide)
    | stem a => exact .weaken (.caseStem (.var rfl) (.caseStem (.var rfl) .leaf)) (by decide)
    | fork a b =>
      exact .weaken (.caseStem (.var rfl) (.caseFork (.var rfl) (.stem (.var rfl)))) (by decide)

theorem grpMP_cost (x y : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram [.fork x y] r15RefRecMPF
      (r15RefRecMP x y) (grpMPWork x y) := by
  cases x with
  | stem impl =>
    cases impl with
    | fork tag rhs =>
      cases tag with
      | leaf =>
        cases rhs with
        | fork A B =>
          cases y with
          | stem A' =>
            have ie := r15RefRecursiveOld_cost (gsuEq_cost A A')
            by_cases he : A = A' <;>
              simp only [he, decide_true, decide_false] at ie <;>
              simp only [grpMPWork, r15RefRecMP, he, ite_true, ite_false] <;>
              unfold r15RefRecMPF <;> r15Ref_run
          | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecMPF; r15Ref_run
        | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecMPF; r15Ref_run
      | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecMPF; r15Ref_run
    | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecMPF; r15Ref_run
  | _ => change Tree.gcRunLe _ _ _ .leaf 10000; unfold r15RefRecMPF; r15Ref_run

theorem grpNec_cost (kN p x : Tree) :
    Tree.gcRunLe r15RefRecursiveProgram [.fork kN (.fork p x)] r15RefRecNecF
      (r15RefRecNec kN p x) (r15RefNecWork kN p) := by
  cases x with
  | leaf => unfold r15RefRecNecF r15RefRecNec r15RefNecWork; r15Ref_run
  | fork a b => unfold r15RefRecNecF r15RefRecNec r15RefNecWork; r15Ref_run
  | stem s =>
    have iz := r15RefRecursiveOld_cost (gsuSizeB_cost p)
    have il := r15RefRecursiveOld_cost (gsuLL_cost (gpwSizeB p) kN).1
    cases hb : (gpwLL (gpwSizeB p) kN).1 <;>
      rw [hb] at il <;>
      simp [r15RefRecNec, hb] <;>
      simp only [r15RefRecNecF, r15RefNecWork, gpwQ, gpwBox] <;> r15Ref_run

end Gat
end TreeCalculus
